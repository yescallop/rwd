/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.Umlaufsatz.PolygonUmlaufsatz

/-!
# Ear-Cut / Diagonal-Split Induction for the Discrete Hopf Umlaufsatz

This file completes the strong induction on `K ≥ 3` proving:
- `Rwd.SimplePoly.turningSum_and_rightExt`
- `Rwd.SimplePoly.turningSum_eq_two_pi_of_lexMin_pos`
- `Rwd.SimplePoly.turningSum_eq_neg_two_pi_of_lexMin_neg`
- `Rwd.SimplePoly.turningSum_eq_pm_two_pi`
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

namespace SimplePoly

/-! ### Section 1: Disjointness, thickenings, and the 4-point angular order lemma -/

lemma polyCross_eq_of_seg_disjoint {K : ℕ} [NeZero K] (P : SimplePoly K) {a b : Plane}
    (hdisj : ∀ i : Fin K, Disjoint (closedSeg a b) (closedSeg (P.v i) (P.v (i + 1)))) :
    P.polyCross a = P.polyCross b := by
  refine chainCross_eq_of_seg_disjoint P.seq_closed fun k hk ↦ ?_
  rw [P.seq_of_lt hk]
  have hsucc : P.seq (k + 1) = P.v ((⟨k, hk⟩ : Fin K) + 1) := P.seq_succ ⟨k, hk⟩
  rw [hsucc]
  exact hdisj ⟨k, hk⟩

lemma isCompact_closedSeg (a b : Plane) : IsCompact (closedSeg a b) := by
  have hcont : Continuous (fun t : ℝ ↦ a + t • (b - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact isCompact_Icc.image hcont

/-- If a compact set `S` is disjoint from all edges `i ∈ F` of `P`, then there is a uniform
margin `η > 0` such that every point within `dist < η` of `S` avoids all edges `i ∈ F`. -/
lemma exists_margin_avoiding_edges {K : ℕ} [NeZero K] (P : SimplePoly K)
    {S : Set Plane} (hS : IsCompact S) (F : Finset (Fin K))
    (hdisj : ∀ i ∈ F, Disjoint S (closedSeg (P.v i) (P.v (i + 1)))) :
    ∃ η > 0, ∀ z ∈ S, ∀ w : Plane, dist w z < η →
      ∀ i ∈ F, w ∉ closedSeg (P.v i) (P.v (i + 1)) := by
  let U : Set Plane := ⋃ i ∈ F, closedSeg (P.v i) (P.v (i + 1))
  have hU_closed : IsClosed U :=
    isClosed_biUnion_finset fun i _ ↦ isClosed_closedSeg (P.v i) (P.v (i + 1))
  have hsub : S ⊆ Uᶜ := by
    intro x hx hxU
    simp only [U, Set.mem_iUnion, exists_prop] at hxU
    obtain ⟨i, hi, hxi⟩ := hxU
    exact Set.disjoint_left.mp (hdisj i hi) hx hxi
  obtain ⟨η, hη, hthick⟩ := hS.exists_thickening_subset_open hU_closed.isOpen_compl hsub
  refine ⟨η, hη, fun z hz w hw i hi hwi ↦ ?_⟩
  have hmem : w ∈ Metric.thickening η S := Metric.mem_thickening_iff.mpr ⟨z, hz, hw⟩
  have hnotU : w ∉ U := hthick hmem
  exact hnotU (Set.mem_biUnion hi hwi)

/-- Counterclockwise rotation of a vector `u` by angle `α`. -/
noncomputable def rotAng (α : ℝ) (u : Plane) : Plane :=
  (Real.cos α * u.1 - Real.sin α * u.2, Real.sin α * u.1 + Real.cos α * u.2)

lemma rotAng_eq_add_rightNormal (α : ℝ) (u : Plane) :
    rotAng α u = Real.cos α • u - Real.sin α • rightNormal u := by
  ext <;> simp [rotAng, rightNormal]; ring

lemma toComplex_rotAng (α : ℝ) (u : Plane) :
    toComplex (rotAng α u) = Complex.exp ((α : ℂ) * Complex.I) * toComplex u := by
  apply Complex.ext
  · simp [toComplex, rotAng, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp [toComplex, rotAng, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring


private lemma arg_exp_mul_I_coe_angle (x : ℝ) :
    ((Complex.exp ((x : ℂ) * Complex.I)).arg : Real.Angle) = (x : Real.Angle) := by
  rw [Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]

lemma dist_add_rotAng (p u : Plane) (α ε : ℝ) (hε : 0 ≤ ε) :
    dist (p + ε • rotAng α u) p ≤ ε * (|u.1| + |u.2|) := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  gcongr
  rw [Prod.norm_def]
  apply max_le
  · simp only [Real.norm_eq_abs, rotAng]
    calc |Real.cos α * u.1 - Real.sin α * u.2|
        ≤ |Real.cos α * u.1| + |Real.sin α * u.2| := abs_sub _ _
      _ = |Real.cos α| * |u.1| + |Real.sin α| * |u.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |u.1| + 1 * |u.2| := by
        gcongr
        · exact Real.abs_cos_le_one α
        · exact Real.abs_sin_le_one α
      _ = |u.1| + |u.2| := by ring
  · simp only [Real.norm_eq_abs, rotAng]
    calc |Real.sin α * u.1 + Real.cos α * u.2|
        ≤ |Real.sin α * u.1| + |Real.cos α * u.2| := abs_add_le _ _
      _ = |Real.sin α| * |u.1| + |Real.cos α| * |u.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |u.1| + 1 * |u.2| := by
        gcongr
        · exact Real.abs_sin_le_one α
        · exact Real.abs_cos_le_one α
      _ = |u.1| + |u.2| := by ring

/-- Every point on the chord between `rotAng α u` and `rotAng β u` (for `0 < α < β < 2π`
with `β - α < π`) avoids the positive ray of `u` and the positive ray of `rotAng φ u`
whenever `β < φ < 2π`. -/
lemma rotAng_chord_avoids_rays {u : Plane} (hu : u ≠ 0) {α β φ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hgap : β - α < Real.pi) (hβφ : β < φ) (hφ : φ < 2 * Real.pi)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let v := (1 - s) • rotAng α u + s • rotAng β u
    (∀ c : ℝ, 0 ≤ c → v ≠ c • u) ∧ (∀ c : ℝ, 0 ≤ c → v ≠ c • rotAng φ u) := by
  intro v
  have huc : toComplex u ≠ 0 := toComplex_ne_zero hu
  set mid : ℝ := (α + β) / 2
  set δ : ℝ := (β - α) / 2
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδhi : δ < Real.pi / 2 := by dsimp only [δ]; linarith
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδhi⟩
  set wC : ℂ := ⟨Real.cos δ, (2 * s - 1) * Real.sin δ⟩
  have hvC : toComplex v / toComplex u = Complex.exp ((mid : ℂ) * Complex.I) * wC := by
    have hv_lin : toComplex v =
        ((1 - s : ℝ) : ℂ) * toComplex (rotAng α u) + (s : ℂ) * toComplex (rotAng β u) := by
      apply Complex.ext <;> simp [v, toComplex]
    rw [hv_lin, toComplex_rotAng, toComplex_rotAng]
    have hpull : ((1 - s : ℝ) : ℂ) * (Complex.exp (↑α * Complex.I) * toComplex u) +
        (s : ℂ) * (Complex.exp (↑β * Complex.I) * toComplex u) =
        (((1 - s : ℝ) : ℂ) * Complex.exp (↑α * Complex.I) +
          (s : ℂ) * Complex.exp (↑β * Complex.I)) * toComplex u := by ring
    rw [hpull, mul_div_cancel_right₀ _ huc]
    have hα_eq : ((α : ℂ) * Complex.I) = ((mid : ℂ) * Complex.I) + ((-δ : ℂ) * Complex.I) := by
      push_cast [mid, δ]; ring
    have hβ_eq : ((β : ℂ) * Complex.I) = ((mid : ℂ) * Complex.I) + ((δ : ℂ) * Complex.I) := by
      push_cast [mid, δ]; ring
    rw [hα_eq, hβ_eq, Complex.exp_add, Complex.exp_add]
    have hfact : ((1 - s : ℝ) : ℂ) *
        (Complex.exp (↑mid * Complex.I) * Complex.exp (-↑δ * Complex.I)) +
        (s : ℂ) * (Complex.exp (↑mid * Complex.I) * Complex.exp (↑δ * Complex.I)) =
        Complex.exp (↑mid * Complex.I) *
          (((1 - s : ℝ) : ℂ) * Complex.exp (-↑δ * Complex.I) +
            (s : ℂ) * Complex.exp (↑δ * Complex.I)) := by ring
    rw [hfact]; congr 1
    rw [show (-↑δ : ℂ) * Complex.I = (((-δ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    apply Complex.ext
    · simp [wC, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
    · simp [wC, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  have hwC_ne : wC ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [wC] at this; linarith
  -- Bound `|wC.arg| ≤ δ` via `cos |wC.arg| = cos δ / ‖wC‖ ≥ cos δ`!
  have hwC_arg : -δ ≤ wC.arg ∧ wC.arg ≤ δ := by
    have hnorm_le : ‖wC‖ ≤ 1 := by
      rw [Complex.norm_def, Real.sqrt_le_one]
      have hnsq : Complex.normSq wC =
          (Real.cos δ) ^ 2 + ((2 * s - 1) * Real.sin δ) ^ 2 := by
        simp [Complex.normSq, wC, sq]
      rw [hnsq]
      have hsq1 : (2 * s - 1) ^ 2 ≤ 1 := by nlinarith
      have hsin_sq : ((2 * s - 1) * Real.sin δ) ^ 2 ≤ (Real.sin δ) ^ 2 := by
        nlinarith [sq_nonneg (Real.sin δ)]
      linarith [Real.cos_sq_add_sin_sq δ]
    have hcos_ge : Real.cos δ ≤ Real.cos |wC.arg| := by
      rw [Real.cos_abs, Complex.cos_arg hwC_ne]
      have : wC.re = Real.cos δ := rfl
      rw [this]
      exact le_div_iff₀ (norm_pos_iff.mpr hwC_ne) |>.mpr (by nlinarith)
    have habs_lt : |wC.arg| ≤ Real.pi := abs_le.mpr
      ⟨le_of_lt (Complex.neg_pi_lt_arg wC), Complex.arg_le_pi wC⟩
    have habs_le : |wC.arg| ≤ δ := by
      by_contra hgt
      push Not at hgt
      have hstrict : Real.cos |wC.arg| < Real.cos δ :=
        Real.strictAntiOn_cos ⟨le_of_lt hδ0, by linarith⟩ ⟨abs_nonneg _, habs_lt⟩ hgt
      linarith
    exact abs_le.mp habs_le
  have hθ_range : α ≤ mid + wC.arg ∧ mid + wC.arg ≤ β := by
    dsimp only [mid, δ] at hwC_arg ⊢; constructor <;> linarith
  have hv_angle : ((toComplex v / toComplex u).arg : Real.Angle) =
      ((mid + wC.arg : ℝ) : Real.Angle) := by
    rw [hvC, Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hwC_ne,
      arg_exp_mul_I_coe_angle, Real.Angle.coe_add]
  constructor
  · intro c hc heq
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc with rfl | hpos
      · exfalso
        have h0 : toComplex v / toComplex u = 0 := by
          rw [heq, zero_smul]; simp only [div_eq_zero_iff]; exact Or.inl rfl
        rw [hvC] at h0
        exact mul_ne_zero (Complex.exp_ne_zero _) hwC_ne h0
      · exact hpos
    have hdiv : toComplex v / toComplex u = (c : ℂ) := by
      have : toComplex v = (c : ℂ) * toComplex u := by
        rw [heq]; apply Complex.ext <;> simp [toComplex]
      rw [this, mul_div_cancel_right₀ _ huc]
    rw [hdiv, Complex.arg_ofReal_of_nonneg (le_of_lt hc_pos)] at hv_angle
    have hzero : ((mid + wC.arg : ℝ) : Real.Angle) = 0 := hv_angle.symm
    rw [Real.Angle.coe_eq_zero_iff] at hzero
    obtain ⟨k, hk⟩ := hzero
    rw [zsmul_eq_mul] at hk
    have hk_gt : (0 : ℤ) < k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ 0 := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    have hk_lt : k < 1 := by
      by_contra hge; push Not at hge
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    omega
  · intro c hc heq
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc with rfl | hpos
      · exfalso
        have h0 : toComplex v / toComplex u = 0 := by
          rw [heq, zero_smul]; simp only [div_eq_zero_iff]; exact Or.inl rfl
        rw [hvC] at h0
        exact mul_ne_zero (Complex.exp_ne_zero _) hwC_ne h0
      · exact hpos
    have hdiv : toComplex v / toComplex u = (c : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      have : toComplex v = (c : ℂ) * toComplex (rotAng φ u) := by
        rw [heq]; apply Complex.ext <;> simp [toComplex]
      rw [this, toComplex_rotAng, ← mul_assoc, mul_div_cancel_right₀ _ huc]
    rw [hdiv, Complex.arg_ofReal_mul hc_pos, arg_exp_mul_I_coe_angle] at hv_angle
    have hsub : ((φ - (mid + wC.arg) : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, hv_angle, sub_self]
    rw [Real.Angle.coe_eq_zero_iff] at hsub
    obtain ⟨k, hk⟩ := hsub
    rw [zsmul_eq_mul] at hk
    have hk_gt : (0 : ℤ) < k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ 0 := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    have hk_lt : k < 1 := by
      by_contra hge; push Not at hge
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    omega

/-- Any nonzero vector `v` not a positive scalar multiple of `u` is a positive scalar multiple
of `rotAng (ccwAngle u v) u`. -/
lemma eq_pos_smul_rotAng_ccwAngle {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ v = c • rotAng (ccwAngle u v) u := by
  have huc : toComplex u ≠ 0 := toComplex_ne_zero hu
  have hvc : toComplex v ≠ 0 := toComplex_ne_zero hv
  set z : ℂ := toComplex v / toComplex u
  have hz : z ≠ 0 := div_ne_zero hvc huc
  refine ⟨‖z‖, norm_pos_iff.mpr hz, ?_⟩
  have harg_eq : ((ccwAngle u v : ℝ) : Real.Angle) = (z.arg : Real.Angle) := by
    unfold ccwAngle turnAngle
    split_ifs
    · rfl
    · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  have hexp : Complex.exp ((ccwAngle u v : ℂ) * Complex.I) =
      Complex.exp ((z.arg : ℂ) * Complex.I) := by
    have hsub : ((ccwAngle u v - z.arg : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, harg_eq, sub_self]
    have h := Real.Angle.coe_eq_zero_iff.mp hsub
    obtain ⟨k, hk⟩ := h
    rw [zsmul_eq_mul] at hk
    have h2 : (ccwAngle u v : ℂ) * Complex.I =
        (z.arg : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hk' : (ccwAngle u v : ℂ) = (z.arg : ℂ) + (k : ℂ) * (2 * Real.pi) := by
        have hreal : ccwAngle u v = z.arg + (k : ℝ) * (2 * Real.pi) := by linarith
        exact_mod_cast hreal
      rw [hk']; ring
    rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hpolar : (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have hC : toComplex v = (‖z‖ : ℂ) * toComplex (rotAng (ccwAngle u v) u) := by
    rw [toComplex_rotAng, hexp, ← mul_assoc, hpolar]
    simp [z, div_mul_cancel₀ _ huc]
  apply Prod.ext
  · simpa [toComplex] using congrArg Complex.re hC
  · simpa [toComplex] using congrArg Complex.im hC

set_option maxHeartbeats 600000 in
-- Four-step polygonal path homotopy in the vertex neighborhood.
/-- **Angular order lemma (`ccwAngle_lt_of_rightExt`)**:
If `P : SimplePoly K` satisfies `HasRightExt` and a ray `w ≠ 0` from vertex `P.v i₀`
(not positively collinear with `e_out = P.edge i₀` or `-e_in = -P.edge (i₀ - 1)`)
enters the exterior (`P.polyCross (P.v i₀ + ε • w) = false` for all small `ε > 0`),
then `ccwAngle (P.edge i₀) (-P.edge (i₀ - 1)) < ccwAngle (P.edge i₀) w`. -/
lemma ccwAngle_lt_of_rightExt {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hExt : P.HasRightExt) (i₀ : Fin K) {w : Plane} (hw : w ≠ 0)
    (h_ne_out : ∀ c : ℝ, 0 < c → w ≠ c • P.edge i₀)
    (h_ne_in : ∀ c : ℝ, 0 < c → w ≠ c • (-P.edge (i₀ - 1)))
    (h_ext_w : ∃ r₁ > 0, ∀ ε : ℝ, 0 < ε → ε < r₁ → P.polyCross (P.v i₀ + ε • w) = false) :
    ccwAngle (P.edge i₀) (-P.edge (i₀ - 1)) < ccwAngle (P.edge i₀) w := by
  set u := P.edge i₀
  set v_in := -P.edge (i₀ - 1)
  have hu : u ≠ 0 := P.edge_ne_zero i₀
  have hvin : v_in ≠ 0 := neg_ne_zero.mpr (P.edge_ne_zero (i₀ - 1))
  set φ := ccwAngle u v_in
  set θ := ccwAngle u w
  have hθ_pos : 0 < θ := ccwAngle_pos
  have hφ_pos : 0 < φ := ccwAngle_pos
  -- Both `θ < 2π` and `φ < 2π` (neither `w` nor `v_in` is a positive multiple of `u`!).
  have h_vin_ne_u : ∀ c : ℝ, 0 < c → v_in ≠ c • u := by
    intro c hc heq
    have hback := P.hno_back (i₀ - 1) c⁻¹ (inv_pos.mpr hc)
    have h1 : i₀ - 1 + 1 = i₀ := sub_add_cancel i₀ 1
    rw [h1] at hback
    apply hback
    have heq' : P.v (i₀ - 1) - P.v i₀ = c • (P.v (i₀ + 1) - P.v i₀) := by
      simpa [v_in, u, edge, h1] using heq
    rw [heq', smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
  have hccw_lt_2pi : ∀ z : Plane, z ≠ 0 → (∀ c : ℝ, 0 < c → z ≠ c • u) →
      ccwAngle u z < 2 * Real.pi := by
    intro z hz hne
    have hle := ccwAngle_le_two_pi (u := u) (v := z)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨c, hc, hzc⟩ := eq_pos_smul_rotAng_ccwAngle hu hz
    rw [heq] at hzc
    have hrot2 : rotAng (2 * Real.pi) u = u := by
      ext <;> simp [rotAng, Real.cos_two_pi, Real.sin_two_pi]
    rw [hrot2] at hzc
    exact hne c hc hzc
  have hθ_lt : θ < 2 * Real.pi := hccw_lt_2pi w hw h_ne_out
  have hφ_lt : φ < 2 * Real.pi := hccw_lt_2pi v_in hvin h_vin_ne_u
  -- Express `v_in` and `w` as positive multiples of `rotAng φ u` and `rotAng θ u`.
  obtain ⟨c_in, hc_in, hvin_eq⟩ := eq_pos_smul_rotAng_ccwAngle hu hvin
  obtain ⟨c_w, hc_w, hw_eq⟩ := eq_pos_smul_rotAng_ccwAngle hu hw
  have hθ_ne_φ : θ ≠ φ := by
    intro heq
    change w = c_w • rotAng θ u at hw_eq; rw [heq] at hw_eq
    apply h_ne_in (c_w / c_in) (div_pos hc_w hc_in)
    rw [hw_eq, hvin_eq, smul_smul, div_mul_cancel₀ _ (ne_of_gt hc_in)]
  -- Suppose for contradiction `θ < φ`.
  by_contra hle
  push Not at hle
  have hθφ : θ < φ := lt_of_le_of_ne hle hθ_ne_φ
  -- Step 1: get radius `r₀ > 0` around `P.v i₀` avoiding all non-incident edges of `P`.
  let F_non : Finset (Fin K) := (Finset.univ.erase i₀).erase (i₀ - 1)
  have hdisj_v : ∀ i ∈ F_non,
      Disjoint ({P.v i₀} : Set Plane) (closedSeg (P.v i) (P.v (i + 1))) := by
    intro i hi
    simp only [F_non, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    rw [Set.disjoint_singleton_left]
    intro hmem
    have hmem0 : P.v i₀ ∈ closedSeg (P.v i₀) (P.v (i₀ + 1)) :=
      ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    have hinter := P.hinter i₀ i hi.2.symm
    have hne1 : i ≠ i₀ + 1 := by
      intro heq
      subst heq
      have hsub := Set.mem_inter hmem0 hmem
      rw [hinter] at hsub
      simp only [↓reduceIte, Set.mem_singleton_iff] at hsub
      exact P.hstep i₀ hsub.symm
    have hne2 : i₀ ≠ i + 1 := fun heq ↦ hi.1 (by rw [heq]; abel)
    rw [ite_eq_right hne1, ite_eq_right hne2] at hinter
    exact Set.notMem_empty (P.v i₀) (hinter ▸ Set.mem_inter hmem0 hmem)
  obtain ⟨r₀, hr₀, hr₀_avoid⟩ := P.exists_margin_avoiding_edges isCompact_singleton F_non hdisj_v
  -- Step 2: get `δ_ext > 0` from `hExt i₀` and `r₁ > 0` from `h_ext_w`.
  obtain ⟨δ_ext, hδ_ext, hExt_i₀⟩ := hExt i₀
  obtain ⟨r₁, hr₁, hExt_w⟩ := h_ext_w
  -- Step 3: choose `ε > 0` small enough that:
  -- * `ε * (|u.1| + |u.2|) < r₀` (so all 4 arc points lie in `B(P.v i₀, r₀)`)
  -- * `ε * Real.cos (θ / 8) < 1 / 2` (so `ε * cos(θ/8) • u` is strictly before `midEdge i₀`)
  -- * `ε / c_w < r₁` (so `P.v i₀ + ε • rotAng θ u` has `polyCross = false`)
  set Nu : ℝ := |u.1| + |u.2|
  have hNu_pos : 0 < Nu := by
    by_contra h; push Not at h
    have h1 : u.1 = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg u.2]) (abs_nonneg u.1))
    have h2 : u.2 = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg u.1]) (abs_nonneg u.2))
    exact hu (Prod.ext h1 h2)
  set α₀ : ℝ := θ / 8
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; linarith
  have hα₀_lt : α₀ < Real.pi / 4 := by dsimp only [α₀]; linarith
  have hcos_α₀ : 0 < Real.cos α₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_α₀ : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα₀_pos (by linarith)
  set ε : ℝ := min (r₀ / (2 * Nu)) (min (1 / 4) (r₁ * c_w / 2))
  have hε_pos : 0 < ε := lt_min (div_pos hr₀ (by positivity))
    (lt_min (by norm_num) (div_pos (mul_pos hr₁ hc_w) (by norm_num)))
  -- Now get uniform margin `η_seg > 0` around the closed sub-segment
  -- `S_seg = closedSeg (P.v i₀ + (ε * cos α₀) • u) (P.midEdge i₀)` avoiding ALL edges `j ≠ i₀`!
  set s₀ : ℝ := ε * Real.cos α₀
  have hs₀_pos : 0 < s₀ := mul_pos hε_pos hcos_α₀
  have hs₀_lt : s₀ < 1 / 2 := by
    have hε14 : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hcos1 : Real.cos α₀ ≤ 1 := Real.cos_le_one α₀
    nlinarith
  set a_seg : Plane := P.v i₀ + s₀ • u
  set b_seg : Plane := P.midEdge i₀
  have hdisj_seg : ∀ j ∈ Finset.univ.erase i₀,
      Disjoint (closedSeg a_seg b_seg) (closedSeg (P.v j) (P.v (j + 1))) := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_j
    -- Every `z ∈ closedSeg a_seg b_seg` is `P.v i₀ + t • u` with `t ∈ [s₀, 1/2] ⊂ (0, 1)`.
    rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    set τ : ℝ := (1 - t) * s₀ + t * (1 / 2)
    have hτ0 : 0 < τ := by dsimp only [τ]; nlinarith
    have hτ1 : τ < 1 := by dsimp only [τ]; nlinarith
    have hzeq : a_seg + t • (b_seg - a_seg) = P.v i₀ + τ • u := by
      have hb : b_seg = P.v i₀ + (1 / 2 : ℝ) • u := by
        simp only [b_seg, midEdge, u, edge]; ext <;> simp <;> ring
      rw [hb]; simp only [a_seg, τ]; ext <;> simp <;> ring
    dsimp only at hz_j; rw [hzeq] at hz_j
    have hz_i₀ : P.v i₀ + τ • u ∈ closedSeg (P.v i₀) (P.v (i₀ + 1)) :=
      ⟨τ, ⟨le_of_lt hτ0, le_of_lt hτ1⟩, rfl⟩
    have hinter := P.hinter i₀ j hj.symm
    have hmem := Set.mem_inter hz_i₀ hz_j
    rw [hinter] at hmem
    split_ifs at hmem with h1 h2
    · rw [Set.mem_singleton_iff] at hmem
      have : (1 - τ) • u = 0 := by
        have hpeq : P.v i₀ + τ • u = P.v i₀ + (1 : ℝ) • u := by
          rw [hmem, h1]; simp [u, edge]
        ext
        · have hf := congrArg Prod.fst hpeq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, one_mul] at hf
          simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_eq_zero]; right; nlinarith
        · have hs := congrArg Prod.snd hpeq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, one_mul] at hs
          simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_eq_zero]; right; nlinarith
      rcases smul_eq_zero.mp this with h | h
      · linarith
      · exact hu h
    · rw [Set.mem_singleton_iff] at hmem
      have : τ • u = 0 := by
        have := congrArg (fun x ↦ x - P.v i₀) hmem; simpa using this
      rcases smul_eq_zero.mp this with h | h
      · linarith
      · exact hu h
    · exact Set.notMem_empty _ hmem
  obtain ⟨η_seg, hη_seg, hη_avoid⟩ :=
    P.exists_margin_avoiding_edges (isCompact_closedSeg a_seg b_seg)
      (Finset.univ.erase i₀) hdisj_seg
  -- Pick a small `η > 0` with `η < δ_ext`, `η * Nu < η_seg`, and `η ≤ ε * Real.sin α₀`.
  set η : ℝ := min (δ_ext / 2) (min (η_seg / (2 * Nu)) (ε * Real.sin α₀))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (div_pos hη_seg (by positivity))
    (mul_pos hε_pos hsin_α₀))
  -- Point `q_L = b_seg - η • rightNormal u` has `P.polyCross q_L = true`!
  set q_L : Plane := b_seg - η • rightNormal u
  have hqL_true : P.polyCross q_L = true :=
    (hExt_i₀ η hη_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2
  -- Point `q'_L = a_seg - η • rightNormal u`: segment `[q_L, q'_L]` avoids ALL edges of `P`!
  set q'_L : Plane := a_seg - η • rightNormal u
  have h_qL_eq : P.polyCross q_L = P.polyCross q'_L := by
    apply P.polyCross_eq_of_seg_disjoint
    intro j
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_j
    rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    set z₀ : Plane := b_seg + t • (a_seg - b_seg)
    have hz0_in : z₀ ∈ closedSeg a_seg b_seg := by
      rw [closedSeg_comm]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hzeq : q_L + t • (q'_L - q_L) = z₀ - η • rightNormal u := by
      simp only [q_L, q'_L, z₀]; ext <;> simp <;> ring
    dsimp only at hz_j; rw [hzeq] at hz_j
    by_cases hj : j = i₀
    · rw [hj] at hz_j
      -- `z₀ - η • rightNormal u` has `det2 u (· - P.v i₀) = +η * ‖u‖² > 0`, whereas every point
      -- on `closedSeg (P.v i₀) (P.v (i₀ + 1))` has `det2 u (· - P.v i₀) = 0`!
      rcases hz_j with ⟨s, _, hs⟩
      have hdet0 : det2 u ((P.v i₀ + s • u) - P.v i₀) = 0 := by simp [det2]; ring
      have hdet_pos : 0 < det2 u ((z₀ - η • rightNormal u) - P.v i₀) := by
        have hz0_u : ∃ τ : ℝ, z₀ = P.v i₀ + τ • u := by
          rcases hz0_in with ⟨r, _, hr⟩
          have hb : b_seg = P.v i₀ + (1 / 2 : ℝ) • u := by
            simp only [b_seg, midEdge, u, edge]; ext <;> simp <;> ring
          refine ⟨(1 - r) * s₀ + r * (1 / 2), ?_⟩
          rw [← hr, hb]; simp only [a_seg]; ext <;> simp <;> ring
        obtain ⟨τ, hτ⟩ := hz0_u
        rw [hτ]
        have hcalc : det2 u (P.v i₀ + τ • u - η • rightNormal u - P.v i₀) =
            -η * det2 u (rightNormal u) := by simp [det2, rightNormal]; ring
        rw [hcalc]
        nlinarith [det2_rightNormal_neg hu]
      have hs' : P.v i₀ + s • u = z₀ - η • rightNormal u := by simpa [u, edge] using hs
      rw [hs'] at hdet0; linarith
    · have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hdist : dist (z₀ - η • rightNormal u) z₀ < η_seg := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt hη_pos)]
        have hnr : ‖rightNormal u‖ ≤ Nu := by
          rw [Prod.norm_def]; simp only [Real.norm_eq_abs, rightNormal, abs_neg, Nu]
          exact max_le (by linarith [abs_nonneg u.1]) (by linarith [abs_nonneg u.2])
        have hη_le : η ≤ η_seg / (2 * Nu) := (min_le_right _ _).trans (min_le_left _ _)
        have hmul : η * Nu ≤ η_seg / 2 := by
          have := mul_le_mul_of_nonneg_right hη_le (le_of_lt hNu_pos)
          rwa [show η_seg / (2 * Nu) * Nu = η_seg / 2 by field_simp [ne_of_gt hNu_pos]] at this
        have : η * ‖rightNormal u‖ ≤ η * Nu := mul_le_mul_of_nonneg_left hnr (le_of_lt hη_pos)
        linarith
      exact hη_avoid z₀ hz0_in (z₀ - η • rightNormal u) hdist j hj_mem hz_j
  -- Now express `q'_L` as `P.v i₀ + ε' • rotAng α' u` with `α' ∈ (0, α₀]` and `ε' ≤ ε`!
  -- Specifically: `q'_L - P.v i₀ = s₀ • u - η • rightNormal u`.
  -- Connect `q'_L` to `p₁ = P.v i₀ + ε • rotAng α₀ u`!
  -- Notice `p₁ - P.v i₀ = s₀ • u - (ε * sin α₀) • rightNormal u` (SAME `s₀`!),
  -- so `[q'_L, p₁]` is `P.v i₀ + s₀ • u - t' • rightNormal u` with `t' ∈ [η, ε * sin α₀]`!
  -- Every point on `[q'_L, p₀]` has `dist · (P.v i₀) < r₀` and `det2 u (· - P.v i₀) > 0`.
  -- AND `ccwAngle u (· - P.v i₀) ∈ (0, α₀]` (so it avoids `u` and `v_in` too!).
  set p : ℕ → Plane := fun k ↦ P.v i₀ + ε • rotAng ((k : ℝ) * (θ / 4)) u
  have hεNu : ε * Nu < r₀ := by
    have h1 : ε ≤ r₀ / (2 * Nu) := min_le_left _ _
    have h2 : ε * Nu ≤ r₀ / 2 := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hNu_pos)
      rwa [show r₀ / (2 * Nu) * Nu = r₀ / 2 by field_simp [ne_of_gt hNu_pos]] at this
    linarith
  -- Helper: any chord `[P.v i₀ + ε • rotAng α u, P.v i₀ + ε • rotAng β u]` with
  -- `0 < α < β ≤ θ` and `β - α < π` avoids ALL edges of `P`!
  have hchord_eq : ∀ α β : ℝ, 0 < α → α < β → β - α < Real.pi → β ≤ θ →
      P.polyCross (P.v i₀ + ε • rotAng α u) = P.polyCross (P.v i₀ + ε • rotAng β u) := by
    intro α β hα hαβ hgap hβθ
    apply P.polyCross_eq_of_seg_disjoint
    intro j
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_j
    rcases hz_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hzeq : (P.v i₀ + ε • rotAng α u) +
        s • ((P.v i₀ + ε • rotAng β u) - (P.v i₀ + ε • rotAng α u)) =
        P.v i₀ + ε • ((1 - s) • rotAng α u + s • rotAng β u) := by
      ext <;> simp <;> ring
    dsimp only at hz_j; rw [hzeq] at hz_j
    by_cases hj1 : j = i₀
    · rw [hj1] at hz_j
      rcases hz_j with ⟨t, ⟨ht0, ht1⟩, ht_eq⟩
      have hveq : (1 - s) • rotAng α u + s • rotAng β u = (t / ε) • u := by
        have h1 : ε • ((1 - s) • rotAng α u + s • rotAng β u) = t • u := by
          have := congrArg (fun x ↦ x - P.v i₀) ht_eq
          simpa [u, edge] using this.symm
        rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul]
      exact (rotAng_chord_avoids_rays hu hα hαβ hgap (lt_of_le_of_lt hβθ hθφ) hφ_lt hs0 hs1).1
        (t / ε) (div_nonneg ht0 (le_of_lt hε_pos)) hveq
    · by_cases hj2 : j = i₀ - 1
      · rw [hj2] at hz_j
        rcases hz_j with ⟨t, ⟨ht0, ht1⟩, ht_eq⟩
        have h1 : i₀ - 1 + 1 = i₀ := sub_add_cancel i₀ 1
        have hveq : (1 - s) • rotAng α u + s • rotAng β u = ((1 - t) * c_in / ε) • rotAng φ u := by
          have hsub : P.v (i₀ - 1) + t • (P.v i₀ - P.v (i₀ - 1)) - P.v i₀ = (1 - t) • v_in := by
            simp only [v_in, edge, h1]; ext <;> simp <;> ring
          have h2 : ε • ((1 - s) • rotAng α u + s • rotAng β u) = (1 - t) • v_in := by
            have := congrArg (fun x ↦ x - P.v i₀) ht_eq
            rw [h1] at this
            rw [← hsub, this]; abel
          rw [hvin_eq, smul_smul] at h2
          rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul,
            inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul]
        exact (rotAng_chord_avoids_rays hu hα hαβ hgap (lt_of_le_of_lt hβθ hθφ) hφ_lt hs0 hs1).2
          ((1 - t) * c_in / ε)
          (div_nonneg (mul_nonneg (by linarith) (le_of_lt hc_in)) (le_of_lt hε_pos))
          hveq
      · have hj_mem : j ∈ F_non :=
          Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
        have hdist : dist (P.v i₀ + ε • ((1 - s) • rotAng α u + s • rotAng β u)) (P.v i₀) < r₀ := by
          have hconv : P.v i₀ + ε • ((1 - s) • rotAng α u + s • rotAng β u) - P.v i₀ =
              (1 - s) • (ε • rotAng α u) + s • (ε • rotAng β u) := by
            ext <;> simp <;> ring
          rw [dist_eq_norm, hconv]
          have hd1 : ‖ε • rotAng α u‖ ≤ ε * Nu := by
            have := dist_add_rotAng (P.v i₀) u α ε (le_of_lt hε_pos)
            rwa [dist_eq_norm, add_sub_cancel_left] at this
          have hd2 : ‖ε • rotAng β u‖ ≤ ε * Nu := by
            have := dist_add_rotAng (P.v i₀) u β ε (le_of_lt hε_pos)
            rwa [dist_eq_norm, add_sub_cancel_left] at this
          calc ‖(1 - s) • (ε • rotAng α u) + s • (ε • rotAng β u)‖
              ≤ ‖(1 - s) • (ε • rotAng α u)‖ + ‖s • (ε • rotAng β u)‖ := norm_add_le _ _
            _ = (1 - s) * ‖ε • rotAng α u‖ + s * ‖ε • rotAng β u‖ := by
              rw [norm_smul (1 - s), norm_smul s, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hs0]
            _ ≤ (1 - s) * (ε * Nu) + s * (ε * Nu) := by gcongr
            _ = ε * Nu := by ring
            _ < r₀ := hεNu
        exact hr₀_avoid (P.v i₀) (Set.mem_singleton _) _ hdist j hj_mem hz_j
  -- Connect `q'_L` to `p₀ := P.v i₀ + ε • rotAng α₀ u`!
  -- Both are `P.v i₀ + s₀ • u - t • rightNormal u` with `t ∈ [η, ε * sin α₀]`.
  set p₀ : Plane := P.v i₀ + ε • rotAng α₀ u
  have h_q'L_p0 : P.polyCross q'_L = P.polyCross p₀ := by
    apply P.polyCross_eq_of_seg_disjoint
    intro j
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_j
    rcases hz_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    set t_n : ℝ := (1 - s) * η + s * (ε * Real.sin α₀)
    have htn_pos : 0 < t_n := by
      have : η ≤ ε * Real.sin α₀ := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
    have htn_le : t_n ≤ ε * Real.sin α₀ := by
      have : η ≤ ε * Real.sin α₀ := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
    have hzeq : q'_L + s • (p₀ - q'_L) = P.v i₀ + s₀ • u - t_n • rightNormal u := by
      have hp0_eq : p₀ = P.v i₀ + s₀ • u - (ε * Real.sin α₀) • rightNormal u := by
        simp only [p₀, rotAng_eq_add_rightNormal, s₀]; ext <;> simp <;> ring
      rw [hp0_eq]; simp only [q'_L, a_seg, t_n]; ext <;> simp <;> ring
    dsimp only at hz_j; rw [hzeq] at hz_j
    by_cases hj1 : j = i₀
    · rw [hj1] at hz_j
      rcases hz_j with ⟨t, _, ht_eq⟩
      have hdet0 : det2 u ((P.v i₀ + t • u) - P.v i₀) = 0 := by simp [det2]; ring
      have hs' : P.v i₀ + t • u = P.v i₀ + s₀ • u - t_n • rightNormal u := by
        simpa [u, edge] using ht_eq
      rw [hs'] at hdet0
      have hcalc : det2 u (P.v i₀ + s₀ • u - t_n • rightNormal u - P.v i₀) =
          -t_n * det2 u (rightNormal u) := by simp [det2, rightNormal]; ring
      rw [hcalc] at hdet0
      nlinarith [det2_rightNormal_neg hu]
    · by_cases hj2 : j = i₀ - 1
      · rw [hj2] at hz_j
        -- `s₀ • u - t_n • rightNormal u` has angle in `(0, α₀] ⊂ (0, φ)`.
        rcases hz_j with ⟨t, ⟨ht0, ht1⟩, ht_eq⟩
        have h1 : i₀ - 1 + 1 = i₀ := sub_add_cancel i₀ 1
        have hsub : P.v (i₀ - 1) + t • (P.v i₀ - P.v (i₀ - 1)) - P.v i₀ = (1 - t) • v_in := by
          simp only [v_in, edge, h1]; ext <;> simp <;> ring
        have h2 : s₀ • u - t_n • rightNormal u = ((1 - t) * c_in) • rotAng φ u := by
          dsimp only at ht_eq
          have h3 := congrArg (fun x ↦ x - P.v i₀) ht_eq
          rw [h1, hsub] at h3
          have h4 : s₀ • u - t_n • rightNormal u = (1 - t) • v_in := by
            rw [h3]; abel
          rw [h4, hvin_eq, smul_smul]
        -- In `ℂ`, `(toComplex (s₀ • u - t_n • rightNormal u)) / toComplex u = ⟨s₀, t_n⟩`!
        set zC : ℂ := ⟨s₀, t_n⟩
        have hzC_eq : toComplex (s₀ • u - t_n • rightNormal u) / toComplex u = zC := by
          have hmul : toComplex (s₀ • u - t_n • rightNormal u) = zC * toComplex u := by
            apply Complex.ext <;> simp [zC, toComplex, rightNormal]
          rw [hmul, mul_div_cancel_right₀ _ (toComplex_ne_zero hu)]
        have hzC_ne : zC ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp [zC] at this; linarith
        have hzC_arg_pos : 0 < zC.arg := by
          by_contra hle0
          push Not at hle0
          have hsin_le : Real.sin zC.arg ≤ 0 := by
            have hlo := Complex.neg_pi_lt_arg zC
            have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 (le_of_lt hlo)
            exact this
          have hsin_pos : 0 < Real.sin zC.arg := by
            rw [Complex.sin_arg]; exact div_pos htn_pos (norm_pos_iff.mpr hzC_ne)
          linarith
        have hzC_arg_le : zC.arg ≤ α₀ := by
          have hnorm_le : ‖zC‖ ≤ ε := by
            rw [Complex.norm_def, Real.sqrt_le_iff]
            refine ⟨le_of_lt hε_pos, ?_⟩
            have hnsq : Complex.normSq zC = s₀ ^ 2 + t_n ^ 2 := by simp [Complex.normSq, zC, sq]
            rw [hnsq]
            have h1 : t_n ^ 2 ≤ (ε * Real.sin α₀) ^ 2 := by nlinarith
            have h2 : s₀ ^ 2 + (ε * Real.sin α₀) ^ 2 = ε ^ 2 := by
              simp only [s₀]
              linear_combination ε ^ 2 * Real.cos_sq_add_sin_sq α₀
            linarith
          have hcos_ge : Real.cos α₀ ≤ Real.cos zC.arg := by
            rw [Complex.cos_arg hzC_ne]
            have : zC.re = s₀ := rfl
            rw [this, le_div_iff₀ (norm_pos_iff.mpr hzC_ne)]
            simp only [s₀]; nlinarith
          by_contra hgt
          push Not at hgt
          have hstrict : Real.cos zC.arg < Real.cos α₀ :=
            Real.strictAntiOn_cos ⟨le_of_lt hα₀_pos, by linarith⟩
              ⟨le_of_lt hzC_arg_pos, Complex.arg_le_pi zC⟩ hgt
          linarith
        have hc_pos : 0 < (1 - t) * c_in := by
          by_contra hle0
          have h0 : (1 - t) * c_in = 0 := le_antisymm (not_lt.mp hle0)
            (mul_nonneg (by linarith) (le_of_lt hc_in))
          rw [h0, zero_smul] at h2
          rw [h2] at hzC_eq
          have h0c : toComplex (0 : Plane) = 0 := rfl
          rw [h0c, zero_div] at hzC_eq
          have : zC = 0 := hzC_eq.symm
          have := congrArg Complex.re this; simp [zC] at this; linarith
        have hdiv2 : toComplex (s₀ • u - t_n • rightNormal u) / toComplex u =
            (((1 - t) * c_in : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
          have : toComplex (s₀ • u - t_n • rightNormal u) =
              (((1 - t) * c_in : ℝ) : ℂ) * toComplex (rotAng φ u) := by
            rw [h2]; apply Complex.ext <;> simp [toComplex]
          rw [this, toComplex_rotAng, ← mul_assoc, mul_div_cancel_right₀ _ (toComplex_ne_zero hu)]
        have hang : ((φ - zC.arg : ℝ) : Real.Angle) = 0 := by
          rw [Real.Angle.coe_sub]
          have h := congrArg (fun w : ℂ ↦ (w.arg : Real.Angle)) (hzC_eq.symm.trans hdiv2)
          rw [Complex.arg_ofReal_mul hc_pos, arg_exp_mul_I_coe_angle] at h
          rw [h, sub_self]
        rw [Real.Angle.coe_eq_zero_iff] at hang
        obtain ⟨k, hk⟩ := hang; rw [zsmul_eq_mul] at hk
        have h1' : (0 : ℤ) < k := by
          by_contra h; push Not at h
          have : (k : ℝ) ≤ 0 := by exact_mod_cast h
          dsimp only [α₀] at hzC_arg_le
          nlinarith [Real.pi_pos]
        have h2' : k < 1 := by
          by_contra h; push Not at h
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
          nlinarith [Real.pi_pos]
        omega
      · have hj_mem : j ∈ F_non :=
          Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
        have hdist : dist (P.v i₀ + s₀ • u - t_n • rightNormal u) (P.v i₀) < r₀ := by
          have h1 : P.v i₀ + s₀ • u - t_n • rightNormal u - P.v i₀ =
              s₀ • u - t_n • rightNormal u := by abel
          rw [dist_eq_norm, h1]
          have hnorm_le : ‖s₀ • u - t_n • rightNormal u‖ ≤ ε * Nu := by
            rw [Prod.norm_def]
            apply max_le
            · simp only [Real.norm_eq_abs, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, rightNormal]
              calc |s₀ * u.1 - t_n * u.2|
                  ≤ |s₀ * u.1| + |t_n * u.2| := abs_sub _ _
                _ = s₀ * |u.1| + t_n * |u.2| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos hcos_α₀,
                    abs_of_pos htn_pos]
                _ ≤ ε * |u.1| + ε * |u.2| := by
                  have hs0_le : s₀ ≤ ε := by
                    simp only [s₀]; nlinarith [Real.cos_le_one α₀]
                  have htn_le' : t_n ≤ ε := by nlinarith [Real.sin_le_one α₀]
                  gcongr
                _ = ε * Nu := by ring
            · simp only [Real.norm_eq_abs, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, rightNormal]
              calc |s₀ * u.2 - t_n * (-u.1)|
                  = |s₀ * u.2 + t_n * u.1| := by ring_nf
                _ ≤ |s₀ * u.2| + |t_n * u.1| := abs_add_le _ _
                _ = s₀ * |u.2| + t_n * |u.1| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos hcos_α₀,
                    abs_of_pos htn_pos]
                _ ≤ ε * |u.2| + ε * |u.1| := by
                  have hs0_le : s₀ ≤ ε := by
                    simp only [s₀]; nlinarith [Real.cos_le_one α₀]
                  have htn_le' : t_n ≤ ε := by nlinarith [Real.sin_le_one α₀]
                  gcongr
                _ = ε * Nu := by ring
          linarith
        exact hr₀_avoid (P.v i₀) (Set.mem_singleton _) _ hdist j hj_mem hz_j
  -- Chain the 4 chords from `α₀ = θ/8` to `θ/4 → θ/2 → 3θ/4 → θ`!
  have h1 := hchord_eq α₀ (θ / 4) hα₀_pos (by dsimp only [α₀]; linarith [hθ_pos])
    (by dsimp only [α₀]; linarith [hθ_lt]) (by linarith [hθ_pos])
  have h2 := hchord_eq (θ / 4) (θ / 2) (by linarith [hθ_pos]) (by linarith [hθ_pos])
    (by linarith [hθ_lt]) (by linarith [hθ_pos])
  have h3 := hchord_eq (θ / 2) (3 * θ / 4) (by linarith [hθ_pos]) (by linarith [hθ_pos])
    (by linarith [hθ_lt]) (by linarith [hθ_pos])
  have h4 := hchord_eq (3 * θ / 4) θ (by linarith [hθ_pos]) (by linarith [hθ_pos])
    (by linarith [hθ_lt]) (le_refl θ)
  have hp_end_false : P.polyCross (P.v i₀ + ε • rotAng θ u) = false := by
    have hpt : P.v i₀ + ε • rotAng θ u = P.v i₀ + (ε / c_w) • w := by
      rw [hw_eq, smul_smul, div_mul_cancel₀ _ (ne_of_gt hc_w)]
    rw [hpt]
    have hlt_r1 : ε / c_w < r₁ := by
      have hε_le : ε ≤ r₁ * c_w / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [div_lt_iff₀ hc_w]; linarith [mul_pos hr₁ hc_w]
    exact hExt_w (ε / c_w) (div_pos hε_pos hc_w) hlt_r1
  have hcontra : true = false :=
    hqL_true.symm.trans (h_qL_eq.trans (h_q'L_p0.trans
      (h1.trans (h2.trans (h3.trans (h4.trans hp_end_false))))))
  exact Bool.noConfusion hcontra

end SimplePoly

end Rwd
