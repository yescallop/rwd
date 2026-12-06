/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.Umlaufsatz.Induction

/-!
# Discrete Hopf Umlaufsatz via Ear-Cut / Diagonal-Split Induction

This file proves the discrete Hopf Umlaufsatz for simple polygons `P : SimplePoly K` (`K ≥ 3`):
- `Rwd.SimplePoly.turningSum_and_rightExt`: strong induction on `K ≥ 3`
- `Rwd.SimplePoly.turningSum_eq_two_pi_of_lexMin_pos`
- `Rwd.SimplePoly.turningSum_eq_neg_two_pi_of_lexMin_neg`
- `Rwd.SimplePoly.turningSum_eq_pm_two_pi`
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

namespace SimplePoly

/-! ### Section 1: Angular order cyclicity and lex-min exterior rays -/

/-- If `0 < ccwAngle u v < ccwAngle u w < 2π` (all nonzero, none positively collinear),
then `ccwAngle v w < ccwAngle v u`. -/
lemma ccwAngle_cyclic_lt {u v w : Plane} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : ccwAngle u v < 2 * Real.pi) (huw : ccwAngle u w < 2 * Real.pi)
    (hlt : ccwAngle u v < ccwAngle u w) :
    ccwAngle v w < ccwAngle v u := by
  have huc := toComplex_ne_zero hu
  have hvc := toComplex_ne_zero hv
  have hwc := toComplex_ne_zero hw
  set α := ccwAngle u v
  set β := ccwAngle u w
  have hα0 : 0 < α := ccwAngle_pos
  -- Compute `ccwAngle v w = β - α` and `ccwAngle v u = 2π - α` via `Complex.arg` mod `2π`!
  have hmod : ∀ a b : Plane, a ≠ 0 → b ≠ 0 →
      ((ccwAngle a b : ℝ) : Real.Angle) = ((turnAngle a b : ℝ) : Real.Angle) := by
    intro a b _ _
    unfold ccwAngle
    split_ifs
    · rfl
    · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  have hvw_ang : ((ccwAngle v w : ℝ) : Real.Angle) = ((β - α : ℝ) : Real.Angle) := by
    rw [hmod v w hv hw, Real.Angle.coe_sub, hmod u w hu hw, hmod u v hu hv]
    unfold turnAngle
    have hdiv : toComplex w / toComplex v =
        (toComplex w / toComplex u) / (toComplex v / toComplex u) := by
      field_simp [huc, hvc]
    rw [hdiv, Complex.arg_div_coe_angle (div_ne_zero hwc huc) (div_ne_zero hvc huc)]
  have hvu_ang : ((ccwAngle v u : ℝ) : Real.Angle) = ((2 * Real.pi - α : ℝ) : Real.Angle) := by
    rw [hmod v u hv hu, Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub, hmod u v hu hv]
    unfold turnAngle
    have hdiv : toComplex u / toComplex v = (toComplex v / toComplex u)⁻¹ := by
      field_simp [huc, hvc]
    rw [hdiv, Complex.arg_inv_coe_angle]
  have huniq : ∀ x y : ℝ, 0 < x → x ≤ 2 * Real.pi → 0 < y → y < 2 * Real.pi →
      (x : Real.Angle) = (y : Real.Angle) → x = y := by
    intro x y hx0 hx2 hy0 hy2 h
    rw [← sub_eq_zero, ← Real.Angle.coe_sub, Real.Angle.coe_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [zsmul_eq_mul] at hk
    have hk1 : (-1 : ℤ) < k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ -1 := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    have hk2 : k < 1 := by
      by_contra hge; push Not at hge
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by omega
    rw [hk0] at hk; simp at hk; linarith
  have hvw_eq : ccwAngle v w = β - α :=
    huniq (ccwAngle v w) (β - α) ccwAngle_pos ccwAngle_le_two_pi
      (by linarith) (by linarith) hvw_ang
  have hvu_eq : ccwAngle v u = 2 * Real.pi - α :=
    huniq (ccwAngle v u) (2 * Real.pi - α) ccwAngle_pos ccwAngle_le_two_pi
      (by linarith) (by linarith) hvu_ang
  linarith

/-- For any `P : SimplePoly K` whose vertex `0` is lex-min, any point strictly to the left of
`P.v 0` (`q.1 < (P.v 0).1`) has `P.polyCross q = false`. -/
lemma polyCross_eq_false_of_lt_lexMin {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j)) {q : Plane} (hq : q.1 < (P.v 0).1) :
    P.polyCross q = false := by
  have hlt_all : ∀ j : Fin K, q.1 < (P.v j).1 := fun j ↦ by
    rcases hmin j with h | ⟨heq, _⟩
    · linarith
    · linarith
  have hloop : ∀ k : ℕ, k ≤ K → chainCross P.seq q k = false := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [chainCross]
      rw [ih (Nat.le_of_succ_le hk)]
      have h1 : P.seq k = P.v ⟨k, by omega⟩ := P.seq_of_lt (by omega)
      have h2 : P.seq (k + 1) = P.v (⟨k, by omega⟩ + 1) := P.seq_succ ⟨k, by omega⟩
      rw [h1, h2, segCross_of_lt_x (hlt_all _) (hlt_all _)]
      rfl
  exact hloop K (le_refl K)

/-- If `P.v 0` is lex-min, then `P.polyCross (P.v 0) = false` when `P` is shifted or tested
along a ray from `P.v 0` strictly in the exterior (CW of both incident edges or CCW of both). -/
lemma polyCross_eq_false_of_lexMin_ray {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j)) {w : Plane}
    (hlex : lexLe (0, 0) w)
    (hside : (0 < det2 w (P.v 1 - P.v 0) ∧ 0 < det2 w (P.v (0 - 1) - P.v 0)) ∨
             (0 < det2 (P.v 1 - P.v 0) w ∧ 0 < det2 (P.v (0 - 1) - P.v 0) w)) :
    ∃ r > 0, ∀ ε : ℝ, 0 < ε → ε < r → P.polyCross (P.v 0 + ε • w) = false := by
  let F_non : Finset (Fin K) := (Finset.univ.erase 0).erase (0 - 1)
  have hdisj_v : ∀ i ∈ F_non,
      Disjoint ({P.v 0} : Set Plane) (closedSeg (P.v i) (P.v (i + 1))) := by
    intro i hi
    simp only [F_non, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    rw [Set.disjoint_singleton_left]
    intro hmem
    have hmem0 : P.v 0 ∈ closedSeg (P.v 0) (P.v (0 + 1)) :=
      ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    have hinter := P.hinter 0 i hi.2.symm
    have hne1 : i ≠ 0 + 1 := by
      intro heq; subst heq
      have hsub := Set.mem_inter hmem0 hmem
      rw [hinter] at hsub; simp only [↓reduceIte, Set.mem_singleton_iff] at hsub
      exact P.hstep 0 hsub.symm
    have hne2 : (0 : Fin K) ≠ i + 1 := fun heq ↦ hi.1 (by rw [heq]; abel)
    rw [ite_eq_right hne1, ite_eq_right hne2] at hinter
    exact Set.notMem_empty (P.v 0) (hinter ▸ Set.mem_inter hmem0 hmem)
  obtain ⟨r₀, hr₀, hr₀_avoid⟩ := P.exists_margin_avoiding_edges isCompact_singleton F_non hdisj_v
  set Nw : ℝ := max (|w.1| + |w.2|) 1
  have hNw_pos : 0 < Nw := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨r₀ / (2 * Nw), div_pos hr₀ (by positivity), fun ε hε hεr ↦ ?_⟩
  have hεNw : ε * Nw < r₀ := by
    have h1 : ε * (2 * Nw) < r₀ := (lt_div_iff₀ (by positivity)).mp hεr
    nlinarith
  -- Choose waypoint `q_mid = P.v 0 + ε • (0, ±1)` and left point `q_left = P.v 0 + ε • (-1, 0)`.
  -- For `hside.1` (CW of both edges): go `w → (0, -1) → (-1, 0)`.
  -- For `hside.2` (CCW of both edges): go `w → (0, 1) → (-1, 0)`.
  set q_left : Plane := P.v 0 + ε • ((-1 : ℝ), (0 : ℝ))
  have hq_left : P.polyCross q_left = false :=
    P.polyCross_eq_false_of_lt_lexMin hmin (by simp [q_left]; linarith)
  have hnorm_le : ∀ a : Plane, max |a.1| |a.2| ≤ Nw → ‖ε • a‖ < r₀ := by
    intro a ha
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε), Prod.norm_def]
    simp only [Real.norm_eq_abs]
    nlinarith
  have hstep_disj : ∀ a b : Plane,
      max |a.1| |a.2| ≤ Nw → max |b.1| |b.2| ≤ Nw →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c : ℝ, 0 ≤ c →
        (1 - s) • a + s • b ≠ c • (P.v 1 - P.v 0)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c : ℝ, 0 ≤ c →
        (1 - s) • a + s • b ≠ c • (P.v (0 - 1) - P.v 0)) →
      P.polyCross (P.v 0 + ε • a) = P.polyCross (P.v 0 + ε • b) := by
    intro a b ha hb h_av1 h_av2
    apply P.polyCross_eq_of_seg_disjoint
    intro j
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_j
    rcases hz_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hzeq : (P.v 0 + ε • a) + s • ((P.v 0 + ε • b) - (P.v 0 + ε • a)) =
        P.v 0 + ε • ((1 - s) • a + s • b) := by ext <;> simp <;> ring
    dsimp only at hz_j; rw [hzeq] at hz_j
    by_cases hj1 : j = 0
    · rw [hj1] at hz_j
      rcases hz_j with ⟨t, ⟨ht0, _⟩, ht_eq⟩
      have h1 : ε • ((1 - s) • a + s • b) = t • (P.v 1 - P.v 0) := by
        have := congrArg (fun x ↦ x - P.v 0) ht_eq
        have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
        rw [h01] at this; simpa using this.symm
      have h2 : (1 - s) • a + s • b = (t / ε) • (P.v 1 - P.v 0) := by
        rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul]
      exact h_av1 s ⟨hs0, hs1⟩ (t / ε) (div_nonneg ht0 (le_of_lt hε)) h2
    · by_cases hj2 : j = 0 - 1
      · rw [hj2] at hz_j
        rcases hz_j with ⟨t, ⟨_, ht1⟩, ht_eq⟩
        have h1 : (0 : Fin K) - 1 + 1 = 0 := sub_add_cancel 0 1
        have hsub : P.v (0 - 1) + t • (P.v 0 - P.v (0 - 1)) - P.v 0 =
            (1 - t) • (P.v (0 - 1) - P.v 0) := by ext <;> simp <;> ring
        have h2 : ε • ((1 - s) • a + s • b) = (1 - t) • (P.v (0 - 1) - P.v 0) := by
          have := congrArg (fun x ↦ x - P.v 0) ht_eq
          rw [h1] at this; rw [← hsub, this]; abel
        have h3 : (1 - s) • a + s • b = ((1 - t) / ε) • (P.v (0 - 1) - P.v 0) := by
          rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul]
        exact h_av2 s ⟨hs0, hs1⟩ ((1 - t) / ε) (div_nonneg (by linarith) (le_of_lt hε)) h3
      · have hj_mem : j ∈ F_non :=
          Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
        have hdist : dist (P.v 0 + ε • ((1 - s) • a + s • b)) (P.v 0) < r₀ := by
          have hconv : P.v 0 + ε • ((1 - s) • a + s • b) - P.v 0 =
              (1 - s) • (ε • a) + s • (ε • b) := by ext <;> simp <;> ring
          rw [dist_eq_norm, hconv]
          calc ‖(1 - s) • (ε • a) + s • (ε • b)‖
              ≤ ‖(1 - s) • (ε • a)‖ + ‖s • (ε • b)‖ := norm_add_le _ _
            _ = (1 - s) * ‖ε • a‖ + s * ‖ε • b‖ := by
              rw [norm_smul (1 - s), norm_smul s, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hs0]
            _ < (1 - s) * r₀ + s * r₀ := by
              have ha' := hnorm_le a ha; have hb' := hnorm_le b hb
              rcases eq_or_lt_of_le hs0 with rfl | hs0' <;> nlinarith
            _ = r₀ := by ring
        exact hr₀_avoid (P.v 0) (Set.mem_singleton _) _ hdist j hj_mem hz_j
  have hlex_v : ∀ j : Fin K, j ≠ 0 → 0 ≤ (P.v j - P.v 0).1 ∧
      ((P.v j - P.v 0).1 = 0 → 0 < (P.v j - P.v 0).2) := by
    intro j hj
    rcases hmin j with h | ⟨heq, hle⟩
    · refine ⟨by simp; linarith, fun h0 ↦ by simp at h0; linarith⟩
    · refine ⟨by simp [heq], fun _ ↦ ?_⟩
      simp only [Prod.snd_sub]
      refine lt_of_le_of_ne (by linarith) fun h2 ↦
        hj (P.injective_v (Prod.ext heq.symm (by linarith)))
  have hv1_ne : (1 : Fin K) ≠ 0 := by
    intro h; exact P.hstep 0 (by rw [zero_add, h])
  have hvm_ne : (0 : Fin K) - 1 ≠ 0 := by
    intro h; exact P.hstep (0 - 1) (by rw [sub_add_cancel, h])
  have hw_bound : max |w.1| |w.2| ≤ Nw :=
    le_trans (max_le (by linarith [abs_nonneg w.2]) (by linarith [abs_nonneg w.1]))
      (le_max_left _ _)
  have h1_bound : max |(0 : ℝ)| |(-1 : ℝ)| ≤ Nw := by
    simp only [abs_zero, abs_neg, abs_one, max_eq_right zero_le_one]; exact le_max_right _ _
  have h2_bound : max |(0 : ℝ)| |(1 : ℝ)| ≤ Nw := by
    simp only [abs_zero, abs_one, max_eq_right zero_le_one]; exact le_max_right _ _
  have hL_bound : max |(-1 : ℝ)| |(0 : ℝ)| ≤ Nw := by
    simp only [abs_neg, abs_one, abs_zero, max_eq_left zero_le_one]; exact le_max_right _ _
  -- Helper: `(0, -1)` is never `c • u` for `c ≥ 0` when `0 ≤ u.1` and `(u.1 = 0 → 0 < u.2)`.
  have hnot_down : ∀ u : Plane, (0 ≤ u.1 ∧ (u.1 = 0 → 0 < u.2)) →
      ∀ c : ℝ, 0 ≤ c → ((0 : ℝ), (-1 : ℝ)) ≠ c • u := by
    intro u hu c hc heq
    have hx : (0 : ℝ) = c * u.1 := by simpa using congrArg Prod.fst heq
    have hy : (-1 : ℝ) = c * u.2 := by simpa using congrArg Prod.snd heq
    rcases mul_eq_zero.mp hx.symm with rfl | hu1
    · linarith
    · have hu2 := hu.2 hu1; nlinarith
  have hnot_seg_down : ∀ u : Plane, (0 ≤ u.1 ∧ (u.1 = 0 → 0 < u.2)) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c : ℝ, 0 ≤ c →
        (1 - s) • ((0 : ℝ), -1) + s • ((-1 : ℝ), 0) ≠ c • u := by
    intro u hu s ⟨hs0, _⟩ c hc heq
    have hx : -s = c * u.1 := by simpa using congrArg Prod.fst heq
    have hs0' : s = 0 := by nlinarith [mul_nonneg hc hu.1]
    subst hs0'
    exact hnot_down u hu c hc (by simpa using heq)
  have hnot_seg_up : ∀ u : Plane, 0 < u.1 →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c : ℝ, 0 ≤ c →
        (1 - s) • ((0 : ℝ), 1) + s • ((-1 : ℝ), 0) ≠ c • u := by
    intro u hu s ⟨hs0, _⟩ c hc heq
    have hx : -s = c * u.1 := by simpa using congrArg Prod.fst heq
    have hy : 1 - s = c * u.2 := by simpa using congrArg Prod.snd heq
    have hs0' : s = 0 := by nlinarith [mul_nonneg hc (le_of_lt hu)]
    subst hs0'
    have hc0 : c = 0 := by nlinarith
    rw [hc0] at hy; linarith
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- CW of both edges: `w → (0, -1) → (-1, 0)`
    have hstep1 : P.polyCross (P.v 0 + ε • w) = P.polyCross (P.v 0 + ε • ((0 : ℝ), -1)) := by
      apply hstep_disj w (0, -1) hw_bound h1_bound
      · intro s ⟨hs0, hs1⟩ c hc heq
        have hd := congrArg (fun p ↦ det2 p (P.v 1 - P.v 0)) heq
        have hdet_0m1 : 0 ≤ det2 ((0 : ℝ), -1) (P.v 1 - P.v 0) := by
          simp only [det2]; linarith [(hlex_v 1 hv1_ne).1]
        have hlin : (1 - s) * det2 w (P.v 1 - P.v 0) +
            s * det2 ((0 : ℝ), -1) (P.v 1 - P.v 0) = 0 := by
          simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hd ⊢; linarith
        rcases eq_or_lt_of_le hs1 with rfl | hs1'
        · exact hnot_down _ (hlex_v 1 hv1_ne) c hc (by simpa using heq)
        · nlinarith
      · intro s ⟨hs0, hs1⟩ c hc heq
        have hd := congrArg (fun p ↦ det2 p (P.v (0 - 1) - P.v 0)) heq
        have hdet_0m1 : 0 ≤ det2 ((0 : ℝ), -1) (P.v (0 - 1) - P.v 0) := by
          simp only [det2]; linarith [(hlex_v (0 - 1) hvm_ne).1]
        have hlin : (1 - s) * det2 w (P.v (0 - 1) - P.v 0) +
            s * det2 ((0 : ℝ), -1) (P.v (0 - 1) - P.v 0) = 0 := by
          simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hd ⊢; linarith
        rcases eq_or_lt_of_le hs1 with rfl | hs1'
        · exact hnot_down _ (hlex_v (0 - 1) hvm_ne) c hc (by simpa using heq)
        · nlinarith
    have hstep2 : P.polyCross (P.v 0 + ε • ((0 : ℝ), -1)) = P.polyCross q_left :=
      hstep_disj (0, -1) (-1, 0) h1_bound hL_bound
        (hnot_seg_down _ (hlex_v 1 hv1_ne)) (hnot_seg_down _ (hlex_v (0 - 1) hvm_ne))
    rw [hstep1, hstep2, hq_left]
  · -- CCW of both edges: `w → (0, 1) → (-1, 0)`
    have hx_pos_of_det : ∀ u : Plane, (0 ≤ u.1 ∧ (u.1 = 0 → 0 < u.2)) →
        0 < det2 u w → 0 < u.1 := by
      intro u hu hdu
      refine lt_of_le_of_ne hu.1 fun hx0 ↦ ?_
      have hu2 : 0 < u.2 := hu.2 hx0.symm
      have hdu' : det2 u w = -u.2 * w.1 := by simp [det2, ← hx0]
      rw [hdu'] at hdu
      rcases hlex with hw1 | ⟨hw1, _⟩
      · nlinarith
      · dsimp only at hw1; rw [← hw1] at hdu; linarith
    have hv1_x : 0 < (P.v 1 - P.v 0).1 := hx_pos_of_det _ (hlex_v 1 hv1_ne) h1
    have hvm_x : 0 < (P.v (0 - 1) - P.v 0).1 := hx_pos_of_det _ (hlex_v (0 - 1) hvm_ne) h2
    have hstep1 : P.polyCross (P.v 0 + ε • w) = P.polyCross (P.v 0 + ε • ((0 : ℝ), 1)) := by
      apply hstep_disj w (0, 1) hw_bound h2_bound
      · intro s ⟨hs0, hs1⟩ c hc heq
        have hd := congrArg (fun p ↦ det2 (P.v 1 - P.v 0) p) heq
        have hdet_01 : 0 < det2 (P.v 1 - P.v 0) ((0 : ℝ), 1) := by
          simp only [det2, mul_one, mul_zero, sub_zero]; exact hv1_x
        have hlin : (1 - s) * det2 (P.v 1 - P.v 0) w +
            s * det2 (P.v 1 - P.v 0) ((0 : ℝ), 1) = 0 := by
          simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hd ⊢; linarith
        rcases eq_or_lt_of_le hs0 with rfl | hs0' <;> nlinarith
      · intro s ⟨hs0, hs1⟩ c hc heq
        have hd := congrArg (fun p ↦ det2 (P.v (0 - 1) - P.v 0) p) heq
        have hdet_01 : 0 < det2 (P.v (0 - 1) - P.v 0) ((0 : ℝ), 1) := by
          simp only [det2, mul_one, mul_zero, sub_zero]; exact hvm_x
        have hlin : (1 - s) * det2 (P.v (0 - 1) - P.v 0) w +
            s * det2 (P.v (0 - 1) - P.v 0) ((0 : ℝ), 1) = 0 := by
          simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hd ⊢; linarith
        rcases eq_or_lt_of_le hs0 with rfl | hs0' <;> nlinarith
    have hstep2 : P.polyCross (P.v 0 + ε • ((0 : ℝ), 1)) = P.polyCross q_left :=
      hstep_disj (0, 1) (-1, 0) h2_bound hL_bound (hnot_seg_up _ hv1_x) (hnot_seg_up _ hvm_x)
    rw [hstep1, hstep2, hq_left]

/-! ### Section 2: Geometric disjointness for Ear-Cut and Diagonal-Split -/

/-- **Ear-cut chord disjointness**: If `p₀, p₁, p₂` form a positively oriented triangle
(`0 < det2 (p₁ - p₀) (p₂ - p₀)`) and a segment `[a, b]` has neither endpoint in `T \ {p₁, p₂}`,
meets `[p₀, p₁]` only at `{a, b} ∩ {p₁}`, meets `[p₀, p₂]` only at `{a, b} ∩ {p₂}`, and is not
the chord `[p₁, p₂]` itself, then `[a, b]` meets `[p₁, p₂]` only at `{a, b} ∩ {p₁, p₂}` (and
contains no interior point of `T`). -/
lemma closedSeg_inter_tri_of_no_vert {p₀ p₁ p₂ a b : Plane}
    (hD : 0 < det2 (p₁ - p₀) (p₂ - p₀))
    (ha_tri : InClosedTri p₀ p₁ p₂ a → a = p₁ ∨ a = p₂)
    (hb_tri : InClosedTri p₀ p₁ p₂ b → b = p₁ ∨ b = p₂)
    (he0 : ∀ y ∈ closedSeg a b, y ∈ closedSeg p₀ p₁ → y = p₁ ∧ (a = p₁ ∨ b = p₁))
    (he2 : ∀ y ∈ closedSeg a b, y ∈ closedSeg p₀ p₂ → y = p₂ ∧ (a = p₂ ∨ b = p₂))
    (hnot_chord : ¬ ((a = p₁ ∧ b = p₂) ∨ (a = p₂ ∧ b = p₁)))
    (hab : a ≠ b) :
    ∀ z ∈ closedSeg a b, InClosedTri p₀ p₁ p₂ z → z = p₁ ∨ z = p₂ := by
  have hDne : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0 := ne_of_gt hD
  intro z hz_ab hz_tri
  by_contra hne
  push Not at hne
  obtain ⟨hz_ne1, hz_ne2⟩ := hne
  -- First rule out `z ∈ [p₀, p₁]` or `z ∈ [p₀, p₂]`:
  have hB_pos : 0 < baryB p₀ p₁ p₂ z := by
    refine lt_of_le_of_ne hz_tri.2.1 fun h0 ↦ ?_
    have hz_e2 := mem_closedSeg_of_baryB_zero hDne hz_tri h0.symm
    rw [closedSeg_comm] at hz_e2
    exact hz_ne2 (he2 z hz_ab hz_e2).1
  have hC_pos : 0 < baryC p₀ p₁ p₂ z := by
    refine lt_of_le_of_ne hz_tri.2.2 fun h0 ↦ ?_
    have hz_e0 := mem_closedSeg_of_baryC_zero hDne hz_tri h0.symm
    exact hz_ne1 (he0 z hz_ab hz_e0).1
  -- Helper: if an endpoint `e ∈ {a, b}` has `0 < baryA e`, derive a contradiction.
  have h_no_pos_A : ∀ e : Plane, e ∈ ({a, b} : Set Plane) → 0 < baryA p₀ p₁ p₂ e → False := by
    intro e he hAe
    have he_not_tri : ¬ InClosedTri p₀ p₁ p₂ e := by
      intro htri
      have he12 : e = p₁ ∨ e = p₂ := by
        rcases he with rfl | rfl
        · exact ha_tri htri
        · exact hb_tri htri
      rcases he12 with rfl | rfl
      · linarith [(bary_self_p1 hDne).1]
      · linarith [(bary_self_p2 hDne).1]
    -- Choose `δ ∈ (0, 1)` so `x = (1 - δ) • z + δ • e` lies strictly inside `T` with `baryA x > 0`.
    set dB := |baryB p₀ p₁ p₂ e - baryB p₀ p₁ p₂ z| + 1
    set dC := |baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z| + 1
    set δ : ℝ := min (1 / 2) (min (baryB p₀ p₁ p₂ z / (2 * dB)) (baryC p₀ p₁ p₂ z / (2 * dC)))
    have hδ0 : 0 < δ := lt_min (by norm_num)
      (lt_min (div_pos hB_pos (by positivity)) (div_pos hC_pos (by positivity)))
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set x : Plane := (1 - δ) • z + δ • e
    have hxA : 0 < baryA p₀ p₁ p₂ x := by
      simp only [x]; rw [baryA_affine]; nlinarith [hz_tri.1]
    have hxB : 0 < baryB p₀ p₁ p₂ x := by
      simp only [x]; rw [baryB_affine]
      have hδB : δ ≤ baryB p₀ p₁ p₂ z / (2 * dB) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : δ * dB ≤ baryB p₀ p₁ p₂ z / 2 := by
        have := mul_le_mul_of_nonneg_right hδB (by positivity : (0 : ℝ) ≤ dB)
        rwa [show baryB p₀ p₁ p₂ z / (2 * dB) * dB = baryB p₀ p₁ p₂ z / 2 by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < dB)]] at this
      have h2 : -(baryB p₀ p₁ p₂ e - baryB p₀ p₁ p₂ z) ≤ dB := by
        linarith [neg_le_abs (baryB p₀ p₁ p₂ e - baryB p₀ p₁ p₂ z)]
      nlinarith
    have hxC : 0 < baryC p₀ p₁ p₂ x := by
      simp only [x]; rw [baryC_affine]
      have hδC : δ ≤ baryC p₀ p₁ p₂ z / (2 * dC) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : δ * dC ≤ baryC p₀ p₁ p₂ z / 2 := by
        have := mul_le_mul_of_nonneg_right hδC (by positivity : (0 : ℝ) ≤ dC)
        rwa [show baryC p₀ p₁ p₂ z / (2 * dC) * dC = baryC p₀ p₁ p₂ z / 2 by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < dC)]] at this
      have h2 : -(baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z) ≤ dC := by
        linarith [neg_le_abs (baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z)]
      nlinarith
    have hx_tri : InClosedTri p₀ p₁ p₂ x := ⟨le_of_lt hxA, le_of_lt hxB, le_of_lt hxC⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hy_tri, hy_exit⟩ := seg_exit_tri hx_tri he_not_tri
    set y : Plane := (1 - t) • x + t • e
    have hyA : 0 < baryA p₀ p₁ p₂ y := by
      simp only [y]; rw [baryA_affine]; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
    -- `y ∈ closedSeg a b` because `z ∈ closedSeg a b` and `e ∈ {a, b}`:
    have hy_ab : y ∈ closedSeg a b := by
      rcases hz_ab with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rcases he with rfl | rfl
      · have h0 : 0 ≤ s * (1 - δ) * (1 - t) :=
          mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
        have h1 : s * (1 - δ) * (1 - t) ≤ 1 := by
          have h12 : s * (1 - δ) ≤ 1 := by nlinarith
          have h12_0 : 0 ≤ s * (1 - δ) := mul_nonneg hs0 (by linarith)
          nlinarith
        refine ⟨s * (1 - δ) * (1 - t), ⟨h0, h1⟩, ?_⟩
        ext <;> simp [y, x] <;> ring
      · have h0 : 0 ≤ (1 - s) * (1 - δ) * (1 - t) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        have h1 : (1 - s) * (1 - δ) * (1 - t) ≤ 1 := by
          have h12 : (1 - s) * (1 - δ) ≤ 1 := by nlinarith
          have h12_0 : 0 ≤ (1 - s) * (1 - δ) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        refine ⟨1 - (1 - s) * (1 - δ) * (1 - t), ⟨by linarith, by linarith⟩, ?_⟩
        ext <;> simp [y, x] <;> ring
    rcases hy_exit with ⟨_, hlt⟩ | ⟨hB0, _⟩ | ⟨hC0, _⟩
    · linarith
    · have hy_e2 := mem_closedSeg_of_baryB_zero hDne hy_tri hB0
      rw [closedSeg_comm] at hy_e2
      have hyp2 := (he2 y hy_ab hy_e2).1
      rw [hyp2, (bary_self_p2 hDne).1] at hyA; linarith
    · have hy_e0 := mem_closedSeg_of_baryC_zero hDne hy_tri hC0
      have hyp1 := (he0 y hy_ab hy_e0).1
      rw [hyp1, (bary_self_p1 hDne).1] at hyA; linarith
  have hAa_le : baryA p₀ p₁ p₂ a ≤ 0 := le_of_not_gt (h_no_pos_A a (Set.mem_insert a _))
  have hAb_le : baryA p₀ p₁ p₂ b ≤ 0 := le_of_not_gt (h_no_pos_A b (Set.mem_insert_of_mem a rfl))
  rcases hz_ab with ⟨s, ⟨hs0, hs1⟩, hzs⟩
  have hAz_eq : baryA p₀ p₁ p₂ z = (1 - s) * baryA p₀ p₁ p₂ a + s * baryA p₀ p₁ p₂ b := by
    have hzs' : z = (1 - s) • a + s • b := by rw [← hzs]; ext <;> simp <;> ring
    rw [hzs', baryA_affine]
  have hAz_0 : baryA p₀ p₁ p₂ z = 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - s) hAa_le
    have h2 := mul_nonpos_of_nonneg_of_nonpos hs0 hAb_le
    linarith [hz_tri.1]
  -- Now `baryA a = 0 ∨ s = 1` and `baryA b = 0 ∨ s = 0`.
  have ha_or_s1 : baryA p₀ p₁ p₂ a = 0 ∨ s = 1 := by
    by_contra h; push Not at h
    have hAa_neg : baryA p₀ p₁ p₂ a < 0 := lt_of_le_of_ne hAa_le h.1
    have hs1' : s < 1 := lt_of_le_of_ne hs1 h.2
    have h2 := mul_nonpos_of_nonneg_of_nonpos hs0 hAb_le
    nlinarith
  have hb_or_s0 : baryA p₀ p₁ p₂ b = 0 ∨ s = 0 := by
    by_contra h; push Not at h
    have hAb_neg : baryA p₀ p₁ p₂ b < 0 := lt_of_le_of_ne hAb_le h.1
    have hs0' : 0 < s := lt_of_le_of_ne hs0 h.2.symm
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - s) hAa_le
    nlinarith
  rcases ha_or_s1 with hAa0 | rfl
  · rcases hb_or_s0 with hAb0 | rfl
    · -- Both `baryA a = 0` and `baryA b = 0`: both lie on the line `p₁ p₂`.
      have hCz_lt1 : baryC p₀ p₁ p₂ z < 1 := by linarith [bary_sum_eq_one hDne (p := z)]
      have h_no_out : ∀ e f : Plane, (e = a ∧ f = b) ∨ (e = b ∧ f = a) →
          baryA p₀ p₁ p₂ e = 0 → baryA p₀ p₁ p₂ f = 0 → ¬ InClosedTri p₀ p₁ p₂ e → False := by
        intro e f hef hAe0 hAf0 he_out
        have hsum_e := bary_sum_eq_one hDne (p := e)
        have hCe_out : baryC p₀ p₁ p₂ e < 0 ∨ 1 < baryC p₀ p₁ p₂ e := by
          by_contra h; push Not at h
          exact he_out ⟨le_of_eq hAe0.symm, by linarith, h.1⟩
        have hz_ef : z ∈ closedSeg e f := by
          rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨s, ⟨hs0, hs1⟩, hzs⟩
          · rw [closedSeg_comm]; exact ⟨s, ⟨hs0, hs1⟩, hzs⟩
        rcases hCe_out with hCe_neg | hCe_gt1
        · -- `baryC e < 0 < baryC z`, so `p₁` lies strictly between `e` and `z`!
          set u : ℝ := -baryC p₀ p₁ p₂ e / (baryC p₀ p₁ p₂ z - baryC p₀ p₁ p₂ e)
          have hu0 : 0 < u := div_pos (by linarith) (by linarith)
          have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hp1_eq : (1 - u) • e + u • z = p₁ := by
            have hA : baryA p₀ p₁ p₂ ((1 - u) • e + u • z) = 0 := by
              rw [baryA_affine, hAe0, hAz_0]; ring
            have hC : baryC p₀ p₁ p₂ ((1 - u) • e + u • z) = 0 := by
              rw [baryC_affine]
              have hd : 0 < baryC p₀ p₁ p₂ z - baryC p₀ p₁ p₂ e := by linarith
              dsimp only [u]; field_simp [ne_of_gt hd]
              ring
            have hB : baryB p₀ p₁ p₂ ((1 - u) • e + u • z) = 1 := by
              linarith [bary_sum_eq_one hDne (p := (1 - u) • e + u • z)]
            have hrec := bary_reconstruct hDne (p := (1 - u) • e + u • z)
            rw [hA, hB, hC] at hrec; simpa using hrec.symm
          have hp1_in : p₁ ∈ closedSeg a b := by
            rcases hz_ef with ⟨r, ⟨hr0, hr1⟩, rfl⟩
            have hmem_ef : p₁ ∈ closedSeg e f := by
              refine ⟨u * r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
              rw [← hp1_eq]; ext <;> simp <;> ring
            rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem_ef
            · rwa [closedSeg_comm] at hmem_ef
          have hp1_e0 : p₁ ∈ closedSeg p₀ p₁ := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
          have hab_p1 := (he0 p₁ hp1_in hp1_e0).2
          have he_ne1 : e ≠ p₁ := fun h ↦ by rw [h, (bary_self_p1 hDne).2.2] at hCe_neg; linarith
          have hf_eq1 : f = p₁ := by
            rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab_p1.resolve_left he_ne1
            · exact hab_p1.resolve_right he_ne1
          -- Now `z ∈ closedSeg e p₁` has `baryC z ≤ max(baryC e, 0) = 0`, contradicting `hC_pos`!
          rcases hz_ef with ⟨r, ⟨hr0, hr1⟩, hzr⟩
          rw [hf_eq1] at hzr
          have : baryC p₀ p₁ p₂ z = (1 - r) * baryC p₀ p₁ p₂ e + r * baryC p₀ p₁ p₂ p₁ := by
            have hzr' : z = (1 - r) • e + r • p₁ := by rw [← hzr]; ext <;> simp <;> ring
            rw [hzr', baryC_affine]
          rw [(bary_self_p1 hDne).2.2] at this
          nlinarith
        · -- `baryC z < 1 < baryC e`, so `p₂` lies strictly between `e` and `z`!
          set u : ℝ := (baryC p₀ p₁ p₂ e - 1) / (baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z)
          have hu0 : 0 < u := div_pos (by linarith) (by linarith)
          have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hp2_eq : (1 - u) • e + u • z = p₂ := by
            have hA : baryA p₀ p₁ p₂ ((1 - u) • e + u • z) = 0 := by
              rw [baryA_affine, hAe0, hAz_0]; ring
            have hC : baryC p₀ p₁ p₂ ((1 - u) • e + u • z) = 1 := by
              rw [baryC_affine]
              have hd : 0 < baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z := by linarith
              dsimp only [u]; field_simp [ne_of_gt hd]
              ring
            have hB : baryB p₀ p₁ p₂ ((1 - u) • e + u • z) = 0 := by
              linarith [bary_sum_eq_one hDne (p := (1 - u) • e + u • z)]
            have hrec := bary_reconstruct hDne (p := (1 - u) • e + u • z)
            rw [hA, hB, hC] at hrec; simpa using hrec.symm
          have hp2_in : p₂ ∈ closedSeg a b := by
            rcases hz_ef with ⟨r, ⟨hr0, hr1⟩, rfl⟩
            have hmem_ef : p₂ ∈ closedSeg e f := by
              refine ⟨u * r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
              rw [← hp2_eq]; ext <;> simp <;> ring
            rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem_ef
            · rwa [closedSeg_comm] at hmem_ef
          have hp2_e2 : p₂ ∈ closedSeg p₀ p₂ := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
          have hab_p2 := (he2 p₂ hp2_in hp2_e2).2
          have he_ne2 : e ≠ p₂ := fun h ↦ by rw [h, (bary_self_p2 hDne).2.2] at hCe_gt1; linarith
          have hf_eq2 : f = p₂ := by
            rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab_p2.resolve_left he_ne2
            · exact hab_p2.resolve_right he_ne2
          rcases hz_ef with ⟨r, ⟨hr0, hr1⟩, hzr⟩
          rw [hf_eq2] at hzr
          have : baryC p₀ p₁ p₂ z = (1 - r) * baryC p₀ p₁ p₂ e + r * baryC p₀ p₁ p₂ p₂ := by
            have hzr' : z = (1 - r) • e + r • p₂ := by rw [← hzr]; ext <;> simp <;> ring
            rw [hzr', baryC_affine]
          rw [(bary_self_p2 hDne).2.2] at this
          nlinarith
      by_cases ha_in : InClosedTri p₀ p₁ p₂ a
      · by_cases hb_in : InClosedTri p₀ p₁ p₂ b
        · rcases ha_tri ha_in with rfl | rfl <;> rcases hb_tri hb_in with rfl | rfl
          · exact hab rfl
          · exact hnot_chord (Or.inl ⟨rfl, rfl⟩)
          · exact hnot_chord (Or.inr ⟨rfl, rfl⟩)
          · exact hab rfl
        · exact h_no_out b a (Or.inr ⟨rfl, rfl⟩) hAb0 hAa0 hb_in
      · exact h_no_out a b (Or.inl ⟨rfl, rfl⟩) hAa0 hAb0 ha_in
    · -- `s = 0`: `z = a`
      have hza : a = z := by simpa using hzs
      subst hza
      rcases ha_tri hz_tri with rfl | rfl
      · exact hz_ne1 rfl
      · exact hz_ne2 rfl
  · -- `s = 1`: `z = b`
    have hzb : b = z := by simpa using hzs
    subst hzb
    rcases hb_tri hz_tri with rfl | rfl
    · exact hz_ne1 rfl
    · exact hz_ne2 rfl

/-- **Diagonal-split disjointness**: If `P.v m` (`2 ≤ m ≤ K - 2`) maximizes `baryA` among all
vertices `P.v j` (`2 ≤ j ≤ K - 2`) in `T = conv(p₀, p₁, p₂)`, then the open diagonal
`(p₀, P.v m)` is disjoint from every edge `[P.v j, P.v (j + 1)]` of `P`. -/
lemma closedSeg_diag_disjoint_of_max_baryA {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (j : Fin K) :
    ∀ z ∈ closedSeg (P.v 0) (P.v m), z ∈ closedSeg (P.v j) (P.v (j + 1)) →
      z = P.v 0 ∨ z = P.v m := by
  set p₀ := P.v 0
  set p₁ := P.v 1
  set p₂ := P.v (0 - 1)
  have hDne : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0 := ne_of_gt hD
  have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
  have h0v : (0 : Fin K).val = 0 := rfl
  have h1v : (1 : Fin K).val = 1 := by
    have : (1 : Fin K).val = 1 % K := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hm1_val : (0 - 1 : Fin K).val = K - 1 := by
    rw [zero_sub, Fin.val_neg, h1v]; split_ifs <;> omega
  have hm_ne0 : m ≠ 0 := fun h ↦ by have := congrArg Fin.val h; omega
  have hm_ne1 : m ≠ 1 := fun h ↦ by have := congrArg Fin.val h; omega
  have hm_nem1 : m ≠ 0 - 1 := fun h ↦ by have := congrArg Fin.val h; omega
  -- `P.v m` does not lie on edge `0` (`[p₀, p₁]`) or edge `0 - 1` (`[p₂, p₀]`):
  have hm_not_e0 : P.v m ∉ closedSeg p₀ p₁ := by
    intro hmem
    have hm_in : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
      ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    have hinter := P.hinter 0 m hm_ne0.symm
    rw [h01] at hinter
    have hsub := Set.mem_inter hmem hm_in
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · exact hm_ne1 h1
    · exact hm_nem1 (by rw [h2]; abel)
    · exact Set.notMem_empty _ hsub
  have hm_not_e2 : P.v m ∉ closedSeg p₀ p₂ := by
    intro hmem
    rw [closedSeg_comm] at hmem
    have hm_in : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
      ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    have hinter := P.hinter (0 - 1) m hm_nem1.symm
    rw [sub_add_cancel] at hinter
    have hsub := Set.mem_inter hmem hm_in
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · exact hm_ne0 (by rw [h1])
    · rw [Set.mem_singleton_iff] at hsub
      exact hm_nem1 (P.injective_v hsub)
    · exact Set.notMem_empty _ hsub
  have hmB_pos : 0 < baryB p₀ p₁ p₂ (P.v m) :=
    lt_of_le_of_ne hm_tri.2.1 fun h0 ↦
      hm_not_e2 (closedSeg_comm p₂ p₀ ▸ mem_closedSeg_of_baryB_zero hDne hm_tri h0.symm)
  have hmC_pos : 0 < baryC p₀ p₁ p₂ (P.v m) :=
    lt_of_le_of_ne hm_tri.2.2 fun h0 ↦ hm_not_e0 (mem_closedSeg_of_baryC_zero hDne hm_tri h0.symm)
  have hmA_lt1 : baryA p₀ p₁ p₂ (P.v m) < 1 := by linarith [bary_sum_eq_one hDne (p := P.v m)]
  intro z hz_diag hz_j
  by_contra hne
  push Not at hne
  obtain ⟨hz_ne0, hz_nem⟩ := hne
  rcases hz_diag with ⟨t, ⟨ht0, ht1⟩, hzt⟩
  have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h ↦
    hz_ne0 (by rw [← h] at hzt; simpa using hzt.symm)
  have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h ↦
    hz_nem (by rw [h] at hzt; simpa using hzt.symm)
  have hzt' : z = (1 - t) • p₀ + t • P.v m := by rw [← hzt]; ext <;> simp [p₀] <;> ring
  have hzA : baryA p₀ p₁ p₂ (P.v m) < baryA p₀ p₁ p₂ z := by
    rw [hzt', baryA_affine, (bary_self_p0 hDne).1]; nlinarith
  have hzB : 0 < baryB p₀ p₁ p₂ z := by
    rw [hzt', baryB_affine, (bary_self_p0 hDne).2.1]; nlinarith
  have hzC : 0 < baryC p₀ p₁ p₂ z := by
    rw [hzt', baryC_affine, (bary_self_p0 hDne).2.2]; nlinarith
  have hz_tri : InClosedTri p₀ p₁ p₂ z := ⟨by linarith [hm_tri.1], le_of_lt hzB, le_of_lt hzC⟩
  -- `j` cannot be `0` or `0 - 1` (where `baryC = 0` or `baryB = 0`, contradicting `hzB, hzC`).
  have hj_ne0 : j ≠ 0 := by
    intro h; rw [h, h01] at hz_j
    rcases hz_j with ⟨s, _, hs⟩
    have hs' : z = (1 - s) • p₀ + s • p₁ := by rw [← hs]; ext <;> simp [p₀, p₁] <;> ring
    have : baryC p₀ p₁ p₂ z = 0 := by
      rw [hs', baryC_affine, (bary_self_p0 hDne).2.2, (bary_self_p1 hDne).2.2]; ring
    linarith
  have hj_nem1 : j ≠ 0 - 1 := by
    intro h; rw [h, sub_add_cancel] at hz_j
    rcases hz_j with ⟨s, _, hs⟩
    have hs' : z = (1 - s) • p₂ + s • p₀ := by rw [← hs]; ext <;> simp [p₀, p₂] <;> ring
    have : baryB p₀ p₁ p₂ z = 0 := by
      rw [hs', baryB_affine, (bary_self_p0 hDne).2.1, (bary_self_p2 hDne).2.1]; ring
    linarith
  -- At least one endpoint `k ∈ {j, j + 1}` has `baryA (P.v k) ≥ baryA z > baryA (P.v m)`.
  rcases hz_j with ⟨s, ⟨hs0, hs1⟩, hzs⟩
  have hzs' : z = (1 - s) • P.v j + s • P.v (j + 1) := by
    rw [← hzs]; ext <;> simp <;> ring
  have hAz_comb : baryA p₀ p₁ p₂ z =
      (1 - s) * baryA p₀ p₁ p₂ (P.v j) + s * baryA p₀ p₁ p₂ (P.v (j + 1)) := by
    rw [hzs', baryA_affine]
  have hex_k : ∃ k : Fin K, (k = j ∨ k = j + 1) ∧ baryA p₀ p₁ p₂ z ≤ baryA p₀ p₁ p₂ (P.v k) := by
    by_cases h : baryA p₀ p₁ p₂ (P.v j) ≤ baryA p₀ p₁ p₂ (P.v (j + 1))
    · exact ⟨j + 1, Or.inr rfl, by nlinarith⟩
    · exact ⟨j, Or.inl rfl, by nlinarith⟩
  obtain ⟨k, hk_or, hkA⟩ := hex_k
  have hk_ne0 : k ≠ 0 := by
    rcases hk_or with rfl | rfl
    · exact hj_ne0
    · intro h; exact hj_nem1 (by rw [← h]; abel)
  have hk_ne1 : k ≠ 1 := by
    intro h; rw [h, (bary_self_p1 hDne).1] at hkA; linarith [hm_tri.1]
  have hk_nem1 : k ≠ 0 - 1 := by
    intro h; rw [h, (bary_self_p2 hDne).1] at hkA; linarith [hm_tri.1]
  have hk2 : 2 ≤ k.val := by
    have h0v : k.val ≠ 0 := fun h ↦ hk_ne0 (Fin.ext h)
    have h1v : k.val ≠ 1 := fun h ↦ hk_ne1 (Fin.ext (by
      rw [h]; exact (Nat.mod_eq_of_lt (by omega : 1 < K)).symm))
    omega
  have hkhi : k.val ≤ K - 2 := by
    have hmv : k.val ≠ K - 1 := fun h ↦ hk_nem1 (Fin.ext (by rw [h, hm1_val]))
    omega
  have hk_not_tri : ¬ InClosedTri p₀ p₁ p₂ (P.v k) :=
    fun htri ↦ by linarith [hm_max k hk2 hkhi htri]
  -- Apply `seg_exit_tri` from `z ∈ T` to `P.v k ∉ T`:
  obtain ⟨u, ⟨hu0, hu1⟩, hy_tri, hy_exit⟩ := seg_exit_tri hz_tri hk_not_tri
  set y : Plane := (1 - u) • z + u • P.v k
  have hyA : baryA p₀ p₁ p₂ (P.v m) < baryA p₀ p₁ p₂ y := by
    simp only [y]; rw [baryA_affine]; rcases eq_or_lt_of_le hu0 with rfl | hu0' <;> nlinarith
  have hy_in_j : y ∈ closedSeg (P.v j) (P.v (j + 1)) := by
    rcases hk_or with rfl | rfl
    · refine ⟨(1 - u) * s, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      simp only [y]; rw [← hzs]; ext <;> simp <;> ring
    · refine ⟨(1 - u) * s + u, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      simp only [y]; rw [← hzs]; ext <;> simp <;> ring
  rcases hy_exit with ⟨_, hlt⟩ | ⟨hB0, _⟩ | ⟨hC0, _⟩
  · linarith [hm_tri.1]
  · -- `y ∈ [p₀, p₂] = edge (0 - 1)` AND `y ∈ edge j`:
    have hy_e2 : y ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) := by
      rw [sub_add_cancel]
      exact mem_closedSeg_of_baryB_zero hDne hy_tri hB0
    have hinter := P.hinter (0 - 1) j hj_nem1.symm
    have hsub := Set.mem_inter hy_e2 hy_in_j
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · rw [sub_add_cancel] at h1; exact hj_ne0 h1
    · rw [Set.mem_singleton_iff] at hsub
      rw [hsub, (bary_self_p2 hDne).1] at hyA; linarith [hm_tri.1]
    · exact Set.notMem_empty _ hsub
  · -- `y ∈ [p₀, p₁] = edge 0` AND `y ∈ edge j`:
    have hy_e0 : y ∈ closedSeg (P.v 0) (P.v (0 + 1)) := by
      rw [h01]; exact mem_closedSeg_of_baryC_zero hDne hy_tri hC0
    have hinter := P.hinter 0 j hj_ne0.symm
    have hsub := Set.mem_inter hy_e0 hy_in_j
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · rw [Set.mem_singleton_iff, h1, h01] at hsub
      rw [hsub, (bary_self_p1 hDne).1] at hyA; linarith [hm_tri.1]
    · exact hj_nem1 (by rw [h2]; abel)
    · exact Set.notMem_empty _ hsub

end SimplePoly

end Rwd
