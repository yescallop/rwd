/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.UniqueCut
public import Rwd.Umlaufsatz.DiagSplit

/-!
# Universal Turning-Number Clique Dichotomy

This module connects the exposure-free unique-cut lemma (`Rwd.UniqueCut`) with the discrete Hopf
Umlaufsatz (`Rwd.UmlaufsatzDiagSplit`) to establish a universal structural dichotomy on single-step
insertion cliques for arbitrary step lists `s : StepList (m + 1)` (`2 ≤ m`).

Fix a step label `u : Fin (m + 1)` and a cyclic ordering `r : Fin m ≃ {i // i ≠ u}` of the
remaining `m` steps, with residual turning sum `W(r) = (1 / 2π) ∑_j turnAngle (r j) (r (j + 1))`.
When `u` is inserted at cut `k : Fin m` (between `z = r (k - 1)` and `v = r k`), the turning sum
changes by `Δ_k ∈ {-2π, 0, +2π}`:
* `Δ_k = +2π` implies `0 < det2 u v` and `InOpenCone z u v` (`IsGoodPosCut`),
* `Δ_k = -2π` implies `det2 u v < 0` and `InOpenCone z u v` (`IsGoodNegCut`).

Consequently, under `HasDistinctCutAbscissas u` and pairwise non-collinearity of steps:
1. At most **1** cut `k` with `Δ_k = +2π` yields a simple walk, and at most **1** cut `k` with
   `Δ_k = -2π` yields a simple walk.
2. If `W(r) = 0`, at most **2** insertions of `u` yield a simple walk (at most 1 CCW and 1 CW),
   generalizing the depth-1 Cycle Lemma to all `W = 0` cliques of arbitrary step lists.
3. If `|W(r)| = 2`, at most **1** insertion of `u` yields a simple walk.
4. If `|W(r)| ≥ 3`, **0** insertions of `u` yield a simple walk.
5. **Orientation Dichotomy**: no clique ever contains both `≥ 2` simple walks of one orientation
   and `≥ 1` simple walk of the opposite orientation.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

/-! ### Section 1: Turn-angle increment identity and cone characterization -/

/-- The turning-angle increment `turnAngle z u + turnAngle u v - turnAngle z v` when inserting `u`
between `z` and `v`. -/
noncomputable def turnDelta (z u v : Plane) : ℝ :=
  turnAngle z u + turnAngle u v - turnAngle z v

/-- For any three nonzero vectors `z, u, v`, `turnDelta z u v` is an integer multiple of `2π`. -/
lemma turnDelta_mod_two_pi {z u v : Plane} (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ d : ℤ, turnDelta z u v = d * (2 * Real.pi) := by
  have hzc := toComplex_ne_zero hz
  have huc := toComplex_ne_zero hu
  have hvc := toComplex_ne_zero hv
  have hang : ((turnDelta z u v : ℝ) : Real.Angle) = 0 := by
    unfold turnDelta turnAngle
    rw [Real.Angle.coe_sub, Real.Angle.coe_add]
    have hmul : (toComplex u / toComplex z) * (toComplex v / toComplex u) =
        toComplex v / toComplex z := by
      field_simp [hzc, huc]
    rw [← Complex.arg_mul_coe_angle (div_ne_zero huc hzc) (div_ne_zero hvc huc), hmul, sub_self]
  obtain ⟨d, hd⟩ := Real.Angle.coe_eq_zero_iff.mp hang
  exact ⟨d, by simpa [zsmul_eq_mul] using hd.symm⟩

/-- For pairwise non-collinear nonzero vectors `z, u, v`, `turnDelta z u v ∈ {-2π, 0, 2π}`. -/
lemma turnDelta_cases {z u v : Plane}
    (hzu : det2 z u ≠ 0) (huv : det2 u v ≠ 0) (hzv : det2 z v ≠ 0) :
    turnDelta z u v = 2 * Real.pi ∨ turnDelta z u v = 0 ∨ turnDelta z u v = -(2 * Real.pi) := by
  have hz : z ≠ 0 := fun h => hzu (by simp [det2, h])
  have hu : u ≠ 0 := fun h => huv (by simp [det2, h])
  have hv : v ≠ 0 := fun h => huv (by simp [det2, h])
  have hbound : ∀ a b : Plane, det2 a b ≠ 0 →
      -Real.pi < turnAngle a b ∧ turnAngle a b < Real.pi := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hneg | hpos
    · have ⟨h1, h2⟩ := turnAngle_neg_of_det2_neg hneg
      exact ⟨h1, lt_trans h2 Real.pi_pos⟩
    · have ⟨h1, h2⟩ := turnAngle_pos_of_det2_pos hpos
      exact ⟨lt_trans (neg_lt_zero.mpr Real.pi_pos) h1, h2⟩
  have ⟨hzu_lo, hzu_hi⟩ := hbound z u hzu
  have ⟨huv_lo, huv_hi⟩ := hbound u v huv
  have ⟨hzv_lo, hzv_hi⟩ := hbound z v hzv
  obtain ⟨d, hd⟩ := turnDelta_mod_two_pi hz hu hv
  have hlo : -(3 * Real.pi) < d * (2 * Real.pi) := by unfold turnDelta at hd; linarith
  have hhi : d * (2 * Real.pi) < 3 * Real.pi := by unfold turnDelta at hd; linarith
  have hd_gt : (-2 : ℤ) < d := by
    by_contra hle; push Not at hle
    have : (d : ℝ) ≤ -2 := by exact_mod_cast hle
    nlinarith [Real.pi_pos]
  have hd_lt : d < 2 := by
    by_contra hge; push Not at hge
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
    nlinarith [Real.pi_pos]
  have hd_cases : d = 1 ∨ d = 0 ∨ d = -1 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · left; simpa using hd
  · right; left; simpa using hd
  · right; right; rw [hd]; ring

/-- If `turnDelta z u v = 2π` (with pairwise non-collinear `z, u, v`), then `0 < det2 u v` and
`InOpenCone z u v`. -/
lemma inOpenCone_of_turnDelta_eq_two_pi {z u v : Plane}
    (hzu : det2 z u ≠ 0) (huv : det2 u v ≠ 0) (hzv : det2 z v ≠ 0)
    (hdelta : turnDelta z u v = 2 * Real.pi) :
    0 < det2 u v ∧ InOpenCone z u v := by
  have hzu_pos : 0 < det2 z u := by
    by_contra hle; push Not at hle
    have hlt : det2 z u < 0 := lt_of_le_of_ne hle hzu
    have ⟨_, h1⟩ := turnAngle_neg_of_det2_neg hlt
    have h2 : turnAngle u v ≤ Real.pi := Complex.arg_le_pi _
    have h3 : -Real.pi < turnAngle z v := Complex.neg_pi_lt_arg _
    unfold turnDelta at hdelta; linarith
  have huv_pos : 0 < det2 u v := by
    by_contra hle; push Not at hle
    have hlt : det2 u v < 0 := lt_of_le_of_ne hle huv
    have ⟨_, h1⟩ := turnAngle_neg_of_det2_neg hlt
    have h2 : turnAngle z u ≤ Real.pi := Complex.arg_le_pi _
    have h3 : -Real.pi < turnAngle z v := Complex.neg_pi_lt_arg _
    unfold turnDelta at hdelta; linarith
  have hzv_neg : det2 z v < 0 := by
    by_contra hge; push Not at hge
    have hgt : 0 < det2 z v := lt_of_le_of_ne hge hzv.symm
    have ⟨h3, _⟩ := turnAngle_pos_of_det2_pos hgt
    have h1 : turnAngle z u ≤ Real.pi := Complex.arg_le_pi _
    have h2 : turnAngle u v ≤ Real.pi := Complex.arg_le_pi _
    unfold turnDelta at hdelta; linarith
  have hvz_pos : 0 < det2 v z := by rw [det2_swap]; linarith
  refine ⟨huv_pos, det2 v z / det2 u v, det2 z u / det2 u v,
    div_pos hvz_pos huv_pos, div_pos hzu_pos huv_pos, ?_⟩
  have hpl := det2_plucker z u v
  have hne : det2 u v ≠ 0 := huv_pos.ne'
  ext
  · have h1 := congrArg Prod.fst hpl
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, Prod.fst_neg, smul_eq_mul] at h1 ⊢
    field_simp [hne]; linarith
  · have h2 := congrArg Prod.snd hpl
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, Prod.snd_neg, smul_eq_mul] at h2 ⊢
    field_simp [hne]; linarith

/-- If `turnDelta z u v = -2π` (with pairwise non-collinear `z, u, v`), then `det2 u v < 0` and
`InOpenCone z u v`. -/
lemma inOpenCone_of_turnDelta_eq_neg_two_pi {z u v : Plane}
    (hzu : det2 z u ≠ 0) (huv : det2 u v ≠ 0) (hzv : det2 z v ≠ 0)
    (hdelta : turnDelta z u v = -(2 * Real.pi)) :
    det2 u v < 0 ∧ InOpenCone z u v := by
  have hzu_neg : det2 z u < 0 := by
    by_contra hge; push Not at hge
    have hgt : 0 < det2 z u := lt_of_le_of_ne hge hzu.symm
    have ⟨h1, _⟩ := turnAngle_pos_of_det2_pos hgt
    have h2 : -Real.pi < turnAngle u v := Complex.neg_pi_lt_arg _
    have h3 : turnAngle z v ≤ Real.pi := Complex.arg_le_pi _
    unfold turnDelta at hdelta; linarith
  have huv_neg : det2 u v < 0 := by
    by_contra hge; push Not at hge
    have hgt : 0 < det2 u v := lt_of_le_of_ne hge huv.symm
    have ⟨h1, _⟩ := turnAngle_pos_of_det2_pos hgt
    have h2 : -Real.pi < turnAngle z u := Complex.neg_pi_lt_arg _
    have h3 : turnAngle z v ≤ Real.pi := Complex.arg_le_pi _
    unfold turnDelta at hdelta; linarith
  have hzv_pos : 0 < det2 z v := by
    by_contra hle; push Not at hle
    have hlt : det2 z v < 0 := lt_of_le_of_ne hle hzv
    have ⟨_, h3⟩ := turnAngle_neg_of_det2_neg hlt
    have h1 : -Real.pi < turnAngle z u := Complex.neg_pi_lt_arg _
    have h2 : -Real.pi < turnAngle u v := Complex.neg_pi_lt_arg _
    unfold turnDelta at hdelta; linarith
  have hvz_neg : det2 v z < 0 := by rw [det2_swap]; linarith
  refine ⟨huv_neg, det2 v z / det2 u v, det2 z u / det2 u v,
    div_pos_of_neg_of_neg hvz_neg huv_neg, div_pos_of_neg_of_neg hzu_neg huv_neg, ?_⟩
  have hpl := det2_plucker z u v
  have hne : det2 u v ≠ 0 := huv_neg.ne
  ext
  · have h1 := congrArg Prod.fst hpl
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, Prod.fst_neg, smul_eq_mul] at h1 ⊢
    field_simp [hne]; linarith
  · have h2 := congrArg Prod.snd hpl
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, Prod.snd_neg, smul_eq_mul] at h2 ⊢
    field_simp [hne]; linarith

/-! ### Section 2: Residual turning sum and insertion turning-sum formula -/

namespace StepList

/-- Total turning-angle sum of a cyclic ordering `r` of the `m` steps other than `u`. -/
noncomputable def remTurningSum {m : ℕ} [NeZero m] (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) : ℝ :=
  ∑ j : Fin m, turnAngle (s.steps (r j).val) (s.steps (r (j + 1)).val)

/-- The residual turning sum `remTurningSum` is always an integer multiple of `2π`. -/
lemma remTurningSum_mod_two_pi {m : ℕ} [NeZero m] (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) :
    ∃ W : ℤ, s.remTurningSum u r = W * (2 * Real.pi) := by
  have hprod : ∏ j : Fin m,
      (toComplex (s.steps (r (j + 1)).val) / toComplex (s.steps (r j).val)) = 1 := by
    rw [Finset.prod_div_distrib]
    have hnum : ∏ j : Fin m, toComplex (s.steps (r (j + 1)).val) =
        ∏ j : Fin m, toComplex (s.steps (r j).val) :=
      Fintype.prod_equiv (Equiv.addRight (1 : Fin m)) _ _ fun _ => rfl
    rw [hnum, div_self]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => toComplex_ne_zero (s.nonzero (r j).val)
  have hcoe_prod : ∀ (S : Finset (Fin m)) (f : Fin m → ℂ),
      (∀ j ∈ S, f j ≠ 0) →
      ((∑ j ∈ S, Complex.arg (f j) : ℝ) : Real.Angle) =
        ((Complex.arg (∏ j ∈ S, f j) : ℝ) : Real.Angle) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro hne
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.Angle.coe_add,
        ih (fun j hj => hne j (Finset.mem_insert_of_mem hj)),
        ← Complex.arg_mul_coe_angle (hne a (Finset.mem_insert_self a t))
          (Finset.prod_ne_zero_iff.mpr fun j hj => hne j (Finset.mem_insert_of_mem hj))]
  have hang : ((s.remTurningSum u r : ℝ) : Real.Angle) = 0 := by
    unfold remTurningSum turnAngle
    have hne : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        toComplex (s.steps (r (j + 1)).val) / toComplex (s.steps (r j).val) ≠ 0 := fun j _ =>
      div_ne_zero (toComplex_ne_zero (s.nonzero _)) (toComplex_ne_zero (s.nonzero _))
    rw [hcoe_prod _ _ hne, hprod, Complex.arg_one, Real.Angle.coe_zero]
  obtain ⟨W, hW⟩ := Real.Angle.coe_eq_zero_iff.mp hang
  exact ⟨W, by simpa [zsmul_eq_mul] using hW.symm⟩

/-- Exact turning-sum identity for inserting `u` at cut `k` in `r`:
the polygon turning sum equals `remTurningSum u r + turnDelta z u v`. -/
lemma turningSum_insertStepPerm {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m)
    (hsimp : s.IsSimpleWalk (insertStepPerm u r k)) :
    (SimplePoly.ofStepList (by omega) s (insertStepPerm u r k) hsimp).turningSum =
      s.remTurningSum u r +
        turnDelta (s.steps (r (k - 1)).val) (s.steps u) (s.steps (r k).val) := by
  let P := SimplePoly.ofStepList (by omega) s (insertStepPerm u r k) hsimp
  have hedge : ∀ i : Fin (m + 1), P.edge i = s.steps (insertStepPerm u r k i) := by
    intro i
    change s.waypoint (insertStepPerm u r k) ((i + 1 : Fin (m + 1)).val) -
      s.waypoint (insertStepPerm u r k) i.val = s.steps (insertStepPerm u r k i)
    by_cases hlast : i.val + 1 < m + 1
    · have hval : (i + 1 : Fin (m + 1)).val = i.val + 1 := by
        rw [Fin.val_add_one]; simp [show i ≠ Fin.last m from fun h => by subst h; simp at hlast]
      rw [hval, s.waypoint_succ_sub]
    · have hi_eq : i.val = m := by omega
      have hlast_eq : i = Fin.last m := Fin.ext hi_eq
      have hval : (i + 1 : Fin (m + 1)).val = 0 := by rw [hlast_eq]; simp
      rw [hval, s.waypoint_zero]
      have hsub := s.waypoint_succ_sub (insertStepPerm u r k) i
      rw [hi_eq, s.waypoint_self] at hsub
      rw [hi_eq]
      exact hsub
  change ∑ i : Fin (m + 1), turnAngle (P.edge i) (P.edge (i + 1)) = _
  simp_rw [hedge]
  rw [Fin.sum_univ_succ]
  have h0 : insertStepPerm u r k 0 = u := insertStepPerm_zero u r k
  have h1 : insertStepPerm u r k (0 + 1 : Fin (m + 1)) = (r k).val := by
    have : (0 + 1 : Fin (m + 1)) = (0 : Fin m).succ := by ext; simp
    rw [this, insertStepPerm_succ, add_zero]
  rw [h0, h1]
  have hm1_ne : (⟨m - 1, by omega⟩ : Fin m) = (-1 : Fin m) := by
    apply Fin.ext
    rw [Fin.val_neg']
    simp [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  have hsplit :
      ∑ j : Fin m, turnAngle (s.steps (insertStepPerm u r k j.succ))
          (s.steps (insertStepPerm u r k (j.succ + 1))) =
        turnAngle (s.steps (r (k - 1)).val) (s.steps u) +
        ∑ j ∈ Finset.univ.erase (-1 : Fin m),
          turnAngle (s.steps (r (k + j)).val) (s.steps (r (k + (j + 1))).val) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : Fin m))]
    congr 1
    · have hsucc_neg1 : ((-1 : Fin m).succ + 1 : Fin (m + 1)) = 0 := by
        rw [← hm1_ne]
        apply Fin.ext
        have : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp; omega)
        rw [this]; simp
      rw [hsucc_neg1, insertStepPerm_succ, insertStepPerm_zero, sub_eq_add_neg]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_ne : j ≠ -1 := (Finset.mem_erase.mp hj).1
      have hj_lt : j.val + 1 < m := by
        have hne_m1 : j.val ≠ m - 1 := fun h => hj_ne (by rw [← hm1_ne]; exact Fin.ext h)
        omega
      have hsucc_add : (j.succ + 1 : Fin (m + 1)) = (j + 1 : Fin m).succ := by
        apply Fin.ext
        have h1' : (j.succ + 1 : Fin (m + 1)).val = j.val + 2 := by
          rw [Fin.val_add_one]
          have hnl : j.succ ≠ Fin.last m := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [hnl]
        have h2' : (j + 1 : Fin m).val = j.val + 1 := by
          rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m),
            Nat.mod_eq_of_lt hj_lt]
        simp [h1', h2']
      rw [hsucc_add, insertStepPerm_succ, insertStepPerm_succ]
  rw [hsplit]
  have hrem_shift : s.remTurningSum u r =
      turnAngle (s.steps (r (k - 1)).val) (s.steps (r k).val) +
      ∑ j ∈ Finset.univ.erase (-1 : Fin m),
        turnAngle (s.steps (r (k + j)).val) (s.steps (r (k + (j + 1))).val) := by
    unfold remTurningSum
    have hshift : ∑ j : Fin m, turnAngle (s.steps (r j).val) (s.steps (r (j + 1)).val) =
        ∑ j : Fin m, turnAngle (s.steps (r (k + j)).val) (s.steps (r (k + (j + 1))).val) :=
      (Fintype.sum_equiv (Equiv.addLeft k) _ _ fun j => by
        change turnAngle (s.steps (r (k + j)).val) (s.steps (r (k + (j + 1))).val) =
          turnAngle (s.steps (r (k + j)).val) (s.steps (r ((k + j) + 1)).val)
        rw [add_assoc]).symm
    rw [hshift, ← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : Fin m))]
    congr 1
    simp [sub_eq_add_neg]
  unfold turnDelta
  linarith

/-! ### Section 3: Universal Turning-Number Clique Dichotomy -/

/-- For a simple insertion of `u` at `k`, whether the resulting polygon is oriented CCW
(`turningSum = +2π`). -/
def IsSimpleCcwInsert {m : ℕ} [NeZero m] (hm : 2 ≤ m) (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) : Prop :=
  ∃ h : s.IsSimpleWalk (insertStepPerm u r k),
    (SimplePoly.ofStepList (by omega) s (insertStepPerm u r k) h).turningSum = 2 * Real.pi

/-- For a simple insertion of `u` at `k`, whether the resulting polygon is oriented CW
(`turningSum = -2π`). -/
def IsSimpleCwInsert {m : ℕ} [NeZero m] (hm : 2 ≤ m) (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) : Prop :=
  ∃ h : s.IsSimpleWalk (insertStepPerm u r k),
    (SimplePoly.ofStepList (by omega) s (insertStepPerm u r k) h).turningSum = -(2 * Real.pi)

private lemma r_sub_one_ne_r {m : ℕ} [NeZero m] (hm : 2 ≤ m) {u : Fin (m + 1)}
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) :
    (r (k - 1)).val ≠ (r k).val := fun h => by
  have hk : k - 1 = k := r.injective (Subtype.ext h)
  have h10 : (1 : Fin m) = 0 := by
    have : k - (k - 1) = k - k := congrArg (k - ·) hk
    simpa using this
  have hv := congrArg Fin.val h10
  rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m), Fin.val_zero] at hv
  omega

/-- **Residual Turning Number `|W| ≥ 3` Exclusion**: if `|W| ≥ 3`, then **no** insertion of `u`
into the cyclic order `r` produces a simple polygon. -/
theorem not_isSimpleWalk_insertStepPerm_of_abs_W_ge_three {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} (hnc : ∀ i j : Fin (m + 1), i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    {u : Fin (m + 1)} (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) {W : ℤ}
    (hW : s.remTurningSum u r = W * (2 * Real.pi)) (hW3 : 3 ≤ |W|) (k : Fin m) :
    ¬ s.IsSimpleWalk (insertStepPerm u r k) := by
  intro hsimp
  have hsum := s.turningSum_insertStepPerm hm u r k hsimp
  have hpm :=
    (SimplePoly.ofStepList (by omega) s (insertStepPerm u r k) hsimp).turningSum_eq_pm_two_pi
  have hdc := turnDelta_cases (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
    (hnc _ _ (r_sub_one_ne_r hm r k))
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hW_abs : (3 : ℝ) ≤ |(W : ℝ)| := by exact_mod_cast hW3
  rcases hdc with hd | hd | hd <;> rcases hpm with hp | hp <;>
    (rw [hW, hd] at hsum; rw [hp] at hsum;
     rcases le_or_gt (0 : ℝ) (W : ℝ) with hWnn | hWneg)
  all_goals
    try rw [abs_of_nonneg hWnn] at hW_abs
    try rw [abs_of_neg hWneg] at hW_abs
    nlinarith

/-- **Zero-Turning-Number Clique Bound (`W = 0`)**:
when `remTurningSum u r = 0`, at most **1** insertion of `u` gives a CCW simple walk and at most
**1** insertion gives a CW simple walk; hence at most **2** insertions yield a simple walk in total.
This generalizes the depth-1 Cycle Lemma to all `W = 0` cliques of arbitrary step lists. -/
theorem card_simple_insertStepPerm_le_two_of_W_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)}
    (hnc : ∀ i j : Fin (m + 1), i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    (hW0 : s.remTurningSum u r = 0) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun k : Fin m => s.IsSimpleCcwInsert hm u r k).card ≤ 1 ∧
    (Finset.univ.filter fun k : Fin m => s.IsSimpleCwInsert hm u r k).card ≤ 1 ∧
    (Finset.univ.filter fun k : Fin m => s.IsSimpleWalk (insertStepPerm u r k)).card ≤ 2 := by
  classical
  have hccw_good : ∀ k : Fin m, s.IsSimpleCcwInsert hm u r k → s.IsGoodPosCut u r k := by
    rintro k ⟨hsimp, hturn⟩
    have hsum := s.turningSum_insertStepPerm hm u r k hsimp
    rw [hW0, zero_add] at hsum
    have hdelta : turnDelta (s.steps (r (k - 1)).val) (s.steps u) (s.steps (r k).val) =
        2 * Real.pi := by linarith
    have ⟨hdet, hcone⟩ := inOpenCone_of_turnDelta_eq_two_pi
      (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
      (hnc _ _ (r_sub_one_ne_r hm r k)) hdelta
    exact ⟨hsimp, hdet, hcone⟩
  have hcw_good : ∀ k : Fin m, s.IsSimpleCwInsert hm u r k → s.IsGoodNegCut u r k := by
    rintro k ⟨hsimp, hturn⟩
    have hsum := s.turningSum_insertStepPerm hm u r k hsimp
    rw [hW0, zero_add] at hsum
    have hdelta : turnDelta (s.steps (r (k - 1)).val) (s.steps u) (s.steps (r k).val) =
        -(2 * Real.pi) := by linarith
    have ⟨hdet, hcone⟩ := inOpenCone_of_turnDelta_eq_neg_two_pi
      (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
      (hnc _ _ (r_sub_one_ne_r hm r k)) hdelta
    exact ⟨hsimp, hdet, hcone⟩
  have hccw_le : (Finset.univ.filter fun k : Fin m => s.IsSimpleCcwInsert hm u r k).card ≤ 1 :=
    le_trans (Finset.card_le_card fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hccw_good k (Finset.mem_filter.mp hk).2⟩)
      (s.card_goodPosCut_le_one hm hgp r)
  have hcw_le : (Finset.univ.filter fun k : Fin m => s.IsSimpleCwInsert hm u r k).card ≤ 1 :=
    le_trans (Finset.card_le_card fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw_good k (Finset.mem_filter.mp hk).2⟩)
      (s.card_goodNegCut_le_one hm hgp r)
  refine ⟨hccw_le, hcw_le, ?_⟩
  have hsub : (Finset.univ.filter fun k : Fin m => s.IsSimpleWalk (insertStepPerm u r k)) ⊆
      (Finset.univ.filter fun k : Fin m => s.IsSimpleCcwInsert hm u r k) ∪
      (Finset.univ.filter fun k : Fin m => s.IsSimpleCwInsert hm u r k) := by
    intro k hk
    have hsimp := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_union]
    rcases (SimplePoly.ofStepList (by omega) s (insertStepPerm u r k) hsimp).turningSum_eq_pm_two_pi
      with hp | hm'
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hp⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hm'⟩)
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Finset.card_union_le _ _) (by omega))

/-- **Turning-Number `|W| = 2` Clique Bound**:
when `|W| = 2`, at most **1** insertion of `u` into `r` yields a simple walk. -/
theorem card_simple_insertStepPerm_le_one_of_abs_W_eq_two {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)}
    (hnc : ∀ i j : Fin (m + 1), i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) {W : ℤ}
    (hW : s.remTurningSum u r = W * (2 * Real.pi)) (hW2 : |W| = 2) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun k : Fin m => s.IsSimpleWalk (insertStepPerm u r k)).card ≤ 1 := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp hW2 with rfl | rfl
  · refine le_trans (Finset.card_le_card fun k hk => ?_) (s.card_goodNegCut_le_one hm hgp r)
    have hsimp := (Finset.mem_filter.mp hk).2
    have hsum := s.turningSum_insertStepPerm hm u r k hsimp
    have hpm :=
      (SimplePoly.ofStepList (by omega) s (insertStepPerm u r k) hsimp).turningSum_eq_pm_two_pi
    have hdc := turnDelta_cases (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
      (hnc _ _ (r_sub_one_ne_r hm r k))
    have hdelta : turnDelta (s.steps (r (k - 1)).val) (s.steps u) (s.steps (r k).val) =
        -(2 * Real.pi) := by
      rcases hdc with hd | hd | hd <;> rcases hpm with hp | hp
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
      · exact hd
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
    have ⟨hdet, hcone⟩ := inOpenCone_of_turnDelta_eq_neg_two_pi
      (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
      (hnc _ _ (r_sub_one_ne_r hm r k)) hdelta
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hdet, hcone⟩
  · refine le_trans (Finset.card_le_card fun k hk => ?_) (s.card_goodPosCut_le_one hm hgp r)
    have hsimp := (Finset.mem_filter.mp hk).2
    have hsum := s.turningSum_insertStepPerm hm u r k hsimp
    have hpm :=
      (SimplePoly.ofStepList (by omega) s (insertStepPerm u r k) hsimp).turningSum_eq_pm_two_pi
    have hdc := turnDelta_cases (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
      (hnc _ _ (r_sub_one_ne_r hm r k))
    have hdelta : turnDelta (s.steps (r (k - 1)).val) (s.steps u) (s.steps (r k).val) =
        2 * Real.pi := by
      rcases hdc with hd | hd | hd <;> rcases hpm with hp | hp
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
      · exact hd
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
      · exfalso; rw [hW, hd] at hsum; norm_num at hsum; linarith
    have ⟨hdet, hcone⟩ := inOpenCone_of_turnDelta_eq_two_pi
      (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
      (hnc _ _ (r_sub_one_ne_r hm r k)) hdelta
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hdet, hcone⟩

/-- **Turning-Number `W = ±1` Single-Orientation Theorem**:
if `W = 1`, no insertion of `u` gives a CW simple walk; if `W = -1`, no insertion gives a CCW
simple walk. -/
theorem not_opposite_orientation_of_W_eq_pm_one {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)}
    (hnc : ∀ i j : Fin (m + 1), i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    {u : Fin (m + 1)} (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) :
    (s.remTurningSum u r = 2 * Real.pi → ∀ k : Fin m, ¬ s.IsSimpleCwInsert hm u r k) ∧
    (s.remTurningSum u r = -(2 * Real.pi) → ∀ k : Fin m, ¬ s.IsSimpleCcwInsert hm u r k) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rintro hW k ⟨hsimp, hturn⟩
    have hsum := s.turningSum_insertStepPerm hm u r k hsimp
    have hdc := turnDelta_cases (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
      (hnc _ _ (r_sub_one_ne_r hm r k))
    rcases hdc with hd | hd | hd <;> linarith
  · rintro hW k ⟨hsimp, hturn⟩
    have hsum := s.turningSum_insertStepPerm hm u r k hsimp
    have hdc := turnDelta_cases (hnc _ _ (r (k - 1)).property) (hnc _ _ (r k).property.symm)
      (hnc _ _ (r_sub_one_ne_r hm r k))
    rcases hdc with hd | hd | hd <;> linarith

/-- **Universal Orientation Dichotomy on Single-Step Cliques**:
for any step `u` with `HasDistinctCutAbscissas u` in a pairwise non-collinear step list and any
cyclic order `r` of the remaining `m ≥ 2` steps, the clique cannot contain both `≥ 2` simple walks
of one orientation and `≥ 1` simple walk of the opposite orientation (equivalently, if both a CCW
and a CW simple walk occur in the clique, then there is at most 1 of each). -/
theorem clique_orientation_dichotomy {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)}
    (hnc : ∀ i j : Fin (m + 1), i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0)
    {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun k : Fin m => s.IsSimpleCcwInsert hm u r k).card = 0 ∨
    (Finset.univ.filter fun k : Fin m => s.IsSimpleCwInsert hm u r k).card = 0 ∨
    ((Finset.univ.filter fun k : Fin m => s.IsSimpleCcwInsert hm u r k).card ≤ 1 ∧
     (Finset.univ.filter fun k : Fin m => s.IsSimpleCwInsert hm u r k).card ≤ 1) := by
  classical
  obtain ⟨W, hW⟩ := s.remTurningSum_mod_two_pi u r
  by_cases hW0 : W = 0
  · subst hW0
    simp only [Int.cast_zero, zero_mul] at hW
    have ⟨h1, h2, _⟩ := s.card_simple_insertStepPerm_le_two_of_W_zero hm hnc hgp r hW
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  · by_cases hW1 : W = 1
    · subst hW1
      simp only [Int.cast_one, one_mul] at hW
      right; left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      exact (s.not_opposite_orientation_of_W_eq_pm_one hm hnc r).1 hW k
    · by_cases hWm1 : W = -1
      · subst hWm1
        have hW' : s.remTurningSum u r = -(2 * Real.pi) := by
          rw [hW]; push_cast; ring
        left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _
        exact (s.not_opposite_orientation_of_W_eq_pm_one hm hnc r).2 hW' k
      · by_cases hW2 : |W| = 2
        · have hle := s.card_simple_insertStepPerm_le_one_of_abs_W_eq_two hm hnc hgp r hW hW2
          right; right
          constructor
          · exact le_trans (Finset.card_le_card fun k hk =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩) hle
          · exact le_trans (Finset.card_le_card fun k hk =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩) hle
        · have hW3 : 3 ≤ |W| := by
            rcases le_or_gt 0 W with hnn | hneg
            · rw [abs_of_nonneg hnn] at hW2 ⊢; omega
            · rw [abs_of_neg hneg] at hW2 ⊢; omega
          left
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ ⟨hsimp, _⟩
          exact s.not_isSimpleWalk_insertStepPerm_of_abs_W_ge_three hm hnc r hW hW3 k hsimp

end StepList

end Rwd
