/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.DepthTwo

/-!
# Verification of the Conjecture for Small Values (`n = 3`, `n = 4`, `n = 5`, and `n = 6`)

This file confirms `MainConjecture` for:
* `n = 3` (`maxTreatProb_three : maxTreatProb 3 = 1`),
* `n = 4` (`exists_not_isSimpleWalk_four`, `treatProb_four_le`, `maxTreatProb_four`),
* `n = 5` (`treatProb_five_le : s.treatProb ≤ 1 / 2`, `maxTreatProb_five : maxTreatProb 5 = 1 / 2`),
* `n = 6` (`treatProb_six_le : s.treatProb ≤ 2 / 5`, `maxTreatProb_six : maxTreatProb 6 = 2 / 5`).

For `n = 5`, combining the Closed Half-Plane Upper Bound
(`StepList.treatProb_le_of_closedHalfPlane`), collinear degeneration
(`StepList.treatProb_eq_zero_of_collinear`), uniqueness of the 2-regular tournament on `Fin 5`
(`exists_relabel_isAlternatingFive`), the Grassmann–Plücker pentagram obstruction
(`not_isSimpleWalk_pentagram`), and the Monotone Two-Chain Crossing Lemma for the five figure-8
orderings (`not_isSimpleWalk_fig8`) rules out at least `6` of the `12` unoriented cyclic orderings
whenever `s` has Tukey depth `≥ 2`. We also exhibit the explicit integer depth-2 maximizer
`depthTwoPentagon` attaining `treatProb = 1 / 2` outside the half-plane cone.

For `n = 6`, every non-collinear admissible step list automatically satisfies `s.HasClosedDepthTwo`
(using the linear functional `x ↦ det2 (s.steps 0) x`, which vanishes at `0` and leaves at most
five nonzero evaluations, so at most two lie on one side), whence
`StepList.treatProb_le_of_closedDepthTwo` immediately yields `maxTreatProb 6 = 2 / 5` and reduces
`MainConjecture` to `n ≥ 7` with Tukey depth `≥ 3`
(`mainConjecture_iff_ge_seven_and_not_hasClosedDepthTwo`).
-/

@[expose] public section

namespace Rwd

/-- Proposition 4.4 (`n = 3`): the maximum treat probability for `3` steps is `1`. -/
theorem maxTreatProb_three : maxTreatProb 3 = 1 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb (n := 3) (by omega)).1
    exact hs ▸ s.treatProb_le_one
  · have h := two_div_sub_one_le_maxTreatProb (n := 3) (by omega)
    norm_num at h
    exact h

/-- Key geometric obstruction for `n = 4`: for every admissible `4`-step list `s`, there exists
at least one permutation `π ∈ S₄` whose walk is not simple. -/
theorem exists_not_isSimpleWalk_four (s : StepList 4) :
    ∃ π : Equiv.Perm (Fin 4), ¬ s.IsSimpleWalk π := by
  by_cases hcol : ∀ i j : Fin 4, det2 (s.steps i) (s.steps j) = 0
  · -- Case 1: all four steps are collinear, so some step points opposite to `s_0`.
    have hcol0 : ∀ i : Fin 4, ∃ r : ℝ, s.steps i = r • s.steps 0 := fun i =>
      exists_smul_of_det2_eq_zero (s.nonzero 0) (hcol 0 i)
    choose r hr using hcol0
    have hr0 : r 0 = 1 := by
      have h : (r 0 - 1) • s.steps 0 = 0 := by
        rw [sub_smul, one_smul, ← hr 0, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (s.nonzero 0))
    have hsum_r : ∑ i : Fin 4, r i = 0 := by
      have hsum : (∑ i : Fin 4, r i) • s.steps 0 = 0 := by
        rw [Finset.sum_smul]
        simpa [← hr] using s.sum_eq_zero
      exact (smul_eq_zero.mp hsum).resolve_right (s.nonzero 0)
    have hneg_exists : ∃ j : Fin 4, j ≠ 0 ∧ r j < 0 := by
      by_contra h
      push Not at h
      rw [Fin.sum_univ_four, hr0] at hsum_r
      linarith [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    obtain ⟨j, hj0, hrj⟩ := hneg_exists
    let π : Equiv.Perm (Fin 4) := Equiv.swap 1 j
    refine ⟨π, s.not_isSimpleWalk_of_opposite_adj π 0 (neg_pos.mpr hrj) ?_⟩
    have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm
    have hπ1 : π (finRotate 4 0) = j := by
      rw [finRotate_apply_zero]; exact Equiv.swap_apply_left 1 j
    rw [hπ0, hπ1, neg_neg]
    exact hr j
  · -- Case 2: not all steps are collinear; maximize `s_i ∧ s_j` over all pairs `(i, j)`.
    push Not at hcol
    obtain ⟨ia, ib, hab_ne⟩ := hcol
    let f : Fin 4 × Fin 4 → ℝ := fun p => det2 (s.steps p.1) (s.steps p.2)
    obtain ⟨⟨i0, i1⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨(0, 0), Finset.mem_univ _⟩
    have hW1_pos : 0 < det2 (s.steps i0) (s.steps i1) := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · have hpos : 0 < f (ib, ia) := by dsimp [f]; rw [det2_swap]; linarith
        exact hpos.trans_le (hmax (ib, ia) (Finset.mem_univ _))
      · exact hgt.trans_le (hmax (ia, ib) (Finset.mem_univ _))
    have hi01 : i0 ≠ i1 := fun h => by rw [h, det2_self] at hW1_pos; exact lt_irrefl 0 hW1_pos
    let π : Equiv.Perm (Fin 4) := permSendingTwo (by decide : (0 : Fin 4) ≠ 2) hi01
    have hπ0 : π 0 = i0 := permSendingTwo_apply_fst _ _
    have hπ2 : π 2 = i1 := permSendingTwo_apply_snd _ _
    refine ⟨π, fun hsimp => ?_⟩
    rw [s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π] at hsimp
    have hinter := hsimp 0 2 (by decide)
    norm_num at hinter
    set a : Plane := s.steps (π 0)
    set c : Plane := s.steps (π 1)
    set b : Plane := s.steps (π 2)
    set d : Plane := s.steps (π 3)
    have hsum : a + c + b + d = 0 := by
      have h := s.sum_eq_zero
      rw [← Equiv.sum_comp π s.steps, Fin.sum_univ_four] at h
      simpa [a, c, b, d, add_assoc] using h
    have hcd : c + d = -(a + b) := eq_neg_of_add_eq_zero_left (by rw [← hsum]; abel)
    have hW1 : 0 < det2 a b := by simpa [a, b, hπ0, hπ2] using hW1_pos
    have hbc_le : det2 b c ≤ det2 a b := by
      simpa [f, a, b, c, hπ0, hπ2] using hmax (π 2, π 1) (Finset.mem_univ _)
    have hbd_le : det2 b d ≤ det2 a b := by
      simpa [f, a, b, d, hπ0, hπ2] using hmax (π 2, π 3) (Finset.mem_univ _)
    have hca_le : det2 c a ≤ det2 a b := by
      simpa [f, a, b, c, hπ0, hπ2] using hmax (π 1, π 0) (Finset.mem_univ _)
    have hda_le : det2 d a ≤ det2 a b := by
      simpa [f, a, b, d, hπ0, hπ2] using hmax (π 3, π 0) (Finset.mem_univ _)
    have hbd_nonneg : 0 ≤ det2 b d := by
      have hid : det2 b c + det2 b d = det2 a b := by
        rw [← det2_add_right, hcd, det2_neg_right, det2_add_right, det2_self, add_zero,
          det2_swap a b, neg_neg]
      linarith
    have hda_nonneg : 0 ≤ det2 d a := by
      have hid : det2 c a + det2 d a = det2 a b := by
        rw [← det2_add_left, hcd, det2_neg_left, det2_add_left, det2_self, zero_add,
          det2_swap a b, neg_neg]
      linarith
    let lam : ℝ := det2 b d / det2 a b
    let mu : ℝ := det2 d a / det2 a b
    have hlam : lam ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hbd_nonneg hW1.le, (div_le_one hW1).mpr hbd_le⟩
    have hmu : mu ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hda_nonneg hW1.le, (div_le_one hW1).mpr hda_le⟩
    let q : Plane := lam • a
    have hq0 : q ∈ s.closedStepSeg π 0 :=
      ⟨lam, hlam, by dsimp only; rw [s.waypoint_succ_sub π 0]; simp [q, a]⟩
    have hq2 : q ∈ s.closedStepSeg π 2 := by
      refine ⟨1 - mu, ⟨by linarith [hmu.2], by linarith [hmu.1]⟩, ?_⟩
      have hv1 : s.waypoint π 1 = a := by simpa [a] using s.waypoint_succ π 0
      have hv2 : s.waypoint π 2 = a + c := by simpa [hv1, c] using s.waypoint_succ π 1
      have hpl : lam • a + mu • b + d = 0 := by
        have h := congrArg ((det2 a b)⁻¹ • ·) (det2_plucker a b d)
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hW1.ne', one_smul, smul_zero] at h
        simpa [lam, mu, div_eq_inv_mul] using h
      have hac : a + c = -(b + d) := eq_neg_of_add_eq_zero_left (by rw [← hsum]; abel)
      dsimp only
      rw [s.waypoint_succ_sub π 2, Fin.val_two, hv2, hac, sub_smul, one_smul]
      change -(b + d) + (b - mu • b) = lam • a
      exact (eq_of_sub_eq_zero (by rw [← hpl]; abel)).symm
    have hmem : q ∈ s.closedStepSeg π 0 ∩ s.closedStepSeg π 2 := ⟨hq0, hq2⟩
    rwa [hinter] at hmem

/-- Proposition 4.4 (`n = 4`, upper bound): every admissible `4`-step list has treat probability
at most `2 / 3`. -/
theorem treatProb_four_le (s : StepList 4) : s.treatProb ≤ 2 / 3 := by
  classical
  let _ : Fintype (StepList.CyclicOrdering 4) := Fintype.ofFinite _
  rw [s.treatProb_eq_cyclicOrdering_ratio]
  have hcard_all : Nat.card (StepList.CyclicOrdering 4) = 3 := by
    have h := StepList.card_cyclicOrdering (n := 4) (by omega)
    have hfac : Nat.factorial (4 - 1) = 6 := by decide
    omega
  obtain ⟨π, hnot⟩ := exists_not_isSimpleWalk_four s
  have hcard_le : Nat.card {q : StepList.CyclicOrdering 4 // s.IsSimpleCyclicOrdering q} ≤ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : Finset.univ.filter s.IsSimpleCyclicOrdering ⊆
        Finset.univ.erase (QuotientGroup.mk π) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Finset.mem_erase.mpr
        ⟨fun heq => hnot (by rwa [← s.isSimpleCyclicOrdering_mk, ← heq]), Finset.mem_univ q⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard_all] at hle
    exact hle
  have hle2 : (Nat.card {q : StepList.CyclicOrdering 4 // s.IsSimpleCyclicOrdering q} : ℝ) ≤ 2 := by
    exact_mod_cast hcard_le
  rw [hcard_all]
  push_cast
  linarith

/-- Proposition 4.4 (`n = 4`): the maximum treat probability for `4` steps is `2 / 3`. -/
theorem maxTreatProb_four : maxTreatProb 4 = 2 / 3 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb (n := 4) (by omega)).1
    exact hs ▸ treatProb_four_le s
  · have h := two_div_sub_one_le_maxTreatProb (n := 4) (by omega)
    norm_num at h
    exact h

/-! ### Complete verification for `n = 5` (`p*(5) = 1 / 2`) -/

/-- A `5`-step list is in *alternating angular order* if every step `s_i` has strictly positive
determinant with both `s_{i+1}` and `s_{i+2}` (indices modulo `5`). -/
def StepList.IsAlternatingFive (s : StepList 5) : Prop :=
  ∀ i : Fin 5, 0 < det2 (s.steps i) (s.steps (i + 1)) ∧ 0 < det2 (s.steps i) (s.steps (i + 2))

private def shiftFive (k : Fin 5) : Equiv.Perm (Fin 5) := dihedralHom 4 (.r k)

private lemma shiftFive_apply (k i : Fin 5) : shiftFive k i = i + k := rfl

private lemma isAlternatingFive_relabel_shiftFive {s : StepList 5} (h : s.IsAlternatingFive)
    (k : Fin 5) : (s.relabel (shiftFive k)).IsAlternatingFive := by
  intro i
  change 0 < det2 (s.steps (i + k)) (s.steps (i + 1 + k)) ∧
    0 < det2 (s.steps (i + k)) (s.steps (i + 2 + k))
  rw [add_right_comm i 1 k, add_right_comm i 2 k]
  exact h (i + k)

/-- Every `5`-step list in alternating angular order has Tukey depth `2` (does not satisfy the
closed half-plane condition), since each step lies in the positive cone of its two neighbors. -/
theorem StepList.not_hasClosedHalfPlane_of_isAlternatingFive {s : StepList 5}
    (h : s.IsAlternatingFive) : ¬ s.HasClosedHalfPlane := by
  rintro ⟨k, ℓ, hk_pos, hle⟩
  let s' : StepList 5 := s.relabel (shiftFive k)
  have hs' : s'.IsAlternatingFive := isAlternatingFive_relabel_shiftFive h k
  have h0_pos : 0 < ℓ (s'.steps 0) := by
    simpa [s', StepList.relabel, shiftFive_apply] using hk_pos
  have h1_le : ℓ (s'.steps 1) ≤ 0 := by
    apply hle
    change (1 : Fin 5) + k ≠ k
    intro heq
    have : (1 : Fin 5) = 0 := by simpa using congrArg (· - k) heq
    exact absurd this (by decide)
  have h4_le : ℓ (s'.steps 4) ≤ 0 := by
    apply hle
    change (4 : Fin 5) + k ≠ k
    intro heq
    have : (4 : Fin 5) = 0 := by simpa using congrArg (· - k) heq
    exact absurd this (by decide)
  have hD4 : 0 < det2 (s'.steps 4) (s'.steps 0) := (hs' 4).1
  have hD0 : 0 < det2 (s'.steps 0) (s'.steps 1) := (hs' 0).1
  have hE4 : 0 < det2 (s'.steps 4) (s'.steps 1) := (hs' 4).2
  have hpl := congrArg ℓ (det2_plucker (s'.steps 1) (s'.steps 4) (s'.steps 0))
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at hpl
  rw [det2_swap (s'.steps 4) (s'.steps 1)] at hpl
  nlinarith

/-- The pentagram ordering `(0, 2, 4, 1, 3)` (`i ↦ 2 * i`) on `Fin 5`. -/
def pentagramPerm : Equiv.Perm (Fin 5) where
  toFun i := 2 * i
  invFun i := 3 * i
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- The canonical figure-8 ordering `(0, 1, 3, 4, 2)` on `Fin 5`. -/
def fig8Perm : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 2
  invFun
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 2
    | 4 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- **Pentagram obstruction for `n = 5`**: in alternating angular order, the pentagram walk
`(s_0, s_2, s_4, s_1, s_3)` is never simple. The Grassmann–Plücker identity produces an index `i`
with `E_{i+1} < D_i` and `E_{i+3} < D_i`, after which the Plücker identity exhibits an intersection
of non-adjacent closed segments `e_0` and `e_3` of the shifted pentagram. -/
theorem not_isSimpleWalk_pentagram {s : StepList 5} (h : s.IsAlternatingFive) :
    ¬ s.IsSimpleWalk pentagramPerm := by
  let D : Fin 5 → ℝ := fun k => det2 (s.steps k) (s.steps (k + 1))
  let E : Fin 5 → ℝ := fun k => det2 (s.steps k) (s.steps (k + 2))
  have hD_pos : ∀ k : Fin 5, 0 < D k := fun k => (h k).1
  have hE_pos : ∀ k : Fin 5, 0 < E k := fun k => (h k).2
  have hgp : ∀ k : Fin 5, D k * E (k + 2) < D (k - 1) * D (k + 1) := by
    intro k
    have hg := det2_grassmann (s.steps (k - 1)) (s.steps k) (s.steps (k + 1)) (s.steps (k + 2))
    have h1 : (k - 1) + 1 = k := sub_add_cancel k 1
    have h2 : (k + 1) + 1 = k + 2 := by abel
    have h3 : (k - 1) + 2 = k + 1 := by
      have : (2 : Fin 5) = 1 + 1 := rfl
      rw [this, ← add_assoc, sub_add_cancel]
    have h4 : (k + 2) + 2 = k - 1 := by
      have : (2 : Fin 5) + 2 = -1 := by decide
      rw [add_assoc, this, sub_eq_add_neg]
    have hd1 : det2 (s.steps (k - 1)) (s.steps k) = D (k - 1) := by dsimp [D]; rw [h1]
    have hd2 : det2 (s.steps (k + 1)) (s.steps (k + 2)) = D (k + 1) := by dsimp [D]; rw [h2]
    have he1 : det2 (s.steps (k - 1)) (s.steps (k + 1)) = E (k - 1) := by dsimp [E]; rw [h3]
    have he2 : det2 (s.steps (k - 1)) (s.steps (k + 2)) = -E (k + 2) := by
      rw [det2_swap]; dsimp [E]; rw [h4]
    rw [hd1, hd2, he1, he2] at hg
    change D (k - 1) * D (k + 1) - E (k - 1) * E k + -E (k + 2) * D k = 0 at hg
    nlinarith [mul_pos (hE_pos (k - 1)) (hE_pos k)]
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image Finset.univ D ⟨0, Finset.mem_univ _⟩
  have hEm2_lt_mp1 : E (m + 2) < D (m + 1) := by
    have h1 := hgp m
    have h2 : D (m - 1) ≤ D m := hm_max (m - 1) (Finset.mem_univ _)
    nlinarith [hD_pos m, hD_pos (m + 1)]
  have hEm2_lt_mm1 : E (m + 2) < D (m - 1) := by
    have h1 := hgp m
    have h2 : D (m + 1) ≤ D m := hm_max (m + 1) (Finset.mem_univ _)
    nlinarith [hD_pos m, hD_pos (m - 1)]
  have hex_i : ∃ i : Fin 5, E (i + 1) < D i ∧ E (i + 3) < D i := by
    rcases le_total (D (m + 3)) (D (m + 2)) with hle | hle
    · refine ⟨m + 1, ?_, ?_⟩
      · simpa [add_assoc, show (1 : Fin 5) + 1 = 2 by decide] using hEm2_lt_mp1
      · have h1 := hgp (m + 2)
        have hsub : (m + 2) - 1 = m + 1 := by abel
        have hadd1 : (m + 2) + 1 = m + 3 := by abel
        have hadd2 : (m + 2) + 2 = (m + 1) + 3 := by abel
        rw [hsub, hadd1, hadd2] at h1
        nlinarith [hD_pos (m + 2), hD_pos (m + 1)]
    · refine ⟨m - 1, ?_, ?_⟩
      · have h1 := hgp (m + 3)
        have hsub : (m + 3) - 1 = m + 2 := by abel
        have hadd1 : (m + 3) + 1 = m - 1 := by
          rw [add_assoc, show (3 : Fin 5) + 1 = -1 by decide, sub_eq_add_neg]
        have hadd2 : (m + 3) + 2 = (m - 1) + 1 := by
          rw [sub_add_cancel, add_assoc, show (3 : Fin 5) + 2 = 0 by decide, add_zero]
        rw [hsub, hadd1, hadd2] at h1
        nlinarith [hD_pos (m + 3), hD_pos (m - 1)]
      · have h3 : (m - 1) + 3 = m + 2 := by
          rw [sub_eq_add_neg, add_assoc, show (-1 : Fin 5) + 3 = 2 by decide]
        rw [h3]
        exact hEm2_lt_mm1
  obtain ⟨i, hEi1, hEi3⟩ := hex_i
  intro hsimp
  let s' : StepList 5 := s.relabel (shiftFive i)
  have hs'_simp : s'.IsSimpleWalk pentagramPerm := by
    rw [s.isSimpleWalk_relabel]
    have hcomm : shiftFive i * pentagramPerm = pentagramPerm * shiftFive (3 * i) := by
      ext j
      change ((2 : Fin 5) * j + i).val = ((2 : Fin 5) * (j + 3 * i)).val
      congr 1
      have h6 : (2 : Fin 5) * (3 * i) = i := by fin_cases i <;> decide
      rw [mul_add, h6]
    rw [hcomm]
    let r : Fin 5 := 3 * i
    have hmem : shiftFive r ∈ dihedralSubgroup 5 := by
      rw [← range_dihedralHom 4]; exact ⟨.r r, rfl⟩
    exact (s.isSimpleWalk_comp_dihedral pentagramPerm hmem).mpr hsimp
  rw [s'.isSimpleWalk_iff_closedStepSeg_inter (by omega) pentagramPerm] at hs'_simp
  have hinter := hs'_simp 0 3 (by decide)
  norm_num at hinter
  set a : Plane := s'.steps 0
  set b : Plane := s'.steps 1
  set c : Plane := s'.steps 2
  set d : Plane := s'.steps 3
  set f : Plane := s'.steps 4
  have hsum : a + b + c + d + f = 0 := by
    have h0 := s'.sum_eq_zero
    rw [Fin.sum_univ_five] at h0
    simpa [a, b, c, d, f, add_assoc] using h0
  have h0i : (0 : Fin 5) + i = i := zero_add i
  have h1i : (1 : Fin 5) + i = i + 1 := add_comm 1 i
  have h3i : (3 : Fin 5) + i = i + 3 := add_comm 3 i
  have h3i' : (3 : Fin 5) + i = (i + 1) + 2 := by fin_cases i <;> decide
  have h0i' : (0 : Fin 5) + i = (i + 3) + 2 := by fin_cases i <;> decide
  have hW : 0 < det2 a b := by
    simpa [a, b, s', StepList.relabel, shiftFive_apply, D, h0i, h1i] using hD_pos i
  have hbd_pos : 0 < det2 b d := by
    simpa [b, d, s', StepList.relabel, shiftFive_apply, E, h1i, h3i'] using hE_pos (i + 1)
  have hbd_lt : det2 b d < det2 a b := by
    simpa [a, b, d, s', StepList.relabel, shiftFive_apply, D, E, h0i, h1i, h3i'] using hEi1
  have hda_pos : 0 < det2 d a := by
    simpa [d, a, s', StepList.relabel, shiftFive_apply, E, h3i, h0i'] using hE_pos (i + 3)
  have hda_lt : det2 d a < det2 a b := by
    have hD_eq : det2 a b = D i := by
      simp [a, b, s', StepList.relabel, shiftFive_apply, D, h0i, h1i]
    have hE_eq : det2 d a = E (i + 3) := by
      simp [d, a, s', StepList.relabel, shiftFive_apply, E, h3i, h0i']
    rw [hD_eq, hE_eq]
    exact hEi3
  let lam : ℝ := det2 b d / det2 a b
  let mu : ℝ := det2 d a / det2 a b
  have hlam : lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hbd_pos.le hW.le, (div_le_one hW).mpr hbd_lt.le⟩
  have hmu : mu ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hda_pos.le hW.le, (div_le_one hW).mpr hda_lt.le⟩
  let q : Plane := lam • a
  have hp0 : pentagramPerm 0 = 0 := by decide
  have hp1 : pentagramPerm 1 = 2 := by decide
  have hp2 : pentagramPerm 2 = 4 := by decide
  have hp3 : pentagramPerm 3 = 1 := by decide
  have hq0 : q ∈ s'.closedStepSeg pentagramPerm 0 :=
    ⟨lam, hlam, by dsimp only; rw [s'.waypoint_succ_sub pentagramPerm 0, hp0]; simp [q, a]⟩
  have hq3 : q ∈ s'.closedStepSeg pentagramPerm 3 := by
    refine ⟨1 - mu, ⟨by linarith [hmu.2], by linarith [hmu.1]⟩, ?_⟩
    have hv1 : s'.waypoint pentagramPerm 1 = a := by
      simpa [hp0, a] using s'.waypoint_succ pentagramPerm 0
    have hv2 : s'.waypoint pentagramPerm 2 = a + c := by
      simpa [hv1, hp1, c] using s'.waypoint_succ pentagramPerm 1
    have hv3 : s'.waypoint pentagramPerm 3 = a + c + f := by
      simpa [hv2, hp2, f] using s'.waypoint_succ pentagramPerm 2
    have hacf : a + c + f = -(b + d) := eq_neg_of_add_eq_zero_left (by rw [← hsum]; abel)
    have hpl : lam • a + mu • b + d = 0 := by
      have h0 := congrArg ((det2 a b)⁻¹ • ·) (det2_plucker a b d)
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hW.ne', one_smul, smul_zero] at h0
      simpa [lam, mu, div_eq_inv_mul] using h0
    dsimp only
    rw [s'.waypoint_succ_sub pentagramPerm 3, hp3]
    change s'.waypoint pentagramPerm 3 + (1 - mu) • b = lam • a
    rw [hv3, hacf, sub_smul, one_smul]
    change -(b + d) + (b - mu • b) = lam • a
    exact (eq_of_sub_eq_zero (by rw [← hpl]; abel)).symm
  have hmem : q ∈ s'.closedStepSeg pentagramPerm 0 ∩ s'.closedStepSeg pentagramPerm 3 := ⟨hq0, hq3⟩
  rwa [hinter] at hmem

/-- **Figure-8 obstruction for `n = 5`**: in alternating angular order, the walk
`(s_0, s_1, s_3, s_4, s_2)` is never simple, directly by `not_isSimpleWalk_of_twoChain_cross`. -/
theorem not_isSimpleWalk_fig8 {s : StepList 5} (h : s.IsAlternatingFive) :
    ¬ s.IsSimpleWalk fig8Perm := by
  have h4 : fig8Perm ⟨5 - 1, by omega⟩ = 2 := rfl
  apply s.not_isSimpleWalk_of_twoChain_cross fig8Perm 2 (by omega) (by omega)
  · intro i hi
    rw [h4]
    fin_cases i
    · change det2 (s.steps 2) (s.steps 0) < 0
      rw [det2_swap]
      have h02 : 0 < det2 (s.steps 0) (s.steps 2) := by simpa using (h 0).2
      linarith
    · change det2 (s.steps 2) (s.steps 1) < 0
      rw [det2_swap]
      have h12 : 0 < det2 (s.steps 1) (s.steps 2) := by simpa using (h 1).1
      linarith
    · simp at hi
    · simp at hi
    · simp at hi
  · intro i hi1 hi2
    rw [h4]
    fin_cases i
    · simp at hi1
    · simp at hi1
    · change 0 < det2 (s.steps 2) (s.steps 3)
      simpa using (h 2).1
    · change 0 < det2 (s.steps 2) (s.steps 4)
      simpa using (h 2).2
    · simp at hi2
  · change 0 < det2 (s.steps 1) (s.steps 3)
    simpa using (h 1).2

/-- The six forbidden permutations in alternating angular order: the pentagram and the five
cyclic relabelings of the figure-8 ordering. -/
private def badPermsFive (a : Fin 6) : Equiv.Perm (Fin 5) :=
  match a.val with
  | 0 => pentagramPerm
  | 1 => shiftFive 0 * fig8Perm
  | 2 => shiftFive 1 * fig8Perm
  | 3 => shiftFive 2 * fig8Perm
  | 4 => shiftFive 3 * fig8Perm
  | _ => shiftFive 4 * fig8Perm

private lemma badPermsFive_coset_inj :
    Function.Injective (fun a : Fin 6 =>
      (QuotientGroup.mk (badPermsFive a) : StepList.CyclicOrdering 5)) := by
  intro a b hab
  have hmem : (badPermsFive a)⁻¹ * badPermsFive b ∈ dihedralSubgroup 5 :=
    QuotientGroup.eq.mp hab
  rw [← range_dihedralHom 4] at hmem
  obtain ⟨g, hg⟩ := hmem
  cases g with
  | r i =>
    have hdec : ∀ (x y : Fin 6) (i : Fin 5),
        (∀ t : Fin 5, t + i = ((badPermsFive x)⁻¹ * badPermsFive y) t) → x = y := by decide
    exact hdec a b i fun t => congrArg (fun f : Equiv.Perm (Fin 5) => f t) hg
  | sr i =>
    have hdec : ∀ (x y : Fin 6) (i : Fin 5),
        (∀ t : Fin 5, Fin.rev t - i = ((badPermsFive x)⁻¹ * badPermsFive y) t) → x = y := by
      decide
    exact hdec a b i fun t => congrArg (fun f : Equiv.Perm (Fin 5) => f t) hg

/-- **Tournament uniqueness for `n = 5`**: every `5`-step list with Tukey depth `≥ 2` and no
collinear pair can be relabeled into alternating angular order. -/
theorem exists_relabel_isAlternatingFive (s : StepList 5) (hnh : ¬ s.HasClosedHalfPlane)
    (hnd : ∀ i j : Fin 5, i ≠ j → det2 (s.steps i) (s.steps j) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 5), (s.relabel σ).IsAlternatingFive := by
  classical
  let T : Fin 5 → Fin 5 → Prop := fun i j => 0 < det2 (s.steps i) (s.steps j)
  have hT_irrefl : ∀ i : Fin 5, ¬ T i i := fun i => by simp [T]
  have hT_asym : ∀ i j : Fin 5, T i j → ¬ T j i := fun i j hij hji => by
    dsimp [T] at hij hji; rw [det2_swap] at hji; linarith
  have hT_total : ∀ i j : Fin 5, i ≠ j → T i j ∨ T j i := fun i j hij => by
    rcases lt_or_gt_of_ne (hnd i j hij) with hlt | hgt
    · right; dsimp [T]; rw [det2_swap]; linarith
    · left; exact hgt
  let out : Fin 5 → Finset (Fin 5) := fun i => Finset.univ.filter fun j => T i j
  have hout_card : ∀ i : Fin 5, (out i).card = 2 := by
    intro i
    let ℓ : Plane →ₗ[ℝ] ℝ := det2Linear (s.steps i)
    have hℓ_sum : ∑ j : Fin 5, ℓ (s.steps j) = 0 := by
      rw [← map_sum, s.sum_eq_zero, map_zero]
    have hℓ_i : ℓ (s.steps i) = 0 := det2_self _
    have hsub_erase : out i ⊆ Finset.univ.erase i := fun j hj => by
      rw [Finset.mem_erase]
      refine ⟨fun hji => hT_irrefl i (hji ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
    have hcard_le4 : (out i).card ≤ 4 := by
      have := Finset.card_le_card hsub_erase
      rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
    have hne0 : (out i).card ≠ 0 := by
      intro h0
      have hall_neg : ∀ j ∈ Finset.univ.erase i, ℓ (s.steps j) < 0 := fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hnot : ¬ T i j := fun h => by
          have : j ∈ out i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
          rw [Finset.card_eq_zero.mp h0] at this
          exact Finset.notMem_empty j this
        exact lt_of_le_of_ne (not_lt.mp hnot) (hnd i j hji.symm)
      have hne_er : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
        omega
      have hsum_neg : ∑ j ∈ Finset.univ.erase i, ℓ (s.steps j) < 0 :=
        Finset.sum_neg hall_neg hne_er
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hℓ_i, zero_add] at hℓ_sum
      linarith
    have hne1 : (out i).card ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      apply hnh
      refine ⟨k, ℓ, ?_, fun j hjk => ?_⟩
      · have : k ∈ out i := by rw [hk]; exact Finset.mem_singleton_self k
        exact (Finset.mem_filter.mp this).2
      · have hnot : j ∉ out i := by rw [hk, Finset.mem_singleton]; exact hjk
        exact not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    have hne3 : (out i).card ≠ 3 := by
      intro h3
      let neg : Finset (Fin 5) := Finset.univ.erase i \ out i
      have hneg_card : neg.card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, h3]
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hneg_card
      apply hnh
      refine ⟨k, -ℓ, ?_, fun j hjk => ?_⟩
      · have hk_mem : k ∈ neg := by rw [hk]; exact Finset.mem_singleton_self k
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk_mem).1).1
        have hk_not : ¬ T i k := fun h =>
          (Finset.mem_sdiff.mp hk_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        have hlt : ℓ (s.steps k) < 0 := lt_of_le_of_ne (not_lt.mp hk_not) (hnd i k hki.symm)
        simp only [LinearMap.neg_apply]; linarith
      · simp only [LinearMap.neg_apply]
        by_cases hji : j = i
        · rw [hji, hℓ_i, neg_zero]
        · have hj_not : j ∉ neg := by rw [hk, Finset.mem_singleton]; exact hjk
          have hj_out : j ∈ out i := by
            by_contra hno
            exact hj_not (Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hno⟩)
          have hpos : 0 < ℓ (s.steps j) := (Finset.mem_filter.mp hj_out).2
          linarith
    have hne4 : (out i).card ≠ 4 := by
      intro h4
      have heq : out i = Finset.univ.erase i :=
        Finset.eq_of_subset_of_card_le hsub_erase (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, h4])
      have hall_pos : ∀ j ∈ Finset.univ.erase i, 0 < ℓ (s.steps j) := fun j hj => by
        rw [← heq] at hj; exact (Finset.mem_filter.mp hj).2
      have hne_er : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
        omega
      have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase i, ℓ (s.steps j) :=
        Finset.sum_pos hall_pos hne_er
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hℓ_i, zero_add] at hℓ_sum
      linarith
    omega
  obtain ⟨a, b, hab, hout0⟩ := Finset.card_eq_two.mp (hout_card 0)
  have hex12 : ∃ i₁ i₂ : Fin 5, i₁ ≠ i₂ ∧ T i₁ i₂ ∧ out 0 = {i₁, i₂} := by
    rcases hT_total a b hab with h | h
    · exact ⟨a, b, hab, h, hout0⟩
    · exact ⟨b, a, hab.symm, h, by rw [hout0, Finset.pair_comm]⟩
  obtain ⟨i₁, i₂, h12, hT12, hout0'⟩ := hex12
  have hT01 : T 0 i₁ := (Finset.mem_filter.mp (show i₁ ∈ out 0 by rw [hout0']; simp)).2
  have hT02 : T 0 i₂ := (Finset.mem_filter.mp (show i₂ ∈ out 0 by rw [hout0']; simp)).2
  have h01 : (0 : Fin 5) ≠ i₁ := fun h => hT_irrefl 0 (h ▸ hT01)
  have h02 : (0 : Fin 5) ≠ i₂ := fun h => hT_irrefl 0 (h ▸ hT02)
  let S : Finset (Fin 5) := Finset.univ \ ({0, i₁, i₂} : Finset (Fin 5))
  have htri_card : ({0, i₁, i₂} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hS_card : S.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      htri_card]
  obtain ⟨c, d, hcd, hS⟩ := Finset.card_eq_two.mp hS_card
  have hex34 : ∃ i₃ i₄ : Fin 5, i₃ ≠ i₄ ∧ T i₃ i₄ ∧ S = {i₃, i₄} := by
    rcases hT_total c d hcd with h | h
    · exact ⟨c, d, hcd, h, hS⟩
    · exact ⟨d, c, hcd.symm, h, by rw [hS, Finset.pair_comm]⟩
  obtain ⟨i₃, i₄, h34, hT34, hS'⟩ := hex34
  have hmem3 : i₃ ∈ S := by rw [hS']; simp
  have hmem4 : i₄ ∈ S := by rw [hS']; simp
  have h3_ne : i₃ ≠ 0 ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
    have := (Finset.mem_sdiff.mp hmem3).2; simpa using this
  have h4_ne : i₄ ≠ 0 ∧ i₄ ≠ i₁ ∧ i₄ ≠ i₂ := by
    have := (Finset.mem_sdiff.mp hmem4).2; simpa using this
  have hout2_eq : out i₂ = {i₃, i₄} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hT2x : T i₂ x := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := fun h => hT_asym 0 i₂ hT02 (h ▸ hT2x)
      have hx1 : x ≠ i₁ := fun h => hT_asym i₁ i₂ hT12 (h ▸ hT2x)
      have hx2 : x ≠ i₂ := fun h => hT_irrefl i₂ (h ▸ hT2x)
      have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx0, hx1, hx2]⟩
      rwa [hS'] at hxS
    · rw [hout_card i₂, Finset.card_pair h34]
  have hT23 : T i₂ i₃ := (Finset.mem_filter.mp (show i₃ ∈ out i₂ by rw [hout2_eq]; simp)).2
  have hT24 : T i₂ i₄ := (Finset.mem_filter.mp (show i₄ ∈ out i₂ by rw [hout2_eq]; simp)).2
  have hT30 : T i₃ 0 := by
    rcases hT_total 0 i₃ h3_ne.1.symm with h03 | h30
    · exfalso
      have : i₃ ∈ out 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i₃, h03⟩
      rw [hout0'] at this
      simp [h3_ne.2.1, h3_ne.2.2] at this
    · exact h30
  have hT40 : T i₄ 0 := by
    rcases hT_total 0 i₄ h4_ne.1.symm with h04 | h40
    · exfalso
      have : i₄ ∈ out 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i₄, h04⟩
      rw [hout0'] at this
      simp [h4_ne.2.1, h4_ne.2.2] at this
    · exact h40
  have hout4_eq : out i₄ = {0, i₁} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hT4x : T i₄ x := (Finset.mem_filter.mp hx).2
      have hx2 : x ≠ i₂ := fun h => hT_asym i₂ i₄ hT24 (h ▸ hT4x)
      have hx3 : x ≠ i₃ := fun h => hT_asym i₃ i₄ hT34 (h ▸ hT4x)
      have hx4 : x ≠ i₄ := fun h => hT_irrefl i₄ (h ▸ hT4x)
      by_contra hxnot
      have hx0 : x ≠ 0 := fun h => hxnot (by simp [h])
      have hx1 : x ≠ i₁ := fun h => hxnot (by simp [h])
      have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx0, hx1, hx2]⟩
      rw [hS'] at hxS
      simp [hx3, hx4] at hxS
    · rw [hout_card i₄, Finset.card_pair h01]
  have hT41 : T i₄ i₁ := (Finset.mem_filter.mp (show i₁ ∈ out i₄ by rw [hout4_eq]; simp)).2
  have hout1_eq : out i₁ = {i₂, i₃} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hT1x : T i₁ x := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := fun h => hT_asym 0 i₁ hT01 (h ▸ hT1x)
      have hx1 : x ≠ i₁ := fun h => hT_irrefl i₁ (h ▸ hT1x)
      have hx4 : x ≠ i₄ := fun h => hT_asym i₄ i₁ hT41 (h ▸ hT1x)
      by_contra hxnot
      have hx2 : x ≠ i₂ := fun h => hxnot (by simp [h])
      have hx3 : x ≠ i₃ := fun h => hxnot (by simp [h])
      have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx0, hx1, hx2]⟩
      rw [hS'] at hxS
      simp [hx3, hx4] at hxS
    · rw [hout_card i₁, Finset.card_pair h3_ne.2.2.symm]
  have hT13 : T i₁ i₃ := (Finset.mem_filter.mp (show i₃ ∈ out i₁ by rw [hout1_eq]; simp)).2
  let f : Fin 5 → Fin 5 := ![0, i₁, i₂, i₃, i₄]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp [f, h01, h01.symm, h02, h02.symm, h12, h12.symm, h34, h34.symm,
        h3_ne.1, h3_ne.1.symm, h3_ne.2.1, h3_ne.2.1.symm, h3_ne.2.2, h3_ne.2.2.symm,
        h4_ne.1, h4_ne.1.symm, h4_ne.2.1, h4_ne.2.1.symm, h4_ne.2.2, h4_ne.2.2.symm] at hxy ⊢
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun i => ?_⟩
  fin_cases i
  · exact ⟨hT01, hT02⟩
  · exact ⟨hT12, hT13⟩
  · exact ⟨hT23, hT24⟩
  · exact ⟨hT34, hT30⟩
  · exact ⟨hT40, hT41⟩

private lemma not_isSimpleWalk_badPermsFive {s : StepList 5} (h : s.IsAlternatingFive)
    (a : Fin 6) : ¬ s.IsSimpleWalk (badPermsFive a) := by
  have h1 : ∀ k : Fin 5, ¬ s.IsSimpleWalk (shiftFive k * fig8Perm) := fun k => by
    rw [← s.isSimpleWalk_relabel]
    exact not_isSimpleWalk_fig8 (isAlternatingFive_relabel_shiftFive h k)
  rcases a with ⟨v, hv⟩
  match v with
  | 0 => exact not_isSimpleWalk_pentagram h
  | 1 => exact h1 0
  | 2 => exact h1 1
  | 3 => exact h1 2
  | 4 => exact h1 3
  | 5 => exact h1 4

/-- Every admissible `5`-step list has treat probability at most `1 / 2`. -/
theorem treatProb_five_le (s : StepList 5) : s.treatProb ≤ 1 / 2 := by
  by_cases hh : s.HasClosedHalfPlane
  · have h := s.treatProb_le_of_closedHalfPlane (by omega) hh
    norm_num at h
    exact h
  · by_cases hcol_pair : ∃ a b : Fin 5, a ≠ b ∧ det2 (s.steps a) (s.steps b) = 0
    · -- A collinear pair at Tukey depth ≥ 2 forces all 5 steps to be collinear (`p(s) = 0`).
      classical
      obtain ⟨a, b, hab, hdet_ab⟩ := hcol_pair
      let ℓ : Plane →ₗ[ℝ] ℝ := det2Linear (s.steps a)
      have hℓ_sum : ∑ j : Fin 5, ℓ (s.steps j) = 0 := by
        rw [← map_sum, s.sum_eq_zero, map_zero]
      have hℓa : ℓ (s.steps a) = 0 := det2_self _
      have hℓb : ℓ (s.steps b) = 0 := hdet_ab
      let pos : Finset (Fin 5) := Finset.univ.filter fun j => 0 < ℓ (s.steps j)
      let neg : Finset (Fin 5) := Finset.univ.filter fun j => ℓ (s.steps j) < 0
      have hdisj : Disjoint pos neg := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
      have hunion_sub : pos ∪ neg ⊆ Finset.univ \ ({a, b} : Finset (Fin 5)) := by
        intro j hj
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ j, ?_⟩
        intro hmem
        have h0 : ℓ (s.steps j) = 0 := by
          rcases Finset.mem_insert.mp hmem with rfl | hjb
          · exact hℓa
          · rw [Finset.mem_singleton.mp hjb]; exact hℓb
        rcases Finset.mem_union.mp hj with hp | hn
        · linarith [(Finset.mem_filter.mp hp).2]
        · linarith [(Finset.mem_filter.mp hn).2]
      have hsum_card : pos.card + neg.card ≤ 3 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        have hle := Finset.card_le_card hunion_sub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hab] at hle
        exact hle
      have hpos_ne1 : pos.card ≠ 1 := by
        intro h1
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
        apply hh
        refine ⟨k, ℓ, ?_, fun j hjk => ?_⟩
        · exact (Finset.mem_filter.mp
            (show k ∈ pos by rw [hk]; exact Finset.mem_singleton_self k)).2
        · have hj : j ∉ pos := by rw [hk, Finset.mem_singleton]; exact hjk
          exact not_lt.mp fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      have hneg_ne1 : neg.card ≠ 1 := by
        intro h1
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
        apply hh
        refine ⟨k, -ℓ, ?_, fun j hjk => ?_⟩
        · have hlt :=
            (Finset.mem_filter.mp (show k ∈ neg by rw [hk]; exact Finset.mem_singleton_self k)).2
          simp only [LinearMap.neg_apply]; linarith
        · have hj : j ∉ neg := by rw [hk, Finset.mem_singleton]; exact hjk
          have hge : 0 ≤ ℓ (s.steps j) :=
            not_lt.mp fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          simp only [LinearMap.neg_apply]; linarith
      have hpos0 : pos.card = 0 := by
        by_contra hne
        have hneg0 : neg.card = 0 := by omega
        have hall_ge : ∀ j : Fin 5, 0 ≤ ℓ (s.steps j) := fun j =>
          not_lt.mp fun hlt => by
            have : j ∈ neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
            rw [Finset.card_eq_zero.mp hneg0] at this
            exact Finset.notMem_empty j this
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hpos_sum : 0 < ∑ j : Fin 5, ℓ (s.steps j) :=
          Finset.sum_pos' (fun j _ => hall_ge j)
            ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
        linarith
      have hneg0 : neg.card = 0 := by
        by_contra hne
        have hall_le : ∀ j : Fin 5, ℓ (s.steps j) ≤ 0 := fun j =>
          not_lt.mp fun hlt => by
            have : j ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
            rw [Finset.card_eq_zero.mp hpos0] at this
            exact Finset.notMem_empty j this
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hneg_sum : 0 < ∑ j : Fin 5, -ℓ (s.steps j) :=
          Finset.sum_pos' (fun j _ => by linarith [hall_le j])
            ⟨k, Finset.mem_univ k, by linarith [(Finset.mem_filter.mp hk).2]⟩
        rw [Finset.sum_neg_distrib] at hneg_sum
        linarith
      have hall_col : ∀ i j : Fin 5, det2 (s.steps i) (s.steps j) = 0 := by
        have h0 : ∀ j : Fin 5, det2 (s.steps a) (s.steps j) = 0 := fun j => by
          have hge : 0 ≤ ℓ (s.steps j) := not_lt.mp fun hlt => by
            have : j ∈ neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
            rw [Finset.card_eq_zero.mp hneg0] at this; exact Finset.notMem_empty j this
          have hle : ℓ (s.steps j) ≤ 0 := not_lt.mp fun hlt => by
            have : j ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
            rw [Finset.card_eq_zero.mp hpos0] at this; exact Finset.notMem_empty j this
          dsimp only [ℓ, det2Linear_apply] at hge hle
          linarith
        intro i j
        obtain ⟨ri, hri⟩ := exists_smul_of_det2_eq_zero (s.nonzero a) (h0 i)
        obtain ⟨rj, hrj⟩ := exists_smul_of_det2_eq_zero (s.nonzero a) (h0 j)
        rw [hri, hrj, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
      rw [s.treatProb_eq_zero_of_collinear (by omega) hall_col]
      norm_num
    · -- General position at Tukey depth ≥ 2: relabel to alternating order and rule out 6/12.
      classical
      push Not at hcol_pair
      obtain ⟨σ, hσ⟩ := exists_relabel_isAlternatingFive s hh hcol_pair
      rw [← s.treatProb_relabel σ]
      let s' : StepList 5 := s.relabel σ
      let _ : Fintype (StepList.CyclicOrdering 5) := Fintype.ofFinite _
      rw [s'.treatProb_eq_cyclicOrdering_ratio]
      have hcard_all : Nat.card (StepList.CyclicOrdering 5) = 12 := by
        have h := StepList.card_cyclicOrdering (n := 5) (by omega)
        have hfac : Nat.factorial (5 - 1) = 24 := by decide
        omega
      let badCosets : Finset (StepList.CyclicOrdering 5) :=
        Finset.univ.image fun a : Fin 6 => (QuotientGroup.mk (badPermsFive a) :
          StepList.CyclicOrdering 5)
      have hbad_card : badCosets.card = 6 := by
        rw [Finset.card_image_of_injective _ badPermsFive_coset_inj, Finset.card_univ,
          Fintype.card_fin]
      have hbad_not : ∀ q ∈ badCosets, ¬ s'.IsSimpleCyclicOrdering q := by
        intro q hq
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hq
        exact not_isSimpleWalk_badPermsFive hσ a
      have hcard_le : Nat.card {q : StepList.CyclicOrdering 5 // s'.IsSimpleCyclicOrdering q} ≤ 6 :=
        by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hdisj : Disjoint (Finset.univ.filter s'.IsSimpleCyclicOrdering) badCosets :=
            Finset.disjoint_left.mpr fun q hq1 hq2 =>
              hbad_not q hq2 (Finset.mem_filter.mp hq1).2
          have hsum_le :
              (Finset.univ.filter s'.IsSimpleCyclicOrdering).card + badCosets.card ≤ 12 := by
            rw [← Finset.card_union_of_disjoint hdisj]
            have hle := Finset.card_le_univ
              ((Finset.univ.filter s'.IsSimpleCyclicOrdering) ∪ badCosets)
            rwa [← Nat.card_eq_fintype_card, hcard_all] at hle
          convert (show (Finset.univ.filter s'.IsSimpleCyclicOrdering).card ≤ 6 by omega) using 1
      have hle6 :
          (Nat.card {q : StepList.CyclicOrdering 5 // s'.IsSimpleCyclicOrdering q} : ℝ) ≤ 6 := by
        exact_mod_cast hcard_le
      rw [hcard_all]
      push_cast
      linarith

/-- Confirmation of `MainConjecture` for `n = 5`: the maximum treat probability is `1 / 2`. -/
theorem maxTreatProb_five : maxTreatProb 5 = 1 / 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb (n := 5) (by omega)).1
    exact hs ▸ treatProb_five_le s
  · have h := two_div_sub_one_le_maxTreatProb (n := 5) (by omega)
    norm_num at h
    exact h

/-- Combining `maxTreatProb_three`, `maxTreatProb_four`, `maxTreatProb_five`, and the Closed
Half-Plane Upper Bound (`StepList.treatProb_le_of_closedHalfPlane`), `MainConjecture` reduces to
step lists with `n ≥ 6` and Tukey depth `≥ 2` (`¬ s.HasClosedHalfPlane`). -/
theorem mainConjecture_iff_ge_six_and_not_hasClosedHalfPlane :
    MainConjecture ↔
      ∀ (n : ℕ), 6 ≤ n → ∀ (s : StepList n), ¬ s.HasClosedHalfPlane →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_not_hasClosedHalfPlane]
  constructor
  · intro h n hn s hns
    exact h n (by omega) s hns
  · intro h n hn s hns
    by_cases h6 : 6 ≤ n
    · exact h n h6 s hns
    · have hcase : n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hcase with rfl | rfl | rfl
      · norm_num; exact s.treatProb_le_one
      · norm_num; exact treatProb_four_le s
      · norm_num; exact treatProb_five_le s

/-! ### An explicit Tukey-depth-2 maximizer for `n = 5` -/

/-- Explicit integer `5`-step list `((2, 0), (1, 2), (-2, 1), (-2, -1), (1, -2))` of Tukey depth `2`
that attains the maximum treat probability `p^*(5) = 1 / 2` outside the half-plane cone. -/
def depthTwoPentagon : StepList 5 where
  steps := ![(2, 0), (1, 2), (-2, 1), (-2, -1), (1, -2)]
  nonzero i := by fin_cases i <;> norm_num
  sum_eq_zero := by
    rw [Fin.sum_univ_five]
    ext <;> norm_num

lemma depthTwoPentagon_isAlternatingFive : depthTwoPentagon.IsAlternatingFive := by
  intro i
  fin_cases i <;> constructor <;> norm_num [depthTwoPentagon, det2]

/-- `depthTwoPentagon` lies outside the closed half-plane cone (it has Tukey depth `2`). -/
theorem not_hasClosedHalfPlane_depthTwoPentagon : ¬ depthTwoPentagon.HasClosedHalfPlane :=
  StepList.not_hasClosedHalfPlane_of_isAlternatingFive depthTwoPentagon_isAlternatingFive

private def goodPermsFive : Fin 6 → Equiv.Perm (Fin 5)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 2 3
  | 3 => Equiv.swap 3 4
  | 4 => Equiv.swap 0 1
  | 5 => Equiv.swap 0 4

private lemma goodPermsFive_coset_inj :
    Function.Injective (fun a : Fin 6 =>
      (QuotientGroup.mk (goodPermsFive a) : StepList.CyclicOrdering 5)) := by
  intro a b hab
  have hmem : (goodPermsFive a)⁻¹ * goodPermsFive b ∈ dihedralSubgroup 5 :=
    QuotientGroup.eq.mp hab
  rw [← range_dihedralHom 4] at hmem
  obtain ⟨g, hg⟩ := hmem
  cases g with
  | r i =>
    have hdec : ∀ (x y : Fin 6) (i : Fin 5),
        (∀ t : Fin 5, t + i = ((goodPermsFive x)⁻¹ * goodPermsFive y) t) → x = y := by decide
    exact hdec a b i fun t => congrArg (fun f : Equiv.Perm (Fin 5) => f t) hg
  | sr i =>
    have hdec : ∀ (x y : Fin 6) (i : Fin 5),
        (∀ t : Fin 5, Fin.rev t - i = ((goodPermsFive x)⁻¹ * goodPermsFive y) t) → x = y := by
      decide
    exact hdec a b i fun t => congrArg (fun f : Equiv.Perm (Fin 5) => f t) hg

private lemma isSimpleWalk_five_of_halfOpen {s : StepList 5} {π : Equiv.Perm (Fin 5)}
    (h : ∀ j k : Fin 5, j < k →
      ∀ a b : ℝ, 0 ≤ a → a < 1 → 0 ≤ b → b < 1 →
      (s.waypoint π j.val).1 + a * (s.steps (π j)).1 =
        (s.waypoint π k.val).1 + b * (s.steps (π k)).1 →
      (s.waypoint π j.val).2 + a * (s.steps (π j)).2 =
        (s.waypoint π k.val).2 + b * (s.steps (π k)).2 → False) :
    s.IsSimpleWalk π := by
  rw [s.isSimpleWalk_iff_pairwise_disjoint_halfOpen (by omega) π]
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x hxj hxk
  obtain ⟨a, ha, hxa⟩ := hxj
  obtain ⟨b, hb, hxb⟩ := hxk
  rw [s.waypoint_succ_sub π j] at hxa
  rw [s.waypoint_succ_sub π k] at hxb
  have hxy : s.waypoint π j.val + a • s.steps (π j) = s.waypoint π k.val + b • s.steps (π k) :=
    hxa.trans hxb.symm
  have h1 : (s.waypoint π j.val).1 + a * (s.steps (π j)).1 =
      (s.waypoint π k.val).1 + b * (s.steps (π k)).1 := by
    simpa [smul_eq_mul] using congrArg Prod.fst hxy
  have h2 : (s.waypoint π j.val).2 + a * (s.steps (π j)).2 =
      (s.waypoint π k.val).2 + b * (s.steps (π k)).2 := by
    simpa [smul_eq_mul] using congrArg Prod.snd hxy
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact h j k hlt a b ha.1 ha.2 hb.1 hb.2 h1 h2
  · exact h k j hgt b a hb.1 hb.2 ha.1 ha.2 h1.symm h2.symm

private lemma waypoint_five_val (s : StepList 5) (π : Equiv.Perm (Fin 5)) :
    s.waypoint π 0 = 0 ∧
    s.waypoint π 1 = s.steps (π 0) ∧
    s.waypoint π 2 = s.steps (π 0) + s.steps (π 1) ∧
    s.waypoint π 3 = s.steps (π 0) + s.steps (π 1) + s.steps (π 2) ∧
    s.waypoint π 4 = s.steps (π 0) + s.steps (π 1) + s.steps (π 2) + s.steps (π 3) := by
  have h0 : s.waypoint π 0 = 0 := s.waypoint_zero π
  have h1 : s.waypoint π 1 = s.steps (π 0) := by simpa [h0] using s.waypoint_succ π 0
  have h2 : s.waypoint π 2 = s.steps (π 0) + s.steps (π 1) := by
    simpa [h1] using s.waypoint_succ π 1
  have h3 : s.waypoint π 3 = s.steps (π 0) + s.steps (π 1) + s.steps (π 2) := by
    simpa [h2] using s.waypoint_succ π 2
  have h4 : s.waypoint π 4 = s.steps (π 0) + s.steps (π 1) + s.steps (π 2) + s.steps (π 3) := by
    simpa [h3] using s.waypoint_succ π 3
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma depthTwoPentagon_good_simple (idx : Fin 6) :
    depthTwoPentagon.IsSimpleWalk (goodPermsFive idx) := by
  have hwp := waypoint_five_val depthTwoPentagon (goodPermsFive idx)
  apply isSimpleWalk_five_of_halfOpen
  intro j k hjk a b ha0 ha1 hb0 hb1 hx hy
  fin_cases j <;> fin_cases k <;>
    (try exact absurd hjk (by decide)) <;>
    (dsimp only at hx hy;
     simp only [hwp.1, hwp.2.1, hwp.2.2.1, hwp.2.2.2.1, hwp.2.2.2.2] at hx hy;
     fin_cases idx <;>
     (simp only [goodPermsFive, depthTwoPentagon, Equiv.Perm.one_apply, Equiv.swap_apply_def]
        at hx hy;
      norm_num at hx hy;
      linarith))

/-- `depthTwoPentagon` achieves `treatProb = 1 / 2`, proving that maximizers at `n = 5` exist
outside the closed half-plane cone (and hence outside the `GL₂(ℝ)`-orbit of `conjecturedList 5`). -/
theorem treatProb_depthTwoPentagon : depthTwoPentagon.treatProb = 1 / 2 := by
  classical
  apply le_antisymm (treatProb_five_le depthTwoPentagon)
  let _ : Fintype (StepList.CyclicOrdering 5) := Fintype.ofFinite _
  rw [depthTwoPentagon.treatProb_eq_cyclicOrdering_ratio]
  have hcard_all : Nat.card (StepList.CyclicOrdering 5) = 12 := by
    have h := StepList.card_cyclicOrdering (n := 5) (by omega)
    have hfac : Nat.factorial (5 - 1) = 24 := by decide
    omega
  let goodCosets : Finset (StepList.CyclicOrdering 5) :=
    Finset.univ.image fun a : Fin 6 => (QuotientGroup.mk (goodPermsFive a) :
      StepList.CyclicOrdering 5)
  have hgood_card : goodCosets.card = 6 := by
    rw [Finset.card_image_of_injective _ goodPermsFive_coset_inj, Finset.card_univ,
      Fintype.card_fin]
  have hsub : goodCosets ⊆ Finset.univ.filter depthTwoPentagon.IsSimpleCyclicOrdering := by
    intro q hq
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, depthTwoPentagon_good_simple a⟩
  have hcard_ge :
      6 ≤ Nat.card {q : StepList.CyclicOrdering 5 // depthTwoPentagon.IsSimpleCyclicOrdering q} :=
    by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact hgood_card ▸ Finset.card_le_card hsub
  have hge6 :
      (6 : ℝ) ≤
        (Nat.card {q : StepList.CyclicOrdering 5 // depthTwoPentagon.IsSimpleCyclicOrdering q} :
          ℝ) := by
    exact_mod_cast hcard_ge
  rw [hcard_all]
  push_cast
  linarith

/-! ### Confirmation for `n = 6` and reduction to `n ≥ 7` with Tukey depth `≥ 3` -/

private lemma exists_subset_pair_of_card_le_two {α : Type*} [DecidableEq α] {S : Finset α}
    (hne : S.Nonempty) (hcard : S.card ≤ 2) : ∃ a b : α, a ∈ S ∧ S ⊆ {a, b} := by
  obtain ⟨a, ha⟩ := hne
  have hrem : (S.erase a).card ≤ 1 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  rcases (S.erase a).eq_empty_or_nonempty with hemp | ⟨b, hb⟩
  · refine ⟨a, a, ha, fun j hj => ?_⟩
    by_cases hja : j = a
    · simp [hja]
    · exfalso
      have : j ∈ S.erase a := Finset.mem_erase.mpr ⟨hja, hj⟩
      rw [hemp] at this
      exact Finset.notMem_empty j this
  · have heq : S.erase a = {b} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hb, fun x hx => by
        by_contra hxb
        have h2 : 2 ≤ (S.erase a).card := by
          have hsub : ({b, x} : Finset α) ⊆ S.erase a :=
            Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hx⟩
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_pair (Ne.symm hxb)] at hle
        omega⟩
    refine ⟨a, b, ha, fun j hj => ?_⟩
    by_cases hja : j = a
    · simp [hja]
    · have : j ∈ S.erase a := Finset.mem_erase.mpr ⟨hja, hj⟩
      rw [heq, Finset.mem_singleton] at this
      simp [this]

/-- Every admissible `6`-step list has treat probability at most `2 / 5`. -/
theorem treatProb_six_le (s : StepList 6) : s.treatProb ≤ 2 / 5 := by
  by_cases hcol : ∀ i j : Fin 6, det2 (s.steps i) (s.steps j) = 0
  · rw [s.treatProb_eq_zero_of_collinear (by omega) hcol]
    norm_num
  · classical
    push Not at hcol
    obtain ⟨ia, ib, hab⟩ := hcol
    let ℓ : Plane →ₗ[ℝ] ℝ := det2Linear (s.steps 0)
    have hℓ_sum : ∑ j : Fin 6, ℓ (s.steps j) = 0 := by
      rw [← map_sum, s.sum_eq_zero, map_zero]
    have hℓ0 : ℓ (s.steps 0) = 0 := det2_self _
    have hne0 : ∃ k : Fin 6, ℓ (s.steps k) ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨ra, hra⟩ := exists_smul_of_det2_eq_zero (s.nonzero 0) (h ia)
      obtain ⟨rb, hrb⟩ := exists_smul_of_det2_eq_zero (s.nonzero 0) (h ib)
      apply hab
      rw [hra, hrb, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    let pos : Finset (Fin 6) := Finset.univ.filter fun j => 0 < ℓ (s.steps j)
    let neg : Finset (Fin 6) := Finset.univ.filter fun j => ℓ (s.steps j) < 0
    have hdisj : Disjoint pos neg := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
    have hsub : pos ∪ neg ⊆ Finset.univ.erase (0 : Fin 6) := by
      intro j hj
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ j⟩
      intro hj0
      subst hj0
      rcases Finset.mem_union.mp hj with hp | hn
      · linarith [(Finset.mem_filter.mp hp).2]
      · linarith [(Finset.mem_filter.mp hn).2]
    have hsum_card : pos.card + neg.card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hpos_ne : pos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle : ∀ j : Fin 6, ℓ (s.steps j) ≤ 0 := fun j =>
        not_lt.mp fun hlt => by
          have : j ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          rw [hemp] at this; exact Finset.notMem_empty j this
      obtain ⟨k, hk⟩ := hne0
      have hk_neg : ℓ (s.steps k) < 0 := lt_of_le_of_ne (hle k) hk
      have hneg_sum : 0 < ∑ j : Fin 6, -ℓ (s.steps j) :=
        Finset.sum_pos' (fun j _ => by linarith [hle j])
          ⟨k, Finset.mem_univ k, by linarith⟩
      rw [Finset.sum_neg_distrib] at hneg_sum
      linarith
    have hneg_ne : neg.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hge : ∀ j : Fin 6, 0 ≤ ℓ (s.steps j) := fun j =>
        not_lt.mp fun hlt => by
          have : j ∈ neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          rw [hemp] at this; exact Finset.notMem_empty j this
      obtain ⟨k, hk⟩ := hne0
      have hk_pos : 0 < ℓ (s.steps k) := lt_of_le_of_ne (hge k) hk.symm
      have hpos_sum : 0 < ∑ j : Fin 6, ℓ (s.steps j) :=
        Finset.sum_pos' (fun j _ => hge j) ⟨k, Finset.mem_univ k, hk_pos⟩
      linarith
    have hd2 : s.HasClosedDepthTwo := by
      by_cases hpc : pos.card ≤ 2
      · obtain ⟨a, b, ha, hsub_ab⟩ := exists_subset_pair_of_card_le_two hpos_ne hpc
        refine ⟨a, b, ℓ, (Finset.mem_filter.mp ha).2, fun j hja hjb => ?_⟩
        exact not_lt.mp fun hlt => by
          have hjmem := hsub_ab (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          simp [hja, hjb] at hjmem
      · have hnc : neg.card ≤ 2 := by omega
        obtain ⟨a, b, ha, hsub_ab⟩ := exists_subset_pair_of_card_le_two hneg_ne hnc
        refine ⟨a, b, -ℓ, ?_, fun j hja hjb => ?_⟩
        · simp only [LinearMap.neg_apply]; linarith [(Finset.mem_filter.mp ha).2]
        · simp only [LinearMap.neg_apply]
          have hge : 0 ≤ ℓ (s.steps j) := not_lt.mp fun hlt => by
            have hjmem := hsub_ab (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
            simp [hja, hjb] at hjmem
          linarith
    have hle := s.treatProb_le_of_closedDepthTwo (by omega) hd2
    norm_num at hle
    exact hle

/-- Confirmation of `MainConjecture` for `n = 6`: the maximum treat probability is `2 / 5`. -/
theorem maxTreatProb_six : maxTreatProb 6 = 2 / 5 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb (n := 6) (by omega)).1
    exact hs ▸ treatProb_six_le s
  · have h := two_div_sub_one_le_maxTreatProb (n := 6) (by omega)
    norm_num at h
    exact h

/-- Combining `maxTreatProb_three`, `maxTreatProb_four`, `maxTreatProb_five`, `maxTreatProb_six`,
and the Closed Tukey-Depth-2 Upper Bound (`StepList.treatProb_le_of_closedDepthTwo`),
`MainConjecture` reduces to step lists with `n ≥ 7` and Tukey depth `≥ 3`
(`¬ s.HasClosedDepthTwo`). -/
theorem mainConjecture_iff_ge_seven_and_not_hasClosedDepthTwo :
    MainConjecture ↔
      ∀ (n : ℕ), 7 ≤ n → ∀ (s : StepList n), ¬ s.HasClosedDepthTwo →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_not_hasClosedDepthTwo]
  constructor
  · intro h n hn s hns
    exact h n (by omega) s hns
  · intro h n hn s hns
    by_cases h7 : 7 ≤ n
    · exact h n h7 s hns
    · have hcase : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · norm_num; exact s.treatProb_le_one
      · norm_num; exact treatProb_four_le s
      · norm_num; exact treatProb_five_le s
      · norm_num; exact treatProb_six_le s

end Rwd
