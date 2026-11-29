/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Conjecture

/-!
# Verification of the Conjecture for Small Values (`n = 3` and `n = 4`)

This file formalizes Proposition 4.4, confirming `MainConjecture` for `n = 3` (`maxTreatProb 3 = 1`)
and `n = 4` (`maxTreatProb 4 = 2 / 3`).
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

end Rwd
