/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HalfPlane

import Rwd.MainLie.Main

/-!
# Five-step configurations and a non-half-plane maximizer

We retain the alternating angular order classification, the pentagram and figure-eight
obstructions, and the explicit five-step depth-two maximizer. For its exact probability,
six simple unoriented cyclic classes give the lower bound; the general sharp theorem supplies
the upper bound.
-/

@[expose] public section

namespace Rwd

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
  have hup := mainConjecture_iff_forall_le.mp mainConjecture 5 (by omega) depthTwoPentagon
  norm_num at hup
  apply le_antisymm hup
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

end Rwd
