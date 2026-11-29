/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Symmetries

/-!
# The Main Conjecture and Baseline Lower Bound

This file formalizes Problem 2.7 (attainment of `maxTreatProb`), Conjecture 4.1 (`MainConjecture`),
Proposition 4.2 (`conjecturedList`, `isSimpleWalk_conjecturedList_iff`, `treatProb_conjecturedList`,
`two_div_sub_one_le_maxTreatProb`), and Remark 4.3 (`treatProb_linear_equiv_conjecturedList`).
-/

@[expose] public section

namespace Rwd

/-- Given distinct `i, j` and distinct `a, b` in `Fin n`, constructs a permutation sending
`i ↦ a` and `j ↦ b`. -/
def permSendingTwo {n : ℕ} {i j a b : Fin n} (_hij : i ≠ j) (_hab : a ≠ b) :
    Equiv.Perm (Fin n) :=
  Equiv.swap i a * Equiv.swap j (Equiv.swap i a b)

lemma permSendingTwo_apply_fst {n : ℕ} {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    permSendingTwo hij hab i = a := by
  have hne : Equiv.swap i a b ≠ i := fun h =>
    hab ((Equiv.swap_apply_eq_iff.mp h).trans (Equiv.swap_apply_left i a)).symm
  simp [permSendingTwo, Equiv.swap_apply_of_ne_of_ne hij hne.symm]

lemma permSendingTwo_apply_snd {n : ℕ} {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    permSendingTwo hij hab j = b := by
  simp [permSendingTwo]

private lemma conjecturedList_steps_decomp {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (if i.val = 0 then ((2 - (n : ℝ), 0) : Plane)
      else if i.val = 1 then (0, 2 - (n : ℝ))
      else (1, 1)) =
    (1, 1) + (if i = ⟨0, by omega⟩ then (1 - (n : ℝ), -1) else 0) +
      (if i = ⟨1, by omega⟩ then (-1, 1 - (n : ℝ)) else 0) := by
  by_cases h0 : i = ⟨0, by omega⟩
  · subst h0; simp only [Fin.mk.injEq, zero_ne_one, ↓reduceIte]; ext <;> simp; ring
  · by_cases h1 : i = ⟨1, by omega⟩
    · subst h1; simp only [one_ne_zero, Fin.mk.injEq, ↓reduceIte]; ext <;> simp; ring
    · have h0' : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      have h1' : i.val ≠ 1 := fun h => h1 (Fin.ext h)
      simp [h0, h1, h0', h1']

/-- The conjectured extremal admissible step list `s^(n)` of Conjecture 4.1:
`s_0 = (2 - n, 0)`, `s_1 = (0, 2 - n)`, and `s_i = (1, 1)` for `2 ≤ i < n`. -/
def conjecturedList (n : ℕ) (hn : 3 ≤ n) : StepList n where
  steps i :=
    if i.val = 0 then (2 - (n : ℝ), 0)
    else if i.val = 1 then (0, 2 - (n : ℝ))
    else (1, 1)
  nonzero i := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    split_ifs <;> intro h
    · have h1 := congrArg Prod.fst h; simp at h1; linarith
    · have h2 := congrArg Prod.snd h; simp at h2; linarith
    · norm_num [Prod.ext_iff] at h
  sum_eq_zero := by
    simp only [conjecturedList_steps_decomp hn, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ext <;> simp; ring

/-- Exact closed-form waypoint formula for `conjecturedList n hn` under any permutation `π`,
obtained by decomposing `s_i = (1, 1) + (1 - n, -1) δ_{i,0} + (-1, 1 - n) δ_{i,1}`. -/
private lemma conjecturedList_waypoint {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    {j : ℕ} (hj : j ≤ n) :
    (conjecturedList n hn).waypoint π j =
      ((j : ℝ), (j : ℝ)) +
        (if (π⁻¹ ⟨0, by omega⟩).val < j then (1 - (n : ℝ), -1) else 0) +
        (if (π⁻¹ ⟨1, by omega⟩).val < j then (-1, 1 - (n : ℝ)) else 0) := by
  let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < j
  have hFcard : F.card = j := by
    have eF : F ≃ Fin j :=
      { toFun := fun i => ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
        invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Nat.card_eq_finsetCard, Nat.card_congr eF, Nat.card_fin]
  have hdecomp : ∀ i : Fin n,
      (conjecturedList n hn).steps (π i) =
        (1, 1) + (if i = π⁻¹ ⟨0, by omega⟩ then (1 - (n : ℝ), -1) else 0) +
          (if i = π⁻¹ ⟨1, by omega⟩ then (-1, 1 - (n : ℝ)) else 0) := by
    intro i
    change (if (π i).val = 0 then ((2 - (n : ℝ), 0) : Plane)
      else if (π i).val = 1 then (0, 2 - (n : ℝ)) else (1, 1)) = _
    rw [conjecturedList_steps_decomp hn (π i)]
    simp only [Equiv.Perm.inv_def, Equiv.eq_symm_apply]
  unfold StepList.waypoint
  change ∑ i ∈ F, (conjecturedList n hn).steps (π i) = _
  simp only [hdecomp, Finset.sum_add_distrib, Finset.sum_const, hFcard, Finset.sum_ite_eq',
    F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hj_smul : j • ((1 : ℝ), (1 : ℝ)) = ((j : ℝ), (j : ℝ)) := by ext <;> simp
  rw [hj_smul]

private lemma conjecturedList_isSimple_case_k0 {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩) (hπ1 : π ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    (conjecturedList n hn).IsSimpleWalk π := by
  have hn0 : 0 < n := by omega
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv0 : (π⁻¹ ⟨0, by omega⟩).val = 0 :=
    congrArg Fin.val ((Equiv.symm_apply_eq π).mpr hπ0.symm)
  have hinv1 : (π⁻¹ ⟨1, by omega⟩).val = 1 :=
    congrArg Fin.val ((Equiv.symm_apply_eq π).mpr hπ1.symm)
  have hwp : ∀ {j : ℕ}, j ≤ n → (conjecturedList n hn).waypoint π j =
      ((j : ℝ), (j : ℝ)) + (if 0 < j then (1 - (n : ℝ), -1) else 0) +
        (if 1 < j then (-1, 1 - (n : ℝ)) else 0) := by
    intro j hj
    rw [conjecturedList_waypoint hn π hj, hinv0, hinv1]
  rw [(conjecturedList n hn).isSimpleWalk_iff_pairwise_disjoint_halfOpen hn0 π]
  have hseg0 : ∀ x ∈ (conjecturedList n hn).halfOpenStepSeg π ⟨0, hn0⟩,
      x.2 = 0 ∧ 2 - (n : ℝ) < x.1 ∧ x.1 ≤ 0 := by
    rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [hwp (by omega : 0 ≤ n), hwp (by omega : 1 ≤ n)]
    simp only [lt_self_iff_false, zero_lt_one, show ¬(1 < 0) by omega, ↓reduceIte, Nat.cast_zero,
      Nat.cast_one, add_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul, sub_zero]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  have hseg1 : ∀ x ∈ (conjecturedList n hn).halfOpenStepSeg π ⟨1, by omega⟩,
      x.1 = 2 - (n : ℝ) ∧ 2 - (n : ℝ) < x.2 ∧ x.2 ≤ 0 := by
    rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [hwp (by omega : 1 ≤ n), hwp (by omega : 2 ≤ n)]
    simp only [zero_lt_one, lt_self_iff_false, show 0 < 2 by omega, show 1 < 2 by omega, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat, add_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  have hsegj : ∀ (j : Fin n), 2 ≤ j.val →
      ∀ x ∈ (conjecturedList n hn).halfOpenStepSeg π j,
        x.1 = x.2 ∧ (j.val : ℝ) - (n : ℝ) ≤ x.1 ∧ x.1 < (j.val : ℝ) + 1 - (n : ℝ) ∧ x.1 < 0 := by
    rintro j hj x ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [hwp j.isLt.le, hwp j.isLt]
    have hjle : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    simp only [show 0 < j.val by omega, show 1 < j.val by omega, show 0 < j.val + 1 by omega,
      show 1 < j.val + 1 by omega, ↓reduceIte, Nat.cast_succ,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    exact ⟨by ring, by linarith, by linarith, by linarith⟩
  have hdisj_lt : ∀ j k : Fin n, j.val < k.val →
      Disjoint ((conjecturedList n hn).halfOpenStepSeg π j)
        ((conjecturedList n hn).halfOpenStepSeg π k) := by
    intro j k hlt
    rw [Set.disjoint_iff]
    rintro x ⟨hxj, hxk⟩
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · rw [show j = ⟨0, hn0⟩ from Fin.ext hj0] at hxj
      obtain ⟨hy0, hx1, hx2⟩ := hseg0 x hxj
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (show 0 < k.val by omega)) with hk1 | hk2
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1.symm] at hxk
        obtain ⟨hx1', _, _⟩ := hseg1 x hxk; linarith
      · obtain ⟨hxy, _, _, hxlt0⟩ := hsegj k hk2 x hxk; linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjpos) with hj1 | hj2
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1.symm] at hxj
        obtain ⟨hx1, hy1, _⟩ := hseg1 x hxj
        obtain ⟨hxy, _, _, _⟩ := hsegj k (by omega) x hxk; linarith
      · obtain ⟨_, _, hjhi, _⟩ := hsegj j hj2 x hxj
        obtain ⟨_, hklo, _, _⟩ := hsegj k (by omega) x hxk
        have : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
  intro j k hjk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · exact hdisj_lt j k hlt
  · exact (hdisj_lt k j hgt).symm

/-- Exact characterization of simple walks for `s^(n)`: `γ_{s^(n),π}` is simple if and only if
the positions `π⁻¹(0)` and `π⁻¹(1)` are cyclically adjacent modulo `n`. -/
theorem isSimpleWalk_conjecturedList_iff {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    (conjecturedList n hn).IsSimpleWalk π ↔
      π⁻¹ ⟨1, by omega⟩ = cyclicShift n (π⁻¹ ⟨0, by omega⟩) ∨
      π⁻¹ ⟨0, by omega⟩ = cyclicShift n (π⁻¹ ⟨1, by omega⟩) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn0 : 0 < m' + 1 := Nat.succ_pos m'
  let i0 : Fin (m' + 1) := ⟨0, hn0⟩
  let i1 : Fin (m' + 1) := ⟨1, by omega⟩
  let g : Equiv.Perm (Fin (m' + 1)) := dihedralHom m' (.r (π⁻¹ i0))
  have hg : g ∈ dihedralSubgroup (m' + 1) := by
    rw [← range_dihedralHom m']; exact ⟨.r (π⁻¹ i0), rfl⟩
  let π' : Equiv.Perm (Fin (m' + 1)) := π * g
  have hπ'0 : π' i0 = i0 := by
    change π (i0 + π⁻¹ i0) = i0
    rw [show i0 = 0 from rfl, zero_add]; simp [Equiv.Perm.inv_def]
  have hπ'1_inv : π'⁻¹ i1 = π⁻¹ i1 - π⁻¹ i0 := by
    apply g.injective
    have hg_inv : g (π'⁻¹ i1) = π⁻¹ i1 :=
      π.injective (by change π' (π'⁻¹ i1) = π (π⁻¹ i1); simp [Equiv.Perm.inv_def])
    rw [hg_inv]
    change π⁻¹ i1 = (π⁻¹ i1 - π⁻¹ i0) + π⁻¹ i0
    abel
  have hadj_iff :
      (π⁻¹ i1 = cyclicShift (m' + 1) (π⁻¹ i0) ∨ π⁻¹ i0 = cyclicShift (m' + 1) (π⁻¹ i1)) ↔
        π'⁻¹ i1 = i1 ∨ π'⁻¹ i1 = -i1 := by
    have hi1 : i1 = 1 := by ext; simp [i1, Nat.mod_eq_of_lt (by omega : 1 < m' + 1)]
    rw [cyclicShift_apply, cyclicShift_apply, hπ'1_inv, hi1]
    constructor <;> rintro (h | h)
    · left; rw [h]; abel
    · right; rw [h]; abel
    · left; exact eq_add_of_sub_eq' h
    · right
      calc
        π⁻¹ i0 = π⁻¹ 1 - (π⁻¹ 1 - π⁻¹ i0) := by abel
        _ = π⁻¹ 1 - (-1) := by rw [h]
        _ = π⁻¹ 1 + 1 := by abel
  rw [← (conjecturedList (m' + 1) hn).isSimpleWalk_comp_dihedral π hg, hadj_iff]
  change (conjecturedList (m' + 1) hn).IsSimpleWalk π' ↔ _
  constructor
  · intro hsimp
    by_contra hnot
    push Not at hnot
    obtain ⟨hne1, hne_neg1⟩ := hnot
    let im : Fin (m' + 1) := π'⁻¹ i1
    set m : ℕ := im.val
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hinv0 : π'⁻¹ i1 = i0 := Fin.ext hm0
      have : i1 = i0 := by rw [← hπ'0, ← hinv0]; simp [Equiv.Perm.inv_def]
      simp [i0, i1, Fin.ext_iff] at this
    have hm_ne1 : m ≠ 1 := fun h => hne1 (Fin.ext h)
    have hm_ne_last : m ≠ m' := fun h => hne_neg1 <| Fin.ext <| h.trans <| by
      rw [Fin.val_neg']; simp [i1, Nat.mod_eq_of_lt (by omega : m' < m' + 1)]
    have hm_lt : m < m' + 1 := im.isLt
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hm_le : (m : ℝ) ≤ (m' : ℝ) - 1 := by
      have : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast (show m + 1 ≤ m' by omega)
      linarith
    have hn2_pos : (0 : ℝ) < (m' : ℝ) - 1 := by linarith
    have hinv0 : (π'⁻¹ i0).val = 0 :=
      congrArg Fin.val ((Equiv.symm_apply_eq π').mpr hπ'0.symm)
    rw [(conjecturedList (m' + 1) hn).isSimpleWalk_iff_pairwise_disjoint_halfOpen hn0 π'] at hsimp
    let q : Plane := ((m : ℝ) - (m' : ℝ), 0)
    have hq0 : q ∈ (conjecturedList (m' + 1) hn).halfOpenStepSeg π' i0 := by
      refine ⟨((m' : ℝ) - (m : ℝ)) / ((m' : ℝ) - 1),
        ⟨div_nonneg (by linarith) hn2_pos.le, (div_lt_one hn2_pos).mpr (by linarith)⟩, ?_⟩
      rw [StepList.waypoint_succ_sub]
      have hstep0 : (conjecturedList (m' + 1) hn).steps (π' i0) = (1 - (m' : ℝ), 0) := by
        rw [hπ'0]; simp only [conjecturedList, i0, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ext <;> simp; ring
      rw [hstep0]
      ext <;> simp [q, i0]
      field_simp [hn2_pos.ne']; ring
    have hπ'm : π' im = i1 := by simp [im]
    have hqm : q ∈ (conjecturedList (m' + 1) hn).halfOpenStepSeg π' im := by
      refine ⟨((m : ℝ) - 1) / ((m' : ℝ) - 1),
        ⟨div_nonneg (by linarith) hn2_pos.le, (div_lt_one hn2_pos).mpr (by linarith)⟩, ?_⟩
      rw [StepList.waypoint_succ_sub, conjecturedList_waypoint hn π' hm_lt.le]
      have hstepm : (conjecturedList (m' + 1) hn).steps (π' im) = (0, 1 - (m' : ℝ)) := by
        rw [hπ'm]; simp only [conjecturedList, i1, one_ne_zero, ↓reduceIte, Nat.cast_add,
          Nat.cast_one]
        ext <;> simp; ring
      have hinv0' : (π'⁻¹ ⟨0, by omega⟩).val = 0 := hinv0
      have hinv1' : (π'⁻¹ ⟨1, by omega⟩).val = m := rfl
      rw [hstepm, hinv0', hinv1']
      simp only [hm_pos, lt_self_iff_false, ↓reduceIte]
      ext
      · simp [q]; ring
      · simp only [q, Prod.snd_add, Prod.smul_snd, add_zero, smul_eq_mul]
        field_simp [hn2_pos.ne']; ring
    have hne_0m : i0 ≠ im := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
    exact Set.disjoint_left.mp (hsimp hne_0m) hq0 hqm
  · rintro (h1 | hneg1)
    · exact conjecturedList_isSimple_case_k0 hn π' hπ'0 (((Equiv.symm_apply_eq π').mp h1).symm)
    · let h : Equiv.Perm (Fin (m' + 1)) := dihedralHom m' (.sr (Fin.rev 0))
      have hh : h ∈ dihedralSubgroup (m' + 1) := by
        rw [← range_dihedralHom m']; exact ⟨.sr (Fin.rev 0), rfl⟩
      rw [← (conjecturedList (m' + 1) hn).isSimpleWalk_comp_dihedral π' hh]
      have h_apply : ∀ x : Fin (m' + 1), h x = -x := fun x => by
        change Fin.rev x - Fin.rev 0 = -x
        have := Fin.rev_add (0 : Fin (m' + 1)) x
        rw [zero_add] at this
        rw [this]; abel
      have hπ''0 : (π' * h) i0 = i0 := by
        change π' (h i0) = i0
        rw [h_apply, show (-i0 : Fin (m' + 1)) = i0 from neg_zero]
        exact hπ'0
      have hπ''1 : (π' * h) i1 = i1 := by
        change π' (h i1) = i1
        rw [h_apply, ← hneg1]; simp [Equiv.Perm.inv_def]
      exact conjecturedList_isSimple_case_k0 hn (π' * h) hπ''0 hπ''1

/-- For any `n ≥ 3` and distinct `a, b : Fin n`, the fraction of permutations `π ∈ S_n` placing
`a` and `b` at cyclically adjacent positions is `2 / (n - 1)`. -/
theorem card_perm_cycAdj {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    (Nat.card {π : Equiv.Perm (Fin n) //
      π⁻¹ b = cyclicShift n (π⁻¹ a) ∨ π⁻¹ a = cyclicShift n (π⁻¹ b)} : ℝ) /
      (Nat.factorial n : ℝ) = 2 / ((n : ℝ) - 1) := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  let P := {p : Fin n × Fin n // p.1 ≠ p.2}
  let p0 : P := ⟨(a, b), hab⟩
  let f : Equiv.Perm (Fin n) → P := fun π => ⟨(π⁻¹ a, π⁻¹ b), π⁻¹.injective.ne hab⟩
  let F0 := {π : Equiv.Perm (Fin n) // f π = p0}
  have hfib : ∀ p : P, {π : Equiv.Perm (Fin n) // f π = p} ≃ F0 := fun p =>
    let τ := permSendingTwo hab p.property
    { toFun := fun ⟨π, hπ⟩ => ⟨π * τ, Subtype.ext (Prod.ext
        (by
          have h : π⁻¹ a = p.val.1 := congrArg (fun q : P => q.val.1) hπ
          change τ⁻¹ (π⁻¹ a) = a
          rw [h, ← permSendingTwo_apply_fst hab p.property]; simp [τ, Equiv.Perm.inv_def])
        (by
          have h : π⁻¹ b = p.val.2 := congrArg (fun q : P => q.val.2) hπ
          change τ⁻¹ (π⁻¹ b) = b
          rw [h, ← permSendingTwo_apply_snd hab p.property]; simp [τ, Equiv.Perm.inv_def]))⟩
      invFun := fun ⟨π, hπ⟩ => ⟨π * τ⁻¹, Subtype.ext (Prod.ext
        (by
          have h : π⁻¹ a = a := congrArg (fun q : P => q.val.1) hπ
          change τ (π⁻¹ a) = p.val.1
          rw [h]; exact permSendingTwo_apply_fst hab p.property)
        (by
          have h : π⁻¹ b = b := congrArg (fun q : P => q.val.2) hπ
          change τ (π⁻¹ b) = p.val.2
          rw [h]; exact permSendingTwo_apply_snd hab p.property))⟩
      left_inv := fun ⟨π, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨π, _⟩ => Subtype.ext (by simp) }
  let Adj : P → Prop := fun p =>
    p.val.2 = cyclicShift n p.val.1 ∨ p.val.1 = cyclicShift n p.val.2
  have hden : Nat.factorial n = Nat.card P * Nat.card F0 := by
    have eAll : Equiv.Perm (Fin n) ≃ P × F0 :=
      (Equiv.sigmaFiberEquiv f).symm.trans
        ((Equiv.sigmaCongrRight hfib).trans (Equiv.sigmaEquivProd P F0))
    rw [← Fintype.card_fin n, ← Fintype.card_perm,
      ← Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Nat.card_congr eAll, Nat.card_prod]
  have hnum : Nat.card {π : Equiv.Perm (Fin n) // Adj (f π)} =
      Nat.card {p : P // Adj p} * Nat.card F0 := by
    have e2 : {π : Equiv.Perm (Fin n) // Adj (f π)} ≃
        Σ p : {p : P // Adj p}, {π : Equiv.Perm (Fin n) // f π = p.val} :=
      { toFun := fun ⟨π, hπ⟩ => ⟨⟨f π, hπ⟩, ⟨π, rfl⟩⟩
        invFun := fun ⟨⟨_, hp⟩, ⟨π, hπ⟩⟩ => ⟨π, hπ ▸ hp⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨p, hp⟩, ⟨π, hπ⟩⟩ => by dsimp only; cases hπ; rfl }
    have e3 : {π : Equiv.Perm (Fin n) // Adj (f π)} ≃ {p : P // Adj p} × F0 :=
      e2.trans ((Equiv.sigmaCongrRight fun p : {p : P // Adj p} => hfib p.val).trans
        (Equiv.sigmaEquivProd _ _))
    rw [Nat.card_congr e3, Nat.card_prod]
  have hcardP : Nat.card P = n * (n - 1) := by
    have eP : P ≃ (Finset.univ : Finset (Fin n)).offDiag :=
      Equiv.subtypeEquivRight fun p => by simp [Finset.mem_offDiag]
    rw [Nat.card_congr eP, Nat.card_eq_finsetCard, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, Nat.mul_sub_one]
  have h1ne0 : (1 : Fin n) ≠ 0 := fun h => by
    have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at this
  have hne_pm : ∀ x : Fin n, x - 1 ≠ x + 1 := by
    intro x h
    have h2 : (1 : Fin n) + 1 = 0 := by
      have hsub : (x + 1) - (x - 1) = 0 := sub_eq_zero.mpr h.symm
      rwa [show (x + 1) - (x - 1) = (1 : Fin n) + 1 by abel] at hsub
    have hval := congrArg Fin.val h2
    simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hval
    omega
  have hcardAdj : Nat.card {p : P // Adj p} = 2 * n := by
    let eAdj : Bool × Fin n ≃ {p : P // Adj p} :=
      { toFun := fun ⟨c, x⟩ => if c then
          ⟨⟨(x, x - 1), fun h => h1ne0 (by
            have : (x : Fin n) - (x - 1) = 0 := sub_eq_zero.mpr h
            simpa [sub_sub_cancel] using this)⟩, Or.inr (by simp)⟩
        else
          ⟨⟨(x, x + 1), fun h => h1ne0 (by
            have : (x + 1 : Fin n) - x = 0 := sub_eq_zero.mpr h.symm
            simpa [add_sub_cancel_left] using this)⟩, Or.inl (by simp)⟩
        invFun := fun ⟨⟨⟨x, y⟩, _⟩, _⟩ => (decide (y ≠ x + 1), x)
        left_inv := fun ⟨c, x⟩ => by cases c <;> simp [hne_pm x]
        right_inv := fun ⟨⟨⟨x, y⟩, hxy⟩, hadj⟩ => by
          have hadj' : y = x + 1 ∨ x = y + 1 := by
            simpa [Adj, cyclicShift_apply] using hadj
          rcases hadj' with h | h
          · subst h; simp
          · have hy : y = x - 1 := by rw [h]; abel
            subst hy; simp [hne_pm x] }
    rw [← Nat.card_congr eAdj, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool,
      Nat.card_fin]
  have hF0_ne : (Nat.card F0 : ℝ) ≠ 0 := by
    have : Nonempty F0 := ⟨⟨1, rfl⟩⟩
    exact_mod_cast (Nat.card_pos (α := F0)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  change (Nat.card {π : Equiv.Perm (Fin n) // Adj (f π)} : ℝ) / (Nat.factorial n : ℝ) = _
  rw [hnum, hden, hcardP, hcardAdj]
  push_cast
  rw [hcast]
  field_simp [hF0_ne, hn_ne, hn1_ne]

/-- Proposition 4.2: the conjectured list `s^(n)` achieves treat probability `2 / (n - 1)` for all
`n ≥ 3`. -/
theorem treatProb_conjecturedList {n : ℕ} (hn : 3 ≤ n) :
    (conjecturedList n hn).treatProb = 2 / ((n : ℝ) - 1) := by
  unfold StepList.treatProb
  have hcard : Nat.card {π : Equiv.Perm (Fin n) // (conjecturedList n hn).IsSimpleWalk π} =
      Nat.card {π : Equiv.Perm (Fin n) //
        π⁻¹ ⟨1, by omega⟩ = cyclicShift n (π⁻¹ ⟨0, by omega⟩) ∨
        π⁻¹ ⟨0, by omega⟩ = cyclicShift n (π⁻¹ ⟨1, by omega⟩)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun π => isSimpleWalk_conjecturedList_iff hn π)
  rw [hcard]
  exact card_perm_cycAdj hn (by simp [Fin.ext_iff])

/-- The set of achievable treat probabilities for fixed `n` is finite. -/
theorem range_treatProb_finite (n : ℕ) :
    (Set.range (StepList.treatProb (n := n))).Finite := by
  refine (Set.finite_range fun k : Fin (Nat.factorial n + 1) =>
    (k.val : ℝ) / (Nat.factorial n : ℝ)).subset ?_
  rintro _ ⟨s, rfl⟩
  have hle : Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} ≤ Nat.factorial n := by
    have h1 := Nat.card_le_card_of_injective
      (f := (Subtype.val : {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} → Equiv.Perm (Fin n)))
      Subtype.val_injective
    rwa [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
      Fintype.card_perm, Fintype.card_fin] at h1
  exact ⟨⟨Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π}, Nat.lt_succ_of_le hle⟩, rfl⟩

lemma treatProb_le_maxTreatProb {n : ℕ} (s : StepList n) :
    s.treatProb ≤ maxTreatProb n :=
  le_csSup (range_treatProb_finite n).bddAbove ⟨s, rfl⟩

/-- Problem 2.7 (attainment of the maximum): for every `n ≥ 3`, `maxTreatProb n` is attained by
some admissible step list `s ∈ 𝒜_n`. -/
theorem isGreatest_maxTreatProb {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest (Set.range (StepList.treatProb (n := n))) (maxTreatProb n) := by
  have hfin := range_treatProb_finite n
  have hFne : hfin.toFinset.Nonempty :=
    ⟨(conjecturedList n hn).treatProb, hfin.mem_toFinset.mpr ⟨conjecturedList n hn, rfl⟩⟩
  have hmax : IsGreatest (Set.range (StepList.treatProb (n := n))) (hfin.toFinset.max' hFne) :=
    ⟨hfin.mem_toFinset.mp (Finset.max'_mem _ hFne),
      fun x hx => Finset.le_max' _ x (hfin.mem_toFinset.mpr hx)⟩
  unfold maxTreatProb
  rwa [hmax.csSup_eq]

/-- Every `n ≥ 3` satisfies the lower bound `2 / (n - 1) ≤ p*(n)` (Proposition 4.2). -/
theorem two_div_sub_one_le_maxTreatProb {n : ℕ} (hn : 3 ≤ n) :
    2 / ((n : ℝ) - 1) ≤ maxTreatProb n := by
  rw [← treatProb_conjecturedList hn]
  exact treatProb_le_maxTreatProb (conjecturedList n hn)

/-- Conjecture 4.1 (the main open conjecture): for every integer `n ≥ 3`, the maximum treat
probability is `p*(n) = 2 / (n - 1)`. -/
def MainConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → maxTreatProb n = 2 / ((n : ℝ) - 1)

/-- `MainConjecture` is equivalent to the upper bound `p(s) ≤ 2 / (n - 1)` for all `s ∈ 𝒜_n`. -/
lemma mainConjecture_iff_forall_le :
    MainConjecture ↔ ∀ (n : ℕ), 3 ≤ n → ∀ s : StepList n, s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  constructor
  · intro h n hn s
    rw [← h n hn]
    exact treatProb_le_maxTreatProb s
  · intro h n hn
    apply le_antisymm
    · obtain ⟨s, hs⟩ := (isGreatest_maxTreatProb hn).1
      exact hs ▸ h n hn s
    · exact two_div_sub_one_le_maxTreatProb hn

/-- `MainConjecture` is equivalent to `conjecturedList n hn` attaining `maxTreatProb n`. -/
lemma mainConjecture_iff_conjecturedList :
    MainConjecture ↔ ∀ (n : ℕ) (hn : 3 ≤ n), (conjecturedList n hn).treatProb = maxTreatProb n := by
  constructor
  · intro h n hn
    rw [treatProb_conjecturedList hn, h n hn]
  · intro h n hn
    rw [← h n hn, treatProb_conjecturedList hn]

/-- Remark 4.3: for any two linearly independent vectors `w₁, w₂ ∈ ℝ²`, the step list
`(w₁, w₂, u, …, u)` with `u = -(1 / (n - 2)) • (w₁ + w₂)` is a `GL₂(ℝ)`-image of `s^(n)`
and therefore also achieves treat probability `2 / (n - 1)`. -/
theorem treatProb_linear_equiv_conjecturedList {n : ℕ} (hn : 3 ≤ n)
    (w₁ w₂ : Plane) (hlin : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ (A : Plane ≃ₗ[ℝ] Plane),
      ((conjecturedList n hn).mapLinear A).steps ⟨0, by omega⟩ = w₁ ∧
      ((conjecturedList n hn).mapLinear A).steps ⟨1, by omega⟩ = w₂ ∧
      (∀ i : Fin n, 2 ≤ i.val →
        ((conjecturedList n hn).mapLinear A).steps i =
          (-((1 : ℝ) / ((n : ℝ) - 2))) • (w₁ + w₂)) ∧
      ((conjecturedList n hn).mapLinear A).treatProb = 2 / ((n : ℝ) - 1) := by
  have h2n : 2 - (n : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdet : det2 ((2 - (n : ℝ))⁻¹ • w₁) ((2 - (n : ℝ))⁻¹ • w₂) ≠ 0 := by
    rw [det2_smul_left, det2_smul_right]
    exact mul_ne_zero (inv_ne_zero h2n)
      (mul_ne_zero (inv_ne_zero h2n) ((det2_ne_zero_iff_linearIndependent w₁ w₂).mpr hlin))
  let A : Plane ≃ₗ[ℝ] Plane := linearEquivOfDet2 ((2 - (n : ℝ))⁻¹ • w₁) ((2 - (n : ℝ))⁻¹ • w₂) hdet
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · change A (2 - (n : ℝ), 0) = w₁
    simp [A, smul_smul, mul_inv_cancel₀ h2n]
  · change A (0, 2 - (n : ℝ)) = w₂
    simp [A, smul_smul, mul_inv_cancel₀ h2n]
  · intro i hi
    have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    change A ((conjecturedList n hn).steps i) = _
    simp only [conjecturedList, hi0, hi1, ↓reduceIte, A, linearEquivOfDet2_apply, one_smul,
      ← smul_add]
    congr 1
    rw [one_div, ← inv_neg, neg_sub]
  · rw [(conjecturedList n hn).treatProb_mapLinear A, treatProb_conjecturedList hn]

end Rwd
