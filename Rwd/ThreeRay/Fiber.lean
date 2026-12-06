/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.TheoremA
public import Rwd.ThreeRay.TwoRun
public import Rwd.ThreeRay.ThreeRunExclusion
public import Rwd.ThreeRay.Unimodal
public import Rwd.ThreeRay.Combinatorics

/-!
# Three-Ray Fiber Decomposition and Fiberwise Bounds

For a normalized three-ray step list `s = threeRayStepList a b c` with `3` steps on ray
`A = (-2, 0)`, `nB` steps on ray `B = (1, 1)`, and `nC` steps on ray `C = (1, -1)`
(`∑ a = ∑ b = ∑ c = 1`, `m = nB + nC`), this file decomposes all simple permutations of
`Fin (m + 3)` into rooted permutations `(π 0).val < m` grouped by their residual `B, C`
permutation `σ : Equiv.Perm (Fin m)` and number of `A`-runs (`1`, `2`, or `3`), applies
Theorem A (`threeRay_theoremA`) to deduce the extremum dichotomy and turning-number parity
for generic weights, and proves the fiberwise bounds for `1`-run, `2`-run (Theorem B),
`3`-run (Theorem C), and unimodal `3`-run (Theorem D) fibers.
-/

@[expose] public section

namespace Rwd

open Finset

/-! ### Section 1: Normalized Three-Ray Step List and Residual Chain -/

/-- The `m = nB + nC` residual `B, C` step vectors in `(u, v)` coordinates:
indices `< nB` are `B`-steps `(b j, b j)` and indices `≥ nB` are `C`-steps `(c k, -c k)`. -/
def bcSteps {nB nC : ℕ} (b : Fin nB → ℝ) (c : Fin nC → ℝ) : Fin (nB + nC) → Plane :=
  fun x ↦
    if h : x.val < nB then (b ⟨x.val, h⟩, b ⟨x.val, h⟩)
    else (c ⟨x.val - nB, by omega⟩, -c ⟨x.val - nB, by omega⟩)

/-- The residual chain obtained by permuting `bcSteps b c` by `σ : Equiv.Perm (Fin (nB + nC))`. -/
def residualSteps {nB nC : ℕ} (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (σ : Equiv.Perm (Fin (nB + nC))) : Fin (nB + nC) → Plane :=
  fun i ↦ bcSteps b c (σ i)

lemma bcSteps_u_pos {nB nC : ℕ} {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (x : Fin (nB + nC)) :
    0 < (bcSteps b c x).1 := by
  unfold bcSteps
  split_ifs with h
  · exact hb ⟨x.val, h⟩
  · exact hc ⟨x.val - nB, by omega⟩

lemma residualSteps_u_pos {nB nC : ℕ} {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (σ : Equiv.Perm (Fin (nB + nC)))
    (i : Fin (nB + nC)) : 0 < (residualSteps b c σ i).1 :=
  bcSteps_u_pos hb hc (σ i)

lemma sum_bcSteps_split {nB nC : ℕ} (f : Plane → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ) :
    ∑ x : Fin (nB + nC), f (bcSteps b c x) =
      (∑ j : Fin nB, f (b j, b j)) + ∑ k : Fin nC, f (c k, -c k) := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [bcSteps, j.isLt]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnot : ¬ (nB + k.val < nB) := by omega
    simp only [bcSteps, Fin.val_natAdd, dite_eq_right hnot]
    have hsub : nB + k.val - nB = k.val := by omega
    simp [hsub]

lemma bcSteps_sum_u {nB nC : ℕ} {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) :
    ∑ x : Fin (nB + nC), (bcSteps b c x).1 = 2 := by
  rw [sum_bcSteps_split (fun p ↦ p.1)]
  simp only [hb_sum, hc_sum]
  norm_num

lemma bcSteps_sum_v {nB nC : ℕ} {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) :
    ∑ x : Fin (nB + nC), (bcSteps b c x).2 = 0 := by
  rw [sum_bcSteps_split (fun p ↦ p.2)]
  simp only [Finset.sum_neg_distrib, hb_sum, hc_sum]
  ring

lemma residualSteps_sum_u {nB nC : ℕ} {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) (σ : Equiv.Perm (Fin (nB + nC))) :
    ∑ i : Fin (nB + nC), (residualSteps b c σ i).1 = 2 := by
  unfold residualSteps
  rw [Equiv.sum_comp σ (fun x ↦ (bcSteps b c x).1)]
  exact bcSteps_sum_u hb_sum hc_sum

lemma residualSteps_sum_v {nB nC : ℕ} {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) (σ : Equiv.Perm (Fin (nB + nC))) :
    ∑ i : Fin (nB + nC), (residualSteps b c σ i).2 = 0 := by
  unfold residualSteps
  rw [Equiv.sum_comp σ (fun x ↦ (bcSteps b c x).2)]
  exact bcSteps_sum_v hb_sum hc_sum

/-- Normalized three-ray `StepList` in `(u, v)` coordinates:
indices `0 .. nB + nC - 1` are `bcSteps b c`, and indices `nB + nC .. nB + nC + 2`
are the three `A`-steps `(-2 * a i, 0)`. -/
def threeRayStepList {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) :
    StepList (nB + nC + 3) where
  steps := fun x ↦
    if h : x.val < nB + nC then bcSteps b c ⟨x.val, h⟩
    else (-2 * a ⟨x.val - (nB + nC), by omega⟩, 0)
  nonzero := fun x h0 ↦ by
    split_ifs at h0 with h
    · have hu := bcSteps_u_pos hb hc ⟨x.val, h⟩
      have h1 : (bcSteps b c ⟨x.val, h⟩).1 = 0 := congrArg Prod.fst h0
      linarith
    · have ha' := ha ⟨x.val - (nB + nC), by omega⟩
      have h1 : -2 * a ⟨x.val - (nB + nC), by omega⟩ = 0 := congrArg Prod.fst h0
      linarith
  sum_eq_zero := by
    rw [Fin.sum_univ_add]
    have h1 : ∑ x : Fin (nB + nC),
        (if h : (Fin.castAdd 3 x).val < nB + nC then bcSteps b c ⟨(Fin.castAdd 3 x).val, h⟩
         else (-2 * a ⟨(Fin.castAdd 3 x).val - (nB + nC), by omega⟩, 0)) =
        ∑ x : Fin (nB + nC), bcSteps b c x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [x.isLt]
    have h2 : ∑ i : Fin 3,
        (if h : (Fin.natAdd (nB + nC) i).val < nB + nC then
          bcSteps b c ⟨(Fin.natAdd (nB + nC) i).val, h⟩
         else (-2 * a ⟨(Fin.natAdd (nB + nC) i).val - (nB + nC), by omega⟩, 0)) =
        ∑ i : Fin 3, ((-2 * a i : ℝ), (0 : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnot : ¬ (nB + nC + i.val < nB + nC) := by omega
      simp only [Fin.val_natAdd, dite_eq_right hnot]
      have hsub : nB + nC + i.val - (nB + nC) = i.val := by omega
      simp [hsub]
    rw [h1, h2]
    ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero]
      rw [bcSteps_sum_u hb_sum hc_sum, ← Finset.mul_sum, ha_sum]
      ring
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_zero]
      rw [bcSteps_sum_v hb_sum hc_sum]
      simp

/-- Ray type of step index `x : Fin (nB + nC + 3)` in `threeRayStepList`. -/
def threeRayTypeOf {nB nC : ℕ} (x : Fin (nB + nC + 3)) : ThreeRayType :=
  if x.val < nB then .B else if x.val < nB + nC then .C else .A

lemma onThreeRay_threeRayStepList {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (x : Fin (nB + nC + 3)) :
    OnThreeRay (threeRayTypeOf x)
      ((threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).steps x) := by
  unfold threeRayTypeOf threeRayStepList bcSteps OnThreeRay
  by_cases hB : x.val < nB
  · have hm : x.val < nB + nC := by omega
    simp [hB, hm, hb ⟨x.val, hB⟩]
  · by_cases hm : x.val < nB + nC
    · simp [hB, hm, hc ⟨x.val - nB, by omega⟩]
    · simp [hB, hm, ha ⟨x.val - (nB + nC), by omega⟩]

/-- Helper: for generic weights, `g₁ < g₂` implies `gapHeight r g₁ ≠ gapHeight r g₂`. -/
private lemma gapHeight_residualSteps_ne_of_lt {nB nC : ℕ}
    {a : Fin 3 → ℝ} {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hgen : IsGenericThreeRay a b c) (σ : Equiv.Perm (Fin (nB + nC)))
    {g₁ g₂ : Fin (nB + nC)} (hlt : g₁.val < g₂.val) :
    gapHeight (residualSteps b c σ) g₁ ≠ gapHeight (residualSteps b c σ) g₂ := by
  intro hEq
  let I : Finset (Fin (nB + nC)) :=
    Finset.univ.filter fun i : Fin (nB + nC) ↦ g₁.val ≤ i.val ∧ i.val < g₂.val
  have hdiff : ∑ i ∈ I, (residualSteps b c σ i).2 = 0 := by
    have hsub := sub_eq_zero.mpr hEq.symm
    have hgh : ∀ g : Fin (nB + nC), gapHeight (residualSteps b c σ) g =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) ↦ i.val < g.val),
          (residualSteps b c σ i).2 := fun g ↦ by
      simp [gapHeight]
    rw [hgh g₂, hgh g₁] at hsub
    have hsplit :
        (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g₂.val) =
        (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g₁.val) ∪ I := by
      ext i; simp only [I, mem_filter, mem_univ, true_and, mem_union]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g₁.val) I := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [I, mem_filter, mem_univ, true_and] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left] at hsub
    exact hsub
  let S : Finset (Fin nB) :=
    Finset.univ.filter fun j : Fin nB ↦
      σ.symm ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ ∈ I
  let T : Finset (Fin nC) :=
    Finset.univ.filter fun k : Fin nC ↦
      σ.symm ⟨nB + k.val, Nat.add_lt_add_left k.isLt nB⟩ ∈ I
  have hST : ∑ j ∈ S, b j - ∑ k ∈ T, c k = 0 := by
    rw [← hdiff]
    let IB := I.filter fun i ↦ (σ i).val < nB
    let IC := I.filter fun i ↦ nB ≤ (σ i).val
    have hI_split : I = IB ∪ IC := by
      ext i; simp only [IB, IC, mem_union, mem_filter]; by_cases h : (σ i).val < nB
      · simp [h]
      · have h' : nB ≤ (σ i).val := Nat.le_of_not_lt h; simp [h, h']
    have hI_disj : Disjoint IB IC := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [IB, IC, mem_filter] at h1 h2; omega
    have hsumB : ∑ i ∈ IB, (residualSteps b c σ i).2 = ∑ j ∈ S, b j := by
      refine Finset.sum_bij (fun i hi ↦ ⟨(σ i).val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have ⟨hiI, _⟩ := Finset.mem_filter.mp hi
        simp only [S, mem_filter, mem_univ, true_and]
        have hval : (⟨(σ i).val, (σ i).isLt⟩ : Fin (nB + nC)) = σ i := Fin.ext rfl
        rw [hval, σ.symm_apply_apply]
        exact hiI
      · intro i₁ _ i₂ _ h
        apply σ.injective
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        have hjI : σ.symm ⟨j.val, by omega⟩ ∈ I := (Finset.mem_filter.mp hj).2
        refine ⟨σ.symm ⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨hjI, by simp [j.isLt]⟩, ?_⟩
        exact Fin.ext (by simp)
      · intro i hi
        have hiB := (Finset.mem_filter.mp hi).2
        simp [residualSteps, bcSteps, dite_eq_left hiB]
    have hsumC : ∑ i ∈ IC, (residualSteps b c σ i).2 = -(∑ k ∈ T, c k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun i hi ↦ ⟨(σ i).val - nB, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have ⟨hiI, hiC⟩ := Finset.mem_filter.mp hi
        simp only [T, mem_filter, mem_univ, true_and]
        have hval : (⟨nB + ((σ i).val - nB), by omega⟩ : Fin (nB + nC)) = σ i :=
          Fin.ext (by dsimp; omega)
        rw [hval, σ.symm_apply_apply]
        exact hiI
      · intro i₁ h1 i₂ h2 h
        have hC1 := (Finset.mem_filter.mp h1).2
        have hC2 := (Finset.mem_filter.mp h2).2
        have hv : (σ i₁).val - nB = (σ i₂).val - nB := congrArg Fin.val h
        apply σ.injective
        exact Fin.ext (by omega)
      · intro k hk
        have hkI : σ.symm ⟨nB + k.val, by omega⟩ ∈ I := (Finset.mem_filter.mp hk).2
        refine ⟨σ.symm ⟨nB + k.val, by omega⟩, Finset.mem_filter.mpr ⟨hkI, by simp⟩, ?_⟩
        exact Fin.ext (by simp)
      · intro i hi
        have hiC := (Finset.mem_filter.mp hi).2
        have hnot : ¬ (σ i).val < nB := by omega
        simp [residualSteps, bcSteps, dite_eq_right hnot]
    rw [hI_split, Finset.sum_union hI_disj, hsumB, hsumC]
    ring
  have hnonempty : S ≠ ∅ ∨ T ≠ ∅ := by
    have hg1 : g₁ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, hlt⟩
    by_cases hB : (σ g₁).val < nB
    · left; intro hS
      have hmem : (⟨(σ g₁).val, hB⟩ : Fin nB) ∈ S := by
        simp only [S, mem_filter, mem_univ, true_and]
        have hval : (⟨(σ g₁).val, by omega⟩ : Fin (nB + nC)) = σ g₁ := Fin.ext rfl
        rw [hval, σ.symm_apply_apply]; exact hg1
      rw [hS] at hmem; exact Finset.notMem_empty _ hmem
    · right; intro hT
      have hmem : (⟨(σ g₁).val - nB, by omega⟩ : Fin nC) ∈ T := by
        simp only [T, mem_filter, mem_univ, true_and]
        have hval : (⟨nB + ((σ g₁).val - nB), by omega⟩ : Fin (nB + nC)) = σ g₁ :=
          Fin.ext (by dsimp; omega)
        rw [hval, σ.symm_apply_apply]; exact hg1
      rw [hT] at hmem; exact Finset.notMem_empty _ hmem
  have hproper : S ≠ Finset.univ ∨ T ≠ Finset.univ := by
    have hg2 : g₂ ∉ I := by
      simp only [I, mem_filter, mem_univ, true_and, not_and, not_lt]
      intro _; exact le_refl _
    by_cases hB : (σ g₂).val < nB
    · left; intro hS
      have hmem : (⟨(σ g₂).val, hB⟩ : Fin nB) ∈ S := by rw [hS]; exact Finset.mem_univ _
      simp only [S, mem_filter, mem_univ, true_and] at hmem
      have hval : (⟨(σ g₂).val, by omega⟩ : Fin (nB + nC)) = σ g₂ := Fin.ext rfl
      rw [hval, σ.symm_apply_apply] at hmem
      exact hg2 hmem
    · right; intro hT
      have hmem : (⟨(σ g₂).val - nB, by omega⟩ : Fin nC) ∈ T := by rw [hT]; exact Finset.mem_univ _
      simp only [T, mem_filter, mem_univ, true_and] at hmem
      have hval : (⟨nB + ((σ g₂).val - nB), by omega⟩ : Fin (nB + nC)) = σ g₂ :=
        Fin.ext (by dsimp; omega)
      rw [hval, σ.symm_apply_apply] at hmem
      exact hg2 hmem
  exact hgen.bc_ne S T hnonempty hproper (sub_eq_zero.mp hST)

/-- For generic weights, `gapHeight (residualSteps b c σ)` is injective for every `σ`. -/
lemma gapHeight_residualSteps_inj {nB nC : ℕ}
    {a : Fin 3 → ℝ} {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hgen : IsGenericThreeRay a b c) (σ : Equiv.Perm (Fin (nB + nC))) :
    Function.Injective (gapHeight (residualSteps b c σ)) := by
  intro g₁ g₂ hEq
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact gapHeight_residualSteps_ne_of_lt hgen σ hlt hEq
  · exact gapHeight_residualSteps_ne_of_lt hgen σ hgt hEq.symm

/-! ### Section 2: Cyclic-Shift Rooting Identity -/

/-- Cyclic shift by `k` steps on `Fin n` (as an additive equivalence `i ↦ i + k`). -/
def addShiftPerm {n : ℕ} [NeZero n] (k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.addRight k

lemma isSimpleWalk_comp_addShift {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) (k : Fin n) :
    s.IsSimpleWalk (π * addShiftPerm k) ↔ s.IsSimpleWalk π := by
  have hpow : ∀ r : ℕ, s.IsSimpleWalk (π * (cyclicShift n) ^ r) ↔ s.IsSimpleWalk π := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ← mul_assoc, s.isSimpleWalk_comp_cyclicShift, ih]
  have heq : addShiftPerm k = (cyclicShift n) ^ k.val := by
    ext i
    simp only [addShiftPerm, Equiv.coe_addRight, cyclicShift]
    have hrot : ∀ r : ℕ, ((finRotate n) ^ r) i = i + Fin.ofNat n r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]
        rw [add_assoc]
        congr 1
        apply Fin.ext
        have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        simp [Fin.val_add, Nat.add_mod]
    rw [hrot k.val]; congr 1; apply Fin.ext; simp
  rw [heq]
  exact hpow k.val

open Classical in
/-- Out of all `m + 3` cyclic shifts of any permutation `π : Equiv.Perm (Fin (m + 3))`,
exactly `m` have `(π' 0).val < m`. Hence `m` times the total simple-walk count equals `m + 3`
times the rooted simple-walk count. -/
theorem card_simple_mul_eq_rooted {m : ℕ} (s : StepList (m + 3)) :
    m * (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 3)) ↦ s.IsSimpleWalk π).card =
      (m + 3) * (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 3)) ↦
        (π ⟨0, by omega⟩).val < m ∧ s.IsSimpleWalk π).card := by
  classical
  let _ : NeZero (m + 3) := ⟨by omega⟩
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 3)) ↦ s.IsSimpleWalk π
  let R := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 3)) ↦
    (π ⟨0, by omega⟩).val < m ∧ s.IsSimpleWalk π
  let P := (S ×ˢ (Finset.univ : Finset (Fin (m + 3)))).filter fun p ↦
    (p.1 p.2).val < m
  have hLHS : P.card = m * S.card := by
    have hsum : P.card =
        ∑ π ∈ S, (Finset.univ.filter fun k : Fin (m + 3) ↦ (π k).val < m).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hconst : ∀ π ∈ S,
        (Finset.univ.filter fun k : Fin (m + 3) ↦ (π k).val < m).card = m := by
      intro π _
      have hcard : (Finset.univ.filter fun k : Fin (m + 3) ↦ (π k).val < m).card =
          (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun k hk ↦ ⟨(π k).val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ h
          exact π.injective (Fin.ext (by simpa using congrArg Fin.val h))
        · intro i _
          refine ⟨π.symm ⟨i.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i.isLt]⟩,
            Fin.ext (by simp)⟩
      rw [hcard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hRHS : P.card = (m + 3) * R.card := by
    let Q := R ×ˢ (Finset.univ : Finset (Fin (m + 3)))
    have hbij : P.card = Q.card := by
      refine Finset.card_bij
        (fun p _ ↦ (p.1 * addShiftPerm p.2, p.2)) ?_ ?_ ?_
      · intro ⟨π, k⟩ hp
        simp only [P, S, mem_filter, mem_product, mem_univ, true_and, and_true] at hp
        simp only [Q, R, mem_product, mem_filter, mem_univ, true_and, and_true]
        refine ⟨?_, (isSimpleWalk_comp_addShift s π k).mpr hp.1⟩
        change (π (0 + k)).val < m
        simpa using hp.2
      · intro ⟨π₁, k₁⟩ _ ⟨π₂, k₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, rfl⟩ := h
        exact Prod.ext (mul_right_cancel h1) rfl
      · intro ⟨π', k⟩ hq
        simp only [Q, R, mem_product, mem_filter, mem_univ, true_and, and_true] at hq
        refine ⟨(π' * (addShiftPerm k)⁻¹, k), ?_, ?_⟩
        · simp only [P, S, mem_filter, mem_product, mem_univ, true_and, and_true]
          have hinv : (addShiftPerm k)⁻¹ = addShiftPerm (-k) := by
            ext i; simp [addShiftPerm]
          refine ⟨?_, ?_⟩
          · rw [hinv]
            exact (isSimpleWalk_comp_addShift s π' (-k)).mpr hq.2
          · rw [Equiv.Perm.mul_apply, hinv]
            change (π' (k + -k)).val < m
            rw [add_neg_cancel]
            exact hq.1
        · simp
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [← hLHS, hRHS]

/-! ### Section 3: Rooted Residual Extraction and Gap Assignment -/

/-- List of positions in `0, 1, ..., m + 2` where `π` places a residual `BC`-step (`< m`). -/
def bcPosList {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) : List (Fin (m + 3)) :=
  (List.finRange (m + 3)).filter fun k ↦ decide ((π k).val < m)

lemma bcPosList_length {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) :
    (bcPosList π).length = m := by
  have hnodup : (bcPosList π).Nodup := (List.nodup_finRange (m + 3)).filter _
  have htoFinset : (bcPosList π).toFinset =
      Finset.univ.filter fun k : Fin (m + 3) ↦ (π k).val < m := by
    ext k; simp [bcPosList]
  rw [← List.toFinset_card_of_nodup hnodup, htoFinset]
  have hcard : (Finset.univ.filter fun k : Fin (m + 3) ↦ (π k).val < m).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun k hk ↦ ⟨(π k).val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; exact π.injective (Fin.ext (by simpa using congrArg Fin.val h))
    · intro i _
      refine ⟨π.symm ⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i.isLt]⟩,
        Fin.ext (by simp)⟩
  rw [hcard, Finset.card_univ, Fintype.card_fin]

/-- The `i`-th residual `BC`-step position in `π` (`0 ≤ i < m`), strictly increasing in `i`. -/
def bcPos {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (i : Fin m) : Fin (m + 3) :=
  (bcPosList π).get ⟨i.val, by rw [bcPosList_length]; exact i.isLt⟩

lemma bcPos_lt_m {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (i : Fin m) :
    (π (bcPos π i)).val < m := by
  have hmem : bcPos π i ∈ bcPosList π := List.get_mem _ _
  simp only [bcPosList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
  exact hmem

lemma bcPos_strictMono {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) :
    StrictMono (bcPos π) := by
  have hpair : (bcPosList π).Pairwise (· < ·) := by
    unfold bcPosList
    exact (List.pairwise_lt_finRange (m + 3)).filter _
  intro i j hij
  exact List.pairwise_iff_get.mp hpair ⟨i.val, by rw [bcPosList_length]; exact i.isLt⟩
    ⟨j.val, by rw [bcPosList_length]; exact j.isLt⟩ hij

lemma bcPos_zero {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m + 3)))
    (h0 : (π ⟨0, by omega⟩).val < m) :
    bcPos π ⟨0, hm⟩ = ⟨0, by omega⟩ := by
  have hmem : (⟨0, by omega⟩ : Fin (m + 3)) ∈ bcPosList π := by
    simp only [bcPosList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact h0
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
  have hidx_lt : idx.val < m := by
    have hlen := bcPosList_length π
    have := idx.isLt
    omega
  have hval : (bcPos π ⟨0, hm⟩).val ≤ (bcPos π ⟨idx.val, hidx_lt⟩).val := by
    by_cases hz : idx.val = 0
    · have : (⟨0, hm⟩ : Fin m) = ⟨idx.val, hidx_lt⟩ := Fin.ext hz.symm
      rw [this]
    · exact le_of_lt (bcPos_strictMono π (show (⟨0, hm⟩ : Fin m) < ⟨idx.val, hidx_lt⟩ by
        change 0 < idx.val; omega))
  have hidx_eq : bcPos π ⟨idx.val, hidx_lt⟩ = ⟨0, by omega⟩ := by
    simpa [bcPos] using hidx
  rw [hidx_eq] at hval
  exact Fin.ext (Nat.eq_zero_of_le_zero hval)

lemma mem_range_bcPos_iff {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (k : Fin (m + 3)) :
    (∃ i : Fin m, bcPos π i = k) ↔ (π k).val < m := by
  constructor
  · rintro ⟨i, rfl⟩; exact bcPos_lt_m π i
  · intro hk
    have hmem : k ∈ bcPosList π := by simp [bcPosList, hk]
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
    have hidx_lt : idx.val < m := by
      have hlen := bcPosList_length π
      have := idx.isLt
      omega
    exact ⟨⟨idx.val, hidx_lt⟩, by simpa [bcPos] using hidx⟩

/-- The residual permutation `σ : Equiv.Perm (Fin m)` induced by `π : Equiv.Perm (Fin (m + 3))`. -/
noncomputable def residualPerm {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun i : Fin m ↦ ⟨(π (bcPos π i)).val, bcPos_lt_m π i⟩)
    (Finite.injective_iff_bijective.mp fun i j h ↦ by
      have hv : π (bcPos π i) = π (bcPos π j) := Fin.ext (by simpa using congrArg Fin.val h)
      exact (bcPos_strictMono π).injective (π.injective hv))

lemma residualPerm_apply_val {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (i : Fin m) :
    (residualPerm π i).val = (π (bcPos π i)).val := rfl

/-- The number of residual `BC`-steps appearing strictly before position `p` in `π`. -/
def bcCountBefore {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (p : Fin (m + 3)) : ℕ :=
  (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m).card

lemma bcCountBefore_bcPos {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (i : Fin m) :
    bcCountBefore π (bcPos π i) = i.val := by
  unfold bcCountBefore
  have hcard : (Finset.univ.filter fun q : Fin (m + 3) ↦
      q.val < (bcPos π i).val ∧ (π q).val < m).card = (Finset.univ : Finset (Fin i.val)).card := by
    symm
    refine Finset.card_bij (fun j _ ↦ bcPos π ⟨j.val, lt_trans j.isLt i.isLt⟩) ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        bcPos_strictMono π (show (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin m) < i from j.isLt),
        bcPos_lt_m π _⟩
    · intro x _ y _ h
      have := (bcPos_strictMono π).injective h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      obtain ⟨j, rfl⟩ := (mem_range_bcPos_iff π q).mpr hq.2
      have hji : j.val < i.val := by
        by_contra hge
        have hle : (bcPos π i).val ≤ (bcPos π j).val := by
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
          · rw [Fin.ext heq]
          · exact le_of_lt (bcPos_strictMono π hlt)
        omega
      exact ⟨⟨j.val, hji⟩, Finset.mem_univ _, rfl⟩
  rw [hcard, Finset.card_univ, Fintype.card_fin]

lemma bcCountBefore_le {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (p : Fin (m + 3)) :
    bcCountBefore π p ≤ m := by
  unfold bcCountBefore
  calc (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m).card
      ≤ (Finset.univ.filter fun q : Fin (m + 3) ↦ (π q).val < m).card :=
        Finset.card_le_card fun q hq ↦ by
          simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq.2
    _ = m := by
      have hnodup : (bcPosList π).Nodup := (List.nodup_finRange (m + 3)).filter _
      have hto : (bcPosList π).toFinset =
          Finset.univ.filter fun q : Fin (m + 3) ↦ (π q).val < m := by
        ext q; simp [bcPosList]
      rw [← hto, List.toFinset_card_of_nodup hnodup, bcPosList_length]

lemma bcCountBefore_pos_of_pos {m : ℕ} (π : Equiv.Perm (Fin (m + 3)))
    (h0 : (π ⟨0, by omega⟩).val < m) {p : Fin (m + 3)} (hp : 0 < p.val) :
    0 < bcCountBefore π p := by
  unfold bcCountBefore
  exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, h0⟩⟩

/-- The gap index `g : Fin m` into which `A`-step `i : Fin 3` is inserted by a rooted
permutation `π`: `bcCountBefore π (π.symm (m + i)) % m`. -/
def gapOfA {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m + 3))) (i : Fin 3) : Fin m :=
  ⟨bcCountBefore π (π.symm ⟨m + i.val, by omega⟩) % m, Nat.mod_lt _ hm⟩

/-- The set of gaps of `residualPerm π` that receive at least one `A`-step in `π`. -/
def usedGaps {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m + 3))) : Finset (Fin m) :=
  Finset.univ.image (gapOfA hm π)

lemma gapOfA_eq_iff {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m + 3)))
    (h0 : (π ⟨0, by omega⟩).val < m) (i : Fin 3) (g : Fin m) :
    gapOfA hm π i = g ↔
      let p := π.symm ⟨m + i.val, by omega⟩
      bcCountBefore π p = if g.val = 0 then m else g.val := by
  dsimp only
  have hp_ne0 : (π.symm ⟨m + i.val, by omega⟩).val ≠ 0 := by
    intro hzero
    have heq : π.symm ⟨m + i.val, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hzero
    have := congrArg π heq
    simp only [Equiv.apply_symm_apply] at this
    have hv : m + i.val = (π ⟨0, by omega⟩).val := congrArg Fin.val this
    omega
  have hpos : 0 < bcCountBefore π (π.symm ⟨m + i.val, by omega⟩) :=
    bcCountBefore_pos_of_pos π h0 (Nat.pos_of_ne_zero hp_ne0)
  have hle : bcCountBefore π (π.symm ⟨m + i.val, by omega⟩) ≤ m := bcCountBefore_le π _
  simp only [gapOfA, Fin.ext_iff]
  split_ifs with hg0
  · rw [hg0]
    constructor
    · intro hmod
      rcases eq_or_lt_of_le hle with h | h
      · exact h
      · rw [Nat.mod_eq_of_lt h] at hmod; omega
    · intro hEq; rw [hEq, Nat.mod_self]
  · constructor
    · intro hmod
      rcases eq_or_lt_of_le hle with h | h
      · rw [h, Nat.mod_self] at hmod; omega
      · rwa [Nat.mod_eq_of_lt h] at hmod
    · intro hEq; rw [hEq, Nat.mod_eq_of_lt g.isLt]

/-- The `v`-coordinate of `waypoint π p.val` equals the gap height of `residualSteps` at
`bcCountBefore π p % m`. -/
lemma waypoint_v_eq_gapHeight {nB nC : ℕ} (hm : 0 < nB + nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (π : Equiv.Perm (Fin (nB + nC + 3))) (p : Fin (nB + nC + 3)) :
    ((threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).waypoint π p.val).2 =
      gapHeight (residualSteps b c (residualPerm π)) ⟨bcCountBefore π p % (nB + nC),
        Nat.mod_lt _ hm⟩ := by
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  change (s.waypoint π p.val).2 = _
  have hk_le : bcCountBefore π p ≤ nB + nC := bcCountBefore_le π p
  have hwp : (s.waypoint π p.val).2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (nB + nC + 3) ↦ q.val < p.val), (s.steps (π q)).2 := by
    simp [StepList.waypoint, Prod.snd_sum]
  rw [hwp]
  -- Drop `A`-steps (which have `v`-component `0`)
  have hdrop : ∑ q ∈ Finset.univ.filter (fun q : Fin (nB + nC + 3) ↦ q.val < p.val),
      (s.steps (π q)).2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (nB + nC + 3) ↦
          q.val < p.val ∧ (π q).val < nB + nC),
        (s.steps (π q)).2 := by
    symm
    refine Finset.sum_subset (fun q hq ↦ by
      simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq.1) ?_
    intro q hq hnot
    simp only [mem_filter, mem_univ, true_and] at hq hnot
    have hge : ¬ (π q).val < nB + nC := fun h ↦ hnot ⟨hq, h⟩
    simp [s, threeRayStepList, dite_eq_right hge]
  rw [hdrop]
  -- Biject the filtered `q`'s with `i : Fin (nB + nC)` satisfying `i.val < bcCountBefore π p`
  have hbij : ∑ q ∈ Finset.univ.filter (fun q : Fin (nB + nC + 3) ↦
      q.val < p.val ∧ (π q).val < nB + nC), (s.steps (π q)).2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) ↦ i.val < bcCountBefore π p),
        (residualSteps b c (residualPerm π) i).2 := by
    symm
    refine Finset.sum_bij (fun i _ ↦ bcPos π i) ?_ ?_ ?_ ?_
    · intro i hi
      have hik : i.val < bcCountBefore π p := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, bcPos_lt_m π i⟩
      by_contra hge
      have hle : p.val ≤ (bcPos π i).val := by omega
      have hsub : (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦
          q.val < p.val ∧ (π q).val < nB + nC) ⊆
          (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦
          q.val < (bcPos π i).val ∧ (π q).val < nB + nC) := by
        intro q hq
        simp only [mem_filter, mem_univ, true_and] at hq ⊢
        exact ⟨lt_of_lt_of_le hq.1 hle, hq.2⟩
      have hcard := Finset.card_le_card hsub
      change bcCountBefore π p ≤ bcCountBefore π (bcPos π i) at hcard
      rw [bcCountBefore_bcPos] at hcard
      omega
    · intro i₁ _ i₂ _ h; exact (bcPos_strictMono π).injective h
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      obtain ⟨i, rfl⟩ := (mem_range_bcPos_iff π q).mpr hq.2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hsub : (Finset.univ.filter fun r : Fin (nB + nC + 3) ↦
          r.val < (bcPos π i).val ∧ (π r).val < nB + nC) ⊂
          (Finset.univ.filter fun r : Fin (nB + nC + 3) ↦
          r.val < p.val ∧ (π r).val < nB + nC) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨bcPos π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2⟩, by simp⟩
        · intro r hr
          simp only [mem_filter, mem_univ, true_and] at hr ⊢
          exact ⟨lt_trans hr.1 hq.1, hr.2⟩
      have hcard := Finset.card_lt_card hsub
      change bcCountBefore π (bcPos π i) < bcCountBefore π p at hcard
      rwa [bcCountBefore_bcPos] at hcard
    · intro i _
      have hlt : (π (bcPos π i)).val < nB + nC := bcPos_lt_m π i
      simp only [s, threeRayStepList, dite_eq_left hlt, residualSteps, residualPerm]
      rfl
  rw [hbij]
  simp only [gapHeight]
  rcases eq_or_lt_of_le hk_le with hkm | hklt
  · rw [hkm, Nat.mod_self]
    have hall : (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < nB + nC) = Finset.univ := by
      ext i; simp
    rw [hall, residualSteps_sum_v hb_sum hc_sum]
    simp
  · rw [Nat.mod_eq_of_lt hklt]


/-! ### Section 4: Theorem A on Rooted Three-Ray Fibers -/

/-- Predicate that gap `g` of residual permutation `σ` is a `B → C` transition gap. -/
def isBCGap {nB nC : ℕ} [NeZero (nB + nC)] (σ : Equiv.Perm (Fin (nB + nC)))
    (g : Fin (nB + nC)) : Prop :=
  (σ (g - 1)).val < nB ∧ nB ≤ (σ g).val

/-- Predicate that gap `g` of residual permutation `σ` is a `C → B` transition gap. -/
def isCBGap {nB nC : ℕ} [NeZero (nB + nC)] (σ : Equiv.Perm (Fin (nB + nC)))
    (g : Fin (nB + nC)) : Prop :=
  nB ≤ (σ (g - 1)).val ∧ (σ g).val < nB

/-- Predicate that gap `g` of residual permutation `σ` is a transition gap (`B → C` or `C → B`). -/
def isTransGap {nB nC : ℕ} [NeZero (nB + nC)] (σ : Equiv.Perm (Fin (nB + nC)))
    (g : Fin (nB + nC)) : Prop :=
  isBCGap σ g ∨ isCBGap σ g

instance {nB nC : ℕ} [NeZero (nB + nC)] (σ : Equiv.Perm (Fin (nB + nC))) :
    DecidablePred (isBCGap σ) := fun g ↦ by unfold isBCGap; infer_instance

instance {nB nC : ℕ} [NeZero (nB + nC)] (σ : Equiv.Perm (Fin (nB + nC))) :
    DecidablePred (isCBGap σ) := fun g ↦ by unfold isCBGap; infer_instance

instance {nB nC : ℕ} [NeZero (nB + nC)] (σ : Equiv.Perm (Fin (nB + nC))) :
    DecidablePred (isTransGap σ) := fun g ↦ by unfold isTransGap; infer_instance

lemma card_isBCGap_eq_runCount {nB nC : ℕ} [NeZero (nB + nC)]
    (σ : Equiv.Perm (Fin (nB + nC))) :
    (Finset.univ.filter (isBCGap σ)).card = runCount nB nC σ := by
  unfold runCount isBCGap
  refine Finset.card_bij (fun g _ ↦ g - 1) ?_ ?_ ?_
  · intro g hg
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simpa using h2⟩
  · intro g₁ _ g₂ _ h; exact sub_left_injective h
  · intro i hi
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h1, h2⟩, by simp⟩

lemma card_isCBGap_eq_card_isBCGap {nB nC : ℕ} [NeZero (nB + nC)]
    (σ : Equiv.Perm (Fin (nB + nC))) :
    (Finset.univ.filter (isCBGap σ)).card = (Finset.univ.filter (isBCGap σ)).card := by
  have hsum : (∑ g : Fin (nB + nC),
      ((if (σ (g - 1)).val < nB then (1 : ℤ) else 0) -
       (if (σ g).val < nB then (1 : ℤ) else 0))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ g : Fin (nB + nC), (if (σ (g - 1)).val < nB then (1 : ℤ) else 0) =
        ∑ g : Fin (nB + nC), (if (σ g).val < nB then (1 : ℤ) else 0) :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin (nB + nC)))
        (fun g ↦ if (σ g).val < nB then (1 : ℤ) else 0)
    rw [hshift, sub_self]
  have hpt : ∀ g : Fin (nB + nC),
      ((if (σ (g - 1)).val < nB then (1 : ℤ) else 0) -
       (if (σ g).val < nB then (1 : ℤ) else 0)) =
      (if isBCGap σ g then (1 : ℤ) else 0) - (if isCBGap σ g then (1 : ℤ) else 0) := by
    intro g
    unfold isBCGap isCBGap
    by_cases h1 : (σ (g - 1)).val < nB <;> by_cases h2 : (σ g).val < nB
    · have h1' : ¬ nB ≤ (σ (g - 1)).val := by omega
      have h2' : ¬ nB ≤ (σ g).val := by omega
      simp [h1, h2, h1', h2']
    · have h2' : nB ≤ (σ g).val := by omega
      have h1' : ¬ nB ≤ (σ (g - 1)).val := by omega
      simp [h1, h2, h1', h2']
    · have h1' : nB ≤ (σ (g - 1)).val := by omega
      have h2' : ¬ nB ≤ (σ g).val := by omega
      simp [h1, h2, h1', h2']
    · have h1' : nB ≤ (σ (g - 1)).val := by omega
      have h2' : nB ≤ (σ g).val := by omega
      simp [h1, h2, h1', h2']
  simp_rw [hpt] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have hcast : ((Finset.univ.filter (isBCGap σ)).card : ℤ) =
      ((Finset.univ.filter (isCBGap σ)).card : ℤ) := by
    have h1 : (∑ g : Fin (nB + nC), if isBCGap σ g then (1 : ℤ) else 0) =
        ((Finset.univ.filter (isBCGap σ)).card : ℤ) := by simp [Finset.sum_boole]
    have h2 : (∑ g : Fin (nB + nC), if isCBGap σ g then (1 : ℤ) else 0) =
        ((Finset.univ.filter (isCBGap σ)).card : ℤ) := by simp [Finset.sum_boole]
    linarith
  exact_mod_cast hcast.symm

lemma card_isTransGap_eq_two_mul_runCount {nB nC : ℕ} [NeZero (nB + nC)]
    (σ : Equiv.Perm (Fin (nB + nC))) :
    (Finset.univ.filter (isTransGap σ)).card = 2 * runCount nB nC σ := by
  have hunion : Finset.univ.filter (isTransGap σ) =
      Finset.univ.filter (isBCGap σ) ∪ Finset.univ.filter (isCBGap σ) := by
    ext g; simp [isTransGap]
  have hdisj : Disjoint (Finset.univ.filter (isBCGap σ)) (Finset.univ.filter (isCBGap σ)) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    simp only [mem_filter, mem_univ, true_and, isBCGap, isCBGap] at h1 h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_isCBGap_eq_card_isBCGap,
    card_isBCGap_eq_runCount, two_mul]

private lemma fin_zero_sub_one_val' {m : ℕ} [NeZero m] (hm : 0 < m) :
    ((⟨0, hm⟩ : Fin m) - 1).val = m - 1 := by
  have h0 : (⟨0, hm⟩ : Fin m) = 0 := rfl
  rw [h0, zero_sub]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | hgt
  · have hlt := (-1 : Fin m).isLt; omega
  · have h1val : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hgt]
    rw [Fin.val_neg' (1 : Fin m), h1val, Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_one_val_pos' {m : ℕ} [NeZero m] {g : Fin m} (hg : 0 < g.val) :
    (g - 1).val = g.val - 1 := by
  have hne : g ≠ 0 := fun h ↦ by rw [h, Fin.val_zero] at hg; omega
  exact Fin.val_sub_one_of_ne_zero hne

/-- Characterization of `g ∉ usedGaps`: no `A`-step sits in gap `g` iff `bcPos π g - 1` is
the previous `BC`-step `bcPos π (g - 1)`. -/
lemma not_mem_usedGaps_iff_prev_bcPos {m : ℕ} [NeZero m] (hm : 0 < m)
    (π : Equiv.Perm (Fin (m + 3))) (h0 : (π ⟨0, by omega⟩).val < m) (g : Fin m) :
    g ∉ usedGaps hm π ↔ bcPos π g - 1 = bcPos π (g - 1) := by
  let _ : NeZero (m + 3) := ⟨by omega⟩
  have hzero : bcPos π ⟨0, hm⟩ = ⟨0, by omega⟩ := bcPos_zero hm π h0
  by_cases hg0 : g.val = 0
  · have hg : g = ⟨0, hm⟩ := Fin.ext hg0
    subst hg
    have hgm1 : (⟨0, hm⟩ - 1 : Fin m) = ⟨m - 1, by omega⟩ :=
      Fin.ext (fin_zero_sub_one_val' hm)
    have hpos0 : (bcPos π ⟨0, hm⟩ - 1 : Fin (m + 3)).val = m + 2 := by
      rw [hzero]
      simp
    constructor
    · intro hnot
      by_contra hne
      have hlt : (bcPos π (⟨0, hm⟩ - 1)).val < m + 2 := by
        have hle := (bcPos π (⟨0, hm⟩ - 1)).isLt
        have hne' : (bcPos π (⟨0, hm⟩ - 1)).val ≠ m + 2 := fun hv ↦
          hne (Fin.ext (by rw [hpos0, hv]))
        omega
      let p : Fin (m + 3) := ⟨m + 2, by omega⟩
      have hp_not_bc : ¬ (π p).val < m := by
        intro hbc
        obtain ⟨j, hj⟩ := (mem_range_bcPos_iff π p).mpr hbc
        have hj_le : j.val ≤ m - 1 := by have := j.isLt; omega
        have hlast_le : (bcPos π j).val ≤ (bcPos π (⟨0, hm⟩ - 1)).val := by
          rw [hgm1]
          rcases eq_or_lt_of_le hj_le with heq | hltj
          · have : j = ⟨m - 1, by omega⟩ := Fin.ext heq
            rw [this]
          · exact le_of_lt (bcPos_strictMono π (show j < ⟨m - 1, by omega⟩ from hltj))
        rw [hj] at hlast_le
        dsimp [p] at hlast_le
        have hlast_le' : m + 2 ≤ (bcPos π (⟨0, hm⟩ - 1)).val := hlast_le
        omega
      let iA : Fin 3 := ⟨(π p).val - m, by have := (π p).isLt; omega⟩
      have hπp : π.symm ⟨m + iA.val, by omega⟩ = p := by
        have hval : (⟨m + iA.val, by omega⟩ : Fin (m + 3)) = π p := Fin.ext (by dsimp [iA]; omega)
        rw [hval, π.symm_apply_apply]
      have hcnt : bcCountBefore π p = m := by
        have hsub : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) =
            Finset.univ.filter fun q : Fin (m + 3) ↦ (π q).val < m := by
          ext q
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · exact fun h ↦ h.2
          · intro hq
            refine ⟨?_, hq⟩
            have hne_p : q ≠ p := fun hqp ↦ hp_not_bc (hqp ▸ hq)
            have hlt_q := q.isLt
            have hne_v : q.val ≠ m + 2 := fun hv ↦ hne_p (Fin.ext hv)
            dsimp [p]; omega
        unfold bcCountBefore
        rw [hsub]
        have hnodup : (bcPosList π).Nodup := (List.nodup_finRange (m + 3)).filter _
        have hto : (bcPosList π).toFinset =
            Finset.univ.filter fun q : Fin (m + 3) ↦ (π q).val < m := by
          ext q; simp [bcPosList]
        rw [← hto, List.toFinset_card_of_nodup hnodup, bcPosList_length]
      have hgap : gapOfA hm π iA = ⟨0, hm⟩ := by
        rw [gapOfA_eq_iff hm π h0 iA ⟨0, hm⟩]
        simp [hπp, hcnt]
      exact hnot (Finset.mem_image.mpr ⟨iA, Finset.mem_univ _, hgap⟩)
    · intro heq hmem
      obtain ⟨iA, _, hgap⟩ := Finset.mem_image.mp hmem
      rw [gapOfA_eq_iff hm π h0 iA ⟨0, hm⟩] at hgap
      dsimp only at hgap
      simp only [ite_true] at hgap
      set p := π.symm ⟨m + iA.val, by omega⟩
      have hp_not_bc : ¬ (π p).val < m := by simp [p]
      have hp_ne : p ≠ bcPos π (⟨0, hm⟩ - 1) := fun h ↦ hp_not_bc (h ▸ bcPos_lt_m π _)
      have hp_val_lt : p.val < m + 2 := by
        have hle := p.isLt
        have hne' : p.val ≠ m + 2 := fun hv ↦ hp_ne (Fin.ext (by
          rw [← heq, hpos0, hv]))
        omega
      have hcnt_lt : bcCountBefore π p < m := by
        have hsub : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) ⊂
            Finset.univ.filter fun q : Fin (m + 3) ↦ (π q).val < m := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨bcPos π (⟨0, hm⟩ - 1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, bcPos_lt_m π _⟩, ?_⟩
            simp only [mem_filter, mem_univ, true_and, not_and]
            intro hlt _
            have hv : (bcPos π (⟨0, hm⟩ - 1)).val = m + 2 := by rw [← heq, hpos0]
            omega
          · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq.2
        have hcard := Finset.card_lt_card hsub
        have htot : (Finset.univ.filter fun q : Fin (m + 3) ↦ (π q).val < m).card = m := by
          have hnodup : (bcPosList π).Nodup := (List.nodup_finRange (m + 3)).filter _
          have hto : (bcPosList π).toFinset =
              Finset.univ.filter fun q : Fin (m + 3) ↦ (π q).val < m := by
            ext q; simp [bcPosList]
          rw [← hto, List.toFinset_card_of_nodup hnodup, bcPosList_length]
        change bcCountBefore π p < _ at hcard
        omega
      omega
  · have hg_pos : 0 < g.val := Nat.pos_of_ne_zero hg0
    have hgm1_val : (g - 1).val = g.val - 1 := fin_sub_one_val_pos' hg_pos
    have hlt_bc : (bcPos π (g - 1)).val < (bcPos π g).val :=
      bcPos_strictMono π (show g - 1 < g by change (g - 1).val < g.val; omega)
    have hpos_val : (bcPos π g - 1 : Fin (m + 3)).val = (bcPos π g).val - 1 :=
      fin_sub_one_val_pos' (by omega)
    constructor
    · intro hnot
      by_contra hne
      have hlt : (bcPos π (g - 1)).val < (bcPos π g).val - 1 := by
        have hne' : (bcPos π g).val - 1 ≠ (bcPos π (g - 1)).val := fun hv ↦
          hne (Fin.ext (by rw [hpos_val, hv]))
        omega
      let p : Fin (m + 3) := bcPos π g - 1
      have hp_not_bc : ¬ (π p).val < m := by
        intro hbc
        obtain ⟨j, hj⟩ := (mem_range_bcPos_iff π p).mpr hbc
        have hj_lt : j.val < g.val := by
          by_contra hge
          have hle : (bcPos π g).val ≤ (bcPos π j).val := by
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt'
            · rw [Fin.ext heq]
            · exact le_of_lt (bcPos_strictMono π hlt')
          rw [hj] at hle; dsimp [p] at hle; omega
        have hj_gt : (g - 1).val < j.val := by
          by_contra hle
          have hle' : (bcPos π j).val ≤ (bcPos π (g - 1)).val := by
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt'
            · rw [Fin.ext heq]
            · exact le_of_lt (bcPos_strictMono π hlt')
          rw [hj] at hle'; dsimp [p] at hle'; omega
        omega
      let iA : Fin 3 := ⟨(π p).val - m, by have := (π p).isLt; omega⟩
      have hπp : π.symm ⟨m + iA.val, by omega⟩ = p := by
        have hval : (⟨m + iA.val, by omega⟩ : Fin (m + 3)) = π p := Fin.ext (by dsimp [iA]; omega)
        rw [hval, π.symm_apply_apply]
      have hcnt : bcCountBefore π p = g.val := by
        have hsub : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) =
            (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < (bcPos π g).val ∧ (π q).val < m) := by
          ext q
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro ⟨hq1, hq2⟩; exact ⟨by dsimp [p] at hq1; omega, hq2⟩
          · intro ⟨hq1, hq2⟩
            refine ⟨?_, hq2⟩
            have hne_p : q ≠ p := fun hqp ↦ hp_not_bc (hqp ▸ hq2)
            have hne_v : q.val ≠ p.val := fun hv ↦ hne_p (Fin.ext hv)
            dsimp [p] at hne_v ⊢; omega
        unfold bcCountBefore
        rw [hsub]
        exact bcCountBefore_bcPos π g
      have hgap : gapOfA hm π iA = g := by
        rw [gapOfA_eq_iff hm π h0 iA g]
        simp [hg0, hπp, hcnt]
      exact hnot (Finset.mem_image.mpr ⟨iA, Finset.mem_univ _, hgap⟩)
    · intro heq hmem
      obtain ⟨iA, _, hgap⟩ := Finset.mem_image.mp hmem
      rw [gapOfA_eq_iff hm π h0 iA g] at hgap
      dsimp only at hgap
      rw [ite_eq_right hg0] at hgap
      set p := π.symm ⟨m + iA.val, by omega⟩
      have hp_not_bc : ¬ (π p).val < m := by simp [p]
      have hp_lt : p.val < (bcPos π g).val := by
        by_contra hge
        have hle : (bcPos π g).val ≤ p.val := Nat.le_of_not_lt hge
        have hlt' : (bcPos π g).val < p.val := by
          rcases eq_or_lt_of_le hle with h | h
          · exact False.elim (hp_not_bc ((Fin.ext h) ▸ bcPos_lt_m π g))
          · exact h
        have hsub : (Finset.univ.filter fun q : Fin (m + 3) ↦
            q.val < (bcPos π g).val ∧ (π q).val < m) ⊂
            (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨bcPos π g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', bcPos_lt_m π g⟩,
              by simp⟩
          · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢
            exact ⟨lt_trans hq.1 hlt', hq.2⟩
        have hcard := Finset.card_lt_card hsub
        change bcCountBefore π (bcPos π g) < bcCountBefore π p at hcard
        rw [bcCountBefore_bcPos] at hcard
        omega
      have hp_gt : (bcPos π (g - 1)).val < p.val := by
        by_contra hle
        have hsub : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) ⊆
            (Finset.univ.filter fun q : Fin (m + 3) ↦
              q.val < (bcPos π (g - 1)).val ∧ (π q).val < m) := by
          intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢
          exact ⟨lt_of_lt_of_le hq.1 (Nat.le_of_not_lt hle), hq.2⟩
        have hcard := Finset.card_le_card hsub
        change bcCountBefore π p ≤ bcCountBefore π (bcPos π (g - 1)) at hcard
        rw [bcCountBefore_bcPos, hgm1_val] at hcard
        omega
      have hv : (bcPos π (g - 1)).val = (bcPos π g).val - 1 := by rw [← heq, hpos_val]
      omega

lemma mem_usedGaps_iff_prev_A {nB nC : ℕ} [NeZero (nB + nC)] (hm : 0 < nB + nC)
    (π : Equiv.Perm (Fin (nB + nC + 3))) (h0 : (π ⟨0, by omega⟩).val < nB + nC)
    (g : Fin (nB + nC)) :
    g ∈ usedGaps hm π ↔ threeRayTypeOf (π (bcPos π g - 1)) = .A := by
  let _ : NeZero (nB + nC + 3) := ⟨by omega⟩
  have hA_iff : ∀ k : Fin (nB + nC + 3),
      threeRayTypeOf (π k) = .A ↔ ¬ (π k).val < nB + nC := by
    intro k
    unfold threeRayTypeOf
    by_cases hB : (π k).val < nB
    · have hm' : (π k).val < nB + nC := by omega
      simp [hB, hm']
    · by_cases hm' : (π k).val < nB + nC <;> simp [hB, hm']
  rw [hA_iff, ← not_iff_not, not_not, not_mem_usedGaps_iff_prev_bcPos hm π h0 g]
  constructor
  · intro heq; rw [heq]; exact bcPos_lt_m π (g - 1)
  · intro hlt
    obtain ⟨j, hj⟩ := (mem_range_bcPos_iff π (bcPos π g - 1)).mpr hlt
    rw [← hj]
    congr 1
    by_contra hne
    -- `bcPos π j = bcPos π g - 1` forces `j = g - 1`
    by_cases hg0 : g.val = 0
    · have hg : g = ⟨0, hm⟩ := Fin.ext hg0
      subst hg
      have hpos : (bcPos π ⟨0, hm⟩ - 1 : Fin (nB + nC + 3)).val = nB + nC + 2 := by
        rw [bcPos_zero hm π h0]
        simp
      have hgm1 : ((⟨0, hm⟩ : Fin (nB + nC)) - 1).val = nB + nC - 1 :=
        fin_zero_sub_one_val' hm
      have hj_lt : j < (⟨0, hm⟩ : Fin (nB + nC)) - 1 := by
        change j.val < ((⟨0, hm⟩ : Fin (nB + nC)) - 1).val
        have hlt_j := j.isLt
        have hne_v : j.val ≠ ((⟨0, hm⟩ : Fin (nB + nC)) - 1).val := fun hv ↦ hne (Fin.ext hv)
        omega
      have hlt_pos := bcPos_strictMono π hj_lt
      have hlt_max := (bcPos π (⟨0, hm⟩ - 1)).isLt
      rw [hj] at hlt_pos
      omega
    · have hg_pos : 0 < g.val := Nat.pos_of_ne_zero hg0
      have hgm1 : (g - 1).val = g.val - 1 := fin_sub_one_val_pos' hg_pos
      have hpos : (bcPos π g - 1 : Fin (nB + nC + 3)).val = (bcPos π g).val - 1 := by
        have hlt_g : 0 < (bcPos π g).val := by
          have := bcPos_strictMono π (show (⟨0, hm⟩ : Fin (nB + nC)) < g from hg_pos)
          rw [bcPos_zero hm π h0] at this; exact this
        exact fin_sub_one_val_pos' hlt_g
      have hj_lt : j.val < g.val := by
        by_contra hge
        have hle : (bcPos π g).val ≤ (bcPos π j).val := by
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt'
          · rw [Fin.ext heq]
          · exact le_of_lt (bcPos_strictMono π hlt')
        rw [hj] at hle
        have hlt_g : 0 < (bcPos π g).val := by
          have := bcPos_strictMono π (show (⟨0, hm⟩ : Fin (nB + nC)) < g from hg_pos)
          rw [bcPos_zero hm π h0] at this; exact this
        omega
      have hne_v : j.val ≠ g.val - 1 := fun hv ↦ hne (Fin.ext (by omega))
      have hj_lt' : j < g - 1 := by change j.val < (g - 1).val; omega
      have hlt_1 := bcPos_strictMono π hj_lt'
      have hlt_2 := bcPos_strictMono π (show g - 1 < g by change (g - 1).val < g.val; omega)
      rw [hj] at hlt_1
      omega

/-- **Theorem A on Rooted Fibers**: For generic weights and any rooted simple walk `π` on
`threeRayStepList a b c`, with `σ = residualPerm π` and unique extrema `g_max, g_min` of
`gapHeight (residualSteps b c σ)`, either:
- **CCW**: `g_max ∈ usedGaps π`, `g_min ∉ usedGaps π`, and
  `#{g ∈ usedGaps π | isBCGap σ g} - #{g ∈ usedGaps π | isCBGap σ g} = 1`; or
- **CW**: `g_min ∈ usedGaps π`, `g_max ∉ usedGaps π`, and
  `#{g ∈ usedGaps π | isBCGap σ g} - #{g ∈ usedGaps π | isCBGap σ g} = -1`. -/
theorem usedGaps_theoremA {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC) [NeZero (nB + nC)]
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c)
    (π : Equiv.Perm (Fin (nB + nC + 3)))
    (h0 : (π ⟨0, by omega⟩).val < nB + nC)
    (hsimp : (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π)
    (g_max g_min : Fin (nB + nC))
    (hmax : ∀ g, gapHeight (residualSteps b c (residualPerm π)) g ≤
      gapHeight (residualSteps b c (residualPerm π)) g_max)
    (hmin : ∀ g, gapHeight (residualSteps b c (residualPerm π)) g_min ≤
      gapHeight (residualSteps b c (residualPerm π)) g) :
    let hm : 0 < nB + nC := by omega
    let σ := residualPerm π
    let U := usedGaps hm π
    let d : ℤ := ((U.filter (isBCGap σ)).card : ℤ) - ((U.filter (isCBGap σ)).card : ℤ)
    (g_max ∈ U ∧ g_min ∉ U ∧ d = 1) ∨ (g_min ∈ U ∧ g_max ∉ U ∧ d = -1) := by
  let hm : 0 < nB + nC := by omega
  let _ : NeZero (nB + nC + 3) := ⟨by omega⟩
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let σ := residualPerm π
  let r := residualSteps b c σ
  let U := usedGaps hm π
  let P := SimplePoly.ofStepList (by omega) s π hsimp
  let τ : Fin (nB + nC + 3) → ThreeRayType := fun p ↦ threeRayTypeOf (π p)
  have hP_edge : ∀ p : Fin (nB + nC + 3), P.edge p = s.steps (π p) := by
    intro p
    unfold SimplePoly.edge P SimplePoly.ofStepList
    dsimp only
    have h1val : (1 : Fin (nB + nC + 3)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : p.val + 1 < nB + nC + 3
    · have hv : (p + 1).val = p.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π p, add_sub_cancel_left]
    · have hlast : p.val + 1 = nB + nC + 3 := by have := p.isLt; omega
      have hv : (p + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π p; rw [hlast] at hws
      rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
  have hτ : ∀ p, OnThreeRay (τ p) (P.edge p) := fun p ↦ by
    rw [hP_edge p]; exact onThreeRay_threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum (π p)
  obtain ⟨i_max, i_min, hmax_v, hmin_v, hout_max, hin_min, hcases⟩ := threeRay_theoremA P τ hτ
  have hinj : Function.Injective (gapHeight r) := gapHeight_residualSteps_inj hgen σ
  have hv_eq : ∀ p : Fin (nB + nC + 3),
      (P.v p).2 = gapHeight r ⟨bcCountBefore π p % (nB + nC), Nat.mod_lt _ hm⟩ := fun p ↦
    waypoint_v_eq_gapHeight hm a b c ha hb hc ha_sum hb_sum hc_sum π p
  have hv_bcPos : ∀ g : Fin (nB + nC), (P.v (bcPos π g)).2 = gapHeight r g := by
    intro g
    rw [hv_eq]
    congr 1
    apply Fin.ext
    dsimp only
    rw [bcCountBefore_bcPos, Nat.mod_eq_of_lt g.isLt]
  have hg_imax : (⟨bcCountBefore π i_max % (nB + nC), Nat.mod_lt _ hm⟩ : Fin (nB + nC)) = g_max :=
    hinj (le_antisymm (hmax _) (by rw [← hv_eq, ← hv_bcPos]; exact hmax_v (bcPos π g_max)))
  have hg_imin : (⟨bcCountBefore π i_min % (nB + nC), Nat.mod_lt _ hm⟩ : Fin (nB + nC)) = g_min :=
    hinj (le_antisymm (by rw [← hv_eq, ← hv_bcPos]; exact hmin_v (bcPos π g_min)) (hmin _))
  -- Identify `i_max = bcPos π g_max` (since `τ i_max = .C`)
  have himax_bc : (π i_max).val < nB + nC := by
    by_contra hge
    have hA : τ i_max = .A := by
      unfold τ threeRayTypeOf
      have hB' : ¬ (π i_max).val < nB := by omega
      simp [hB', hge]
    rw [hout_max] at hA; exact ThreeRayType.noConfusion hA
  obtain ⟨g₁, hg₁⟩ := (mem_range_bcPos_iff π i_max).mpr himax_bc
  have himax_eq : i_max = bcPos π g_max := by
    have : g₁ = g_max := by
      rw [← hg_imax, ← hg₁]
      apply Fin.ext; dsimp only; rw [bcCountBefore_bcPos, Nat.mod_eq_of_lt g₁.isLt]
    rw [← this, hg₁]
  -- Relate `transCount τ .C .B - transCount τ .B .C` to `U ∩ BC` and `U ∩ CB`
  have hBC_count : transCount τ .B .C = (Finset.univ.filter fun g : Fin (nB + nC) ↦
      g ∉ U ∧ isBCGap σ g).card := by
    unfold transCount
    refine Finset.card_bij (fun p hp ↦ ?_) ?_ ?_ ?_
    · have hC : τ (p + 1) = .C := (Finset.mem_filter.mp hp).2.2
      have hbc : (π (p + 1)).val < nB + nC := by
        by_contra hge
        have hA : τ (p + 1) = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π (p + 1)).val < nB by omega, hge]
        rw [hC] at hA; exact ThreeRayType.noConfusion hA
      exact ⟨bcCountBefore π (p + 1), by
        obtain ⟨g, hg⟩ := (mem_range_bcPos_iff π (p + 1)).mpr hbc
        rw [← hg, bcCountBefore_bcPos]; exact g.isLt⟩
    · intro p hp
      have ⟨hB', hC'⟩ := (Finset.mem_filter.mp hp).2
      have hbc1 : (π (p + 1)).val < nB + nC := by
        by_contra hge
        have hA : τ (p + 1) = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π (p + 1)).val < nB by omega, hge]
        rw [hC'] at hA; exact ThreeRayType.noConfusion hA
      obtain ⟨g, hg⟩ := (mem_range_bcPos_iff π (p + 1)).mpr hbc1
      have hg_eq : (⟨bcCountBefore π (p + 1), by
          rw [← hg, bcCountBefore_bcPos]; exact g.isLt⟩ : Fin (nB + nC)) = g :=
        Fin.ext (by dsimp only; rw [← hg, bcCountBefore_bcPos])
      rw [hg_eq]
      have hp_eq : p = bcPos π g - 1 := by rw [hg]; simp
      have hg_notU : g ∉ U := by
        rw [mem_usedGaps_iff_prev_A hm π h0 g, ← hp_eq]
        change τ p ≠ .A; rw [hB']; decide
      have hp_prev : p = bcPos π (g - 1) := by
        rw [hp_eq, (not_mem_usedGaps_iff_prev_bcPos hm π h0 g).mp hg_notU]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_notU, ?_, ?_⟩
      · -- `(σ (g - 1)).val < nB`
        rw [residualPerm_apply_val, ← hp_prev]
        by_contra hge
        have hnotB : τ p ≠ .B := by
          unfold τ threeRayTypeOf; simp only [ite_eq_right hge]; split_ifs <;> decide
        exact hnotB hB'
      · -- `nB ≤ (σ g).val`
        rw [residualPerm_apply_val, hg]
        by_contra hlt
        have hB1 : τ (p + 1) = .B := by unfold τ threeRayTypeOf; simp [Nat.lt_of_not_le hlt]
        rw [hC'] at hB1; exact ThreeRayType.noConfusion hB1
    · intro p₁ hp₁ p₂ hp₂ h
      have hbc1 : (π (p₁ + 1)).val < nB + nC := by
        have hC := (Finset.mem_filter.mp hp₁).2.2
        by_contra hge
        have hA : τ (p₁ + 1) = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π (p₁ + 1)).val < nB by omega, hge]
        rw [hC] at hA; exact ThreeRayType.noConfusion hA
      have hbc2 : (π (p₂ + 1)).val < nB + nC := by
        have hC := (Finset.mem_filter.mp hp₂).2.2
        by_contra hge
        have hA : τ (p₂ + 1) = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π (p₂ + 1)).val < nB by omega, hge]
        rw [hC] at hA; exact ThreeRayType.noConfusion hA
      obtain ⟨g₁, hg₁⟩ := (mem_range_bcPos_iff π (p₁ + 1)).mpr hbc1
      obtain ⟨g₂, hg₂⟩ := (mem_range_bcPos_iff π (p₂ + 1)).mpr hbc2
      have hv : bcCountBefore π (p₁ + 1) = bcCountBefore π (p₂ + 1) := congrArg Fin.val h
      rw [← hg₁, ← hg₂, bcCountBefore_bcPos, bcCountBefore_bcPos] at hv
      have hge : g₁ = g₂ := Fin.ext hv
      have hp12 : p₁ + 1 = p₂ + 1 := by rw [← hg₁, ← hg₂, hge]
      exact add_right_cancel hp12
    · intro g hg
      have ⟨hg_notU, hBC⟩ := (Finset.mem_filter.mp hg).2
      refine ⟨bcPos π g - 1, ?_, Fin.ext (by simp [bcCountBefore_bcPos])⟩
      have hp_prev : bcPos π g - 1 = bcPos π (g - 1) :=
        (not_mem_usedGaps_iff_prev_bcPos hm π h0 g).mp hg_notU
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hp_prev]
        unfold τ threeRayTypeOf
        have hltB : (π (bcPos π (g - 1))).val < nB := hBC.1
        simp [hltB]
      · simp only [sub_add_cancel]
        unfold τ threeRayTypeOf
        have hgeB : ¬ (π (bcPos π g)).val < nB := Nat.not_lt.mpr hBC.2
        have hltm : (π (bcPos π g)).val < nB + nC := bcPos_lt_m π g
        simp [hgeB, hltm]
  have hCB_count : transCount τ .C .B = (Finset.univ.filter fun g : Fin (nB + nC) ↦
      g ∉ U ∧ isCBGap σ g).card := by
    unfold transCount
    refine Finset.card_bij (fun p hp ↦ ?_) ?_ ?_ ?_
    · have hB' : τ (p + 1) = .B := (Finset.mem_filter.mp hp).2.2
      have hbc : (π (p + 1)).val < nB + nC := by
        by_contra hge
        have hA : τ (p + 1) = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π (p + 1)).val < nB by omega, hge]
        rw [hB'] at hA; exact ThreeRayType.noConfusion hA
      exact ⟨bcCountBefore π (p + 1), by
        obtain ⟨g, hg⟩ := (mem_range_bcPos_iff π (p + 1)).mpr hbc
        rw [← hg, bcCountBefore_bcPos]; exact g.isLt⟩
    · intro p hp
      have ⟨hC', hB'⟩ := (Finset.mem_filter.mp hp).2
      have hbc1 : (π (p + 1)).val < nB + nC := by
        by_contra hge
        have hA : τ (p + 1) = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π (p + 1)).val < nB by omega, hge]
        rw [hB'] at hA; exact ThreeRayType.noConfusion hA
      obtain ⟨g, hg⟩ := (mem_range_bcPos_iff π (p + 1)).mpr hbc1
      have hg_eq : (⟨bcCountBefore π (p + 1), by
          rw [← hg, bcCountBefore_bcPos]; exact g.isLt⟩ : Fin (nB + nC)) = g :=
        Fin.ext (by dsimp only; rw [← hg, bcCountBefore_bcPos])
      rw [hg_eq]
      have hp_eq : p = bcPos π g - 1 := by rw [hg]; simp
      have hg_notU : g ∉ U := by
        rw [mem_usedGaps_iff_prev_A hm π h0 g, ← hp_eq]
        change τ p ≠ .A; rw [hC']; decide
      have hp_prev : p = bcPos π (g - 1) := by
        rw [hp_eq, (not_mem_usedGaps_iff_prev_bcPos hm π h0 g).mp hg_notU]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_notU, ?_, ?_⟩
      · rw [residualPerm_apply_val, ← hp_prev]
        by_contra hlt
        have hB1 : τ p = .B := by unfold τ threeRayTypeOf; simp [Nat.lt_of_not_le hlt]
        rw [hC'] at hB1; exact ThreeRayType.noConfusion hB1
      · rw [residualPerm_apply_val, hg]
        by_contra hge
        have hnotB : τ (p + 1) ≠ .B := by
          unfold τ threeRayTypeOf; simp only [ite_eq_right hge]; split_ifs; decide
        exact hnotB hB'
    · intro p₁ hp₁ p₂ hp₂ h
      have hbc1 : (π (p₁ + 1)).val < nB + nC := by
        have hB' := (Finset.mem_filter.mp hp₁).2.2
        by_contra hge
        have hA : τ (p₁ + 1) = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π (p₁ + 1)).val < nB by omega, hge]
        rw [hB'] at hA; exact ThreeRayType.noConfusion hA
      have hbc2 : (π (p₂ + 1)).val < nB + nC := by
        have hB' := (Finset.mem_filter.mp hp₂).2.2
        by_contra hge
        have hA : τ (p₂ + 1) = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π (p₂ + 1)).val < nB by omega, hge]
        rw [hB'] at hA; exact ThreeRayType.noConfusion hA
      obtain ⟨g₁, hg₁⟩ := (mem_range_bcPos_iff π (p₁ + 1)).mpr hbc1
      obtain ⟨g₂, hg₂⟩ := (mem_range_bcPos_iff π (p₂ + 1)).mpr hbc2
      have hv : bcCountBefore π (p₁ + 1) = bcCountBefore π (p₂ + 1) := congrArg Fin.val h
      rw [← hg₁, ← hg₂, bcCountBefore_bcPos, bcCountBefore_bcPos] at hv
      have hge : g₁ = g₂ := Fin.ext hv
      have hp12 : p₁ + 1 = p₂ + 1 := by rw [← hg₁, ← hg₂, hge]
      exact add_right_cancel hp12
    · intro g hg
      have ⟨hg_notU, hCB⟩ := (Finset.mem_filter.mp hg).2
      refine ⟨bcPos π g - 1, ?_, Fin.ext (by simp [bcCountBefore_bcPos])⟩
      have hp_prev : bcPos π g - 1 = bcPos π (g - 1) :=
        (not_mem_usedGaps_iff_prev_bcPos hm π h0 g).mp hg_notU
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hp_prev]
        unfold τ threeRayTypeOf
        have hgeB : ¬ (π (bcPos π (g - 1))).val < nB := Nat.not_lt.mpr hCB.1
        have hltm : (π (bcPos π (g - 1))).val < nB + nC := bcPos_lt_m π (g - 1)
        simp [hgeB, hltm]
      · simp only [sub_add_cancel]
        unfold τ threeRayTypeOf
        have hltB : (π (bcPos π g)).val < nB := hCB.2
        simp [hltB]
  -- Algebraic identity: `transCount τ .C .B - transCount τ .B .C = |U ∩ BC| - |U ∩ CB|`
  have hdiff_eq : (transCount τ .C .B : ℤ) - (transCount τ .B .C : ℤ) =
      ((U.filter (isBCGap σ)).card : ℤ) - ((U.filter (isCBGap σ)).card : ℤ) := by
    have hsplitBC : (Finset.univ.filter (isBCGap σ)).card =
        (U.filter (isBCGap σ)).card +
        (Finset.univ.filter fun g : Fin (nB + nC) ↦ g ∉ U ∧ isBCGap σ g).card := by
      have hunion : Finset.univ.filter (isBCGap σ) =
          U.filter (isBCGap σ) ∪
          Finset.univ.filter (fun g : Fin (nB + nC) ↦ g ∉ U ∧ isBCGap σ g) := by
        ext g; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
      have hdisj : Disjoint (U.filter (isBCGap σ))
          (Finset.univ.filter fun g : Fin (nB + nC) ↦ g ∉ U ∧ isBCGap σ g) := by
        rw [Finset.disjoint_left]; intro g h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h2.1 h1.1
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hsplitCB : (Finset.univ.filter (isCBGap σ)).card =
        (U.filter (isCBGap σ)).card +
        (Finset.univ.filter fun g : Fin (nB + nC) ↦ g ∉ U ∧ isCBGap σ g).card := by
      have hunion : Finset.univ.filter (isCBGap σ) =
          U.filter (isCBGap σ) ∪
          Finset.univ.filter (fun g : Fin (nB + nC) ↦ g ∉ U ∧ isCBGap σ g) := by
        ext g; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
      have hdisj : Disjoint (U.filter (isCBGap σ))
          (Finset.univ.filter fun g : Fin (nB + nC) ↦ g ∉ U ∧ isCBGap σ g) := by
        rw [Finset.disjoint_left]; intro g h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; exact h2.1 h1.1
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have htot := card_isCBGap_eq_card_isBCGap σ
    rw [hBC_count, hCB_count]
    omega
  -- Conclude from the CCW / CW cases of `threeRay_theoremA`
  rcases hcases with ⟨hw1, hmaxA, hminB⟩ | ⟨hwm1, hmaxB, hminA⟩
  · left
    refine ⟨?_, ?_, by linarith⟩
    · rw [mem_usedGaps_iff_prev_A hm π h0 g_max, ← himax_eq]; exact hmaxA
    · -- `i_min` has `τ i_min = .B`, so `i_min = bcPos π g_min`, and `τ (i_min - 1) = .C ≠ .A`
      have himin_bc : (π i_min).val < nB + nC := by
        by_contra hge
        have hA : τ i_min = .A := by
          unfold τ threeRayTypeOf; simp [show ¬ (π i_min).val < nB by omega, hge]
        rw [hminB] at hA; exact ThreeRayType.noConfusion hA
      obtain ⟨g₂, hg₂⟩ := (mem_range_bcPos_iff π i_min).mpr himin_bc
      have himin_eq : i_min = bcPos π g_min := by
        have : g₂ = g_min := by
          rw [← hg_imin, ← hg₂]
          apply Fin.ext; dsimp only; rw [bcCountBefore_bcPos, Nat.mod_eq_of_lt g₂.isLt]
        rw [← this, hg₂]
      rw [mem_usedGaps_iff_prev_A hm π h0 g_min, ← himin_eq]
      change τ (i_min - 1) ≠ .A; rw [hin_min]; decide
  · right
    refine ⟨?_, ?_, by linarith⟩
    · -- `i_min` has `τ i_min = .A`, so `i_min` is an `A`-step in gap `g_min`
      have himin_ge : ¬ (π i_min).val < nB + nC := by
        intro hlt
        unfold τ threeRayTypeOf at hminA
        by_cases hB' : (π i_min).val < nB <;> simp [hB', hlt] at hminA
      let iA : Fin 3 := ⟨(π i_min).val - (nB + nC), by have := (π i_min).isLt; omega⟩
      have hπi : π.symm ⟨nB + nC + iA.val, by omega⟩ = i_min := by
        have hval : (⟨nB + nC + iA.val, by omega⟩ : Fin (nB + nC + 3)) = π i_min :=
          Fin.ext (by dsimp [iA]; omega)
        rw [hval, π.symm_apply_apply]
      have hgap : gapOfA hm π iA = g_min := by
        apply Fin.ext; simp only [gapOfA, hπi]; exact congrArg Fin.val hg_imin
      exact Finset.mem_image.mpr ⟨iA, Finset.mem_univ _, hgap⟩
    · rw [mem_usedGaps_iff_prev_A hm π h0 g_max, ← himax_eq]
      change τ (i_max - 1) ≠ .A; rw [hmaxB]; decide

end Rwd
