/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.DepthTwo
public import Rwd.ThreeRay.UnimodalFiber

/-!
# Three-Ray Compensated and Separated Probability Bounds (Theorem E)

This file assembles Theorems A–D into the complete formal proofs of Theorem E(1) and
Theorem E(2) from `notes/2026-12-04/010-compensated-three-run-count.md`, including
arbitrary positive step lengths with repeated values and tied transverse heights.

## Main results

- `Rwd.threeRay_treatProb_le_generic`: Theorem E(1) for generic normalized three-ray
  step lists with `3 ≤ nB ≤ nC ≤ 7 * nB - 2`.
- `Rwd.threeRay_treatProb_le`: Theorem E(1) for all normalized three-ray step lists
  with `3 ≤ nB ≤ nC ≤ 7 * nB - 2` (arbitrary positive lengths, including ties).
- `Rwd.threeRayThreeRunProb`: the separated three-run simplicity fraction `q_3(s)`.
- `Rwd.threeRay_threeRunProb_le_generic`: Theorem E(2) for generic normalized
  three-ray step lists with `3 ≤ nB ≤ nC ≤ 7 * nB - 6`.
- `Rwd.threeRay_threeRunProb_le`: Theorem E(2) for all normalized three-ray step
  lists with `3 ≤ nB ≤ nC ≤ 7 * nB - 6` (including ties).
- `Rwd.threeRay_stepList_treatProb_le`: Theorem E(1) for an arbitrary zero-sum
  three-ray `StepList n` with ray counts `(3, nB, nC)` satisfying
  `3 ≤ min nB nC` and `max nB nC ≤ 7 * min nB nC - 2`, via `GL₂(ℝ)` invariance.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators
open Finset

/-! ### Run-count bounds and integer moment identities -/

private lemma one_le_runCount {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC) [NeZero (nB + nC)]
    (σ : Equiv.Perm (Fin (nB + nC))) : 1 ≤ runCount nB nC σ := by
  classical
  have h0B : (σ.symm ⟨0, by omega⟩ : Fin (nB + nC)) ∈ Finset.univ := Finset.mem_univ _
  -- Walk forward from a `B`-position until hitting a `C`-position; there must be a `B → C` step.
  by_contra h0
  have hempty : ∀ i : Fin (nB + nC), (σ i).val < nB → (σ (i + 1)).val < nB := by
    intro i hi
    by_contra hge
    have hmem : i ∈ Finset.univ.filter (fun j : Fin (nB + nC) ↦
        (σ j).val < nB ∧ nB ≤ (σ (j + 1)).val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, Nat.not_lt.mp hge⟩
    have hpos : 0 < runCount nB nC σ := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  have hall : ∀ k : ℕ, ∀ i : Fin (nB + nC), (σ i).val < nB →
      (σ (i + k • (1 : Fin (nB + nC)))).val < nB := by
    intro k
    induction k with
    | zero => intro i hi; simpa using hi
    | succ k ih =>
      intro i hi
      have h1 := ih i hi
      have h2 := hempty (i + k • (1 : Fin (nB + nC))) h1
      simpa [add_nsmul, add_assoc] using h2
  let i₀ := σ.symm ⟨0, by omega⟩
  have hi₀ : (σ i₀).val < nB := by simp [i₀]; omega
  let j₀ := σ.symm ⟨nB, by omega⟩
  have hj₀_ge : nB ≤ (σ j₀).val := by simp [j₀]
  have hreach := hall (j₀ - i₀).val i₀ hi₀
  have hval : ∀ k : ℕ, (k • (1 : Fin (nB + nC))).val = k % (nB + nC) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1v : (1 : Fin (nB + nC)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [add_nsmul, one_nsmul, Fin.val_add, ih, h1v, Nat.mod_add_mod]
  have hcast : (j₀ - i₀).val • (1 : Fin (nB + nC)) = j₀ - i₀ := by
    apply Fin.ext; rw [hval, Nat.mod_eq_of_lt (j₀ - i₀).isLt]
  rw [hcast, add_sub_cancel] at hreach
  omega

private lemma two_mul_runCount_le {nB nC : ℕ} [NeZero (nB + nC)]
    (σ : Equiv.Perm (Fin (nB + nC))) : 2 * runCount nB nC σ ≤ nB + nC := by
  classical
  have h1 : runCount nB nC σ = (Finset.univ.filter (isBCGap σ)).card :=
    (card_isBCGap_eq_runCount σ).symm
  have h2 : (Finset.univ.filter (isCBGap σ)).card = (Finset.univ.filter (isBCGap σ)).card :=
    card_isCBGap_eq_card_isBCGap σ
  have h3 : (Finset.univ.filter (isTransGap σ)).card = 2 * runCount nB nC σ :=
    card_isTransGap_eq_two_mul_runCount σ
  rw [← h3]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- Exact integer identity for `∑ k` multiplied by `(m - 1) * (m - 2)`. -/
private lemma int_sum_runCount_mul {nB nC : ℕ} (hB : 2 ≤ nB) (hC : 2 ≤ nC) [NeZero (nB + nC)] :
    let m : ℤ := (nB + nC : ℕ)
    (m - 1) * (m - 2) * (∑ σ : Equiv.Perm (Fin (nB + nC)), (runCount nB nC σ : ℤ)) =
      ((nB + nC).factorial : ℤ) * (m - 2) * ((nB : ℤ) * nC) := by
  have hnat := sum_runCount_eq (by omega : 1 ≤ nB) (by omega : 1 ≤ nC)
  have hfac : (nB + nC).factorial = (nB + nC) * (nB + nC - 1) * (nB + nC - 2).factorial := by
    obtain ⟨k, hk⟩ : ∃ k, nB + nC = k + 2 := ⟨nB + nC - 2, by omega⟩
    rw [hk, Nat.factorial_succ, Nat.factorial_succ]; simp; ring
  have hsum : (∑ σ : Equiv.Perm (Fin (nB + nC)), (runCount nB nC σ : ℤ)) =
      ((nB + nC : ℕ) : ℤ) * (nB : ℤ) * (nC : ℤ) * ((nB + nC - 2).factorial : ℤ) := by
    rw [← Nat.cast_sum, hnat]; push_cast; ring
  have hm1 : ((nB + nC - 1 : ℕ) : ℤ) = ((nB + nC : ℕ) : ℤ) - 1 := by omega
  have hfacZ : ((nB + nC).factorial : ℤ) =
      ((nB + nC : ℕ) : ℤ) * (((nB + nC : ℕ) : ℤ) - 1) * ((nB + nC - 2).factorial : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hfac
    push_cast at this
    rw [hm1] at this
    exact this
  rw [hsum, hfacZ]; ring

/-- Exact integer identity for `∑ k * (k - 1)` multiplied by `(m - 1) * (m - 2)`. -/
private lemma int_sum_runCount_sq_mul {nB nC : ℕ} (hB : 2 ≤ nB) (hC : 2 ≤ nC)
    [NeZero (nB + nC)] :
    let m : ℤ := (nB + nC : ℕ)
    let t : ℤ := (nB : ℤ) * nC
    (m - 1) * (m - 2) *
      (∑ σ : Equiv.Perm (Fin (nB + nC)),
        (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) =
      ((nB + nC).factorial : ℤ) * t * (t - m + 1) := by
  have hnat := sum_runCount_mul_sub_one_eq hB hC
  have hcast : ∀ σ : Equiv.Perm (Fin (nB + nC)),
      (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1) =
      ((runCount nB nC σ * (runCount nB nC σ - 1) : ℕ) : ℤ) := by
    intro σ
    have hk := one_le_runCount (by omega : 1 ≤ nB) (by omega : 1 ≤ nC) σ
    push_cast [Nat.cast_sub hk]; ring
  simp_rw [hcast]
  rw [← Nat.cast_sum, hnat]
  have hfac : (nB + nC).factorial =
      (nB + nC) * (nB + nC - 1) * (nB + nC - 2) * (nB + nC - 3) * (nB + nC - 4).factorial := by
    obtain ⟨k, hk⟩ : ∃ k, nB + nC = k + 4 := ⟨nB + nC - 4, by omega⟩
    rw [hk, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    simp; ring
  have hm1 : ((nB + nC - 1 : ℕ) : ℤ) = ((nB + nC : ℕ) : ℤ) - 1 := by omega
  have hm2 : ((nB + nC - 2 : ℕ) : ℤ) = ((nB + nC : ℕ) : ℤ) - 2 := by omega
  have hm3 : ((nB + nC - 3 : ℕ) : ℤ) = ((nB + nC : ℕ) : ℤ) - 3 := by omega
  have hB1 : ((nB - 1 : ℕ) : ℤ) = (nB : ℤ) - 1 := by omega
  have hC1 : ((nC - 1 : ℕ) : ℤ) = (nC : ℤ) - 1 := by omega
  have hfacZ : ((nB + nC).factorial : ℤ) =
      ((nB + nC : ℕ) : ℤ) * (((nB + nC : ℕ) : ℤ) - 1) * (((nB + nC : ℕ) : ℤ) - 2) *
      (((nB + nC : ℕ) : ℤ) - 3) * ((nB + nC - 4).factorial : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hfac
    push_cast at this
    rw [hm1, hm2, hm3] at this
    exact this
  push_cast
  rw [hm3, hB1, hC1, hfacZ]
  push_cast
  ring

/-- Per-fiber integer upper bound on `card_fiberR3_le`. -/
private lemma int_fiberR3_le {nB nC : ℕ} (hB : 2 ≤ nB) (hC : 2 ≤ nC) [NeZero (nB + nC)]
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) (σ : Equiv.Perm (Fin (nB + nC))) :
    let m : ℤ := (nB + nC : ℕ)
    let k : ℤ := runCount nB nC σ
    ((fiberR (by omega : 0 < nB + nC)
      (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) σ 3).card : ℤ) ≤
    3 * (m - 2 * k) * (m - 2 * k - 1) + 3 * (2 * k - 2) * (2 * k - 3) := by
  have h3 := card_fiberR3_le hB hC a b c ha hb hc ha_sum hb_sum hc_sum hgen σ
  have hk1 := one_le_runCount (by omega : 1 ≤ nB) (by omega : 1 ≤ nC) σ
  have h2k := two_mul_runCount_le σ
  have hA : (((nB + nC - 2 * runCount nB nC σ) * (nB + nC - 2 * runCount nB nC σ - 1) : ℕ) : ℤ) =
      (((nB + nC : ℕ) : ℤ) - 2 * (runCount nB nC σ : ℤ)) *
      (((nB + nC : ℕ) : ℤ) - 2 * (runCount nB nC σ : ℤ) - 1) := by
    by_cases hz : nB + nC - 2 * runCount nB nC σ = 0
    · rw [hz, zero_mul, Nat.cast_zero]
      have : ((nB + nC : ℕ) : ℤ) - 2 * (runCount nB nC σ : ℤ) = 0 := by omega
      rw [this, zero_mul]
    · have h1 : 1 ≤ nB + nC - 2 * runCount nB nC σ := by omega
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2k]; ring
  have hB' : (((2 * runCount nB nC σ - 2) * (2 * runCount nB nC σ - 3) : ℕ) : ℤ) =
      (2 * (runCount nB nC σ : ℤ) - 2) * (2 * (runCount nB nC σ : ℤ) - 3) := by
    by_cases hk : runCount nB nC σ = 1
    · rw [hk]; norm_num
    · have h2 : 2 ≤ 2 * runCount nB nC σ := by omega
      have h3' : 3 ≤ 2 * runCount nB nC σ := by omega
      push_cast [Nat.cast_sub h2, Nat.cast_sub h3']; ring
  have h3Z : (2 : ℤ) * ((fiberR (by omega : 0 < nB + nC)
      (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) σ 3).card : ℤ) ≤
      6 * (((nB + nC - 2 * runCount nB nC σ) * (nB + nC - 2 * runCount nB nC σ - 1) : ℕ) : ℤ) +
      6 * (((2 * runCount nB nC σ - 2) * (2 * runCount nB nC σ - 3) : ℕ) : ℤ) := by
    have := Nat.cast_le (α := ℤ).mpr h3
    push_cast at this ⊢; linarith
  rw [hA, hB'] at h3Z
  linarith

/-! ### Theorem E(1): Generic and general normalized three-ray bounds -/

/-- **Theorem E(1) (Generic Normalized Three-Ray Bound)**:
For any generic normalized three-ray step list with `3 ≤ nB ≤ nC ≤ 7 * nB - 2`,
`s.treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1)`. -/
theorem threeRay_treatProb_le_generic {nB nC : ℕ}
    (hB : 3 ≤ nB) (hBC : nB ≤ nC) (hupper : nC ≤ 7 * nB - 2)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) :
    (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + 3 : ℝ) - 1) := by
  classical
  have hm : 0 < nB + nC := by omega
  let _ : NeZero (nB + nC) := ⟨by omega⟩
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  -- Reduce to total rooted fiber sum `≤ 2 * m! * m * (m + 1)`
  have hsum_le : ∑ σ : Equiv.Perm (Fin (nB + nC)),
      ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card) ≤
      2 * (nB + nC).factorial * (nB + nC) * (nB + nC + 1) := by
    set m : ℤ := ((nB + nC : ℕ) : ℤ)
    set t : ℤ := (nB : ℤ) * nC
    have hm12_pos : (0 : ℤ) < (m - 1) * (m - 2) := by
      have : (6 : ℤ) ≤ m := by omega
      nlinarith
    have hfac_pos : (0 : ℤ) < ((nB + nC).factorial : ℤ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    suffices hZ : (m - 1) * (m - 2) *
        ((∑ σ : Equiv.Perm (Fin (nB + nC)),
          ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card : ℤ)) -
         2 * ((nB + nC).factorial : ℤ) * m * (m + 1)) ≤ 0 by
      have hle : (∑ σ : Equiv.Perm (Fin (nB + nC)),
          ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card : ℤ)) ≤
          2 * ((nB + nC).factorial : ℤ) * m * (m + 1) := by nlinarith
      simp only [m] at hle; exact_mod_cast hle
    -- Upper bound on `fiberR 1 + fiberR 2 + fiberR 3` for each `σ`
    have hpt_12 : ∀ σ : Equiv.Perm (Fin (nB + nC)),
        ((fiberR hm s σ 1).card : ℤ) + ((fiberR hm s σ 2).card : ℤ) ≤
        12 + 12 * (m - 2 * (runCount nB nC σ : ℤ)) := by
      intro σ
      have h1 := Nat.cast_le (α := ℤ).mpr
        (card_fiberR1_le (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen σ)
      have h2 := Nat.cast_le (α := ℤ).mpr
        (card_fiberR2_le (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen σ)
      have h2k := two_mul_runCount_le σ
      push_cast [Nat.cast_sub h2k] at h1 h2
      have hm_eq : m = (nB : ℤ) + (nC : ℤ) := by simp [m]
      linarith
    have hpt_3 : ∀ σ : Equiv.Perm (Fin (nB + nC)),
        ((fiberR hm s σ 3).card : ℤ) ≤
        3 * (m - 2 * (runCount nB nC σ : ℤ)) * (m - 2 * (runCount nB nC σ : ℤ) - 1) +
        3 * (2 * (runCount nB nC σ : ℤ) - 2) * (2 * (runCount nB nC σ : ℤ) - 3) :=
      fun σ ↦ int_fiberR3_le (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen σ
    -- Algebraic sum of the per-fiber upper bound
    have hbase_sum : (m - 1) * (m - 2) *
        ((∑ σ : Equiv.Perm (Fin (nB + nC)),
          (12 + 12 * (m - 2 * (runCount nB nC σ : ℤ)) +
           3 * (m - 2 * (runCount nB nC σ : ℤ)) * (m - 2 * (runCount nB nC σ : ℤ) - 1) +
           3 * (2 * (runCount nB nC σ : ℤ) - 2) * (2 * (runCount nB nC σ : ℤ) - 3))) -
         2 * ((nB + nC).factorial : ℤ) * m * (m + 1)) =
        ((nB + nC).factorial : ℤ) * compensatedQuad m t := by
      have hrew : ∀ σ : Equiv.Perm (Fin (nB + nC)),
          (12 + 12 * (m - 2 * (runCount nB nC σ : ℤ)) +
           3 * (m - 2 * (runCount nB nC σ : ℤ)) * (m - 2 * (runCount nB nC σ : ℤ) - 1) +
           3 * (2 * (runCount nB nC σ : ℤ) - 2) * (2 * (runCount nB nC σ : ℤ) - 3)) =
          (2 * m * (m + 1) + (m ^ 2 + 7 * m + 30)) -
          12 * (m + 2) * (runCount nB nC σ : ℤ) +
          24 * ((runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) := fun σ ↦ by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hS1 := int_sum_runCount_mul (by omega : 2 ≤ nB) (by omega : 2 ≤ nC)
      have hS2 := int_sum_runCount_sq_mul (by omega : 2 ≤ nB) (by omega : 2 ≤ nC)
      dsimp only at hS1 hS2
      change (m - 1) * (m - 2) *
          (((nB + nC).factorial : ℤ) * (2 * m * (m + 1) + (m ^ 2 + 7 * m + 30)) -
            12 * (m + 2) * (∑ σ : Equiv.Perm (Fin (nB + nC)), (runCount nB nC σ : ℤ)) +
            24 * (∑ σ : Equiv.Perm (Fin (nB + nC)),
              (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) -
            2 * ((nB + nC).factorial : ℤ) * m * (m + 1)) = _
      have hexpand : (m - 1) * (m - 2) *
          (((nB + nC).factorial : ℤ) * (2 * m * (m + 1) + (m ^ 2 + 7 * m + 30)) -
            12 * (m + 2) * (∑ σ : Equiv.Perm (Fin (nB + nC)), (runCount nB nC σ : ℤ)) +
            24 * (∑ σ : Equiv.Perm (Fin (nB + nC)),
              (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) -
            2 * ((nB + nC).factorial : ℤ) * m * (m + 1)) =
          ((nB + nC).factorial : ℤ) * ((m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) -
          12 * (m + 2) * ((m - 1) * (m - 2) *
            ∑ σ : Equiv.Perm (Fin (nB + nC)), (runCount nB nC σ : ℤ)) +
          24 * ((m - 1) * (m - 2) *
            ∑ σ : Equiv.Perm (Fin (nB + nC)),
              (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) := by ring
      rw [hexpand, hS1, hS2]
      unfold compensatedQuad; ring
    by_cases h319 : nB = 3 ∧ nC = 19
    · -- Special `(3, 19)` case: apply the `k = 1` unimodal subtraction
      rcases h319 with ⟨rfl, rfl⟩
      let U := Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 + 19)) ↦ runCount 3 19 σ = 1)
      have hU_card : U.card = (3 + 19) * (3 : ℕ).factorial * (19 : ℕ).factorial :=
        card_runCount_eq_one (by omega) (by omega)
      have hU_le := Nat.cast_le (α := ℤ).mpr
        (sum_card_fiberR3_unimodal_le (by omega) (by omega) a b c ha hb hc
          ha_sum hb_sum hc_sum hgen)
      push_cast at hU_le
      -- Saving on `U` relative to general per-fiber bound is `U.card * (2*1 + 18*17)`
      have hdiff3 : (∑ σ : Equiv.Perm (Fin (3 + 19)), ((fiberR hm s σ 3).card : ℤ)) +
          ((3 + 19 : ℕ) : ℤ) * ((3 : ℕ).factorial : ℤ) * ((19 : ℕ).factorial : ℤ) *
            (2 * 1 + 18 * 17) ≤
          ∑ σ : Equiv.Perm (Fin (3 + 19)),
            (3 * (m - 2 * (runCount 3 19 σ : ℤ)) * (m - 2 * (runCount 3 19 σ : ℤ) - 1) +
             3 * (2 * (runCount 3 19 σ : ℤ) - 2) * (2 * (runCount 3 19 σ : ℤ) - 3)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun σ : Equiv.Perm (Fin (3 + 19)) ↦ runCount 3 19 σ = 1),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun σ : Equiv.Perm (Fin (3 + 19)) ↦ runCount 3 19 σ = 1)]
        have hnotU : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 + 19)) ↦
              ¬ runCount 3 19 σ = 1), ((fiberR hm s σ 3).card : ℤ) ≤
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 + 19)) ↦
              ¬ runCount 3 19 σ = 1),
              (3 * (m - 2 * (runCount 3 19 σ : ℤ)) * (m - 2 * (runCount 3 19 σ : ℤ) - 1) +
               3 * (2 * (runCount 3 19 σ : ℤ) - 2) * (2 * (runCount 3 19 σ : ℤ) - 3)) :=
          Finset.sum_le_sum fun σ _ ↦ hpt_3 σ
        have hU_rhs : ∑ σ ∈ U,
            (3 * (m - 2 * (runCount 3 19 σ : ℤ)) * (m - 2 * (runCount 3 19 σ : ℤ) - 1) +
             3 * (2 * (runCount 3 19 σ : ℤ) - 2) * (2 * (runCount 3 19 σ : ℤ) - 3)) =
            (U.card : ℤ) * (3 * (m - 2) * (m - 3)) := by
          have hcongr : ∀ σ ∈ U,
              (3 * (m - 2 * (runCount 3 19 σ : ℤ)) * (m - 2 * (runCount 3 19 σ : ℤ) - 1) +
               3 * (2 * (runCount 3 19 σ : ℤ) - 2) * (2 * (runCount 3 19 σ : ℤ) - 3)) =
              3 * (m - 2) * (m - 3) := by
            intro σ hσ
            have hk : runCount 3 19 σ = 1 := (Finset.mem_filter.mp hσ).2
            rw [hk]; push_cast; ring
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hU_save : (∑ σ ∈ U, ((fiberR hm s σ 3).card : ℤ)) +
            ((3 + 19 : ℕ) : ℤ) * ((3 : ℕ).factorial : ℤ) * ((19 : ℕ).factorial : ℤ) *
              (2 * 1 + 18 * 17) ≤
            (U.card : ℤ) * (3 * (m - 2) * (m - 3)) := by
          have hm22 : m = 22 := by norm_num [m]
          rw [hU_card, hm22]
          push_cast
          linarith
        change (∑ σ ∈ U, ((fiberR hm s σ 3).card : ℤ)) + _ + _ ≤
          (∑ σ ∈ U, _) + _
        rw [hU_rhs]
        linarith
      have htot_le : (∑ σ : Equiv.Perm (Fin (3 + 19)),
          ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card : ℤ)) +
          ((3 + 19 : ℕ) : ℤ) * ((3 : ℕ).factorial : ℤ) * ((19 : ℕ).factorial : ℤ) *
            (2 * 1 + 18 * 17) ≤
          ∑ σ : Equiv.Perm (Fin (3 + 19)),
            (12 + 12 * (m - 2 * (runCount 3 19 σ : ℤ)) +
             3 * (m - 2 * (runCount 3 19 σ : ℤ)) * (m - 2 * (runCount 3 19 σ : ℤ) - 1) +
             3 * (2 * (runCount 3 19 σ : ℤ) - 2) * (2 * (runCount 3 19 σ : ℤ) - 3)) := by
        have h12_sum : ∑ σ : Equiv.Perm (Fin (3 + 19)),
            (((fiberR hm s σ 1).card : ℤ) + ((fiberR hm s σ 2).card : ℤ)) ≤
            ∑ σ : Equiv.Perm (Fin (3 + 19)), (12 + 12 * (m - 2 * (runCount 3 19 σ : ℤ))) :=
          Finset.sum_le_sum fun σ _ ↦ hpt_12 σ
        have hsplit1 : (∑ σ : Equiv.Perm (Fin (3 + 19)),
            ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card : ℤ)) =
            (∑ σ, (((fiberR hm s σ 1).card : ℤ) + ((fiberR hm s σ 2).card : ℤ))) +
            (∑ σ, ((fiberR hm s σ 3).card : ℤ)) := by
          rw [← Finset.sum_add_distrib]
        have hsplit2 : (∑ σ : Equiv.Perm (Fin (3 + 19)),
            (12 + 12 * (m - 2 * (runCount 3 19 σ : ℤ)) +
             3 * (m - 2 * (runCount 3 19 σ : ℤ)) * (m - 2 * (runCount 3 19 σ : ℤ) - 1) +
             3 * (2 * (runCount 3 19 σ : ℤ) - 2) * (2 * (runCount 3 19 σ : ℤ) - 3))) =
            (∑ σ, (12 + 12 * (m - 2 * (runCount 3 19 σ : ℤ)))) +
            (∑ σ, (3 * (m - 2 * (runCount 3 19 σ : ℤ)) * (m - 2 * (runCount 3 19 σ : ℤ) - 1) +
              3 * (2 * (runCount 3 19 σ : ℤ) - 2) * (2 * (runCount 3 19 σ : ℤ) - 3))) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsplit1, hsplit2]; linarith
      have hfac22 : (m - 1) * (m - 2) *
          (((3 + 19 : ℕ) : ℤ) * ((3 : ℕ).factorial : ℤ) * ((19 : ℕ).factorial : ℤ)) =
          6 * ((3 + 19).factorial : ℤ) := by
        have h22 : (3 + 19).factorial = 22 * 21 * 20 * (19 : ℕ).factorial := by
          change (22 : ℕ).factorial = _
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
        have h3f : (3 : ℕ).factorial = 6 := by decide
        have hm22 : m = 22 := by norm_num [m]
        rw [h22, h3f, hm22]; push_cast; ring
      have hcorr := compensatedQuad_3_19_corrected
      have hm22 : m = 22 := by norm_num [m]
      have ht57 : t = 57 := by norm_num [t]
      have hneg : ((3 + 19).factorial : ℤ) * compensatedQuad m t -
          6 * ((3 + 19).factorial : ℤ) * (2 * 1 + 18 * 17) < 0 := by
        rw [hm22, ht57]
        have : ((3 + 19).factorial : ℤ) * compensatedQuad 22 57 -
            6 * ((3 + 19).factorial : ℤ) * (2 * 1 + 18 * 17) =
            ((3 + 19).factorial : ℤ) * (compensatedQuad 22 57 - 6 * (2 * 1 + 18 * 17)) := by ring
        rw [this, hcorr]; linarith
      have hstep_mul : (m - 1) * (m - 2) *
          ((∑ σ : Equiv.Perm (Fin (3 + 19)),
            ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card : ℤ)) +
           ((3 + 19 : ℕ) : ℤ) * ((3 : ℕ).factorial : ℤ) * ((19 : ℕ).factorial : ℤ) *
             (2 * 1 + 18 * 17) -
           2 * ((3 + 19).factorial : ℤ) * m * (m + 1)) ≤
          ((3 + 19).factorial : ℤ) * compensatedQuad m t := by
        rw [← hbase_sum]
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hm12_pos)
      have hdist : (m - 1) * (m - 2) *
          ((∑ σ : Equiv.Perm (Fin (3 + 19)),
            ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card : ℤ)) +
           ((3 + 19 : ℕ) : ℤ) * ((3 : ℕ).factorial : ℤ) * ((19 : ℕ).factorial : ℤ) *
             (2 * 1 + 18 * 17) -
           2 * ((3 + 19).factorial : ℤ) * m * (m + 1)) =
          (m - 1) * (m - 2) *
            ((∑ σ : Equiv.Perm (Fin (3 + 19)),
              ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card : ℤ)) -
             2 * ((3 + 19).factorial : ℤ) * m * (m + 1)) +
          ((m - 1) * (m - 2) *
            (((3 + 19 : ℕ) : ℤ) * ((3 : ℕ).factorial : ℤ) * ((19 : ℕ).factorial : ℤ))) *
            (2 * 1 + 18 * 17) := by ring
      rw [hdist, hfac22] at hstep_mul
      linarith
    · -- General case: `compensatedQuad m t < 0` directly
      have htot_le : (∑ σ : Equiv.Perm (Fin (nB + nC)),
          ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card : ℤ)) ≤
          ∑ σ : Equiv.Perm (Fin (nB + nC)),
            (12 + 12 * (m - 2 * (runCount nB nC σ : ℤ)) +
             3 * (m - 2 * (runCount nB nC σ : ℤ)) * (m - 2 * (runCount nB nC σ : ℤ) - 1) +
             3 * (2 * (runCount nB nC σ : ℤ) - 2) * (2 * (runCount nB nC σ : ℤ) - 3)) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        linarith [hpt_12 σ, hpt_3 σ]
      have hQ_neg : compensatedQuad m t < 0 := by
        have h := compensatedQuad_neg hB hBC hupper h319
        have hm_eq : m = (nB : ℤ) + (nC : ℤ) := by simp [m]
        rw [hm_eq]; exact h
      nlinarith
  -- Convert `hsum_le` to `s.treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1)`
  have hroot := card_simple_mul_eq_rooted s
  rw [card_rooted_eq_sum_fibers hm s] at hroot
  have hfac3 : (nB + nC + 3).factorial =
      (nB + nC + 3) * (nB + nC + 2) * (nB + nC + 1) * (nB + nC).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hcard_mul : (Finset.univ.filter fun π : Equiv.Perm (Fin (nB + nC + 3)) ↦
      s.IsSimpleWalk π).card * (nB + nC + 2) ≤ 2 * (nB + nC + 3).factorial := by
    have h1 : (nB + nC) * ((Finset.univ.filter fun π : Equiv.Perm (Fin (nB + nC + 3)) ↦
        s.IsSimpleWalk π).card * (nB + nC + 2)) ≤
        (nB + nC) * (2 * (nB + nC + 3).factorial) := by
      calc (nB + nC) * ((Finset.univ.filter fun π : Equiv.Perm (Fin (nB + nC + 3)) ↦
              s.IsSimpleWalk π).card * (nB + nC + 2))
          = ((nB + nC) * (Finset.univ.filter fun π : Equiv.Perm (Fin (nB + nC + 3)) ↦
              s.IsSimpleWalk π).card) * (nB + nC + 2) := by ring
        _ = ((nB + nC + 3) * ∑ σ : Equiv.Perm (Fin (nB + nC)),
              ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card)) *
              (nB + nC + 2) := by rw [hroot]
        _ ≤ ((nB + nC + 3) * (2 * (nB + nC).factorial * (nB + nC) * (nB + nC + 1))) *
              (nB + nC + 2) := by gcongr
        _ = (nB + nC) * (2 * (nB + nC + 3).factorial) := by rw [hfac3]; ring
    exact Nat.le_of_mul_le_mul_left h1 hm
  unfold StepList.treatProb
  have heq : ((nB + nC + 3 : ℝ) - 1) = ((nB + nC + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [heq, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]
  have hcard_eq : Nat.card {π : Equiv.Perm (Fin (nB + nC + 3)) // s.IsSimpleWalk π} =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (nB + nC + 3)) ↦ s.IsSimpleWalk π).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Nat.card {π : Equiv.Perm (Fin (nB + nC + 3)) // s.IsSimpleWalk π} : ℝ) * _ ≤ _
  rw [hcard_eq]
  exact_mod_cast hcard_mul

/-- Coordinate closeness helper for `threeRayStepList`. -/
private lemma threeRayStepList_coords_close {nB nC : ℕ}
    {a a' : Fin 3 → ℝ} {b b' : Fin nB → ℝ} {c c' : Fin nC → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (ha' : ∀ i, 0 < a' i) (hb' : ∀ j, 0 < b' j) (hc' : ∀ k, 0 < c' k)
    (ha'_sum : ∑ i, a' i = 1) (hb'_sum : ∑ j, b' j = 1) (hc'_sum : ∑ k, c' k = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hca : ∀ i, |a' i - a i| < δ / 3) (hcb : ∀ j, |b' j - b j| < δ / 3)
    (hcc : ∀ k, |c' k - c k| < δ / 3) :
    let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
    let s' := threeRayStepList a' b' c' ha' hb' hc' ha'_sum hb'_sum hc'_sum
    ∀ i : Fin (nB + nC + 3),
      |(s'.steps i).1 - (s.steps i).1| < δ ∧ |(s'.steps i).2 - (s.steps i).2| < δ := by
  intro s s' i
  simp only [s, s', threeRayStepList, bcSteps]
  split_ifs with h1 h2
  · have := hcb ⟨i.val, h2⟩; constructor <;> linarith
  · have := hcc ⟨i.val - nB, by omega⟩
    have hneg : |-c' ⟨i.val - nB, by omega⟩ - -c ⟨i.val - nB, by omega⟩| =
        |c' ⟨i.val - nB, by omega⟩ - c ⟨i.val - nB, by omega⟩| := by
      rw [show -c' ⟨i.val - nB, by omega⟩ - -c ⟨i.val - nB, by omega⟩ =
        -(c' ⟨i.val - nB, by omega⟩ - c ⟨i.val - nB, by omega⟩) by ring, abs_neg]
    constructor <;> linarith
  · have := hca ⟨i.val - (nB + nC), by omega⟩
    have hmul : |-2 * a' ⟨i.val - (nB + nC), by omega⟩ - -2 * a ⟨i.val - (nB + nC), by omega⟩| =
        2 * |a' ⟨i.val - (nB + nC), by omega⟩ - a ⟨i.val - (nB + nC), by omega⟩| := by
      rw [show -2 * a' ⟨i.val - (nB + nC), by omega⟩ - -2 * a ⟨i.val - (nB + nC), by omega⟩ =
        (-2) * (a' ⟨i.val - (nB + nC), by omega⟩ - a ⟨i.val - (nB + nC), by omega⟩) by ring,
        abs_mul]; norm_num
    constructor
    · linarith
    · simp [hδ]

/-- **Theorem E(1) (Normalized Three-Ray Bound, Arbitrary Positive Step Lengths)**:
For any normalized three-ray step list with `3 ≤ nB ≤ nC ≤ 7 * nB - 2` and arbitrary
positive step lengths (including repeated lengths and tied transverse heights),
`s.treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1)`. -/
theorem threeRay_treatProb_le {nB nC : ℕ}
    (hB : 3 ≤ nB) (hBC : nB ≤ nC) (hupper : nC ≤ 7 * nB - 2)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) :
    (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + 3 : ℝ) - 1) := by
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  obtain ⟨δ, hδ, hclose⟩ := s.exists_pos_treatProb_le_of_close (by omega)
  obtain ⟨a', b', c', ha', hb', hc', ha'_sum, hb'_sum, hc'_sum, hca, hcb, hcc, hgen⟩ :=
    exists_generic_threeRay_close (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum
      (by linarith : 0 < δ / 3)
  let s' := threeRayStepList a' b' c' ha' hb' hc' ha'_sum hb'_sum hc'_sum
  have hle1 : s.treatProb ≤ s'.treatProb :=
    hclose s' (threeRayStepList_coords_close ha hb hc ha_sum hb_sum hc_sum
      ha' hb' hc' ha'_sum hb'_sum hc'_sum hδ hca hcb hcc)
  exact hle1.trans (threeRay_treatProb_le_generic hB hBC hupper a' b' c' ha' hb' hc'
    ha'_sum hb'_sum hc'_sum hgen)

/-! ### Theorem E(2): Separated three-run probability `q_3(s)` -/

/-- The separated three-run simplicity probability `q_3(s)` for a normalized three-ray
step list with `m = nB + nC` residual steps: the fraction of rooted three-run cyclic
orders (`m! * m * (m - 1) * (m - 2)` in total) that produce a simple walk. -/
noncomputable def threeRayThreeRunProb {nB nC : ℕ} (hm : 0 < nB + nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) : ℝ :=
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  (∑ σ : Equiv.Perm (Fin (nB + nC)), (fiberR hm s σ 3).card : ℝ) /
    (((nB + nC).factorial : ℝ) * (nB + nC : ℝ) * ((nB + nC : ℝ) - 1) * ((nB + nC : ℝ) - 2))

/-- **Theorem E(2) (Generic Separated Three-Run Bound)**:
For any generic normalized three-ray step list with `3 ≤ nB ≤ nC ≤ 7 * nB - 6`,
`q_3(s) ≤ 2 * (m - 3) / (m * (m - 1))` where `m = nB + nC`. -/
theorem threeRay_threeRunProb_le_generic {nB nC : ℕ}
    (hB : 3 ≤ nB) (hBC : nB ≤ nC) (hupper : nC ≤ 7 * nB - 6)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) :
    threeRayThreeRunProb (by omega : 0 < nB + nC) a b c ha hb hc ha_sum hb_sum hc_sum ≤
      2 * ((nB + nC : ℝ) - 3) / ((nB + nC : ℝ) * ((nB + nC : ℝ) - 1)) := by
  classical
  have hm : 0 < nB + nC := by omega
  let _ : NeZero (nB + nC) := ⟨by omega⟩
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  set m : ℤ := ((nB + nC : ℕ) : ℤ)
  set t : ℤ := (nB : ℤ) * nC
  have hm12_pos : (0 : ℤ) < (m - 1) * (m - 2) := by
    have : (6 : ℤ) ≤ m := by omega
    nlinarith
  have hfac_pos : (0 : ℤ) < ((nB + nC).factorial : ℤ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsum_le : (∑ σ : Equiv.Perm (Fin (nB + nC)), ((fiberR hm s σ 3).card : ℤ)) ≤
      2 * ((nB + nC).factorial : ℤ) * (m - 2) * (m - 3) := by
    suffices hZ : (m - 1) * (m - 2) *
        ((∑ σ : Equiv.Perm (Fin (nB + nC)), ((fiberR hm s σ 3).card : ℤ)) -
         2 * ((nB + nC).factorial : ℤ) * (m - 2) * (m - 3)) ≤ 0 by nlinarith
    have htot_le : (∑ σ : Equiv.Perm (Fin (nB + nC)), ((fiberR hm s σ 3).card : ℤ)) ≤
        ∑ σ : Equiv.Perm (Fin (nB + nC)),
          (3 * (m - 2 * (runCount nB nC σ : ℤ)) * (m - 2 * (runCount nB nC σ : ℤ) - 1) +
           3 * (2 * (runCount nB nC σ : ℤ) - 2) * (2 * (runCount nB nC σ : ℤ) - 3)) :=
      Finset.sum_le_sum fun σ _ ↦
        int_fiberR3_le (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen σ
    have hbase : (m - 1) * (m - 2) *
        ((∑ σ : Equiv.Perm (Fin (nB + nC)),
          (3 * (m - 2 * (runCount nB nC σ : ℤ)) * (m - 2 * (runCount nB nC σ : ℤ) - 1) +
           3 * (2 * (runCount nB nC σ : ℤ) - 2) * (2 * (runCount nB nC σ : ℤ) - 3))) -
         2 * ((nB + nC).factorial : ℤ) * (m - 2) * (m - 3)) =
        ((nB + nC).factorial : ℤ) * separatedQuad m t := by
      have hrew : ∀ σ : Equiv.Perm (Fin (nB + nC)),
          (3 * (m - 2 * (runCount nB nC σ : ℤ)) * (m - 2 * (runCount nB nC σ : ℤ) - 1) +
           3 * (2 * (runCount nB nC σ : ℤ) - 2) * (2 * (runCount nB nC σ : ℤ) - 3)) =
          (2 * (m - 2) * (m - 3) + (m ^ 2 + 7 * m + 6)) -
          12 * m * (runCount nB nC σ : ℤ) +
          24 * ((runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) := fun σ ↦ by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hS1 := int_sum_runCount_mul (by omega : 2 ≤ nB) (by omega : 2 ≤ nC)
      have hS2 := int_sum_runCount_sq_mul (by omega : 2 ≤ nB) (by omega : 2 ≤ nC)
      dsimp only at hS1 hS2
      have hexpand : (m - 1) * (m - 2) *
          (((nB + nC).factorial : ℤ) * (2 * (m - 2) * (m - 3) + (m ^ 2 + 7 * m + 6)) -
            12 * m * (∑ σ : Equiv.Perm (Fin (nB + nC)), (runCount nB nC σ : ℤ)) +
            24 * (∑ σ : Equiv.Perm (Fin (nB + nC)),
              (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) -
            2 * ((nB + nC).factorial : ℤ) * (m - 2) * (m - 3)) =
          ((nB + nC).factorial : ℤ) * ((m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6)) -
          12 * m * ((m - 1) * (m - 2) *
            ∑ σ : Equiv.Perm (Fin (nB + nC)), (runCount nB nC σ : ℤ)) +
          24 * ((m - 1) * (m - 2) *
            ∑ σ : Equiv.Perm (Fin (nB + nC)),
              (runCount nB nC σ : ℤ) * ((runCount nB nC σ : ℤ) - 1)) := by ring
      rw [hexpand, hS1, hS2]
      unfold separatedQuad; ring
    have hQ_neg : separatedQuad m t < 0 := by
      have h := separatedQuad_neg hB hBC hupper
      have hm_eq : m = (nB : ℤ) + (nC : ℤ) := by simp [m]
      rw [hm_eq]; exact h
    nlinarith
  -- Convert `hsum_le` to `threeRayThreeRunProb ≤ 2 * (m - 3) / (m * (m - 1))`
  unfold threeRayThreeRunProb
  have hmR : (6 : ℝ) ≤ (nB + nC : ℝ) := by exact_mod_cast (by omega : 6 ≤ nB + nC)
  have hden1 : (0 : ℝ) < ((nB + nC).factorial : ℝ) * (nB + nC : ℝ) *
      ((nB + nC : ℝ) - 1) * ((nB + nC : ℝ) - 2) := by
    have hf : (0 : ℝ) < ((nB + nC).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    nlinarith [mul_pos hf (by linarith : (0 : ℝ) < (nB + nC : ℝ)),
      mul_pos (by linarith : (0 : ℝ) < (nB + nC : ℝ) - 1)
        (by linarith : (0 : ℝ) < (nB + nC : ℝ) - 2)]
  have hden2 : (0 : ℝ) < (nB + nC : ℝ) * ((nB + nC : ℝ) - 1) := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hsumR : (∑ σ : Equiv.Perm (Fin (nB + nC)), ((fiberR hm s σ 3).card : ℝ)) ≤
      2 * ((nB + nC).factorial : ℝ) * ((nB + nC : ℝ) - 2) * ((nB + nC : ℝ) - 3) := by
    have := Int.cast_le (R := ℝ).mpr hsum_le
    push_cast [m] at this ⊢; exact this
  have hS : (∑ σ : Equiv.Perm (Fin (nB + nC)), (fiberR hm s σ 3).card : ℝ) =
      ∑ σ : Equiv.Perm (Fin (nB + nC)), ((fiberR hm s σ 3).card : ℝ) := rfl
  change (∑ σ : Equiv.Perm (Fin (nB + nC)), (fiberR hm s σ 3).card : ℝ) * _ ≤ _
  rw [hS]
  nlinarith

/-- **Theorem E(2) (Separated Three-Run Bound, Arbitrary Positive Step Lengths)**:
For any normalized three-ray step list with `3 ≤ nB ≤ nC ≤ 7 * nB - 6` and arbitrary
positive step lengths (including ties), `q_3(s) ≤ 2 * (m - 3) / (m * (m - 1))`. -/
theorem threeRay_threeRunProb_le {nB nC : ℕ}
    (hB : 3 ≤ nB) (hBC : nB ≤ nC) (hupper : nC ≤ 7 * nB - 6)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1) :
    threeRayThreeRunProb (by omega : 0 < nB + nC) a b c ha hb hc ha_sum hb_sum hc_sum ≤
      2 * ((nB + nC : ℝ) - 3) / ((nB + nC : ℝ) * ((nB + nC : ℝ) - 1)) := by
  classical
  have hm : 0 < nB + nC := by omega
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  -- Find a uniform `δ > 0` preserving simplicity of every simple walk of `s`
  let T : Finset (Equiv.Perm (Fin (nB + nC + 3))) :=
    Finset.univ.filter fun π ↦ s.IsSimpleWalk π
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ s' : StepList (nB + nC + 3),
      (∀ i, |(s'.steps i).1 - (s.steps i).1| < δ ∧ |(s'.steps i).2 - (s.steps i).2| < δ) →
      ∀ π ∈ T, s'.IsSimpleWalk π := by
    by_cases hT : T.Nonempty
    · have hex : ∀ π : {π // π ∈ T}, ∃ δ : ℝ, 0 < δ ∧ ∀ s' : StepList (nB + nC + 3),
          (∀ i, |(s'.steps i).1 - (s.steps i).1| < δ ∧ |(s'.steps i).2 - (s.steps i).2| < δ) →
          s'.IsSimpleWalk π.val := fun π ↦
        s.exists_pos_isSimpleWalk_of_close (by omega) π.val (Finset.mem_filter.mp π.property).2
      choose δf hδf_pos hδf_prop using hex
      have hne : (Finset.univ : Finset {π // π ∈ T}).Nonempty := by
        obtain ⟨π, hπ⟩ := hT; exact ⟨⟨π, hπ⟩, Finset.mem_univ _⟩
      obtain ⟨π₀, _, hmin⟩ := Finset.exists_min_image Finset.univ δf hne
      refine ⟨δf π₀, hδf_pos π₀, fun s' hs' π hπ ↦ hδf_prop ⟨π, hπ⟩ s' fun i ↦ ?_⟩
      have hle := hmin ⟨π, hπ⟩ (Finset.mem_univ _)
      exact ⟨lt_of_lt_of_le (hs' i).1 hle, lt_of_lt_of_le (hs' i).2 hle⟩
    · refine ⟨1, zero_lt_one, fun _ _ π hπ ↦ False.elim (hT ⟨π, hπ⟩)⟩
  obtain ⟨δ, hδ, hpres⟩ := hδ_ex
  obtain ⟨a', b', c', ha', hb', hc', ha'_sum, hb'_sum, hc'_sum, hca, hcb, hcc, hgen⟩ :=
    exists_generic_threeRay_close (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum
      (by linarith : 0 < δ / 3)
  let s' := threeRayStepList a' b' c' ha' hb' hc' ha'_sum hb'_sum hc'_sum
  have hclose := threeRayStepList_coords_close ha hb hc ha_sum hb_sum hc_sum
    ha' hb' hc' ha'_sum hb'_sum hc'_sum hδ hca hcb hcc
  have hsub : ∀ σ : Equiv.Perm (Fin (nB + nC)),
      (fiberR hm s σ 3).card ≤ (fiberR hm s' σ 3).card := by
    intro σ
    refine Finset.card_le_card fun π hπ ↦ ?_
    rw [mem_fiberR] at hπ ⊢
    exact ⟨hπ.1, hπ.2.1, hπ.2.2.1,
      hpres s' hclose π (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.2.2⟩)⟩
  have hprob_le : threeRayThreeRunProb hm a b c ha hb hc ha_sum hb_sum hc_sum ≤
      threeRayThreeRunProb hm a' b' c' ha' hb' hc' ha'_sum hb'_sum hc'_sum := by
    unfold threeRayThreeRunProb
    have hmR : (6 : ℝ) ≤ (nB + nC : ℝ) := by exact_mod_cast (by omega : 6 ≤ nB + nC)
    have hden : (0 : ℝ) < ((nB + nC).factorial : ℝ) * (nB + nC : ℝ) *
        ((nB + nC : ℝ) - 1) * ((nB + nC : ℝ) - 2) := by
      have hf : (0 : ℝ) < ((nB + nC).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      nlinarith [mul_pos hf (by linarith : (0 : ℝ) < (nB + nC : ℝ)),
        mul_pos (by linarith : (0 : ℝ) < (nB + nC : ℝ) - 1)
          (by linarith : (0 : ℝ) < (nB + nC : ℝ) - 2)]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
    exact_mod_cast Finset.sum_le_sum fun σ _ ↦ hsub σ
  exact hprob_le.trans (threeRay_threeRunProb_le_generic hB hBC hupper a' b' c' ha' hb' hc'
    ha'_sum hb'_sum hc'_sum hgen)

/-! ### Arbitrary Three-Ray `StepList` via `GL₂(ℝ)` Reduction -/

private lemma stepList_ext {n : ℕ} {s₁ s₂ : StepList n}
    (h : ∀ i, s₁.steps i = s₂.steps i) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; funext i; exact h i

private lemma stepList_treatProb_eq_of_steps_equiv {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (s₁ : StepList n₁) (s₂ : StepList n₂)
    (heq : ∀ i : Fin n₁, s₁.steps i = s₂.steps (finCongr h i)) :
    s₁.treatProb = s₂.treatProb := by
  subst h
  have : s₁ = s₂ := stepList_ext fun i ↦ by simpa using heq i
  rw [this]

/-- Reflection `(u, v) ↦ (u, -v)` as a linear equivalence of `Plane`. -/
private def reflectVLinear : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap
    { toFun := fun p ↦ (p.1, -p.2)
      map_add' := fun p q ↦ by ext <;> simp [add_comm]
      map_smul' := fun r p ↦ by ext <;> simp }
    { toFun := fun p ↦ (p.1, -p.2)
      map_add' := fun p q ↦ by ext <;> simp [add_comm]
      map_smul' := fun r p ↦ by ext <;> simp }
    (by ext <;> simp)
    (by ext <;> simp)

/-- Linear equivalence sending two linearly independent vectors `v₁, v₂ : Plane` to
`(1, 1)` and `(1, -1)` respectively. -/
private noncomputable def normalizeRaysLinear {v₁ v₂ : Plane} (hdet : det2 v₁ v₂ ≠ 0) :
    Plane ≃ₗ[ℝ] Plane :=
  let d := det2 v₁ v₂
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p ↦
        (((v₂.2 - v₁.2) * p.1 + (v₁.1 - v₂.1) * p.2) / d,
         ((v₂.2 + v₁.2) * p.1 - (v₁.1 + v₂.1) * p.2) / d)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun r p ↦ by ext <;> simp <;> ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q ↦
        (((q.1 + q.2) / 2) • v₁ + ((q.1 - q.2) / 2) • v₂)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun r p ↦ by ext <;> simp <;> ring }
  have hd : d ≠ 0 := hdet
  LinearEquiv.ofLinearMap f g
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, f, g, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hd] <;> simp only [d, det2] <;> ring)
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, f, g, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hd] <;> simp only [d, det2] <;> ring)

private lemma normalizeRaysLinear_v1 {v₁ v₂ : Plane} (hdet : det2 v₁ v₂ ≠ 0) :
    normalizeRaysLinear hdet v₁ = (1, 1) := by
  ext <;> simp only [normalizeRaysLinear, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk] <;> field_simp [hdet] <;> simp only [det2] <;> ring

private lemma normalizeRaysLinear_v2 {v₁ v₂ : Plane} (hdet : det2 v₁ v₂ ≠ 0) :
    normalizeRaysLinear hdet v₂ = (1, -1) := by
  ext <;> simp only [normalizeRaysLinear, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk] <;> field_simp [hdet] <;> simp only [det2] <;> ring

/-- **Theorem E(1) (General Three-Ray `StepList` Bound)**:
Let `s : StepList (nB + nC + 3)` be any zero-sum step list supported on three rays
`uA, uB, uC` with `det2 uB uC ≠ 0`, having `3` positive multiples of `uA`, `nB` positive
multiples of `uB`, and `nC` positive multiples of `uC` (in any index order `e`).
If `3 ≤ min nB nC` and `max nB nC ≤ 7 * min nB nC - 2`, then
`s.treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1)`. -/
theorem threeRay_stepList_treatProb_le {nB nC : ℕ}
    (hmin : 3 ≤ min nB nC) (hmax : max nB nC ≤ 7 * min nB nC - 2)
    (s : StepList (nB + nC + 3))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + 3)))
    (α : Fin 3 → ℝ) (β : Fin nB → ℝ) (γ : Fin nC → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : ∀ k, 0 < γ k)
    (hsteps : ∀ i : Fin (nB + nC + 3),
      s.steps (e i) =
        if h1 : i.val < nB then β ⟨i.val, h1⟩ • uB
        else if h2 : i.val < nB + nC then γ ⟨i.val - nB, by omega⟩ • uC
        else α ⟨i.val - (nB + nC), by omega⟩ • uA) :
    s.treatProb ≤ 2 / ((nB + nC + 3 : ℝ) - 1) := by
  -- Step 1: relabel `s` by `e` so `B`, `C`, `A` occupy standard blocks
  let s1 := s.relabel e
  have hprob1 : s.treatProb = s1.treatProb := (s.treatProb_relabel e).symm
  -- Step 2: compute ray totals `SA, SB, SC > 0`
  set SA : ℝ := ∑ i : Fin 3, α i
  set SB : ℝ := ∑ j : Fin nB, β j
  set SC : ℝ := ∑ k : Fin nC, γ k
  have hSA : 0 < SA := Finset.sum_pos (fun i _ ↦ hα i) ⟨0, Finset.mem_univ _⟩
  have hSB : 0 < SB := Finset.sum_pos (fun j _ ↦ hβ j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSC : 0 < SC := Finset.sum_pos (fun k _ ↦ hγ k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- `∑ s1.steps = SB • uB + SC • uC + SA • uA = 0`
  have hsum_rays : SB • uB + SC • uC + SA • uA = 0 := by
    have h0 := s1.sum_eq_zero
    have hpart : (∑ i : Fin (nB + nC + 3), s1.steps i) =
        (∑ j : Fin nB, β j • uB) + (∑ k : Fin nC, γ k • uC) + (∑ i : Fin 3, α i • uA) := by
      have hU : (Finset.univ : Finset (Fin (nB + nC + 3))) =
          (Finset.univ.filter fun i : Fin (nB + nC + 3) ↦ i.val < nB) ∪
          ((Finset.univ.filter fun i : Fin (nB + nC + 3) ↦ nB ≤ i.val ∧ i.val < nB + nC) ∪
           (Finset.univ.filter fun i : Fin (nB + nC + 3) ↦ nB + nC ≤ i.val)) := by
        ext i; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; omega
      have hd1 : Disjoint
          (Finset.univ.filter fun i : Fin (nB + nC + 3) ↦ i.val < nB)
          ((Finset.univ.filter fun i : Fin (nB + nC + 3) ↦ nB ≤ i.val ∧ i.val < nB + nC) ∪
           (Finset.univ.filter fun i : Fin (nB + nC + 3) ↦ nB + nC ≤ i.val)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
      have hd2 : Disjoint
          (Finset.univ.filter fun i : Fin (nB + nC + 3) ↦ nB ≤ i.val ∧ i.val < nB + nC)
          (Finset.univ.filter fun i : Fin (nB + nC + 3) ↦ nB + nC ≤ i.val) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
      rw [hU, Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
      congr 1
      · congr 1
        · refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
              Fin.ext rfl⟩
          · intro i hi
            have hlt := (Finset.mem_filter.mp hi).2
            change s.steps (e i) = _; rw [hsteps i, dite_eq_left hlt]
        · refine Finset.sum_bij (fun i hi ↦ ⟨i.val - nB, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro k _
            exact ⟨⟨nB + k.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro i hi
            have h1 := (Finset.mem_filter.mp hi).2
            change s.steps (e i) = _
            rw [hsteps i, dite_eq_right (by omega), dite_eq_left h1.2]
      · refine Finset.sum_bij (fun i hi ↦ ⟨i.val - (nB + nC), by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
        · intro k _
          exact ⟨⟨nB + nC + k.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).2
          change s.steps (e i) = _
          rw [hsteps i, dite_eq_right (by omega), dite_eq_right (by omega)]
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul] at hpart
    rw [← hpart]; exact h0
  -- Step 3: normalize rays via `A` sending `SB • uB ↦ (1, 1)`, `SC • uC ↦ (1, -1)`
  have hdet' : det2 (SB • uB) (SC • uC) ≠ 0 := by
    have : det2 (SB • uB) (SC • uC) = SB * SC * det2 uB uC := by
      simp [det2]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero (ne_of_gt hSB) (ne_of_gt hSC)) hdet
  let A := normalizeRaysLinear hdet'
  have hAB : A (SB • uB) = (1, 1) := normalizeRaysLinear_v1 hdet'
  have hAC : A (SC • uC) = (1, -1) := normalizeRaysLinear_v2 hdet'
  have hAA : A (SA • uA) = (-2, 0) := by
    have heq : SA • uA = -(SB • uB + SC • uC) := eq_neg_of_add_eq_zero_right hsum_rays
    rw [heq, map_neg, map_add, hAB, hAC]; ext <;> norm_num
  let a : Fin 3 → ℝ := fun i ↦ α i / SA
  let b : Fin nB → ℝ := fun j ↦ β j / SB
  let c : Fin nC → ℝ := fun k ↦ γ k / SC
  have ha : ∀ i, 0 < a i := fun i ↦ div_pos (hα i) hSA
  have hb : ∀ j, 0 < b j := fun j ↦ div_pos (hβ j) hSB
  have hc : ∀ k, 0 < c k := fun k ↦ div_pos (hγ k) hSC
  have ha_sum : ∑ i, a i = 1 := by
    simp only [a, ← Finset.sum_div]; exact div_self (ne_of_gt hSA)
  have hb_sum : ∑ j, b j = 1 := by
    simp only [b, ← Finset.sum_div]; exact div_self (ne_of_gt hSB)
  have hc_sum : ∑ k, c k = 1 := by
    simp only [c, ← Finset.sum_div]; exact div_self (ne_of_gt hSC)
  have hmap_eq : s1.mapLinear A = threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum := by
    apply stepList_ext; intro i
    change A (s.steps (e i)) = (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).steps i
    rw [hsteps i]
    simp only [threeRayStepList, bcSteps]
    by_cases h1 : i.val < nB
    · have h12 : i.val < nB + nC := by omega
      rw [dite_eq_left h1, dite_eq_left h12, dite_eq_left h1]
      have : β ⟨i.val, h1⟩ • uB = b ⟨i.val, h1⟩ • (SB • uB) := by
        rw [smul_smul]; simp [b, div_mul_cancel₀ _ (ne_of_gt hSB)]
      rw [this, map_smul, hAB]; ext <;> simp
    · by_cases h2 : i.val < nB + nC
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h2, dite_eq_right h1]
        have : γ ⟨i.val - nB, by omega⟩ • uC = c ⟨i.val - nB, by omega⟩ • (SC • uC) := by
          rw [smul_smul]; simp [c, div_mul_cancel₀ _ (ne_of_gt hSC)]
        rw [this, map_smul, hAC]; ext <;> simp
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2]
        have : α ⟨i.val - (nB + nC), by omega⟩ • uA =
            a ⟨i.val - (nB + nC), by omega⟩ • (SA • uA) := by
          rw [smul_smul]; simp [a, div_mul_cancel₀ _ (ne_of_gt hSA)]
        rw [this, map_smul, hAA]; ext <;> simp; ring
  rw [hprob1, ← s1.treatProb_mapLinear A, hmap_eq]
  -- Step 4: if `nB ≤ nC`, apply `threeRay_treatProb_le`; if `nC < nB`, reflect `(u, v) ↦ (u, -v)`
  by_cases hBC : nB ≤ nC
  · have h3 : 3 ≤ nB := by omega
    have hu : nC ≤ 7 * nB - 2 := by omega
    exact threeRay_treatProb_le h3 hBC hu a b c ha hb hc ha_sum hb_sum hc_sum
  · have hCB : nC ≤ nB := by omega
    have h3 : 3 ≤ nC := by omega
    have hu : nB ≤ 7 * nC - 2 := by omega
    let sN := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
    let sSwap := threeRayStepList a c b ha hc hb ha_sum hc_sum hb_sum
    -- Relabel `Fin (nB + nC + 3)` to `Fin (nC + nB + 3)` swapping the `B` and `C` blocks
    let swapBlocks : Equiv.Perm (Fin (nB + nC + 3)) :=
      { toFun := fun i ↦
          if h1 : i.val < nC then ⟨nB + i.val, by omega⟩
          else if h2 : i.val < nB + nC then ⟨i.val - nC, by omega⟩
          else i
        invFun := fun i ↦
          if h1 : i.val < nB then ⟨nC + i.val, by omega⟩
          else if h2 : i.val < nB + nC then ⟨i.val - nB, by omega⟩
          else i
        left_inv := fun i ↦ by
          apply Fin.ext; dsimp only
          by_cases h1 : i.val < nC
          · have hnot : ¬ (nB + i.val < nB) := by omega
            have hlt : nB + i.val < nB + nC := by omega
            simp only [h1, ↓reduceDIte, hnot, hlt]; omega
          · by_cases h2 : i.val < nB + nC
            · have hlt : i.val - nC < nB := by omega
              simp only [h1, h2, ↓reduceDIte, hlt]; omega
            · have hnot : ¬ (i.val < nB) := by omega
              simp only [h1, h2, hnot, ↓reduceDIte]
        right_inv := fun i ↦ by
          apply Fin.ext; dsimp only
          by_cases h1 : i.val < nB
          · have hnot : ¬ (nC + i.val < nC) := by omega
            have hlt : nC + i.val < nB + nC := by omega
            simp only [h1, ↓reduceDIte, hnot, hlt]; omega
          · by_cases h2 : i.val < nB + nC
            · have hlt : i.val - nB < nC := by omega
              simp only [h1, h2, ↓reduceDIte, hlt]; omega
            · have hnot : ¬ (i.val < nC) := by omega
              simp only [h1, h2, hnot, ↓reduceDIte] }
    have hsteps_eq : ∀ i : Fin (nB + nC + 3),
        ((sN.mapLinear reflectVLinear).relabel swapBlocks).steps i =
        sSwap.steps (finCongr (by omega : nB + nC + 3 = nC + nB + 3) i) := by
      intro i
      simp only [StepList.relabel, StepList.mapLinear, reflectVLinear,
        LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk, sN, sSwap,
        threeRayStepList, bcSteps, swapBlocks, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast]
      by_cases h1 : i.val < nC
      · rw [dite_eq_left h1, dite_eq_left (by dsimp; omega), dite_eq_right (by dsimp; omega),
          dite_eq_left (by omega), dite_eq_left h1]
        have hidx : (⟨nB + i.val - nB, by omega⟩ : Fin nC) = ⟨i.val, h1⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; ext <;> simp
      · by_cases h2 : i.val < nB + nC
        · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left (by dsimp; omega),
            dite_eq_left (by dsimp; omega), dite_eq_left (by omega), dite_eq_right h1]
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2, dite_eq_right (by omega)]
          have hidx : (⟨i.val - (nB + nC), by omega⟩ : Fin 3) =
              ⟨i.val - (nC + nB), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; ext <;> simp
    have hprob_eq : sN.treatProb = sSwap.treatProb := by
      calc sN.treatProb = (sN.mapLinear reflectVLinear).treatProb :=
            (sN.treatProb_mapLinear reflectVLinear).symm
        _ = ((sN.mapLinear reflectVLinear).relabel swapBlocks).treatProb :=
            ((sN.mapLinear reflectVLinear).treatProb_relabel swapBlocks).symm
        _ = sSwap.treatProb :=
            stepList_treatProb_eq_of_steps_equiv (by omega) _ _ hsteps_eq
    change sN.treatProb ≤ _
    rw [      hprob_eq]
    have hres := threeRay_treatProb_le h3 hCB hu a c b ha hc hb ha_sum hc_sum hb_sum
    have heqR : ((nC + nB + 3 : ℝ) - 1) = ((nB + nC + 3 : ℝ) - 1) := by ring
    rwa [heqR] at hres

end Rwd
