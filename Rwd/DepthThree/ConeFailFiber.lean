/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.PluckerReciprocity

/-!
# Cyclic Local-Extremum Alternation & Whitney-Parity Fiber Slack Bound

This module formalizes the exact discrete combinatorics behind the **Whitney-Parity Fiber Slack
Bound** for planar step lists:

1. **Cyclic Local-Extremum Alternation (`card_localMax_eq_card_localMin`)**:
   for any cyclic real sequence `y : Fin m → ℝ` (`NeZero m`) with no adjacent ties
   (`∀ k, y k ≠ y (k + 1)`), the number of strict local maxima equals the number of strict local
   minima (`|M⁺ ∪ M⁻| = |m⁺ ∪ m⁻|`), proved by telescoping `∑ k, (asc (k - 1) - asc k) = 0`.
2. **Whitney-Parity Identity (`card_coneFail_eq_one_add_two_mul`)**:
   given the signed extremum-turn balance `|M⁺| - |M⁻| + |m⁺| - |m⁻| = 2` (the turning-number
   condition `rot(σ) = +1` for a CCW simple polygon), proves `|M⁺| = |m⁻| + 1` and
   `|M⁺ ∪ m⁻| = 1 + 2 * |m⁻|` (strictly odd: `1, 3, 5, …`).
3. **Deterministic Fiber-Slack Lower Bound (`card_fiberSimpleGaps_le_sub_two_mul`,
   `fiberSlack_ge_two_mul_sum`, `treatProb_le_of_real_weighted_two_mul_mMinus`)**:
   whenever all `1 + 2 * m⁻(σ)` cone-failing gaps lie outside `fiberSimpleGaps`, proves
   `f_r(σ) ≤ (m - 1) - 2 * m⁻(σ)`, `fiberSlack ≥ 2 * ∑_{σ ∈ Surv_r} m⁻(σ)`, and the direct
   `treatProb ≤ 2 / m` reduction via `treatProb_le_of_real_weighted_fiberSlack`.
-/

@[expose] public section

namespace Rwd

namespace DepthThree

open ThreeRay

/-! ### Section 1: Cyclic Local-Extremum Alternation -/

/-- Strict cyclic local maximum of `y : Fin m → ℝ` at index `k`. -/
def isLocalMax {m : ℕ} [NeZero m] (y : Fin m → ℝ) (k : Fin m) : Prop :=
  y (k - 1) < y k ∧ y (k + 1) < y k

/-- Strict cyclic local minimum of `y : Fin m → ℝ` at index `k`. -/
def isLocalMin {m : ℕ} [NeZero m] (y : Fin m → ℝ) (k : Fin m) : Prop :=
  y k < y (k - 1) ∧ y k < y (k + 1)

open Classical in
/-- Ascent indicator `asc y k ∈ {0, 1}`: `1` if `y k < y (k + 1)`, else `0`. -/
noncomputable def ascInd {m : ℕ} [NeZero m] (y : Fin m → ℝ) (k : Fin m) : ℤ :=
  if y k < y (k + 1) then 1 else 0

open Classical in
private lemma ascInd_diff_eq {m : ℕ} [NeZero m] (y : Fin m → ℝ)
    (hne : ∀ k : Fin m, y k ≠ y (k + 1)) (k : Fin m) :
    ascInd y (k - 1) - ascInd y k =
      (if isLocalMax y k then (1 : ℤ) else 0) - (if isLocalMin y k then (1 : ℤ) else 0) := by
  unfold ascInd isLocalMax isLocalMin
  have h1 : (k - 1) + 1 = k := sub_add_cancel k 1
  rw [h1]
  have hneL : y (k - 1) ≠ y k := by
    have h := hne (k - 1)
    rwa [h1] at h
  have hneR : y k ≠ y (k + 1) := hne k
  by_cases hL : y (k - 1) < y k <;> by_cases hR : y k < y (k + 1)
  · simp [hL, hR, not_lt_of_gt hL, not_lt_of_gt hR]
  · have hR' : y (k + 1) < y k := lt_of_le_of_ne (le_of_not_gt hR) hneR.symm
    simp [hL, hR, hR', not_lt_of_gt hL]
  · have hL' : y k < y (k - 1) := lt_of_le_of_ne (le_of_not_gt hL) hneL.symm
    simp [hL, hR, hL', not_lt_of_gt hR]
  · simp [hL, hR]

open Classical in
/-- **Cyclic Local-Extremum Alternation Theorem**: for any cyclic real sequence `y : Fin m → ℝ`
with no adjacent ties (`∀ k, y k ≠ y (k + 1)`), the number of strict local maxima equals the
number of strict local minima. -/
theorem card_localMax_eq_card_localMin {m : ℕ} [NeZero m] (y : Fin m → ℝ)
    (hne : ∀ k : Fin m, y k ≠ y (k + 1)) :
    (Finset.univ.filter (isLocalMax y)).card = (Finset.univ.filter (isLocalMin y)).card := by
  have htelesc : ∑ k : Fin m, (ascInd y (k - 1) - ascInd y k) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ k : Fin m, ascInd y (k - 1) = ∑ k : Fin m, ascInd y k := by
      have h := Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun k => ascInd y (k - 1))
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    linarith
  have hsum :
      ∑ k : Fin m, (ascInd y (k - 1) - ascInd y k) =
        ((Finset.univ.filter (isLocalMax y)).card : ℤ) -
          ((Finset.univ.filter (isLocalMin y)).card : ℤ) := by
    trans ∑ k : Fin m,
      ((if isLocalMax y k then (1 : ℤ) else 0) - (if isLocalMin y k then (1 : ℤ) else 0))
    · exact Finset.sum_congr rfl fun k _ => ascInd_diff_eq y hne k
    · rw [Finset.sum_sub_distrib]
      simp [Finset.sum_boole]
  have hZ : ((Finset.univ.filter (isLocalMax y)).card : ℤ) =
      ((Finset.univ.filter (isLocalMin y)).card : ℤ) := by linarith
  exact_mod_cast hZ

/-! ### Section 2: Whitney-Parity Algebraic Identity -/

/-- **Whitney-Parity Counting Identity**: if local maxima partition into `MPlus` and `MMinus`,
local minima partition into `mPlus` and `mMinus`, alternation holds
(`|MPlus| + |MMinus| = |mPlus| + |mMinus|`), and the discrete Whitney turning-number balance
`|MPlus| - |MMinus| + |mPlus| - |mMinus| = 2` holds, then `|MPlus| = |mMinus| + 1` and
`|MPlus| + |mMinus| = 1 + 2 * |mMinus|`. -/
theorem whitney_parity_count {MPlus MMinus mPlus mMinus : ℕ}
    (halt : MPlus + MMinus = mPlus + mMinus)
    (hrot : (MPlus : ℤ) - (MMinus : ℤ) + (mPlus : ℤ) - (mMinus : ℤ) = 2) :
    MPlus = mMinus + 1 ∧ MPlus + mMinus = 1 + 2 * mMinus := by
  have haltZ : (MPlus : ℤ) + (MMinus : ℤ) = (mPlus : ℤ) + (mMinus : ℤ) := by exact_mod_cast halt
  have h1Z : (MPlus : ℤ) = (mMinus : ℤ) + 1 := by linarith
  have h1 : MPlus = mMinus + 1 := by exact_mod_cast h1Z
  exact ⟨h1, by omega⟩

/-- Set-level corollary: if `MPlus` and `mMinus` are disjoint finite sets satisfying the
alternation and Whitney turning-number identities, then
`(MPlus ∪ mMinus).card = 1 + 2 * mMinus.card`. -/
theorem card_coneFail_eq_one_add_two_mul {α : Type*} [DecidableEq α]
    {MPlus MMinus mPlus mMinus : Finset α}
    (hdisj : Disjoint MPlus mMinus)
    (halt : MPlus.card + MMinus.card = mPlus.card + mMinus.card)
    (hrot : (MPlus.card : ℤ) - (MMinus.card : ℤ) + (mPlus.card : ℤ) - (mMinus.card : ℤ) = 2) :
    (MPlus ∪ mMinus).card = 1 + 2 * mMinus.card := by
  rw [Finset.card_union_of_disjoint hdisj]
  exact (whitney_parity_count halt hrot).2

/-! ### Section 3: Deterministic Fiber-Slack Lower Bound & `treatProb` Reduction -/

open Classical in
/-- **Deterministic Fiber-Size Upper Bound**: if `failSet : Finset (Fin m)` is disjoint from
`fiberSimpleGaps s r hm σ` and has cardinality `≥ 1 + 2 * k`, then
`(fiberSimpleGaps s r hm σ).card ≤ (m - 1) - 2 * k` and
`2 * k ≤ (m - 1) - (fiberSimpleGaps s r hm σ).card` (in `ℝ`). -/
theorem card_fiberSimpleGaps_le_sub_two_mul {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (r : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) (failSet : Finset (Fin m)) (k : ℕ)
    (hdisj : Disjoint (fiberSimpleGaps s r hm σ) failSet)
    (hfail_ge : 1 + 2 * k ≤ failSet.card) :
    (fiberSimpleGaps s r hm σ).card + (1 + 2 * k) ≤ m ∧
      (2 : ℝ) * (k : ℝ) ≤ (((m - 1 : ℕ) : ℝ) - ((fiberSimpleGaps s r hm σ).card : ℝ)) := by
  have hunion_le : (fiberSimpleGaps s r hm σ ∪ failSet).card ≤ m := by
    calc (fiberSimpleGaps s r hm σ ∪ failSet).card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Fintype.card_fin m
  rw [Finset.card_union_of_disjoint hdisj] at hunion_le
  have hnat : (fiberSimpleGaps s r hm σ).card + (1 + 2 * k) ≤ m := by omega
  have hreal : (2 : ℝ) * (k : ℝ) ≤
      (((m - 1 : ℕ) : ℝ) - ((fiberSimpleGaps s r hm σ).card : ℝ)) := by
    have hnat' : (fiberSimpleGaps s r hm σ).card + 2 * k ≤ m - 1 := by omega
    have hcast : ((fiberSimpleGaps s r hm σ).card : ℝ) + 2 * (k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat'
    linarith
  exact ⟨hnat, hreal⟩

open Classical in
/-- **Deterministic Fiber-Slack Lower Bound**: summing the Whitney-parity bound over all surviving
fibers `σ ∈ survFibers hm s r s_r` yields `2 * ∑_{σ ∈ Surv_r} mMinus σ ≤ fiberSlack hm s r s_r`. -/
theorem fiberSlack_ge_two_mul_sum {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (r : Fin (m + 1)) (s_r : StepList m)
    (mMinus : Equiv.Perm (Fin m) → ℕ)
    (hbound : ∀ σ ∈ survFibers hm s r s_r,
      ∃ failSet : Finset (Fin m),
        Disjoint (fiberSimpleGaps s r hm σ) failSet ∧ 1 + 2 * mMinus σ ≤ failSet.card) :
    2 * ∑ σ ∈ survFibers hm s r s_r, (mMinus σ : ℝ) ≤ fiberSlack hm s r s_r := by
  unfold fiberSlack
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ hσ => ?_
  rcases hbound σ hσ with ⟨failSet, hdisj, hge⟩
  exact (card_fiberSimpleGaps_le_sub_two_mul hm s r σ failSet (mMinus σ) hdisj hge).2

open Classical in
/-- **Whitney-Parity Weighted `treatProb` Reduction**: if the `wt`-weighted orphan loss is
dominated by `2 * ∑ r, wt r * ∑_{σ ∈ Surv_r} mMinus r σ`, then `s.treatProb ≤ 2 / m`. -/
theorem treatProb_le_of_real_weighted_two_mul_mMinus {m : ℕ} (hm : 2 ≤ m)
    (s : StepList (m + 1)) (wt : Fin (m + 1) → ℝ)
    (hwt_nn : ∀ r : Fin (m + 1), 0 ≤ wt r)
    (hwt_pos : 0 < ∑ r : Fin (m + 1), wt r)
    (s_red : Fin (m + 1) → StepList m)
    (mMinus : Fin (m + 1) → Equiv.Perm (Fin m) → ℕ)
    (hIH : ∀ r : Fin (m + 1), 0 < wt r → (s_red r).treatProb ≤ 2 / ((m : ℝ) - 1))
    (hbound : ∀ r : Fin (m + 1), 0 < wt r → ∀ σ ∈ survFibers (by omega : 0 < m) s r (s_red r),
      ∃ failSet : Finset (Fin m),
        Disjoint (fiberSimpleGaps s r (by omega : 0 < m) σ) failSet ∧
        1 + 2 * mMinus r σ ≤ failSet.card)
    (hdom : ∑ r : Fin (m + 1), wt r * orphLoss (by omega : 0 < m) s r (s_red r) ≤
      2 * ∑ r : Fin (m + 1), wt r *
        ∑ σ ∈ survFibers (by omega : 0 < m) s r (s_red r), (mMinus r σ : ℝ)) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  refine treatProb_le_of_real_weighted_fiberSlack hm s wt hwt_nn hwt_pos s_red hIH ?_
  refine le_trans hdom ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rcases eq_or_lt_of_le (hwt_nn r) with hwr | hwr
  · simp [← hwr]
  · have hsl := fiberSlack_ge_two_mul_sum (by omega : 0 < m) s r (s_red r) (mMinus r)
      (hbound r hwr)
    have hmul := mul_le_mul_of_nonneg_left hsl (hwt_nn r)
    linarith

end DepthThree

end Rwd
