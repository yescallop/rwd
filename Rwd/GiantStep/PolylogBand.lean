/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.GiantStep.GeneralClosure

/-!
# Polylogarithmic-Depth General-Weight Giant-Step 3-Ray Closure

This module sharpens the end-spill bound for general-weight giant-step 3-ray lists from quadratic
`O(L^2 · d/n)` to **linear** `O(L · d/n)` by proving a geometric **First-Gap Non-Empty Lemma**:
whenever a Case A+ simple walk has `s ≥ 1` post-`C_last` `A`-steps, the step immediately after
`C_last` **cannot** be an `A`-step (otherwise the functional `Φ(x, y) = x + y` strictly exceeds
`Φ(C_last)` after that `A`-step and must drop below `Φ(C_last)` before `(b0, 0)`, forcing a
post-`C_last` `B`-step to cross the interior of `C_last`).

Combining this linear end-spill bound `Spill ≤ (2 L_up + 1) · (r / N)` with the unified
fixed-point-free involution Lemma C (Regime I), the short-gap capture Lemma C (Regime II), Case B
decay, and the upper-`δ` conical tail (Regime III) eliminates the `n^{1/3}` polynomial-band
barrier completely and proves the exact `2 / (n - 1)` bound across the entire **polylogarithmic
depth band** `d ≥ 10^{10} R^8 (log (n + 2))^2` up to `HighDepth`, for all bounded-spread positive
weights `(a, b, c, b0)` and **every** `δ ∈ (0, 1)`.

## Main Results

* `Rwd.generalGiantStep_caseA_pos_endSpill_firstGap`: If `s ≥ 1`, step `cLast + 1` is not an
  `A`-step.
* `Rwd.generalGiantStep_caseA_pos_spill_prob_le_tight`: Linear end-spill bound
  `P(Case A+ ∧ s ≥ 1) ≤ (1 / (m + d)) * (L * (r / N) + (L + 1) * (r / N) * ρ' / (1 - ρ'))`.
* `Rwd.generalGiantStep_treatProb_le_polylog_band`: **Main Theorem** — for any fixed ray-spread
  `R ≥ 1`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, all `d` with
  `10^{10} R^8 (log (n + 2))^2 ≤ d` and `2 d + ⌈4 √(n log n)⌉₊ ≤ n`, all positive weights
  `(a, b, c, b0)` with spread `≤ R`, and **every** `δ ∈ (0, 1)`, `treatProb ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepPolylogBand

open scoped BigOperators
open StepList GiantStepModel GiantStepGeneralModel GiantStepCrossing GiantStepCombinatorics
open GiantStepFiber GiantStepCaseA GiantStepGeneralCrossing GiantStepGeneralBounds
open GiantStepGeneralClosure

/-! ### Part 1: First-Gap Non-Empty Lemma for Post-`C_last` End-Spill -/

/-- **First-Gap Non-Empty Lemma**: In a Case A+ simple walk of `generalGiantStepList` with
`s = m - countA π (cLast + 1) ≥ 1` post-`C_last` `A`-steps and `c_max ≤ b0`, the step immediately
after `cLast` **cannot** be an `A`-step. -/
theorem generalGiantStep_caseA_pos_endSpill_firstGap {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {c_max : ℝ} (hc_le : ∀ k, c k ≤ c_max) (hcmax_b0 : c_max ≤ b0)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π)
    (hy_pos : 0 < ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint π
      (cLast hd π).val).2)
    (hp1_lt : (cLast hd π).val + 1 < m + 2 * d - 1) :
    ¬ (d ≤ (π ⟨(cLast hd π).val + 1, by omega⟩).val ∧
      (π ⟨(cLast hd π).val + 1, by omega⟩).val < d + m) := by
  intro hA1
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  let p : Fin (m + 2 * d) := cLast hd π
  have hp_lt : p.val < m + 2 * d - 1 := cLast_lt_last hd π hroot
  have hC : d + m ≤ (π p).val :=
    (Finset.mem_filter.mp (Finset.max'_mem (cPosSet π) (cPosSet_nonempty hd π))).2
  let c_idx : Fin d := ⟨(π p).val - (d + m), by have := (π p).isLt; omega⟩
  have hc_pos : 0 < c c_idx := hc c_idx
  have hst_C : s.steps (π p) = (c c_idx, -c c_idx) := by
    change genGiantVec a b c b0 (π p) = _
    simp only [genGiantVec, show (π p).val ≠ 0 by omega, show ¬ (π p).val < d by omega,
      show ¬ (π p).val < d + m by omega, ↓reduceDIte, c_idx]
  have hnoC_after : ∀ k : Fin (m + 2 * d), p.val + 1 ≤ k.val → k.val < m + 2 * d - 1 →
      0 < (π k).val ∧ (π k).val < d + m := by
    intro k hk1 hk2
    have hne0 : (π k).val ≠ 0 := by
      intro h0
      have heq : π k = π ⟨m + 2 * d - 1, by omega⟩ := by rw [hroot]; exact Fin.ext h0
      have := congrArg Fin.val (π.injective heq); dsimp only at this; omega
    have hltC : (π k).val < d + m := by
      by_contra hge; push Not at hge
      have hle : k.val ≤ p.val :=
        Finset.le_max' (cPosSet π) k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      omega
    exact ⟨by omega, hltC⟩
  have htC_const : ∀ k : ℕ, p.val + 1 ≤ k → k ≤ m + 2 * d - 1 →
      tC_w c π k = ∑ r : Fin d, c r := by
    intro k hk1 hk2
    rw [← tC_w_at_last hd c π hroot]; unfold tC_w; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨_, hiC⟩
      have hle : i.val ≤ p.val :=
        Finset.le_max' (cPosSet π) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩)
      exact ⟨by omega, hiC⟩
    · intro ⟨_, hiC⟩
      have hle : i.val ≤ p.val :=
        Finset.le_max' (cPosSet π) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩)
      exact ⟨by omega, hiC⟩
  have hwp_p1 : s.waypoint π (p.val + 1) = (tC_w c π (p.val + 1) - tB_w b π (p.val + 1),
      tA_w a π (p.val + 1) - tC_w c π (p.val + 1)) :=
    generalGiantStep_waypoint_eq hm hd a b c b0 ha hb hc hb0 hsumA hsumB π hroot (by omega)
  have hwp_last : s.waypoint π (m + 2 * d - 1) = (b0, 0) := by
    have h := generalGiantStep_waypoint_eq hm hd a b c b0 ha hb hc hb0 hsumA hsumB π hroot le_rfl
    rw [tC_w_at_last hd c π hroot, tB_w_at_last hd b π hroot, tA_w_at_last hd a π hroot] at h
    rw [h]; ext <;> dsimp only <;> linarith
  let p1 : Fin (m + 2 * d) := ⟨p.val + 1, by omega⟩
  have hA1' : d ≤ (π p1).val ∧ (π p1).val < d + m := hA1
  have hWp1_y_neg : (s.waypoint π (p.val + 1)).2 < 0 := by
    rw [hwp_p1, htC_const (p.val + 1) le_rfl (by omega), ← hsumA]; dsimp only
    have hsucc := tA_w_succ_of_A a π p1 hA1'
    have hmono := tA_w_mono ha π (by omega : p.val + 2 ≤ m + 2 * d - 1)
    rw [tA_w_at_last hd a π hroot] at hmono
    have ha1_pos : 0 < a ⟨(π p1).val - d, by have := hA1'.2; omega⟩ := ha _
    change tA_w a π (p.val + 2) =
      tA_w a π (p.val + 1) + a ⟨(π p1).val - d, by have := hA1'.2; omega⟩ at hsucc
    linarith
  let Φ : ℕ → ℝ := fun k => (s.waypoint π k).1 + (s.waypoint π k).2
  have hΦ_p_eq : Φ p.val = Φ (p.val + 1) := by
    dsimp only [Φ]
    have hsucc := s.waypoint_succ π p; rw [hst_C] at hsucc
    have h1 := congrArg Prod.fst hsucc; have h2 := congrArg Prod.snd hsucc
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2; linarith
  have hW_p1_y : (s.waypoint π (p.val + 1)).2 = (s.waypoint π p.val).2 - c c_idx := by
    have hsucc := s.waypoint_succ π p; rw [hst_C] at hsucc
    have h2 := congrArg Prod.snd hsucc; simp only [Prod.snd_add] at h2; linarith
  have hb0_lt_Φ0 : b0 < Φ (p.val + 1) := by
    let θ : ℝ := (s.waypoint π p.val).2 / c c_idx
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]; rw [div_le_one hc_pos]; linarith [hW_p1_y, hWp1_y_neg]
    have hy0 : (s.waypoint π p.val + θ • s.steps (π p)).2 = 0 := by
      rw [hst_C]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, θ]
      field_simp [hc_pos.ne']; ring
    have havoid := generalGiantStep_avoid_giant_seg hm hd a b c b0 ha hb hc hb0 hsumA hsumB
      π hroot hsimp p hp_lt hθ0 hθ1
      (fun _ => div_pos hy_pos hc_pos)
      (fun _ => (div_lt_one hc_pos).mpr (by linarith [hW_p1_y, hWp1_y_neg]))
      hy0
    have hx_eq : (s.waypoint π p.val + θ • s.steps (π p)).1 = Φ (p.val + 1) := by
      rw [hst_C]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, θ]
      rw [div_mul_cancel₀ _ hc_pos.ne']; exact hΦ_p_eq
    rw [hx_eq] at havoid
    rcases havoid with hneg | hgt
    · have hWp1_x_ge : b0 ≤ (s.waypoint π (p.val + 1)).1 := by
        rw [hwp_p1, htC_const (p.val + 1) le_rfl (by omega)]; dsimp only
        have htB_le : tB_w b π (p.val + 1) ≤ ∑ q : Fin (d - 1), b q := by
          rw [← tB_w_at_last hd b π hroot]; exact tB_w_mono hb π (by omega)
        linarith
      have hcc : c c_idx ≤ b0 := le_trans (hc_le c_idx) hcmax_b0
      dsimp only [Φ] at hneg; linarith [hW_p1_y, hy_pos, hWp1_x_ge, hcc]
    · exact hgt
  let a1_idx : Fin m := ⟨(π p1).val - d, by have := hA1'.2; omega⟩
  have hst_A1 : s.steps (π p1) = (0, a a1_idx) := by
    change genGiantVec a b c b0 (π p1) = _
    have h1 : (π p1).val ≠ 0 := by have := hA1'.1; omega
    have h2 : ¬ (π p1).val < d := by have := hA1'.1; omega
    simp only [genGiantVec, h1, h2, hA1'.2, ↓reduceDIte, a1_idx]
  have hWp2 : s.waypoint π (p.val + 2) = s.waypoint π (p.val + 1) + (0, a a1_idx) := by
    have h := s.waypoint_succ π p1; rw [hst_A1] at h; exact h
  have hΦ_p2_gt : Φ (p.val + 1) < Φ (p.val + 2) := by
    dsimp only [Φ]; rw [hWp2]; simp only [Prod.fst_add, Prod.snd_add, add_zero]
    linarith [ha a1_idx]
  have hWp2_y_gt : (s.waypoint π (p.val + 1)).2 < (s.waypoint π (p.val + 2)).2 := by
    rw [hWp2]; simp only [Prod.snd_add]; linarith [ha a1_idx]
  have hΦ_last : Φ (m + 2 * d - 1) < Φ (p.val + 1) := by
    dsimp only [Φ]; rw [hwp_last]; simp only [add_zero]; exact hb0_lt_Φ0
  let S_drop : Finset ℕ := (Finset.Icc (p.val + 2) (m + 2 * d - 1)).filter fun k =>
    Φ k ≤ Φ (p.val + 1)
  have hS_ne : S_drop.Nonempty :=
    ⟨m + 2 * d - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hΦ_last.le⟩⟩
  let k1 : ℕ := S_drop.min' hS_ne
  have hk1_mem : k1 ∈ S_drop := Finset.min'_mem S_drop hS_ne
  have hk1_icc : p.val + 2 ≤ k1 ∧ k1 ≤ m + 2 * d - 1 :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hk1_mem).1
  have hk1_le : Φ k1 ≤ Φ (p.val + 1) := (Finset.mem_filter.mp hk1_mem).2
  have hk1_gt_p2 : p.val + 2 < k1 := by
    by_contra hle; have heq : k1 = p.val + 2 := by omega
    rw [heq] at hk1_le; linarith
  let k0 : Fin (m + 2 * d) := ⟨k1 - 1, by omega⟩
  have hk0_ge : p.val + 2 ≤ k0.val := by dsimp only [k0]; omega
  have hk0_lt : k0.val < m + 2 * d - 1 := by dsimp only [k0]; omega
  have hk0_gt : Φ (p.val + 1) < Φ k0.val := by
    by_contra hle; push Not at hle
    have hmem : k0.val ∈ S_drop :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0_ge, by omega⟩, hle⟩
    have hmin := Finset.min'_le S_drop k0.val hmem
    change k1 ≤ k1 - 1 at hmin; omega
  have hk0_type := hnoC_after k0 (by omega) hk0_lt
  have hk0_B : (π k0).val < d := by
    by_contra hge; push Not at hge
    let a_idx : Fin m := ⟨(π k0).val - d, by have := hk0_type.2; omega⟩
    have hst : s.steps (π k0) = (0, a a_idx) := by
      change genGiantVec a b c b0 (π k0) = _
      simp only [genGiantVec, show (π k0).val ≠ 0 by omega, show ¬ (π k0).val < d by omega,
        hk0_type.2, ↓reduceDIte, a_idx]
    have hsucc := s.waypoint_succ π k0
    rw [show k0.val + 1 = k1 by dsimp only [k0]; omega, hst] at hsucc
    have h1 := congrArg Prod.fst hsucc; have h2 := congrArg Prod.snd hsucc
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    have : Φ k1 = Φ k0.val + a a_idx := by dsimp only [Φ]; linarith
    linarith [ha a_idx]
  let b_idx : Fin (d - 1) := ⟨(π k0).val - 1, by omega⟩
  have hb_pos : 0 < b b_idx := hb b_idx
  have hst_B : s.steps (π k0) = (-b b_idx, 0) := by
    change genGiantVec a b c b0 (π k0) = _
    simp only [genGiantVec, show (π k0).val ≠ 0 by omega, hk0_B, ↓reduceDIte, b_idx]
  have hWk1 : s.waypoint π k1 = s.waypoint π k0.val + (-b b_idx, 0) := by
    have h := s.waypoint_succ π k0
    rw [show k0.val + 1 = k1 by dsimp only [k0]; omega, hst_B] at h; exact h
  have hΦ_k1_eq : Φ k1 = Φ k0.val - b b_idx := by
    dsimp only [Φ]; rw [hWk1]; simp only [Prod.fst_add, Prod.snd_add, add_zero]; ring
  have hWk0_y_lo : (s.waypoint π (p.val + 1)).2 < (s.waypoint π k0.val).2 := by
    have hwp_p2 := generalGiantStep_waypoint_eq hm hd a b c b0 ha hb hc hb0 hsumA hsumB π hroot
      (by omega : p.val + 2 ≤ m + 2 * d - 1)
    have hwp_k0 := generalGiantStep_waypoint_eq hm hd a b c b0 ha hb hc hb0 hsumA hsumB π hroot
      (le_of_lt hk0_lt)
    have hmonoA := tA_w_mono ha π hk0_ge
    rw [hwp_k0, htC_const k0.val (by omega) (le_of_lt hk0_lt)]
    rw [hwp_p2, htC_const (p.val + 2) (by omega) (by omega)] at hWp2_y_gt
    dsimp only at hWp2_y_gt ⊢; linarith
  have hWk0_y_hi : (s.waypoint π k0.val).2 < (s.waypoint π p.val).2 := by
    have hwp_k0 := generalGiantStep_waypoint_eq hm hd a b c b0 ha hb hc hb0 hsumA hsumB π hroot
      (le_of_lt hk0_lt)
    rw [hwp_k0, htC_const k0.val (by omega) (le_of_lt hk0_lt)]; dsimp only
    have hmonoA := tA_w_mono ha π (le_of_lt hk0_lt)
    rw [tA_w_at_last hd a π hroot, hsumA] at hmonoA
    linarith [hy_pos]
  let X : Plane := (Φ (p.val + 1) - (s.waypoint π k0.val).2, (s.waypoint π k0.val).2)
  have hX_B : X ∈ s.closedStepSeg π k0 := by
    refine ⟨(Φ k0.val - Φ (p.val + 1)) / b b_idx,
      ⟨div_nonneg (by linarith) hb_pos.le, (div_le_one hb_pos).mpr (by linarith)⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_B]; ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, X, Φ]
      field_simp [hb_pos.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, X]
  have hX_C : X ∈ s.closedStepSeg π p := by
    refine ⟨((s.waypoint π p.val).2 - (s.waypoint π k0.val).2) / c c_idx,
      ⟨div_nonneg (by linarith) hc_pos.le, (div_le_one hc_pos).mpr (by linarith)⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_C]; ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, X]
      rw [div_mul_cancel₀ _ hc_pos.ne']
      have : (s.waypoint π p.val).1 + (s.waypoint π p.val).2 = Φ (p.val + 1) := hΦ_p_eq
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, X]
      field_simp [hc_pos.ne']; ring
  have hinter := ((s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp) p k0
    (by change p.val < k0.val; omega)
  have hmem : X ∈ s.closedStepSeg π p ∩ s.closedStepSeg π k0 := ⟨hX_C, hX_B⟩
  rw [hinter, ite_eq_right (by change k0.val ≠ p.val + 1; omega),
    ite_eq_right (by omega)] at hmem
  exact Set.notMem_empty X hmem

/-! ### Part 2: Weak-Composition First-Gap Decrement Bound -/

/-- Exact ratio `|WeakComp M (r - 1)| / |WeakComp M r| = r / (r + M - 1)` for `1 ≤ M, 1 ≤ r`. -/
private lemma card_weakComp_pred_div {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) :
    (Fintype.card (WeakComp M (r - 1)) : ℝ) / (Fintype.card (WeakComp M r) : ℝ) =
      (r : ℝ) / ((r + M - 1 : ℕ) : ℝ) := by
  rw [card_weakComp M (r - 1) hM, card_weakComp M r hM]
  have hN_pos : (0 : ℝ) < ((r + M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + M - 1)
  have hC_pos : (0 : ℝ) < (Nat.choose (r + M - 1) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
  rw [div_eq_div_iff hC_pos.ne' hN_pos.ne']
  have hid : Nat.choose (r + M - 1) r * r = (r + M - 1) * Nat.choose (r - 1 + M - 1) (r - 1) := by
    have heq1 : r + M - 2 + 1 = r + M - 1 := by omega
    have heq2 : r - 1 + 1 = r := by omega
    have heq3 : r - 1 + M - 1 = r + M - 2 := by omega
    rw [heq3]
    have h2 := Nat.add_one_mul_choose_eq (r + M - 2) (r - 1)
    rw [heq1, heq2] at h2
    linarith
  have hidR : (Nat.choose (r + M - 1) r : ℝ) * (r : ℝ) =
      ((r + M - 1 : ℕ) : ℝ) * (Nat.choose (r - 1 + M - 1) (r - 1) : ℝ) := by exact_mod_cast hid
  linarith

/-- For a fixed gap `q₀ ∈ G ⊆ Fin M`, the probability that a uniform `c : WeakComp M r` satisfies
both `1 ≤ c.val q₀` and `t ≤ ∑ g ∈ G, c.val g` (with `1 ≤ t ≤ r`) is at most
`(r / N) * C((t - 1) + |G| - 1, t - 1) * (r / N) ^ (t - 1)`, where `N = r + M - 1`. -/
lemma weakComp_firstGap_and_subset_ge_prob_le {M r t : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r)
    (G : Finset (Fin M)) (q₀ : Fin M) (hq₀ : q₀ ∈ G) (ht1 : 1 ≤ t) (ht : t ≤ r) :
    ((Finset.univ.filter fun c : WeakComp M r =>
        1 ≤ c.val q₀ ∧ t ≤ ∑ g ∈ G, c.val g).card : ℝ) /
      (Fintype.card (WeakComp M r) : ℝ) ≤
      ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) *
        ((Nat.choose ((t - 1) + G.card - 1) (t - 1) : ℝ) *
          ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) ^ (t - 1)) := by
  classical
  have hG1 : 1 ≤ G.card := Finset.one_le_card.mpr ⟨q₀, hq₀⟩
  let A : Finset (WeakComp M r) :=
    Finset.univ.filter fun c => 1 ≤ c.val q₀ ∧ t ≤ ∑ g ∈ G, c.val g
  let B : Finset (WeakComp M (r - 1)) :=
    Finset.univ.filter fun c' => t - 1 ≤ ∑ g ∈ G, c'.val g
  let inc : WeakComp M (r - 1) → WeakComp M r := fun c' =>
    ⟨fun q => if q = q₀ then c'.val q + 1 else c'.val q, by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin M))
        (fun q => if q = q₀ then c'.val q + 1 else c'.val q) (Finset.mem_univ q₀)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin M)) c'.val (Finset.mem_univ q₀)
      have her : ∑ x ∈ Finset.univ.erase q₀, (if x = q₀ then c'.val x + 1 else c'.val x) =
          ∑ x ∈ Finset.univ.erase q₀, c'.val x :=
        Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
      simp only [↓reduceIte] at h1
      rw [her] at h1
      have hsum := c'.sum_eq
      omega⟩
  have hsub : A ⊆ B.image inc := by
    intro c hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨hc1, hsumG⟩
    let c' : WeakComp M (r - 1) :=
      ⟨fun q => if q = q₀ then c.val q - 1 else c.val q, by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin M))
          (fun q => if q = q₀ then c.val q - 1 else c.val q) (Finset.mem_univ q₀)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin M)) c.val (Finset.mem_univ q₀)
        have her : ∑ x ∈ Finset.univ.erase q₀, (if x = q₀ then c.val x - 1 else c.val x) =
            ∑ x ∈ Finset.univ.erase q₀, c.val x :=
          Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
        simp only [↓reduceIte] at h1
        rw [her] at h1
        have hsum := c.sum_eq
        omega⟩
    have hc'B : c' ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := Finset.add_sum_erase G c'.val hq₀
      have h2 := Finset.add_sum_erase G c.val hq₀
      have her : ∑ x ∈ G.erase q₀, c'.val x = ∑ x ∈ G.erase q₀, c.val x :=
        Finset.sum_congr rfl fun x hx => by
          dsimp only [c']; exact ite_eq_right (Finset.ne_of_mem_erase hx)
      have hq : c'.val q₀ = c.val q₀ - 1 := by dsimp only [c']; simp
      rw [hq, her] at h1; omega
    refine Finset.mem_image.mpr ⟨c', hc'B, ?_⟩
    apply WeakComp.ext; funext q
    dsimp only [inc, c']
    by_cases hqq : q = q₀
    · subst hqq; simp; omega
    · simp [hqq]
  have hcard_le : (A.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hWr_pos : (0 : ℝ) < (Fintype.card (WeakComp M r) : ℝ) := by
    rw [card_weakComp M r hM]; exact_mod_cast Nat.choose_pos (by omega : r ≤ r + M - 1)
  have hWpred_pos : (0 : ℝ) < (Fintype.card (WeakComp M (r - 1)) : ℝ) := by
    rw [card_weakComp M (r - 1) hM]
    exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ r - 1 + M - 1)
  have hsplit : (B.card : ℝ) / (Fintype.card (WeakComp M r) : ℝ) =
      ((Fintype.card (WeakComp M (r - 1)) : ℝ) / (Fintype.card (WeakComp M r) : ℝ)) *
        ((B.card : ℝ) / (Fintype.card (WeakComp M (r - 1)) : ℝ)) := by
    field_simp [hWr_pos.ne', hWpred_pos.ne']
  have hB_prob : (B.card : ℝ) / (Fintype.card (WeakComp M (r - 1)) : ℝ) ≤
      (Nat.choose ((t - 1) + G.card - 1) (t - 1) : ℝ) *
        ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) ^ (t - 1) := by
    have htail := weakComp_subset_ge_prob_le (M := M) (r := r - 1) (t := t - 1)
      hM G hG1 (by omega)
    have hfrac_le : ((r - 1 : ℕ) : ℝ) / ((r - 1 + M - 1 : ℕ) : ℝ) ≤
        (r : ℝ) / ((r + M - 1 : ℕ) : ℝ) := by
      by_cases hr1 : r = 1
      · subst hr1; simp only [Nat.sub_self, Nat.cast_zero, zero_div]; positivity
      · have hd1 : (0 : ℝ) < ((r - 1 + M - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < r - 1 + M - 1)
        have hd2 : (0 : ℝ) < ((r + M - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < r + M - 1)
        rw [div_le_div_iff₀ hd1 hd2]
        have hnat : (r - 1) * (r + M - 1) ≤ r * (r - 1 + M - 1) := by
          have h1 : r = (r - 1) + 1 := by omega
          have h2 : r + M - 1 = (r - 1 + M - 1) + 1 := by omega
          have h3 : r - 1 ≤ r - 1 + M - 1 := by omega
          nlinarith
        exact_mod_cast hnat
    have hpow := pow_le_pow_left₀ (by positivity) hfrac_le (t - 1)
    exact le_trans htail (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
  calc (A.card : ℝ) / (Fintype.card (WeakComp M r) : ℝ)
      ≤ (B.card : ℝ) / (Fintype.card (WeakComp M r) : ℝ) :=
        div_le_div_of_nonneg_right hcard_le hWr_pos.le
    _ = ((r : ℝ) / ((r + M - 1 : ℕ) : ℝ)) *
          ((B.card : ℝ) / (Fintype.card (WeakComp M (r - 1)) : ℝ)) := by
        rw [hsplit, card_weakComp_pred_div hM hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left hB_prob (by positivity)

/-! ### Part 3: Tight Linear End-Spill Bound (`O(L · r / N)`) -/

open Classical in
/-- **Tight General-Weight End-Spill Bound**: Under the same hypotheses as
`generalGiantStep_caseA_pos_spill_prob_le` with `ρ' := 2 * e * (L + 2) * (r / N) < 1`,
the total probability of Case A+ simple walks with `s ≥ 1` post-`C_last` `A`-steps is at most
`(1 / (m + d)) * (L * (r / N) + (L + 1) * (r / N) * ρ' / (1 - ρ'))` — strictly **linear** in
`L * (r / N)` instead of quadratic `L^2 * (r / N)`. -/
theorem generalGiantStep_caseA_pos_spill_prob_le_tight {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_min b_max c_max : ℝ} (hamin : 0 < a_min) (hbmax : 0 < b_max)
    (ha_ge : ∀ i, a_min ≤ a i) (hb_le : ∀ j, b j ≤ b_max) (hc_le : ∀ k, c k ≤ c_max)
    (hcmax_b0 : c_max ≤ b0)
    (hρ'_lt1 : 2 * Real.exp 1 * ((Nat.floor (b_max / a_min) : ℝ) + 2) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) < 1) :
    let L : ℕ := Nat.floor (b_max / a_min)
    let r : ℝ := (d : ℝ) - 1
    let N : ℝ := ((m + 2 * d - 1 : ℕ) : ℝ)
    let ρ' : ℝ := 2 * Real.exp 1 * ((L : ℝ) + 2) * (r / N)
    ((Finset.univ.filter fun π : RootedPerm m d hd =>
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
      IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
      1 ≤ m - countA π.val ((cLast hd π.val).val + 1)).card : ℝ) /
      (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
    (1 / ((m + d : ℕ) : ℝ)) *
      ((L : ℝ) * (r / N) + ((L : ℝ) + 1) * (r / N) * ρ' / (1 - ρ')) := by
  classical
  intro L r N ρ'
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < m + 2 * d - 1)
  have hr_pos : 0 < r := by
    dsimp only [r]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hρ'_nn : 0 ≤ ρ' := by dsimp only [ρ']; positivity
  have h1ρ'_pos : 0 < 1 - ρ' := by linarith
  have hW_pos_R : (0 : ℝ) < (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
    rw [card_weakComp (m + d + 1) (d - 1) (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ (d - 1) + (m + d + 1) - 1)
  have hN_eq : ((d - 1 + (m + d + 1) - 1 : ℕ) : ℝ) = N := by dsimp only [N]; congr 1; omega
  have hr_eq : ((d - 1 : ℕ) : ℝ) = r := by
    dsimp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
  let pSpill : ℕ → ℝ := fun s =>
    if s ≤ L then r / N else (r / N) * ρ' ^ (s / (L + 1))
  -- Per-slice bound for each `s ∈ [1, m]`
  have hslice : ∀ s ∈ Finset.Icc 1 m,
      ((Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        m - countA π.val ((cLast hd π.val).val + 1) = s).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
      (1 / ((m + d : ℕ) : ℝ)) * pSpill s := by
    intro s hsIcc
    rcases Finset.mem_Icc.mp hsIcc with ⟨hs1, hsm⟩
    let G_s : Finset (Fin (m + d + 1)) :=
      Finset.univ.filter fun g => m + d - s ≤ g.val
    let q₀ : Fin (m + d + 1) := ⟨m + d - s, by omega⟩
    have hq₀_mem : q₀ ∈ G_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hGs_card : G_s.card = s + 1 := by
      trans (Finset.Ico (m + d - s) (m + d + 1)).card
      · refine Finset.card_bij (fun g _ => g.val)
          (fun g hg => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hg).2, g.isLt⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun x hx => by
            rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
            exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      · rw [Nat.card_Ico]; omega
    let t_s : ℕ := Nat.floor (((s : ℝ) * a_min) / b_max) + 1
    let BadW_s : Finset (WeakComp (m + d + 1) (d - 1)) :=
      Finset.univ.filter fun g => 1 ≤ g.val q₀ ∧ t_s ≤ ∑ q ∈ G_s, g.val q
    let Qs : Equiv.Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) ×
        Equiv.Perm (Fin (d - 1)) → Prop := fun x =>
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk
        (buildRootedPerm hd x).val ∧
      IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB (buildRootedPerm hd x) ∧
      m - countA (buildRootedPerm hd x).val ((cLast hd (buildRootedPerm hd x).val).val + 1) = s
    have hcard_eq :
        (Finset.univ.filter fun π : RootedPerm m d hd =>
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
          IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast hd π.val).val + 1) = s).card =
        (Finset.univ.filter Qs).card := by
      refine Finset.card_bij (fun π _ => (rootedFiberEquiv hd).symm π)
        (fun π hπ => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hπ_eq : π = buildRootedPerm hd ((rootedFiberEquiv hd).symm π) :=
            ((rootedFiberEquiv hd).apply_symm_apply π).symm
          have hc := (Finset.mem_filter.mp hπ).2; rwa [hπ_eq] at hc)
        (fun _ _ _ _ h => (rootedFiberEquiv hd).symm.injective h)
        (fun x hx => ⟨buildRootedPerm hd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2⟩, (rootedFiberEquiv hd).symm_apply_apply x⟩)
    let CaseA_s : Finset (Equiv.Perm (Fin (m + d))) :=
      Finset.univ.filter fun σ => IsCaseAPosAC_w hd a c σ ∧ sPostAC hd σ = s
    have hsub : Finset.univ.filter Qs ⊆
        CaseA_s ×ˢ (BadW_s ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (d - 1))))) := by
      intro ⟨σ, g, τ⟩ hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hsimp, hpos, hs_eq⟩
      have hposAC := isCaseAPosAC_w_of_buildRootedPerm hm hd ha hb hc hb0 hsumA hsumB σ g τ hpos
      have hsAC : sPostAC hd σ = s := by
        rw [← (buildRootedPerm_sPost_tPost hd σ g τ).1]; exact hs_eq
      have hy_last : 0 < ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint
          (buildRootedPerm hd (σ, g, τ)).val (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val).2 :=
        hpos (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val
          (le_of_lt (cFirst_lt_cLast hd _)) le_rfl
      have hspill := generalGiantStep_caseA_pos_endSpill hm hd ha hb hc hb0 hsumA hsumB
        hamin hbmax ha_ge hb_le hc_le hcmax_b0 _ (buildRootedPerm hd (σ, g, τ)).property
        hsimp hy_last (by omega)
      rw [hs_eq] at hspill
      have hcl_val : (acCLast hd σ).val = m + d - 1 - s := by
        unfold sPostAC at hsAC; have := (acCLast hd σ).isLt; omega
      have htailB : (d - 1) - countB (buildRootedPerm hd (σ, g, τ)).val
          (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val = ∑ q ∈ G_s, g.val q := by
        rw [(buildRootedPerm_sPost_tPost hd σ g τ).2]
        congr 1; ext q; simp only [G_s, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [htailB] at hspill
      -- First-gap non-empty: `1 ≤ g.val q₀`!
      have hq0_pos : 1 ≤ g.val q₀ := by
        by_contra h0; push Not at h0
        have hg0 : g.val q₀ = 0 := by omega
        let k_next : Fin (m + d) := ⟨(acCLast hd σ).val + 1, by omega⟩
        have hpos_next : (posAC hd g k_next).val =
            (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val + 1 := by
          have ⟨_, hcl⟩ := buildRootedPerm_cFirst_cLast hd σ g τ
          rw [hcl]; unfold posAC
          have hgs : gapSum g k_next.val = gapSum g (acCLast hd σ).val + g.val q₀ := by
            unfold gapSum
            have hfil : (Finset.univ.filter fun q : Fin (m + d + 1) => q.val ≤ k_next.val) =
                insert q₀ (Finset.univ.filter fun q : Fin (m + d + 1) =>
                  q.val ≤ (acCLast hd σ).val) := by
              ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, k_next, q₀]
              omega
            rw [hfil, Finset.sum_insert (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, q₀]; omega)]
            ring
          dsimp only [k_next] at hgs ⊢; omega
        have hp1_lt : (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val + 1 < m + 2 * d - 1 := by
          rw [← hpos_next]; exact (posAC hd g k_next).isLt
        have hstep_next : (buildRootedPerm hd (σ, g, τ)).val
            ⟨(cLast hd (buildRootedPerm hd (σ, g, τ)).val).val + 1, by omega⟩ =
            ⟨d + (σ k_next).val, by have := (σ k_next).isLt; omega⟩ := by
          have h1 := buildRootedPerm_posAC hd σ g τ k_next
          have heq : (⟨(cLast hd (buildRootedPerm hd (σ, g, τ)).val).val + 1, by omega⟩ :
              Fin (m + 2 * d)) = ⟨(posAC hd g k_next).val, by omega⟩ := Fin.ext hpos_next.symm
          rw [heq]; exact h1
        have hA_next : d ≤ ((buildRootedPerm hd (σ, g, τ)).val
            ⟨(cLast hd (buildRootedPerm hd (σ, g, τ)).val).val + 1, by omega⟩).val ∧
            ((buildRootedPerm hd (σ, g, τ)).val
              ⟨(cLast hd (buildRootedPerm hd (σ, g, τ)).val).val + 1, by omega⟩).val < d + m := by
          rw [hstep_next]; dsimp only
          have hlt_m : (σ k_next).val < m := by
            by_contra hge; push Not at hge
            have hle := Finset.le_max' (acCPosSet σ) k_next
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
            change k_next.val ≤ (acCLast hd σ).val at hle
            dsimp only [k_next] at hle; omega
          exact ⟨by omega, by omega⟩
        exact generalGiantStep_caseA_pos_endSpill_firstGap hm hd ha hb hc hb0 hsumA hsumB
          hc_le hcmax_b0 _ (buildRootedPerm hd (σ, g, τ)).property hsimp hy_last hp1_lt hA_next
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposAC, hsAC⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0_pos, hspill⟩, Finset.mem_univ _⟩⟩
    have hcard_le : (Finset.univ.filter Qs).card ≤
        CaseA_s.card * BadW_s.card * Nat.factorial (d - 1) := by
      calc (Finset.univ.filter Qs).card
          ≤ (CaseA_s ×ˢ (BadW_s ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (d - 1)))))).card :=
            Finset.card_le_card hsub
        _ = CaseA_s.card * BadW_s.card * Nat.factorial (d - 1) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_perm,
              Fintype.card_fin]; ring
    have hCaseA_le : (CaseA_s.card : ℝ) / (Nat.factorial (m + d) : ℝ) ≤
        1 / ((m + d : ℕ) : ℝ) := by
      have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d)
      have hfac_pos : (0 : ℝ) < (Nat.factorial (m + d) : ℝ) := by positivity
      rw [div_le_div_iff₀ hfac_pos hmd_pos, one_mul]
      exact_mod_cast card_perm_caseA_pos_w_le hd ha hsumA s
    -- Bound `|BadW_s| / |WeakComp| ≤ pSpill s` via `weakComp_firstGap_and_subset_ge_prob_le`
    have hBad_le : (BadW_s.card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
        pSpill s := by
      dsimp only [pSpill]
      split_ifs with hsL
      · have hsub1 : BadW_s ⊆ Finset.univ.filter fun g : WeakComp (m + d + 1) (d - 1) =>
            1 ≤ g.val q₀ ∧ 1 ≤ ∑ q ∈ G_s, g.val q := fun g hg => by
          rcases (Finset.mem_filter.mp hg).2 with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, le_trans (by omega : 1 ≤ t_s) h2⟩
        have htail1 := weakComp_firstGap_and_subset_ge_prob_le (M := m + d + 1) (r := d - 1)
          (t := 1) (by omega) (by omega) G_s q₀ hq₀_mem le_rfl (by omega)
        rw [hN_eq, hr_eq] at htail1
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at htail1
        exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub1)
          hW_pos_R.le) htail1
      · let k_s : ℕ := s / (L + 1)
        have hk1 : 1 ≤ k_s := Nat.div_pos (by omega) (by omega)
        have hq_le_ts : k_s + 1 ≤ t_s := by
          dsimp only [k_s, t_s]
          have hL_gt : b_max / a_min < (L : ℝ) + 1 := Nat.lt_floor_add_one _
          have h1 : (s / (L + 1) : ℕ) * (L + 1) ≤ s := Nat.div_mul_le_self s (L + 1)
          have h1_R : ((s / (L + 1) : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ (s : ℝ) := by exact_mod_cast h1
          have h2 : ((s / (L + 1) : ℕ) : ℝ) ≤ ((s : ℝ) * a_min) / b_max := by
            rw [le_div_iff₀ hbmax]
            have h3 : b_max < ((L : ℝ) + 1) * a_min := by rwa [div_lt_iff₀ hamin] at hL_gt
            nlinarith [Nat.cast_nonneg (α := ℝ) (s / (L + 1))]
          have h3 : s / (L + 1) ≤ Nat.floor (((s : ℝ) * a_min) / b_max) := Nat.le_floor h2
          omega
        by_cases hq_gt : d - 1 < k_s + 1
        · have hemp : BadW_s = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro g hg
            have h1 := (Finset.mem_filter.mp hg).2.2
            have h2 : ∑ q ∈ G_s, g.val q ≤ d - 1 := by
              calc ∑ q ∈ G_s, g.val q ≤ ∑ q : Fin (m + d + 1), g.val q :=
                    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
                _ = d - 1 := g.sum_eq
            omega
          rw [hemp]; simp only [Finset.card_empty, CharP.cast_eq_zero, zero_div]; positivity
        · have hsub_q : BadW_s ⊆ Finset.univ.filter fun g : WeakComp (m + d + 1) (d - 1) =>
              1 ≤ g.val q₀ ∧ k_s + 1 ≤ ∑ q ∈ G_s, g.val q := fun g hg => by
            rcases (Finset.mem_filter.mp hg).2 with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, le_trans hq_le_ts h2⟩
          have htail_q := weakComp_firstGap_and_subset_ge_prob_le (M := m + d + 1) (r := d - 1)
            (t := k_s + 1) (by omega) (by omega) G_s q₀ hq₀_mem (by omega) (by omega)
          rw [Nat.add_sub_cancel, hGs_card, hN_eq, hr_eq] at htail_q
          have hch_le : (Nat.choose (k_s + (s + 1) - 1) k_s : ℝ) ≤
              (2 * Real.exp 1 * ((L : ℝ) + 2)) ^ k_s := by
            have hexp := choose_add_sub_one_le_exp_pow hk1 (by omega : 1 ≤ s + 1)
            have hdiv_le : ((s + 1 : ℕ) : ℝ) / (k_s : ℝ) ≤ 2 * ((L : ℝ) + 1) + 1 := by
              have hk_pos : (0 : ℝ) < (k_s : ℝ) := by exact_mod_cast (by omega : 0 < k_s)
              rw [div_le_iff₀ hk_pos]
              have hlt : s < (k_s + 1) * (L + 1) := by
                dsimp only [k_s]
                have := Nat.lt_div_mul_add (a := s) (b := L + 1) (by omega)
                linarith
              have hle_nat : s + 1 ≤ (2 * k_s) * (L + 1) := by
                have h2k : k_s + 1 ≤ 2 * k_s := by omega
                have := Nat.mul_le_mul_right (L + 1) h2k
                omega
              have hle_R : ((s + 1 : ℕ) : ℝ) ≤ ((2 * k_s * (L + 1) : ℕ) : ℝ) := by
                exact_mod_cast hle_nat
              push_cast at hle_R ⊢; nlinarith [hk_pos]
            have hbase_le : Real.exp 1 * (1 + ((s + 1 : ℕ) : ℝ) / (k_s : ℝ)) ≤
                2 * Real.exp 1 * ((L : ℝ) + 2) := by
              have h1 : 1 + ((s + 1 : ℕ) : ℝ) / (k_s : ℝ) ≤ 2 * ((L : ℝ) + 2) := by linarith
              nlinarith [Real.exp_pos 1]
            exact le_trans hexp (pow_le_pow_left₀ (by positivity) hbase_le k_s)
          have hmul_le : (Nat.choose (k_s + (s + 1) - 1) k_s : ℝ) * (r / N) ^ k_s ≤ ρ' ^ k_s := by
            calc _ ≤ (2 * Real.exp 1 * ((L : ℝ) + 2)) ^ k_s * (r / N) ^ k_s :=
                  mul_le_mul_of_nonneg_right hch_le (by positivity)
              _ = ρ' ^ k_s := by dsimp only [ρ']; rw [← mul_pow]
          exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_q)
            hW_pos_R.le) (le_trans htail_q (mul_le_mul_of_nonneg_left hmul_le (by positivity)))
    have hfac_eq : (Nat.factorial (m + 2 * d - 1) : ℝ) =
        (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      have hcard_f : Fintype.card (RootedPerm m d hd) =
          Nat.factorial (m + d) * Fintype.card (WeakComp (m + d + 1) (d - 1)) *
            Nat.factorial (d - 1) := by
        rw [Fintype.card_congr (rootedFiberEquiv hd).symm, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; ring
      rw [card_rootedPerm] at hcard_f
      have : (Nat.factorial (m + 2 * d - 1) : ℝ) =
          ((Nat.factorial (m + d) * Fintype.card (WeakComp (m + d + 1) (d - 1)) *
            Nat.factorial (d - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_f
      push_cast at this; linarith
    rw [hcard_eq, hfac_eq]
    have hR : ((Finset.univ.filter Qs).card : ℝ) ≤
        (CaseA_s.card : ℝ) * (BadW_s.card : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
      exact_mod_cast hcard_le
    have hfac_d1 : (0 : ℝ) < (Nat.factorial (d - 1) : ℝ) := by positivity
    calc ((Finset.univ.filter Qs).card : ℝ) /
          ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ))
        ≤ ((CaseA_s.card : ℝ) * (BadW_s.card : ℝ) * (Nat.factorial (d - 1) : ℝ)) /
          ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) :=
          div_le_div_of_nonneg_right hR (by positivity)
      _ = ((CaseA_s.card : ℝ) / (Nat.factorial (m + d) : ℝ)) *
          ((BadW_s.card : ℝ) / (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) := by
          field_simp [hfac_d1.ne', hW_pos_R.ne']
      _ ≤ (1 / ((m + d : ℕ) : ℝ)) * pSpill s :=
          mul_le_mul hCaseA_le hBad_le (by positivity) (by positivity)
  -- Partition `s ≥ 1` into `s ∈ Finset.Icc 1 m` and sum `pSpill s`
  have hpart :
      (Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        1 ≤ m - countA π.val ((cLast hd π.val).val + 1)).card ≤
      ∑ s ∈ Finset.Icc 1 m,
        (Finset.univ.filter fun π : RootedPerm m d hd =>
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
          IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast hd π.val).val + 1) = s).card := by
    have hsub : (Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        1 ≤ m - countA π.val ((cLast hd π.val).val + 1)) ⊆
        (Finset.Icc 1 m).biUnion (fun s => Finset.univ.filter fun π : RootedPerm m d hd =>
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
          IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast hd π.val).val + 1) = s) := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_biUnion.mpr ⟨m - countA π.val ((cLast hd π.val).val + 1),
        Finset.mem_Icc.mpr ⟨h3, Nat.sub_le _ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, rfl⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hsum_le :
      ((Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        1 ≤ m - countA π.val ((cLast hd π.val).val + 1)).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
      (1 / ((m + d : ℕ) : ℝ)) * ∑ s ∈ Finset.Icc 1 m, pSpill s := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 2 * d - 1) : ℝ) := by positivity
    calc _ ≤ (∑ s ∈ Finset.Icc 1 m,
              ((Finset.univ.filter fun π : RootedPerm m d hd =>
                (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
                IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
                m - countA π.val ((cLast hd π.val).val + 1) = s).card : ℝ)) /
              (Nat.factorial (m + 2 * d - 1) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hpart) hfac_pos.le
      _ = ∑ s ∈ Finset.Icc 1 m,
            ((Finset.univ.filter fun π : RootedPerm m d hd =>
              (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
              IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
              m - countA π.val ((cLast hd π.val).val + 1) = s).card : ℝ) /
            (Nat.factorial (m + 2 * d - 1) : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ s ∈ Finset.Icc 1 m, (1 / ((m + d : ℕ) : ℝ)) * pSpill s := Finset.sum_le_sum hslice
      _ = _ := (Finset.mul_sum _ _ _).symm
  -- Bound `∑ s ∈ [1, m], pSpill s ≤ L * (r / N) + (L + 1) * (r / N) * ρ' / (1 - ρ')`
  have hpSpill_sum : ∑ s ∈ Finset.Icc 1 m, pSpill s ≤
      (L : ℝ) * (r / N) + ((L : ℝ) + 1) * (r / N) * ρ' / (1 - ρ') := by
    let S_low := (Finset.Icc 1 m).filter (· ≤ L)
    let S_high := (Finset.Icc 1 m).filter (fun s => ¬ s ≤ L)
    have hsplit : ∑ s ∈ Finset.Icc 1 m, pSpill s =
        ∑ s ∈ S_low, pSpill s + ∑ s ∈ S_high, pSpill s :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (· ≤ L) pSpill).symm
    have hlow : ∑ s ∈ S_low, pSpill s ≤ (L : ℝ) * (r / N) := by
      calc ∑ s ∈ S_low, pSpill s
          = ∑ _s ∈ S_low, (r / N) :=
            Finset.sum_congr rfl fun s hs => by
              dsimp only [pSpill]; exact ite_eq_left (Finset.mem_filter.mp hs).2
        _ = (S_low.card : ℝ) * (r / N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (r / N) := by
            have hsub : S_low ⊆ Finset.Icc 1 L := fun s hs => by
              rcases Finset.mem_filter.mp hs with ⟨hI, hL⟩
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hL⟩
            have hc : S_low.card ≤ L :=
              le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    have hhigh : ∑ s ∈ S_high, pSpill s ≤ ((L : ℝ) + 1) * (r / N) * ρ' / (1 - ρ') := by
      let K : ℕ := m / (L + 1) + 1
      have hsub_blocks : S_high ⊆ (Finset.Icc 1 K).biUnion
          (fun k => Finset.Ico (k * (L + 1)) ((k + 1) * (L + 1))) := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hI, hgt⟩
        have hsm := (Finset.mem_Icc.mp hI).2
        have hk1 : 1 ≤ s / (L + 1) := Nat.div_pos (by omega) (by omega)
        have hkK : s / (L + 1) ≤ K := Nat.le_succ_of_le (Nat.div_le_div_right hsm)
        refine Finset.mem_biUnion.mpr ⟨s / (L + 1), Finset.mem_Icc.mpr ⟨hk1, hkK⟩,
          Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self s (L + 1), ?_⟩⟩
        have := Nat.lt_div_mul_add (a := s) (b := L + 1) (by omega)
        linarith
      have hblock_sum : ∑ k ∈ Finset.Icc 1 K,
          ∑ s ∈ Finset.Ico (k * (L + 1)) ((k + 1) * (L + 1)), (r / N) * ρ' ^ (s / (L + 1)) =
          ((L : ℝ) + 1) * (r / N) * ∑ k ∈ Finset.Icc 1 K, ρ' ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hconst : ∀ s ∈ Finset.Ico (k * (L + 1)) ((k + 1) * (L + 1)),
            (r / N) * ρ' ^ (s / (L + 1)) = (r / N) * ρ' ^ k := fun s hs => by
          rcases Finset.mem_Ico.mp hs with ⟨h1, h2⟩
          have hdiv : s / (L + 1) = k := by
            apply Nat.div_eq_of_lt_le
            · exact h1
            · exact h2
          rw [hdiv]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico,
          show (k + 1) * (L + 1) - k * (L + 1) = L + 1 by
            rw [add_mul, one_mul, Nat.add_sub_cancel_left], nsmul_eq_mul]
        push_cast; ring
      have hgeom : ∑ k ∈ Finset.Icc 1 K, ρ' ^ k ≤ ρ' / (1 - ρ') := by
        have hmul : (1 - ρ') * ∑ k ∈ Finset.Icc 1 K, ρ' ^ k = ρ' - ρ' ^ (K + 1) := by
          have h1 : ∑ k ∈ Finset.Icc 1 K, ρ' ^ k =
              ρ' * ∑ j ∈ Finset.range K, ρ' ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k - 1)
              (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              (fun k₁ hk₁ k₂ hk₂ h => by
                have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
              (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
                have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel j 1⟩)
              (fun k hk => by
                have h1 := (Finset.mem_Icc.mp hk).1
                rw [← pow_succ', Nat.sub_add_cancel h1])
          rw [h1, show (1 - ρ') * (ρ' * ∑ j ∈ Finset.range K, ρ' ^ j) =
              ρ' * ((∑ j ∈ Finset.range K, ρ' ^ j) * (1 - ρ')) by ring]
          have hgs := geom_sum_mul_neg ρ' K
          rw [hgs]; ring
        rw [le_div_iff₀ h1ρ'_pos, mul_comm, hmul]
        linarith [pow_nonneg hρ'_nn (K + 1)]
      calc ∑ s ∈ S_high, pSpill s
          = ∑ s ∈ S_high, (r / N) * ρ' ^ (s / (L + 1)) :=
            Finset.sum_congr rfl fun s hs => by
              dsimp only [pSpill]; exact ite_eq_right (Finset.mem_filter.mp hs).2
        _ ≤ ∑ s ∈ (Finset.Icc 1 K).biUnion
              (fun k => Finset.Ico (k * (L + 1)) ((k + 1) * (L + 1))),
              (r / N) * ρ' ^ (s / (L + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_blocks (fun _ _ _ => by positivity)
        _ = ∑ k ∈ Finset.Icc 1 K,
              ∑ s ∈ Finset.Ico (k * (L + 1)) ((k + 1) * (L + 1)),
              (r / N) * ρ' ^ (s / (L + 1)) := by
            refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => ?_
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro s hs1 hs2
            rcases Finset.mem_Ico.mp hs1 with ⟨a1, b1⟩
            rcases Finset.mem_Ico.mp hs2 with ⟨a2, b2⟩
            have h1 : s / (L + 1) = k₁ := Nat.div_eq_of_lt_le a1 b1
            have h2 : s / (L + 1) = k₂ := Nat.div_eq_of_lt_le a2 b2
            exact hne (h1.symm.trans h2)
        _ = ((L : ℝ) + 1) * (r / N) * ∑ k ∈ Finset.Icc 1 K, ρ' ^ k := hblock_sum
        _ ≤ ((L : ℝ) + 1) * (r / N) * (ρ' / (1 - ρ')) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = ((L : ℝ) + 1) * (r / N) * ρ' / (1 - ρ') := by ring
    linarith
  exact le_trans hsum_le (mul_le_mul_of_nonneg_left hpSpill_sum (by positivity))

/-! ### Part 4: Clean Polylog-Band Helpers (Spread Bounds, Case B Decay, 3 Regimes) -/

/-- Spread bounds from `x i₁ ≤ R * x i₂` for all `i₁, i₂`. -/
private lemma polylog_spread_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {R : ℝ}
    (hR : 1 ≤ R) (x : ι → ℝ) (_hx : ∀ i, 0 < x i) (hsp : ∀ i₁ i₂, x i₁ ≤ R * x i₂) :
    ∀ i, (∑ j, x j) / (R * (Fintype.card ι : ℝ)) ≤ x i ∧
      x i ≤ (R * ∑ j, x j) / (Fintype.card ι : ℝ) := by
  intro i
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hR_pos : 0 < R := by linarith
  constructor
  · rw [div_le_iff₀ (mul_pos hR_pos hcard_pos)]
    calc ∑ j, x j ≤ ∑ _j : ι, R * x i := Finset.sum_le_sum fun j _ => hsp j i
      _ = (Fintype.card ι : ℝ) * (R * x i) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = x i * (R * (Fintype.card ι : ℝ)) := by ring
  · rw [le_div_iff₀ hcard_pos]
    calc x i * (Fintype.card ι : ℝ) = ∑ _j : ι, x i := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j, R * x j := Finset.sum_le_sum fun j _ => hsp i j
      _ = R * ∑ j, x j := (Finset.mul_sum _ _ _).symm

/-- Case B decay: under `δ > 1 / (R * d)`, `δ ≤ 1 / (4 * R^2 * √d)`, `20 * log(n + 2) ≤ √d`,
and `98 * R^4 * d ≤ m`, the Case B bound is `≤ 1 / (16 * n^2)`. -/
private lemma polylog_caseB_decay {m d : ℕ} {R δ : ℝ} (hd80 : 80 ≤ d) (hR : 1 ≤ R)
    (hm_ge : 98 * R ^ 4 * (d : ℝ) ≤ (m : ℝ))
    (hδ_gt : 1 / (R * (d : ℝ)) < δ)
    (hδ_sq : δ ≤ 1 / (8 * R ^ 2 * Real.sqrt (d : ℝ)))
    (hlog : 20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ Real.sqrt (d : ℝ)) :
    let tStar : ℕ := Nat.floor (((d : ℝ) - 1) / (R ^ 2 * δ * (d : ℝ))) + 1
    let gMax : ℕ := Nat.ceil (R * δ * (m : ℝ)) + Nat.ceil (R * δ * (d : ℝ)) - 1
    2 * (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar ≤
      1 / (16 * ((m + 2 * d : ℕ) : ℝ) ^ 2) := by
  intro tStar gMax
  have hR_pos : 0 < R := by linarith
  have hR2_ge1 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR4_ge1 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd80_R : (80 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd80
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_gt
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hm_ge98 : 98 * d ≤ m := by
    have : 98 * (d : ℝ) ≤ (m : ℝ) := by nlinarith only [hm_ge, hR4_ge1, hd_pos]
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < ((m + 2 * d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < m + 2 * d - 1)
  have hN_ge_m : (m : ℝ) ≤ ((m + 2 * d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m ≤ m + 2 * d - 1)
  have htStar_ge : 1 / (2 * R ^ 2 * δ) ≤ (tStar : ℝ) := by
    have hfl : ((d : ℝ) - 1) / (R ^ 2 * δ * (d : ℝ)) ≤ (tStar : ℝ) := by
      dsimp only [tStar]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
    have hhalf : 1 / (2 * R ^ 2 * δ) ≤ ((d : ℝ) - 1) / (R ^ 2 * δ * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < R ^ 2 * δ := by positivity
      nlinarith only [hd80_R, hpos]
    linarith
  have htStar_pos : (0 : ℝ) < (tStar : ℝ) := lt_of_lt_of_le (by positivity) htStar_ge
  have htStar_ge_40log : 40 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ (tStar : ℝ) := by
    have h1 : 2 * Real.sqrt (d : ℝ) ≤ 1 / (2 * R ^ 2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      have hm1 := mul_le_mul_of_nonneg_left hδ_sq
        (by positivity : 0 ≤ 8 * R ^ 2 * Real.sqrt (d : ℝ))
      have hrew : 8 * R ^ 2 * Real.sqrt (d : ℝ) * (1 / (8 * R ^ 2 * Real.sqrt (d : ℝ))) = 1 := by
        field_simp [hR_pos.ne', hsd_pos.ne']
      linarith
    linarith
  have hgMax_le : (gMax : ℝ) ≤ 3 * R * δ * (m : ℝ) := by
    have h1 : (Nat.ceil (R * δ * (m : ℝ)) : ℝ) < R * δ * (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (Nat.ceil (R * δ * (d : ℝ)) : ℝ) < R * δ * (d : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hRd_ge1 : 1 ≤ R * δ * (d : ℝ) := by
      have hm1 := mul_lt_mul_of_pos_left hδ_gt (by positivity : 0 < R * (d : ℝ))
      have hrew : R * (d : ℝ) * (1 / (R * (d : ℝ))) = 1 := by field_simp [hR_pos.ne', hd_pos.ne']
      linarith
    have hd_le_m : (d : ℝ) ≤ (m : ℝ) / 98 := by
      have : 98 * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge98
      linarith
    have hg_nat : (gMax : ℝ) ≤
        (Nat.ceil (R * δ * (m : ℝ)) : ℝ) + (Nat.ceil (R * δ * (d : ℝ)) : ℝ) - 1 := by
      dsimp only [gMax]
      have hpos1 : 1 ≤ Nat.ceil (R * δ * (m : ℝ)) + Nat.ceil (R * δ * (d : ℝ)) := by
        have : 1 ≤ Nat.ceil (R * δ * (d : ℝ)) := Nat.ceil_pos.mpr (by positivity)
        omega
      rw [Nat.cast_sub hpos1]; push_cast; linarith
    have hdm : R * δ * (d : ℝ) ≤ R * δ * (m : ℝ) := by
      have hpos : 0 ≤ R * δ := by positivity
      nlinarith only [hd_le_m, hpos]
    linarith only [hg_nat, h1, h2, hRd_ge1, hdm]
  have hbase_le : Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) ≤ Real.exp (-1 / 2) := by
    have hratio : (gMax : ℝ) / (tStar : ℝ) ≤ 6 * R ^ 3 * δ ^ 2 * (m : ℝ) := by
      rw [div_le_iff₀ htStar_pos]
      have h1 : 3 * R * δ * (m : ℝ) = (6 * R ^ 3 * δ ^ 2 * (m : ℝ)) * (1 / (2 * R ^ 2 * δ)) := by
        field_simp [hR_pos.ne', hδ_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left htStar_ge
        (by positivity : 0 ≤ 6 * R ^ 3 * δ ^ 2 * (m : ℝ))
      linarith
    have hterm1 : ((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ) ≤ 1 / 98 := by
      rw [div_le_iff₀ hN_pos]
      have : 98 * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge98
      linarith
    have hterm2 : (6 * R ^ 3 * δ ^ 2 * (m : ℝ)) *
        (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) ≤ 3 / 32 := by
      have hmN : (m : ℝ) / ((m + 2 * d - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN_ge_m
      have hδ2 : δ ^ 2 ≤ 1 / (64 * R ^ 4 * (d : ℝ)) := by
        have hsq := pow_le_pow_left₀ hδ_pos.le hδ_sq 2
        have hrhs : (1 / (8 * R ^ 2 * Real.sqrt (d : ℝ))) ^ 2 = 1 / (64 * R ^ 4 * (d : ℝ)) := by
          rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
        linarith
      have hR3d : 6 * R ^ 3 * δ ^ 2 * ((d : ℝ) - 1) ≤ 3 / 32 := by
        have h1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ 6 * R ^ 3 * (d : ℝ))
        have hrew : 6 * R ^ 3 * (d : ℝ) * (1 / (64 * R ^ 4 * (d : ℝ))) = 3 / (32 * R) := by
          field_simp [hR_pos.ne', hd_pos.ne']; ring
        have h38 : 3 / (32 * R) ≤ 3 / 32 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hd1 : 6 * R ^ 3 * δ ^ 2 * ((d : ℝ) - 1) ≤ 6 * R ^ 3 * δ ^ 2 * (d : ℝ) := by
          have hpos : 0 ≤ 6 * R ^ 3 * δ ^ 2 := by positivity
          nlinarith only [hpos]
        linarith
      have hrew2 : (6 * R ^ 3 * δ ^ 2 * (m : ℝ)) * (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) =
          (6 * R ^ 3 * δ ^ 2 * ((d : ℝ) - 1)) * ((m : ℝ) / ((m + 2 * d - 1 : ℕ) : ℝ)) := by ring
      rw [hrew2]
      have hnn : 0 ≤ 6 * R ^ 3 * δ ^ 2 * ((d : ℝ) - 1) := by
        have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        positivity
      nlinarith only [hR3d, hmN, hnn]
    have hprod_le : (1 + (gMax : ℝ) / (tStar : ℝ)) *
        (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) ≤ 1 / 98 + 3 / 32 := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith : 1 + (gMax : ℝ) / (tStar : ℝ) ≤
        1 + 6 * R ^ 3 * δ ^ 2 * (m : ℝ)) (by
          have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
          positivity : 0 ≤ ((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))
      linarith
    have he_le : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hexp_half : (0.6 : ℝ) ≤ Real.exp (-1 / 2) := by
      have h1 : Real.exp (1 / 2) ≤ 1.66 := by
        have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have h2 : Real.exp (-1 / 2) = 1 / Real.exp (1 / 2) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, inv_eq_one_div]
      rw [h2, le_div_iff₀ (Real.exp_pos _)]; linarith
    have he_pos := Real.exp_pos 1
    have hnn_lhs : 0 ≤ (1 + (gMax : ℝ) / (tStar : ℝ)) *
        (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) := by
      have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
      positivity
    have hrew : Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
        (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) =
        Real.exp 1 * ((1 + (gMax : ℝ) / (tStar : ℝ)) *
          (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) := by ring
    nlinarith only [hrew, hprod_le, he_le, hexp_half, he_pos, hnn_lhs]
  have hpow_le : (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar ≤
      Real.exp (-(tStar : ℝ) / 2) := by
    calc _ ≤ (Real.exp (-1 / 2)) ^ tStar :=
          pow_le_pow_left₀ (by
            have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
            positivity) hbase_le tStar
      _ = Real.exp ((tStar : ℝ) * (-1 / 2)) := (Real.exp_natCast_mul tStar (-1 / 2 : ℝ)).symm
      _ = Real.exp (-(tStar : ℝ) / 2) := by ring_nf
  have hexp_n : Real.exp (-(tStar : ℝ) / 2) ≤ 1 / (32 * ((m + 2 * d : ℕ) : ℝ) ^ 2) := by
    have hn_ge80 : (80 : ℝ) ≤ ((m + 2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 80 ≤ m + 2 * d)
    have h32 : 32 * ((m + 2 * d : ℕ) : ℝ) ^ 2 ≤ (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 := by
      have h1 : ((m + 2 * d : ℕ) : ℝ) ^ 3 ≤ (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 := by
        calc ((m + 2 * d : ℕ) : ℝ) ^ 3 ≤ (((m + 2 * d : ℕ) : ℝ) + 2) ^ 3 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 3
          _ ≤ (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 :=
              pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith only [h1, hn_ge80]
    have hexp20 : Real.exp (20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2)) =
        (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 := by
      rw [show (20 : ℝ) * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) =
        ((20 : ℕ) : ℝ) * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) by norm_num,
        Real.exp_natCast_mul, Real.exp_log (by linarith)]
    calc Real.exp (-(tStar : ℝ) / 2)
        ≤ Real.exp (-(20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp (20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2)) := by
          rw [Real.exp_neg, one_div]
      _ = 1 / (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 := by rw [hexp20]
      _ ≤ 1 / (32 * ((m + 2 * d : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) h32
  have h2eq : 2 * (1 / (32 * ((m + 2 * d : ℕ) : ℝ) ^ 2)) =
      1 / (16 * ((m + 2 * d : ℕ) : ℝ) ^ 2) := by ring
  linarith

/-- **Regime III (Upper-`δ` Conical Tail)** in the polylog band: closes all
`δ ≥ min (1 / (80 * R^2 * log(n + 2))) (1 / (4 * R^2 * √d))`. -/
private lemma polylog_regimeIII_upper_delta {m d : ℕ} {R : ℝ}
    (hm_ge1 : 1 ≤ m) (hd_ge_1000 : 1000 ≤ d) (hd_le_m : d ≤ m) (hR : 1 ≤ R)
    (hpolylog : 10 ^ 10 * R ^ 8 * (Real.log (((m + 2 * d : ℕ) : ℝ) + 2)) ^ 2 ≤ (d : ℝ))
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (hspA : ∀ i₁ i₂, a i₁ ≤ R * a i₂)
    (hspB : ∀ j₁ j₂, b j₁ ≤ R * b j₂)
    (hspC : ∀ k₁ k₂, c k₁ ≤ R * c k₂)
    (hδ_up : min (1 / (80 * R ^ 2 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2)))
      (1 / (8 * R ^ 2 * Real.sqrt (d : ℝ))) ≤ (∑ j, b j) / (∑ k, c k)) :
    (generalGiantStepList hm_ge1 (by omega : 3 ≤ d) a b c b0 ha hb hc hb0 hsumA hsumB).treatProb ≤
      2 / (((m + 2 * d : ℕ) : ℝ) - 1) := by
  let n : ℕ := m + 2 * d
  have hmn : m + 2 * d = n := rfl
  have hR_pos : 0 < R := by linarith
  have hR2_ge1 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR4_ge1 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR8_ge1 : 1 ≤ R ^ 8 := one_le_pow₀ hR
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
    linarith
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_exp 1]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
      dsimp only [n]; exact_mod_cast (by omega : 3 ≤ m + 2 * d + 2)
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
  have hlog_sq_d : 10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2) ≤ Real.sqrt (d : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : (10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2)) ^ 2 =
        10 ^ 10 * R ^ 8 * (Real.log ((n : ℝ) + 2)) ^ 2 := by ring
    rw [hsq]; rwa [hmn] at hpolylog
  let M : ℝ := ∑ k, c k
  let SB : ℝ := ∑ j, b j
  have hM_pos : 0 < M := Finset.sum_pos (fun k _ => hc k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSB_pos : 0 < SB := Finset.sum_pos (fun j _ => hb j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ : ℝ := SB / M
  have hδ0 : 0 < δ := div_pos hSB_pos hM_pos
  have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one hM_pos]; linarith
  have hSB_eq : SB = δ * M := (div_mul_cancel₀ SB hM_pos.ne').symm
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hA_b := polylog_spread_bounds hR a ha hspA
  have hB_b := polylog_spread_bounds hR b hb hspB
  have hC_b := polylog_spread_bounds hR c hc hspC
  simp only [Fintype.card_fin] at hA_b hB_b hC_b
  rw [hsumA] at hA_b
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hB_b
  let a_max : ℝ := R * M / (m : ℝ)
  let u_min : ℝ := (δ / R) * (M / (d : ℝ))
  have hu_pos : 0 < u_min := by dsimp only [u_min]; positivity
  have hu_b : ∀ j, u_min ≤ b j := fun j => by
    refine le_trans ?_ (hB_b j).1
    dsimp only [u_min]; change (δ / R) * (M / (d : ℝ)) ≤ SB / (R * ((d : ℝ) - 1))
    rw [hSB_eq]
    have h1 : (δ / R) * (M / (d : ℝ)) = (δ * M) / (R * (d : ℝ)) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith only [hR_pos])
  have hu_c : ∀ k, u_min ≤ c k := fun k => by
    refine le_trans ?_ (hC_b k).1
    dsimp only [u_min]
    have h1 : (δ / R) * (M / (d : ℝ)) ≤ (1 / R) * (M / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ1.le hR_pos.le) (by positivity)
    have h2 : (1 / R) * (M / (d : ℝ)) = M / (R * (d : ℝ)) := by ring
    linarith
  let R_cone : ℕ := Nat.ceil (R / Real.sqrt δ)
  have hRc1 : 1 ≤ R_cone := Nat.ceil_pos.mpr (by positivity)
  have hscale : (m : ℝ) * a_max ≤ (R_cone : ℝ) ^ 2 * (d : ℝ) * u_min := by
    have h1 : (m : ℝ) * a_max = R * M := by dsimp only [a_max]; field_simp [hm_pos.ne']
    have h2 : R / Real.sqrt δ ≤ (R_cone : ℝ) := Nat.le_ceil _
    have h3 : R ^ 2 / δ ≤ (R_cone : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rwa [div_pow, Real.sq_sqrt hδ0.le] at this
    have h4 : (R ^ 2 / δ) * (d : ℝ) * u_min = R * M := by
      dsimp only [u_min]; field_simp [hδ0.ne', hR_pos.ne', hd_pos.ne']
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (d : ℝ) * u_min)
    linarith
  have hinv_δ : 1 / δ ≤ max (80 * R ^ 2 * Real.log ((n : ℝ) + 2))
      (8 * R ^ 2 * Real.sqrt (d : ℝ)) := by
    let δstar : ℝ := min (1 / (80 * R ^ 2 * Real.log ((n : ℝ) + 2)))
      (1 / (8 * R ^ 2 * Real.sqrt (d : ℝ)))
    have hδs_pos : 0 < δstar := lt_min (by positivity) (by positivity)
    have h1 : 1 / δ ≤ 1 / δstar := div_le_div_of_nonneg_left zero_le_one hδs_pos hδ_up
    dsimp only [δstar] at h1
    rcases min_cases (1 / (80 * R ^ 2 * Real.log ((n : ℝ) + 2)))
        (1 / (8 * R ^ 2 * Real.sqrt (d : ℝ))) with ⟨hm1, _⟩ | ⟨hm1, _⟩
    · rw [hm1, one_div_one_div] at h1; exact le_trans h1 (le_max_left _ _)
    · rw [hm1, one_div_one_div] at h1; exact le_trans h1 (le_max_right _ _)
  have hRc_sq : (R_cone : ℝ) ^ 2 ≤ 4 * R ^ 2 * (1 / δ) := by
    have h1 : (R_cone : ℝ) < R / Real.sqrt δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ R / Real.sqrt δ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hδ0)]
      have : Real.sqrt δ ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1.le
      linarith
    have h3 : (R_cone : ℝ) ≤ 2 * (R / Real.sqrt δ) := by linarith
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
    have h5 : (2 * (R / Real.sqrt δ)) ^ 2 = 4 * R ^ 2 * (1 / δ) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hδ0.le]; ring
    linarith
  have hlog_cone : 1080 * (2 * (R_cone : ℝ) ^ 2 + 1) *
      Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ (d : ℝ) - 1 := by
    rw [hmn]
    have h2R1 : 1080 * (2 * (R_cone : ℝ) ^ 2 + 1) * Real.log ((n : ℝ) + 2) ≤
        9720 * R ^ 2 * (1 / δ) * Real.log ((n : ℝ) + 2) := by
      have h1_le : 1 ≤ R ^ 2 * (1 / δ) := by
        have : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
        nlinarith only [hR2_ge1, this]
      have : 2 * (R_cone : ℝ) ^ 2 + 1 ≤ 9 * R ^ 2 * (1 / δ) := by linarith
      nlinarith only [this, hlog_ge1]
    have hmax_bd : 9720 * R ^ 2 * (1 / δ) * Real.log ((n : ℝ) + 2) ≤ (d : ℝ) - 1 := by
      have hmul := mul_le_mul_of_nonneg_left hinv_δ
        (by positivity : 0 ≤ 9720 * R ^ 2 * Real.log ((n : ℝ) + 2))
      have hd1000 : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
      rcases max_cases (80 * R ^ 2 * Real.log ((n : ℝ) + 2))
          (8 * R ^ 2 * Real.sqrt (d : ℝ)) with ⟨hm1, _⟩ | ⟨hm1, _⟩
      · rw [hm1] at hmul
        have hR4_le_R8 : R ^ 4 ≤ R ^ 8 := by
          have : R ^ 8 = R ^ 4 * R ^ 4 := by ring
          nlinarith only [this, hR4_ge1]
        have hpoly' : 10 ^ 10 * R ^ 8 * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (d : ℝ) := by
          rwa [hmn] at hpolylog
        have hrew : 9720 * R ^ 2 * Real.log ((n : ℝ) + 2) * (80 * R ^ 2 * Real.log ((n : ℝ) + 2)) =
            777600 * R ^ 4 * (Real.log ((n : ℝ) + 2)) ^ 2 := by ring
        have hrew2 : 9720 * R ^ 2 * (1 / δ) * Real.log ((n : ℝ) + 2) =
            9720 * R ^ 2 * Real.log ((n : ℝ) + 2) * (1 / δ) := by ring
        nlinarith only [hmul, hrew, hrew2, hR4_le_R8, hpoly', hd1000,
          sq_nonneg (Real.log ((n : ℝ) + 2))]
      · rw [hm1] at hmul
        have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        have hrew : 9720 * R ^ 2 * Real.log ((n : ℝ) + 2) * (8 * R ^ 2 * Real.sqrt (d : ℝ)) =
            77760 * (R ^ 4 * Real.log ((n : ℝ) + 2)) * Real.sqrt (d : ℝ) := by ring
        have hrew2 : 9720 * R ^ 2 * (1 / δ) * Real.log ((n : ℝ) + 2) =
            9720 * R ^ 2 * Real.log ((n : ℝ) + 2) * (1 / δ) := by ring
        have hstep : 77760 * (R ^ 4 * Real.log ((n : ℝ) + 2)) * Real.sqrt (d : ℝ) ≤
            (77760 / 10 ^ 5 : ℝ) * (d : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hlog_sq_d (Real.sqrt_nonneg (d : ℝ))
          nlinarith only [h1, hsq]
        linarith only [hmul, hrew, hrew2, hstep, hd1000]
    linarith only [h2R1, hmax_bd]
  have hd_min_cone : 16 * (2 * R_cone ^ 2 + 1) ≤ d - 1 := by
    have h1 : (16 * (2 * R_cone ^ 2 + 1) : ℝ) ≤ (d : ℝ) - 1 := by
      have h2 : (16 * (2 * R_cone ^ 2 + 1) : ℝ) ≤
          1080 * (2 * (R_cone : ℝ) ^ 2 + 1) * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) := by
        rw [hmn]; nlinarith only [hlog_ge1, sq_nonneg (R_cone : ℝ)]
      linarith only [h2, hlog_cone]
    have h2 : ((16 * (2 * R_cone ^ 2 + 1) : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; push_cast; linarith only [h1]
    exact_mod_cast h2
  have hd_log_cone : 1080 * ((2 * R_cone ^ 2 + 1 : ℕ) : ℝ) *
      Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; push_cast at hlog_cone ⊢; exact hlog_cone
  exact generalGiantStep_treatProb_le_of_upper_delta hm_ge1 (by omega : 3 ≤ d) hd_le_m hRc1
    a b c b0 ha hb hc hb0 hsumA hsumB hu_pos le_rfl (fun i => (hA_b i).2) hu_b hu_c
    hscale hd_min_cone hd_log_cone

set_option maxHeartbeats 600000 in
-- Combines Regimes I, II, and III over shared polylog-band hypotheses.
/-- Low/mid-depth polylog-band closure (`10^5 * R^8 * d ≤ m + 2 * d` and
`10^{10} * R^8 * (log(n + 2))^2 ≤ d`), covering **all** `δ ∈ (0, 1)`. -/
private lemma generalGiantStep_treatProb_le_polylog_low_depth {m d : ℕ} {R : ℝ}
    (hm_ge1 : 1 ≤ m) (hd_ge_1000 : 1000 ≤ d) (hR : 1 ≤ R)
    (hhigh_d : 10 ^ 5 * R ^ 8 * (d : ℝ) ≤ ((m + 2 * d : ℕ) : ℝ))
    (hpolylog : 10 ^ 10 * R ^ 8 * (Real.log (((m + 2 * d : ℕ) : ℝ) + 2)) ^ 2 ≤ (d : ℝ))
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (hspA : ∀ i₁ i₂, a i₁ ≤ R * a i₂)
    (hspB : ∀ j₁ j₂, b j₁ ≤ R * b j₂)
    (hspC : ∀ k₁ k₂, c k₁ ≤ R * c k₂) :
    (generalGiantStepList hm_ge1 (by omega : 3 ≤ d) a b c b0 ha hb hc hb0 hsumA hsumB).treatProb ≤
      2 / (((m + 2 * d : ℕ) : ℝ) - 1) := by
  classical
  let n : ℕ := m + 2 * d
  have hmn : m + 2 * d = n := rfl
  let s := generalGiantStepList hm_ge1 (by omega : 3 ≤ d) a b c b0 ha hb hc hb0 hsumA hsumB
  have hR_pos : 0 < R := by linarith
  have hR2_ge1 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR4_ge1 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR8_ge1 : 1 ≤ R ^ 8 := one_le_pow₀ hR
  have hR8_ge_R4 : R ^ 4 ≤ R ^ 8 := by
    have : R ^ 8 = R ^ 4 * R ^ 4 := by ring
    nlinarith only [this, hR4_ge1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; exact_mod_cast (by omega : 0 < m + 2 * d)
  have hd1000 : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith only [hd1000]
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_exp 1]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
      dsimp only [n]; exact_mod_cast (by omega : 3 ≤ m + 2 * d + 2)
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
  have hlog_sq_d : 10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2) ≤ Real.sqrt (d : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : (10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2)) ^ 2 =
        10 ^ 10 * R ^ 8 * (Real.log ((n : ℝ) + 2)) ^ 2 := by ring
    rw [hsq]; rwa [hmn] at hpolylog
  have hd_big_R8 : 10 ^ 10 * R ^ 8 ≤ (d : ℝ) := by
    have h1 : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith only [hlog_ge1]
    have hpoly' : 10 ^ 10 * R ^ 8 * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (d : ℝ) := by
      rwa [hmn] at hpolylog
    nlinarith only [h1, hpoly', hR8_ge1]
  have hm_ge98 : 98 * R ^ 4 * (d : ℝ) ≤ (m : ℝ) := by
    have : (m : ℝ) + 2 * (d : ℝ) = ((m + 2 * d : ℕ) : ℝ) := by push_cast; ring
    nlinarith only [this, hhigh_d, hR8_ge_R4, hR4_ge1, hd_pos]
  have hm_ge_98d : 98 * d ≤ m := by
    have : 98 * (d : ℝ) ≤ (m : ℝ) := by nlinarith only [hm_ge98, hR4_ge1, hd_pos]
    exact_mod_cast this
  let M : ℝ := ∑ k, c k
  let SB : ℝ := ∑ j, b j
  have hM_pos : 0 < M := Finset.sum_pos (fun k _ => hc k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSB_pos : 0 < SB := Finset.sum_pos (fun j _ => hb j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ : ℝ := SB / M
  have hδ0 : 0 < δ := div_pos hSB_pos hM_pos
  have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one hM_pos]; linarith
  have hSB_eq : SB = δ * M := (div_mul_cancel₀ SB hM_pos.ne').symm
  have hb0_eq : b0 = (1 - δ) * M := by linarith [hsumB, hSB_eq]
  -- Split at `δstar := min (1 / (80 * R^2 * log(n + 2))) (1 / (4 * R^2 * √d))`
  let δstar : ℝ := min (1 / (80 * R ^ 2 * Real.log ((n : ℝ) + 2)))
    (1 / (8 * R ^ 2 * Real.sqrt (d : ℝ)))
  by_cases hδ_up : δstar ≤ δ
  · exact polylog_regimeIII_upper_delta hm_ge1 hd_ge_1000 (by omega : d ≤ m) hR hpolylog a b c b0
      ha hb hc hb0 hsumA hsumB hspA hspB hspC hδ_up
  · push Not at hδ_up
    have hδ_80log : δ < 1 / (80 * R ^ 2 * Real.log ((n : ℝ) + 2)) :=
      lt_of_lt_of_le hδ_up (min_le_left _ _)
    have hδ_sq : δ < 1 / (8 * R ^ 2 * Real.sqrt (d : ℝ)) :=
      lt_of_lt_of_le hδ_up (min_le_right _ _)
    have hδ_80 : δ < 1 / (80 * R ^ 2) := by
      refine lt_of_lt_of_le hδ_80log ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by nlinarith only [hlog_ge1, hR2_ge1])
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hA_b := polylog_spread_bounds hR a ha hspA
    have hB_b := polylog_spread_bounds hR b hb hspB
    have hC_b := polylog_spread_bounds hR c hc hspC
    simp only [Fintype.card_fin] at hA_b hB_b hC_b
    rw [hsumA] at hA_b
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hB_b
    let a_min : ℝ := M / (R * (m : ℝ))
    let a_max : ℝ := R * M / (m : ℝ)
    let b_min : ℝ := SB / (R * ((d : ℝ) - 1))
    let b_max : ℝ := R * SB / ((d : ℝ) - 1)
    let c_min : ℝ := M / (R * (d : ℝ))
    let c_max : ℝ := R * M / (d : ℝ)
    have hamin : 0 < a_min := by dsimp only [a_min]; positivity
    have hbmin : 0 < b_min := by dsimp only [b_min]; positivity
    have hbmax : 0 < b_max := by dsimp only [b_max]; positivity
    have hcmin : 0 < c_min := by dsimp only [c_min]; positivity
    have hcmax_b0 : c_max ≤ b0 := by
      dsimp only [c_max]; rw [hb0_eq, div_le_iff₀ hd_pos]
      have hδ_half : δ ≤ 1 / 2 := by
        have := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 2)
          (by nlinarith only [hR2_ge1] : (2 : ℝ) ≤ 80 * R ^ 2)
        linarith only [hδ_80, this]
      have h2R_le_d : 2 * R ≤ (d : ℝ) := by
        have hR_le_R8 : R ≤ R ^ 8 := by
          have : R ^ 2 ≤ R ^ 8 := by
            have : R ^ 8 = R ^ 2 * R ^ 2 * R ^ 4 := by ring
            nlinarith only [this, hR2_ge1, hR4_ge1]
          nlinarith only [hR, this]
        nlinarith only [hd_big_R8, hR_le_R8, hR]
      have h1 : R ≤ (1 - δ) * (d : ℝ) := by nlinarith only [hδ_half, h2R_le_d, hR_pos]
      nlinarith only [h1, hM_pos]
    have hac : a_max ≤ c_min := by
      dsimp only [a_max, c_min]
      rw [div_le_div_iff₀ hm_pos (mul_pos hR_pos hd_pos)]
      have hR2_le_R4 : R ^ 2 ≤ R ^ 4 := by
        have : R ^ 4 = R ^ 2 * R ^ 2 := by ring
        nlinarith only [this, hR2_ge1]
      have hrew : R * M * (R * (d : ℝ)) = M * (R ^ 2 * (d : ℝ)) := by ring
      have h1 : R ^ 2 * (d : ℝ) ≤ (m : ℝ) := by nlinarith only [hm_ge98, hR2_le_R4, hd_pos]
      nlinarith only [h1, hM_pos, hrew]
    have hbc : b_max ≤ c_min := by
      dsimp only [b_max, c_min]; rw [hSB_eq, div_le_div_iff₀ hd1_pos (mul_pos hR_pos hd_pos)]
      have h1 : R ^ 2 * δ ≤ 1 / 80 := by
        have hm1 := mul_lt_mul_of_pos_left hδ_80 (by positivity : 0 < R ^ 2)
        have hrew : R ^ 2 * (1 / (80 * R ^ 2)) = 1 / 80 := by field_simp [hR_pos.ne']
        linarith only [hm1, hrew]
      have hrew : R * (δ * M) * (R * (d : ℝ)) = (R ^ 2 * δ) * (M * (d : ℝ)) := by ring
      have hMd : 0 < M * (d : ℝ) := mul_pos hM_pos hd_pos
      have h2 : (1 / 80 : ℝ) * (M * (d : ℝ)) ≤ M * ((d : ℝ) - 1) := by
        nlinarith only [hd1000, hM_pos]
      nlinarith only [h1, hrew, hMd, h2]
    have hSB_amin : SB / a_min = R * δ * (m : ℝ) := by
      dsimp only [a_min]; rw [hSB_eq]; field_simp [hM_pos.ne', hR_pos.ne', hm_pos.ne']
    have hSB_cmin : SB / c_min = R * δ * (d : ℝ) := by
      dsimp only [c_min]; rw [hSB_eq]; field_simp [hM_pos.ne', hR_pos.ne', hd_pos.ne']
    have hcmin_bmax : c_min / b_max = ((d : ℝ) - 1) / (R ^ 2 * δ * (d : ℝ)) := by
      dsimp only [c_min, b_max]; rw [hSB_eq]
      field_simp [hM_pos.ne', hR_pos.ne', hd_pos.ne', hd1_pos.ne', hδ0.ne']
    have hg_le : Nat.ceil (SB / a_min) + Nat.ceil (SB / c_min) - 1 ≤ m + d := by
      rw [hSB_amin, hSB_cmin]
      have h1 : (Nat.ceil (R * δ * (m : ℝ)) : ℝ) < R * δ * (m : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (Nat.ceil (R * δ * (d : ℝ)) : ℝ) < R * δ * (d : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hRδ_le : R * δ ≤ 1 / 80 := by
        have hR_le_R2 : R ≤ R ^ 2 := by nlinarith only [hR]
        have hm1 := mul_lt_mul_of_pos_left hδ_80 (by positivity : 0 < R ^ 2)
        have hrew : R ^ 2 * (1 / (80 * R ^ 2)) = 1 / 80 := by field_simp [hR_pos.ne']
        nlinarith only [hm1, hrew, hR_le_R2, hδ0]
      have hsum_R : ((Nat.ceil (R * δ * (m : ℝ)) + Nat.ceil (R * δ * (d : ℝ)) : ℕ) : ℝ) ≤
          ((m + d + 1 : ℕ) : ℝ) := by
        have h3 : R * δ * (m : ℝ) + R * δ * (d : ℝ) ≤ (m : ℝ) / 80 + (d : ℝ) / 80 := by
          nlinarith only [hRδ_le, hm_pos, hd_pos]
        push_cast; linarith only [h1, h2, h3, hd1000, hm_pos]
      have hsum_nat : Nat.ceil (R * δ * (m : ℝ)) + Nat.ceil (R * δ * (d : ℝ)) ≤ m + d + 1 := by
        exact_mod_cast hsum_R
      omega
    have hmaster := generalGiantStep_treatProb_le_two_caseA_plus_caseB hm_ge1 (by omega : 3 ≤ d)
      ha hb hc hb0 hsumA hsumB hamin hbmax hcmin (fun i => (hA_b i).1) (fun j => (hB_b j).2)
      (fun k => (hC_b k).1) hg_le
    have hcaseB_le : (if SB ≤ c_min then (0 : ℝ) else
        2 * (Real.exp 1 * (1 + ((Nat.ceil (SB / a_min) + Nat.ceil (SB / c_min) - 1 : ℕ) : ℝ) /
          ((Nat.floor (c_min / b_max) + 1 : ℕ) : ℝ)) *
          (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ (Nat.floor (c_min / b_max) + 1)) ≤
        1 / (16 * (n : ℝ) ^ 2) := by
      split_ifs with hle
      · positivity
      · push Not at hle
        rw [hSB_amin, hSB_cmin, hcmin_bmax]
        have hδ_gt : 1 / (R * (d : ℝ)) < δ := by
          dsimp only [c_min] at hle; rw [hSB_eq] at hle
          have h1 : M / (R * (d : ℝ)) = (1 / (R * (d : ℝ))) * M := by ring
          rw [h1] at hle; exact lt_of_mul_lt_mul_right hle hM_pos.le
        have hlog20 : 20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ Real.sqrt (d : ℝ) := by
          rw [hmn]; nlinarith only [hlog_sq_d, hlog_ge1, hR4_ge1]
        have hd_dec := polylog_caseB_decay (by omega : 80 ≤ d) hR hm_ge98 hδ_gt hδ_sq.le hlog20
        rwa [hmn] at hd_dec
    -- Tight linear End-Spill!
    have hbmax_amin : b_max / a_min = R ^ 2 * δ * (m : ℝ) / ((d : ℝ) - 1) := by
      dsimp only [b_max, a_min]; rw [hSB_eq]
      field_simp [hM_pos.ne', hR_pos.ne', hm_pos.ne', hd1_pos.ne']
    let L_up : ℕ := Nat.floor (b_max / a_min)
    have hLup_le_real : (L_up : ℝ) ≤ R ^ 2 * δ * (m : ℝ) / ((d : ℝ) - 1) := by
      rw [← hbmax_amin]; exact Nat.floor_le (by positivity)
    let r : ℝ := (d : ℝ) - 1
    let N : ℝ := ((m + 2 * d - 1 : ℕ) : ℝ)
    let ρ' : ℝ := 2 * Real.exp 1 * ((L_up : ℝ) + 2) * (r / N)
    have hN_ge_half_n : (n : ℝ) / 2 ≤ N := by
      dsimp only [N]; rw [hmn]
      have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]; exact_mod_cast (by omega : 1000 ≤ m + 2 * d)
      have h1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      linarith only [hn1000, h1]
    have hN_pos : 0 < N := by linarith only [hN_ge_half_n, hn_pos]
    have hr_pos : 0 < r := hd1_pos
    have hR2δ_le : R ^ 2 * δ ≤ 1 / 80 := by
      have hm1 := mul_lt_mul_of_pos_left hδ_80 (by positivity : 0 < R ^ 2)
      have hrew : R ^ 2 * (1 / (80 * R ^ 2)) = 1 / 80 := by field_simp [hR_pos.ne']
      linarith only [hm1, hrew]
    have hm_le_N : (m : ℝ) ≤ N := by
      dsimp only [N]; exact_mod_cast (by omega : m ≤ m + 2 * d - 1)
    have hLup_rN_le : (L_up : ℝ) * (r / N) ≤ 1 / 80 := by
      have h1 : (L_up : ℝ) * r ≤ R ^ 2 * δ * (m : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_right hLup_le_real hr_pos.le
        have hrew : R ^ 2 * δ * (m : ℝ) / ((d : ℝ) - 1) * r = R ^ 2 * δ * (m : ℝ) := by
          dsimp only [r]; field_simp [hd1_pos.ne']
        linarith only [hm1, hrew]
      rw [mul_div_assoc', div_le_iff₀ hN_pos]
      nlinarith only [h1, hR2δ_le, hm_le_N, hm_pos]
    have hr_le_N98 : r / N ≤ 1 / 98 := by
      have h1 : 98 * (d : ℝ) ≤ N := by
        dsimp only [N]; exact_mod_cast (by omega : 98 * d ≤ m + 2 * d - 1)
      rw [div_le_iff₀ hN_pos]; dsimp only [r]; linarith only [h1]
    have hρ'_le_half : ρ' ≤ 1 / 2 := by
      have he_le : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hsum : ((L_up : ℝ) + 2) * (r / N) ≤ 1 / 80 + 2 / 98 := by
        nlinarith only [hLup_rN_le, hr_le_N98]
      dsimp only [ρ']; nlinarith only [hsum, he_le, Real.exp_pos 1]
    have hspill_raw := generalGiantStep_caseA_pos_spill_prob_le_tight hm_ge1 (by omega : 3 ≤ d)
      ha hb hc hb0 hsumA hsumB hamin hbmax (fun i => (hA_b i).1) (fun j => (hB_b j).2)
      (fun k => (hC_b k).2) hcmax_b0 (lt_of_le_of_lt hρ'_le_half (by norm_num))
    have hSpill_lin : (L_up : ℝ) * (r / N) + ((L_up : ℝ) + 1) * (r / N) * ρ' / (1 - ρ') ≤
        (2 * (L_up : ℝ) + 1) * (r / N) := by
      have hfrac : ρ' / (1 - ρ') ≤ 1 := by
        rw [div_le_one (by linarith only [hρ'_le_half])]; linarith only [hρ'_le_half]
      have hterm : ((L_up : ℝ) + 1) * (r / N) * ρ' / (1 - ρ') ≤ ((L_up : ℝ) + 1) * (r / N) := by
        rw [mul_div_assoc]
        have hm1 := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ ((L_up : ℝ) + 1) * (r / N))
        linarith only [hm1]
      linarith only [hterm]
    -- Algebraic closure helper
    have hclose_from_gap : ∀ (Saved Spill : ℝ),
        ((Finset.univ.filter fun π : RootedPerm m d (by omega) =>
          s.IsSimpleWalk π.val ∧ IsCaseAPos_w hm_ge1 (by omega) ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast (by omega) π.val).val + 1) = 0).card : ℝ) /
          (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
          (1 / ((m + d : ℕ) : ℝ)) * (1 - Saved) →
        ((Finset.univ.filter fun π : RootedPerm m d (by omega) =>
          s.IsSimpleWalk π.val ∧ IsCaseAPos_w hm_ge1 (by omega) ha hb hc hb0 hsumA hsumB π ∧
          1 ≤ m - countA π.val ((cLast (by omega) π.val).val + 1)).card : ℝ) /
          (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
          (1 / ((m + d : ℕ) : ℝ)) * Spill →
        Spill + ((d : ℝ) - 1) / ((n : ℝ) - 1) + 1 / (32 * (n : ℝ)) ≤ Saved →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
      intro Saved Spill hS0 hS1 hgap
      have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d)
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]; exact_mod_cast (by omega : 2 ≤ m + 2 * d)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn_ge2]
      have hmd_le_n : ((m + d : ℕ) : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]; exact_mod_cast (by omega : m + d ≤ m + 2 * d)
      have hB_in : 1 / (16 * (n : ℝ) ^ 2) ≤ 2 * (1 / ((m + d : ℕ) : ℝ)) * (1 / (32 * (n : ℝ))) := by
        have hrew : 2 * (1 / ((m + d : ℕ) : ℝ)) * (1 / (32 * (n : ℝ))) =
            1 / (16 * ((m + d : ℕ) : ℝ) * (n : ℝ)) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith only [hmd_le_n, hn_pos])
      have htot : s.treatProb ≤
          2 * (1 / ((m + d : ℕ) : ℝ)) * (1 - Saved + Spill + 1 / (32 * (n : ℝ))) := by
        have h1 : s.treatProb ≤ 2 * ((1 / ((m + d : ℕ) : ℝ)) * (1 - Saved)) +
            2 * ((1 / ((m + d : ℕ) : ℝ)) * Spill) + 1 / (16 * (n : ℝ) ^ 2) := by
          linarith only [hmaster, hS0, hS1, hcaseB_le]
        linarith only [h1, hB_in]
      have h1sub : 1 - Saved + Spill + 1 / (32 * (n : ℝ)) ≤
          ((m + d : ℕ) : ℝ) / ((n : ℝ) - 1) := by
        have hmd_eq : ((m + d : ℕ) : ℝ) = ((n : ℝ) - 1) - ((d : ℝ) - 1) := by
          have hmnR : (m : ℝ) + 2 * (d : ℝ) = (n : ℝ) := by exact_mod_cast hmn
          push_cast; linarith only [hmnR]
        rw [hmd_eq, sub_div, div_self hn1_pos.ne']
        linarith only [hgap]
      have hmul := mul_le_mul_of_nonneg_left h1sub (by positivity : 0 ≤ 2 * (1 / ((m + d : ℕ) : ℝ)))
      have hrew2 : 2 * (1 / ((m + d : ℕ) : ℝ)) * (((m + d : ℕ) : ℝ) / ((n : ℝ) - 1)) =
          2 / ((n : ℝ) - 1) := by field_simp [hmd_pos.ne', hn1_pos.ne']
      linarith only [htot, hmul, hrew2]
    have hrN_eq : ((d : ℝ) - 1) / ((n : ℝ) - 1) = r / N := by
      dsimp only [r, N]; rw [hmn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h32n : 1 / (32 * (n : ℝ)) ≤ r / N := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]; exact_mod_cast (by omega : 2 ≤ m + 2 * d)
      rw [← hrN_eq, div_le_div_iff₀ (by positivity) (by linarith only [hn_ge2])]
      nlinarith only [hd1000, hn_ge2]
    -- Split `0 < δ < δstar` into Regime I and Regime II at `4 * R^2 * (d / m)`
    by_cases hδ_small : δ ≤ 4 * R ^ 2 * ((d : ℝ) / (m : ℝ))
    · -- **Regime I (Small-`δ` + Transition Band)**
      have h2d : 2 * (d - 1) ≤ m + d + 1 := by omega
      have hsmall := generalGiantStep_caseA_pos_s0_small_prob_le hm_ge1 (by omega : 3 ≤ d) h2d
        ha hb hc hb0 hsumA hsumB (fun i => (hA_b i).2) (fun j => (hB_b j).2)
        (fun k => (hC_b k).1) hac hbc
      refine hclose_from_gap _ _ hsmall hspill_raw ?_
      have hLup_bd : (L_up : ℝ) ≤ 6 * R ^ 4 := by
        have h1 : R ^ 2 * δ * (m : ℝ) ≤ 4 * R ^ 4 * (d : ℝ) := by
          have hm1 := mul_le_mul_of_nonneg_left hδ_small (by positivity : 0 ≤ R ^ 2 * (m : ℝ))
          have hrew : R ^ 2 * (m : ℝ) * (4 * R ^ 2 * ((d : ℝ) / (m : ℝ))) =
              4 * R ^ 4 * (d : ℝ) := by field_simp [hm_pos.ne']
          have hrew2 : R ^ 2 * (m : ℝ) * δ = R ^ 2 * δ * (m : ℝ) := by ring
          linarith only [hm1, hrew, hrew2]
        have h2 : 4 * R ^ 4 * (d : ℝ) / ((d : ℝ) - 1) ≤ 6 * R ^ 4 := by
          rw [div_le_iff₀ hd1_pos]; nlinarith only [hd1000, hR4_ge1]
        exact le_trans hLup_le_real (le_trans (div_le_div_of_nonneg_right h1 hd1_pos.le) h2)
      have hLHS_le : (L_up : ℝ) * (r / N) + ((L_up : ℝ) + 1) * (r / N) * ρ' / (1 - ρ') +
          ((d : ℝ) - 1) / ((n : ℝ) - 1) + 1 / (32 * (n : ℝ)) ≤ 15 * R ^ 4 * (r / N) := by
        rw [hrN_eq]
        nlinarith only [hSpill_lin, h32n, hLup_bd, hR4_ge1, div_nonneg hr_pos.le hN_pos.le]
      have hm_ge98_R : 98 * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_98d
      have hH1_ge : (d : ℝ) / 2 ≤
          ((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1) := by
        have hden : (0 : ℝ) < (m : ℝ) + (d : ℝ) - 1 := by linarith only [hm_pos, hd1000]
        have hfrac : (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1) ≤ (d : ℝ) / 4 := by
          rw [div_le_iff₀ hden]; nlinarith only [hm_ge98_R, hd1000]
        linarith only [hfrac, hd1000]
      by_cases hdr : (d : ℝ) * (r / N) ≤ 1
      · have hcoef_ge : (1 / 36 : ℝ) * (r / N) ≤
            (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hdr]))
            (by positivity)
        have hSav_ge : (1 / 72 : ℝ) * (d : ℝ) * (r / N) ≤
            (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N) *
              (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)) := by
          have hm1 := mul_le_mul hcoef_ge hH1_ge (by positivity) (by positivity)
          linarith only [hm1]
        nlinarith only [hLHS_le, hSav_ge, hd_big_R8, hR8_ge_R4, div_nonneg hr_pos.le hN_pos.le]
      · push Not at hdr
        have hcoef_ge : (1 / (36 * (d : ℝ) * (r / N))) * (r / N) ≤
            (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hdr]))
            (by positivity)
        have hSav_ge : (1 / 72 : ℝ) ≤
            (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N) *
              (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)) := by
          have hm1 := mul_le_mul hcoef_ge hH1_ge (by positivity) (by positivity)
          have hrew : (1 / (36 * (d : ℝ) * (r / N))) * (r / N) * ((d : ℝ) / 2) = 1 / 72 := by
            have hrN_pos : 0 < r / N := div_pos hr_pos hN_pos
            field_simp [hd_pos.ne', hrN_pos.ne']; ring
          linarith only [hm1, hrew]
        have hrN_tiny : 15 * R ^ 4 * (r / N) ≤ 1 / 72 := by
          have hhigh' : 10 ^ 5 * R ^ 8 * (d : ℝ) ≤ (n : ℝ) := by rwa [hmn] at hhigh_d
          have h1 : 10 ^ 5 * R ^ 4 * r ≤ 2 * N := by
            have hhigh4 : 10 ^ 5 * R ^ 4 * (d : ℝ) ≤ (n : ℝ) := by
              nlinarith only [hhigh', hR8_ge_R4, hd_pos]
            dsimp only [r]; linarith only [hN_ge_half_n, hhigh4, hR4_ge1]
          have h2 : R ^ 4 * (r / N) ≤ 2 / 10 ^ 5 := by
            rw [mul_div_assoc', div_le_iff₀ hN_pos]; linarith only [h1]
          linarith only [h2]
        linarith only [hLHS_le, hSav_ge, hrN_tiny]
    · -- **Regime II (Intermediate-`δ`, `L_lo ≥ 4`)** — now completely independent of `n`!
      push Not at hδ_small
      have hbmin_amax : b_min / a_max = δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1)) := by
        dsimp only [b_min, a_max]; rw [hSB_eq]
        field_simp [hM_pos.ne', hR_pos.ne', hm_pos.ne', hd1_pos.ne']
      let L_lo : ℕ := Nat.floor (b_min / a_max)
      have hLlo_ge4 : 4 ≤ L_lo := by
        refine Nat.le_floor ?_
        rw [hbmin_amax, le_div_iff₀ (by positivity)]
        have hm1 := mul_lt_mul_of_pos_left hδ_small hm_pos
        have hrew : (m : ℝ) * (4 * R ^ 2 * ((d : ℝ) / (m : ℝ))) = 4 * R ^ 2 * (d : ℝ) := by
          field_simp [hm_pos.ne']
        push_cast; nlinarith only [hm1, hrew, hR2_ge1]
      have hLlo_le_m : L_lo ≤ m := by
        have hle : (L_lo : ℝ) ≤ (m : ℝ) := by
          have h1 : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
          rw [hbmin_amax] at h1
          have h2 : δ / (R ^ 2 * ((d : ℝ) - 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith only [hδ1, hR2_ge1, hd1000]
          have hrew : δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1)) =
              (δ / (R ^ 2 * ((d : ℝ) - 1))) * (m : ℝ) := by ring
          nlinarith only [h1, h2, hrew, hm_pos]
        exact_mod_cast hle
      have hLlo_b : (L_lo : ℝ) * a_max ≤ b_min := by
        have h1 : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
        rwa [le_div_iff₀ (by dsimp only [a_max]; positivity)] at h1
      have hLlo_c : (L_lo : ℝ) * a_max ≤ c_min := by
        have hbm_le_bm : b_min ≤ b_max := by
          dsimp only [b_min, b_max]
          rw [div_le_div_iff₀ (mul_pos hR_pos hd1_pos) hd1_pos]
          have hrew : R * SB * (R * ((d : ℝ) - 1)) = R ^ 2 * (SB * ((d : ℝ) - 1)) := by ring
          have hpos : 0 < SB * ((d : ℝ) - 1) := mul_pos hSB_pos hd1_pos
          nlinarith only [hR2_ge1, hpos, hrew]
        linarith only [hLlo_b, hbm_le_bm, hbc]
      have hLge1 := generalGiantStep_caseA_pos_s0_L_ge_1_prob_le hm_ge1 (by omega : 3 ≤ d)
        ha hb hc hb0 hsumA hsumB (fun i => (hA_b i).2) (fun j => (hB_b j).1)
        (fun k => (hC_b k).1) (by omega : 1 ≤ L_lo) hLlo_le_m hLlo_c hLlo_b
      refine hclose_from_gap _ _ hLge1 hspill_raw ?_
      have hLup_vs_Llo : (L_up : ℝ) ≤ 2 * R ^ 4 * (L_lo : ℝ) := by
        have h1 : (b_min / a_max) / 2 ≤ (L_lo : ℝ) := by
          have hlt := Nat.lt_floor_add_one (b_min / a_max)
          have h4 : (4 : ℝ) ≤ (L_lo : ℝ) := by exact_mod_cast hLlo_ge4
          linarith only [hlt, h4]
        have h2 : b_max / a_min = R ^ 4 * (b_min / a_max) := by
          rw [hbmax_amin, hbmin_amax]; field_simp [hR_pos.ne', hd1_pos.ne']
        have h3 : (L_up : ℝ) ≤ b_max / a_min := Nat.floor_le (by positivity)
        nlinarith only [h1, h2, h3, hR4_ge1]
      have hLup_ge4 : (4 : ℝ) ≤ (L_up : ℝ) := by
        have h1 : (4 : ℝ) ≤ (L_lo : ℝ) := by exact_mod_cast hLlo_ge4
        have h2 : L_lo ≤ L_up := Nat.floor_mono (by
          rw [hbmin_amax, hbmax_amin, div_le_div_iff₀ (by positivity) hd1_pos]
          have hrew : R ^ 2 * δ * (m : ℝ) * (R ^ 2 * ((d : ℝ) - 1)) =
              R ^ 4 * (δ * (m : ℝ) * ((d : ℝ) - 1)) := by ring
          have hpos : 0 < δ * (m : ℝ) * ((d : ℝ) - 1) := mul_pos (mul_pos hδ0 hm_pos) hd1_pos
          nlinarith only [hR4_ge1, hpos, hrew])
        have h2_R : (L_lo : ℝ) ≤ (L_up : ℝ) := by exact_mod_cast h2
        linarith only [h1, h2_R]
      -- Linear LHS bound: `Spill + (d-1)/(n-1) + 1/(32 n) ≤ 3 * L_up * (r / N)`!
      have hLHS_le : (L_up : ℝ) * (r / N) + ((L_up : ℝ) + 1) * (r / N) * ρ' / (1 - ρ') +
          ((d : ℝ) - 1) / ((n : ℝ) - 1) + 1 / (32 * (n : ℝ)) ≤ 3 * (L_up : ℝ) * (r / N) := by
        rw [hrN_eq]
        nlinarith only [hSpill_lin, h32n, hLup_ge4, div_nonneg hr_pos.le hN_pos.le]
      let c₁ : ℝ := (1 - r / N) / (1 + r * (L_lo : ℝ) / N)
      let B_lo : ℝ := (d : ℝ) * r * (L_lo : ℝ) / N
      have hrLlo_le : r * (L_lo : ℝ) ≤ δ * (m : ℝ) := by
        have hfl : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
        rw [hbmin_amax] at hfl
        have hm1 := mul_le_mul_of_nonneg_left hfl hr_pos.le
        have hrew : r * (δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1))) = δ * (m : ℝ) / R ^ 2 := by
          dsimp only [r]; field_simp [hd1_pos.ne']
        have hdiv1 : δ * (m : ℝ) / R ^ 2 ≤ δ * (m : ℝ) := div_le_self (by positivity) hR2_ge1
        linarith only [hm1, hrew, hdiv1]
      have hδ80 : δ ≤ 1 / 80 := by
        have := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 80)
          (by nlinarith only [hR2_ge1] : (80 : ℝ) ≤ 80 * R ^ 2)
        linarith only [hδ_80, this]
      have hc1_ge : (1 / 2 : ℝ) ≤ c₁ := by
        dsimp only [c₁]
        have hrLN : r * (L_lo : ℝ) / N ≤ 1 / 80 := by
          rw [div_le_iff₀ hN_pos]; nlinarith only [hrLlo_le, hm_le_N, hδ80, hm_pos]
        rw [le_div_iff₀ (by positivity)]; linarith only [hr_le_N98, hrLN]
      have hH_ge : (d : ℝ) / 2 ≤ ((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) /
          (2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ))) := by
        have hLlo_le_m4 : (L_lo : ℝ) ≤ (m : ℝ) / 4 := by
          have h1 : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
          rw [hbmin_amax] at h1
          have h4 : (4 : ℝ) ≤ R ^ 2 * ((d : ℝ) - 1) := by nlinarith only [hR2_ge1, hd1000]
          have h2 : δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1)) ≤ (m : ℝ) / 4 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith only [hδ1, h4, hm_pos]
          linarith only [h1, h2]
        have hden_ge : (m : ℝ) / 2 ≤ (m : ℝ) + (d : ℝ) - (L_lo : ℝ) := by
          linarith only [hLlo_le_m4, hd_pos, hm_pos]
        have hden_pos : 0 < 2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ)) := by
          linarith only [hden_ge, hm_pos]
        have hnum_le : (d : ℝ) * ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) ≤
            (d : ℝ) / 4 * (2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ))) := by
          have hm_ge98_R : 98 * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_98d
          have hL1 : ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) ≤ (m : ℝ) / 4 := by
            dsimp only [r] at hrLlo_le; nlinarith only [hrLlo_le, hδ80, hm_ge98_R, hd_pos, hm_pos]
          nlinarith only [hL1, hden_ge, hd_pos]
        have hfrac : (d : ℝ) * ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) /
            (2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ))) ≤ (d : ℝ) / 4 := by
          rw [div_le_iff₀ hden_pos]; exact hnum_le
        linarith only [hfrac, hd1000]
      have hSav_ge : (1 / 8 : ℝ) * (B_lo / (1 / 2 + B_lo)) ≤
          (c₁ ^ 2 / (c₁ + B_lo)) * (r * (L_lo : ℝ) / N) *
            (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) /
              (2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ)))) := by
        have hB_pos : 0 < B_lo := by dsimp only [B_lo]; positivity
        have hc_mono : (1 / 2 : ℝ) ^ 2 / (1 / 2 + B_lo) ≤ c₁ ^ 2 / (c₁ + B_lo) := by
          rw [div_le_div_iff₀ (by linarith only [hB_pos]) (by linarith only [hc1_ge, hB_pos])]
          have hdiff : c₁ ^ 2 * (1 / 2 + B_lo) - (1 / 2 : ℝ) ^ 2 * (c₁ + B_lo) =
              (c₁ - 1 / 2) * (c₁ / 2 + (c₁ + 1 / 2) * B_lo) := by ring
          have hnn : 0 ≤ (c₁ - 1 / 2) * (c₁ / 2 + (c₁ + 1 / 2) * B_lo) :=
            mul_nonneg (by linarith only [hc1_ge]) (by positivity)
          linarith only [hdiff, hnn]
        have hmul := mul_le_mul
          (mul_le_mul_of_nonneg_right hc_mono (by positivity : 0 ≤ r * (L_lo : ℝ) / N)) hH_ge
          (by positivity) (by positivity)
        have hrew : (1 / 2 : ℝ) ^ 2 / (1 / 2 + B_lo) * (r * (L_lo : ℝ) / N) * ((d : ℝ) / 2) =
            (1 / 8 : ℝ) * (B_lo / (1 / 2 + B_lo)) := by dsimp only [B_lo]; ring
        linarith only [hmul, hrew]
      by_cases hB1 : 1 ≤ B_lo
      · have hSav_c : (1 / 12 : ℝ) ≤ (1 / 8 : ℝ) * (B_lo / (1 / 2 + B_lo)) := by
          have : (2 / 3 : ℝ) ≤ B_lo / (1 / 2 + B_lo) := by
            rw [le_div_iff₀ (by linarith only [hB1])]; linarith only [hB1]
          linarith only [this]
        linarith only [hLHS_le, hLup_rN_le, hSav_c, hSav_ge]
      · push Not at hB1
        have hSav_b : (1 / 12 : ℝ) * B_lo ≤ (1 / 8 : ℝ) * (B_lo / (1 / 2 + B_lo)) := by
          have hB_pos : 0 < B_lo := by dsimp only [B_lo]; positivity
          have h1 : (2 / 3 : ℝ) * B_lo ≤ B_lo / (1 / 2 + B_lo) := by
            rw [le_div_iff₀ (by linarith only [hB_pos])]; nlinarith only [hB_pos, hB1]
          linarith only [h1]
        have h3_le : 3 * (L_up : ℝ) * (r / N) ≤ (1 / 12 : ℝ) * B_lo := by
          have h1 : 3 * (L_up : ℝ) * (r / N) ≤ 6 * R ^ 4 * (L_lo : ℝ) * (r / N) := by
            nlinarith only [hLup_vs_Llo, div_nonneg hr_pos.le hN_pos.le]
          have h2 : 6 * R ^ 4 * (L_lo : ℝ) * (r / N) ≤
              (1 / 12 : ℝ) * (d : ℝ) * (L_lo : ℝ) * (r / N) := by
            have hcoef : 6 * R ^ 4 ≤ (1 / 12 : ℝ) * (d : ℝ) := by
              nlinarith only [hd_big_R8, hR8_ge_R4]
            have hnn : 0 ≤ (L_lo : ℝ) * (r / N) := by positivity
            nlinarith only [hcoef, hnn]
          have hrew : (1 / 12 : ℝ) * (d : ℝ) * (L_lo : ℝ) * (r / N) = (1 / 12 : ℝ) * B_lo := by
            dsimp only [B_lo]; ring
          linarith only [h1, h2, hrew]
        linarith only [hLHS_le, h3_le, hSav_b, hSav_ge]

/-! ### Part 5: Main Theorem — Full Polylogarithmic-Band Closure for Every `δ ∈ (0, 1)` -/

/-- **Main Theorem (Polylogarithmic-Depth General-Weight Giant-Step 3-Ray Closure)**:
For any fixed ray-spread `R ≥ 1`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, all `d : ℕ`
in the **polylogarithmic-to-linear depth band**
`10^{10} * R^8 * (log (n + 2))^2 ≤ d` and `2 * d + ⌈4 √(n log n)⌉₊ ≤ n`,
all positive ray weights `a : Fin (n - 2 * d) → ℝ`, `b : Fin (d - 1) → ℝ`, `c : Fin d → ℝ`,
`b0 : ℝ` with within-ray spread `≤ R`, and **every** `δ ∈ (0, 1)` (unconstrained `b0`), the
exact conjectured bound `treatProb ≤ 2 / (n - 1)` holds. -/
theorem generalGiantStep_treatProb_le_polylog_band {R : ℝ} (hR : 1 ≤ R) :
    ∃ N₀ : ℕ, ∀ n d : ℕ, N₀ ≤ n →
      10 ^ 10 * R ^ 8 * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (d : ℝ) →
      2 * d + Nat.ceil (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ n →
      ∀ (hm : 1 ≤ n - 2 * d) (hd : 3 ≤ d)
        (a : Fin (n - 2 * d) → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
        (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
        (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k),
        (∀ i₁ i₂, a i₁ ≤ R * a i₂) →
        (∀ j₁ j₂, b j₁ ≤ R * b j₂) →
        (∀ k₁ k₂, c k₁ ≤ R * c k₂) →
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).treatProb ≤
          2 / (((n - 2 * d + 2 * d : ℕ) : ℝ) - 1) := by
  obtain ⟨C_R, hCR_ge_base⟩ : ∃ C_R : ℕ, 10 ^ 6 * R ^ 8 ≤ (C_R : ℝ) :=
    exists_nat_ge (10 ^ 6 * R ^ 8)
  refine ⟨max 10000 (C_R ^ 4), ?_⟩
  intro n d hn hpolylog h2d hm hd a b c b0 ha hb hc hb0 hsumA hsumB hspA hspB hspC
  have hn_ge_10000 : 10000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge_CR4 : C_R ^ 4 ≤ n := le_trans (le_max_right _ _) hn
  have hmn : n - 2 * d + 2 * d = n := Nat.sub_add_cancel (by omega)
  have hR8_ge1 : 1 ≤ R ^ 8 := one_le_pow₀ hR
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_exp 1]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
  have hd_ge_1000 : 1000 ≤ d := by
    have h1 : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith only [hlog_ge1]
    have : (1000 : ℝ) ≤ (d : ℝ) := by nlinarith only [hpolylog, h1, hR8_ge1]
    exact_mod_cast this
  -- Split into Regime 0 (High Depth: `n < 10^5 * R^8 * d`) and Low/Mid Depth
  by_cases hhigh : (n : ℝ) < 10 ^ 5 * R ^ 8 * (d : ℝ)
  · -- **Regime 0 (High Depth)**: `treatProb_le_two_div_of_highDepth`
    have hm_ge : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ ((n - 2 * d : ℕ) : ℝ) := by
      have hceil : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          (Nat.ceil (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ n - 2 * d := by omega
      exact le_trans hceil (by exact_mod_cast hnat)
    have hd_ge : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (d : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog4 : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hn_pos] at h1; linarith
      have hCR_le : (C_R : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (C_R : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_CR4
        have h2 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (C_R : ℝ) ^ (4 : ℕ)) h1
          (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (C_R : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
        norm_num at h2; exact h2
      have hsq_le : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / (10 ^ 5 * R ^ 8) := by
        have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (5 / 4 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog4 hn_pos.le
          have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          linarith
        have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 * (n : ℝ) ^ (5 / 8 : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hpow : (2 * (n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ (5 / 4 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (5 / 8 : ℝ)) 2,
              ← Real.rpow_mul hn_pos.le]; norm_num
          linarith
        have hprod : (10 ^ 5 * R ^ 8) * (8 * (n : ℝ) ^ (5 / 8 : ℝ)) ≤ (n : ℝ) := by
          have h10 : 8 * (10 ^ 5 * R ^ 8) ≤ (C_R : ℝ) := by nlinarith only [hCR_ge_base, hR8_ge1]
          have hpow_le : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) ≤ (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            have : (1 / 4 : ℝ) + 5 / 8 = 7 / 8 := by norm_num
            rw [this]
            calc (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
                    (by norm_num)
              _ = (n : ℝ) := Real.rpow_one _
          have hnn : 0 ≤ (n : ℝ) ^ (5 / 8 : ℝ) := by positivity
          nlinarith only [h10, hCR_le, hpow_le, hnn]
        have h48 : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 8 * (n : ℝ) ^ (5 / 8 : ℝ) := by
          linarith only [hsq]
        rw [le_div_iff₀ (by positivity)]
        have h105 : 0 < 10 ^ 5 * R ^ 8 := by positivity
        nlinarith only [h48, hprod, h105]
      have hd_gt : (n : ℝ) / (10 ^ 5 * R ^ 8) < (d : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hmin_ge : 4 * Real.sqrt (((n - 2 * d + 2 * d : ℕ) : ℝ) *
        Real.log ((n - 2 * d + 2 * d : ℕ) : ℝ)) ≤ ((min d (n - 2 * d) : ℕ) : ℝ) := by
      rw [hmn, Nat.cast_min]; exact le_min hd_ge hm_ge
    have hnd := generalGiantStep_not_hasClosedDepth_pred_min hm hd a b c b0 ha hb hc hb0 hsumA hsumB
    exact treatProb_le_two_div_of_highDepth (d := min d (n - 2 * d)) (by omega) (by omega)
      (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB) hnd hmin_ge
  · -- **Low/Mid Depth (`10^5 * R^8 * d ≤ n`)**
    push Not at hhigh
    rw [← hmn] at hhigh hpolylog
    exact generalGiantStep_treatProb_le_polylog_low_depth hm hd_ge_1000 hR hhigh hpolylog
      a b c b0 ha hb hc hb0 hsumA hsumB hspA hspB hspC

end GiantStepPolylogBand

end Rwd
