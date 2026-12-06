/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.FiberBounds

/-!
# Three-Run Fiber Bounds (Theorems C and D)

Building on `Rwd.ThreeRayFiberBounds`, this file proves:
1. `isSimpleThreeInsert_of_rooted_threeRun`: any rooted simple `3`-run walk on
   `threeRayStepList a b c` satisfies `IsSimpleThreeInsertAssignment`.
2. `card_fiberR3_le` (**Theorem C on fibers**): for generic weights (`nB, nC ≥ 2`),
   `2 * (fiberR hm s σ 3).card ≤ 6 * ((m - 2k)(m - 2k - 1) + (2k - 2)(2k - 3))`.
3. `sum_card_fiberR3_unimodal_le` (**Theorem D on `k = 1` fibers**): summing
   `(fiberR hm s σ 3).card` over all unimodal permutations `runCount nB nC σ = 1` yields
   `≤ m * nB! * nC! * (2(nB - 1)(nB - 2) + 2(nC - 1)(nC - 2) + 6(nB - 1)(nC - 1))`.
-/

@[expose] public section

namespace Rwd

open Finset

/-! ### Section 1: 3-Run Fiber Bridge -/

private lemma fin3_eq_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> decide

private lemma threeInsert_shift_idx_step {M iv g0 g1 g2 : ℕ}
    (hi : iv < M) (_hg0 : g0 < M) (_hg1 : g1 < M) (_hg2 : g2 < M)
    (h01 : g0 ≠ g1) (h02 : g0 ≠ g2) (h12 : g1 ≠ g2) :
    let k3 := iv + (if g0 < iv + 1 then 1 else 0) +
      (if g1 < iv + 1 then 1 else 0) + (if g2 < iv + 1 then 1 else 0)
    let sh := if g0 = 0 ∨ g1 = 0 ∨ g2 = 0 then M + 2 else 0
    (k3 + sh) % (M + 3) =
      iv + (if g0 ≠ 0 ∧ g0 ≤ iv then 1 else 0) +
      (if g1 ≠ 0 ∧ g1 ≤ iv then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≤ iv then 1 else 0) := by
  dsimp only
  set a0 := if g0 < iv + 1 then 1 else 0
  set a1 := if g1 < iv + 1 then 1 else 0
  set a2 := if g2 < iv + 1 then 1 else 0
  set r0 := if g0 ≠ 0 ∧ g0 ≤ iv then 1 else 0
  set r1 := if g1 ≠ 0 ∧ g1 ≤ iv then 1 else 0
  set r2 := if g2 ≠ 0 ∧ g2 ≤ iv then 1 else 0
  set sh := if g0 = 0 ∨ g1 = 0 ∨ g2 = 0 then M + 2 else 0
  have ha0 : (g0 ≤ iv → a0 = 1) ∧ (iv < g0 → a0 = 0) :=
    ⟨fun h ↦ ite_eq_left (by omega), fun h ↦ ite_eq_right (by omega)⟩
  have ha1 : (g1 ≤ iv → a1 = 1) ∧ (iv < g1 → a1 = 0) :=
    ⟨fun h ↦ ite_eq_left (by omega), fun h ↦ ite_eq_right (by omega)⟩
  have ha2 : (g2 ≤ iv → a2 = 1) ∧ (iv < g2 → a2 = 0) :=
    ⟨fun h ↦ ite_eq_left (by omega), fun h ↦ ite_eq_right (by omega)⟩
  have hr0 : (g0 ≠ 0 ∧ g0 ≤ iv → r0 = 1) ∧ (¬ (g0 ≠ 0 ∧ g0 ≤ iv) → r0 = 0) :=
    ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩
  have hr1 : (g1 ≠ 0 ∧ g1 ≤ iv → r1 = 1) ∧ (¬ (g1 ≠ 0 ∧ g1 ≤ iv) → r1 = 0) :=
    ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩
  have hr2 : (g2 ≠ 0 ∧ g2 ≤ iv → r2 = 1) ∧ (¬ (g2 ≠ 0 ∧ g2 ≤ iv) → r2 = 0) :=
    ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩
  have ha0_le : a0 ≤ 1 := by dsimp [a0]; split_ifs <;> omega
  have ha1_le : a1 ≤ 1 := by dsimp [a1]; split_ifs <;> omega
  have ha2_le : a2 ≤ 1 := by dsimp [a2]; split_ifs <;> omega
  have hsh_lt : sh < M + 3 := by dsimp [sh]; split_ifs <;> omega
  have hk_lt : iv + a0 + a1 + a2 < M + 3 := by omega
  have hmod : (iv + a0 + a1 + a2 + sh) % (M + 3) =
      if iv + a0 + a1 + a2 + sh < M + 3 then iv + a0 + a1 + a2 + sh
      else iv + a0 + a1 + a2 + sh - (M + 3) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · calc (iv + a0 + a1 + a2 + sh) % (M + 3)
          = ((iv + a0 + a1 + a2 + sh - (M + 3)) + (M + 3)) % (M + 3) := by congr 1; omega
        _ = (iv + a0 + a1 + a2 + sh - (M + 3)) % (M + 3) := Nat.add_mod_right _ _
        _ = iv + a0 + a1 + a2 + sh - (M + 3) := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hlink : ∀ (g a r : ℕ), (g ≤ iv → a = 1) → (iv < g → a = 0) →
      (g ≠ 0 ∧ g ≤ iv → r = 1) → (¬ (g ≠ 0 ∧ g ≤ iv) → r = 0) →
      (g ≠ 0 → a = r) ∧ (g = 0 → a = 1 ∧ r = 0) := by
    intro g a r h1 h2 h3 h4
    constructor
    · intro hne
      by_cases hle : g ≤ iv
      · rw [h1 hle, h3 ⟨hne, hle⟩]
      · rw [h2 (by omega), h4 (by omega)]
    · intro hz
      exact ⟨h1 (by omega), h4 (by omega)⟩
  have hl0 := hlink g0 a0 r0 ha0.1 ha0.2 hr0.1 hr0.2
  have hl1 := hlink g1 a1 r1 ha1.1 ha1.2 hr1.1 hr1.2
  have hl2 := hlink g2 a2 r2 ha2.1 ha2.2 hr2.1 hr2.2
  by_cases h0 : g0 = 0
  · have hsh_eq : sh = M + 2 := ite_eq_left (Or.inl h0)
    have := hl0.2 h0; have := hl1.1 (by omega); have := hl2.1 (by omega)
    rw [ite_eq_right (by omega)]; omega
  · by_cases h1 : g1 = 0
    · have hsh_eq : sh = M + 2 := ite_eq_left (Or.inr (Or.inl h1))
      have := hl0.1 h0; have := hl1.2 h1; have := hl2.1 (by omega)
      rw [ite_eq_right (by omega)]; omega
    · by_cases h2 : g2 = 0
      · have hsh_eq : sh = M + 2 := ite_eq_left (Or.inr (Or.inr h2))
        have := hl0.1 h0; have := hl1.1 h1; have := hl2.2 h2
        rw [ite_eq_right (by omega)]; omega
      · have hsh_eq : sh = 0 := ite_eq_right (by tauto)
        have := hl0.1 h0; have := hl1.1 h1; have := hl2.1 h2
        rw [ite_eq_left (by omega)]; omega

private lemma threeInsert_shift_idx_ins {M gx gy gz : ℕ}
    (hgx : gx < M) (hgy : gy < M) (hgz : gz < M)
    (hxy : gx ≠ gy) (hxz : gx ≠ gz) (hyz : gy ≠ gz) :
    let kx := gx + (if gy < gx then 1 else 0) + (if gz < gx then 1 else 0)
    let sh := if gx = 0 ∨ gy = 0 ∨ gz = 0 then M + 2 else 0
    let cx := if gx = 0 then M else gx
    let cy := if gy = 0 then M else gy
    let cz := if gz = 0 then M else gz
    (kx + sh) % (M + 3) = cx + (if cy < cx then 1 else 0) + (if cz < cx then 1 else 0) := by
  dsimp only
  set kx := gx + (if gy < gx then 1 else 0) + (if gz < gx then 1 else 0)
  set sh := if gx = 0 ∨ gy = 0 ∨ gz = 0 then M + 2 else 0
  have hsh_lt : sh < M + 3 := by dsimp [sh]; split_ifs <;> omega
  have hkx_lt : kx < M + 3 := by dsimp [kx]; split_ifs <;> omega
  have hmod : (kx + sh) % (M + 3) =
      if kx + sh < M + 3 then kx + sh else kx + sh - (M + 3) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · calc (kx + sh) % (M + 3) = ((kx + sh - (M + 3)) + (M + 3)) % (M + 3) := by congr 1; omega
        _ = (kx + sh - (M + 3)) % (M + 3) := Nat.add_mod_right _ _
        _ = kx + sh - (M + 3) := Nat.mod_eq_of_lt (by omega)
  rw [hmod]; dsimp only [kx]
  by_cases hx0 : gx = 0
  · have hsh_eq : sh = M + 2 := ite_eq_left (Or.inl hx0)
    have hy0 : gy ≠ 0 := by omega
    have hz0 : gz ≠ 0 := by omega
    simp only [hsh_eq, hx0, hy0, hz0, ite_true, ite_false, Nat.not_lt_zero]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    omega
  · by_cases hy0 : gy = 0
    · have hsh_eq : sh = M + 2 := ite_eq_left (Or.inr (Or.inl hy0))
      have hz0 : gz ≠ 0 := by omega
      simp only [hsh_eq, hx0, hy0, hz0, ite_true, ite_false]
      have hyx : 0 < gx := by omega
      have hmy : ¬ (M < gx) := by omega
      simp only [hyx, hmy, ite_true, ite_false]
      by_cases hzx : gz < gx
      · simp only [hzx, ite_true]; rw [ite_eq_right (by omega)]; omega
      · simp only [hzx, ite_false]; rw [ite_eq_right (by omega)]; omega
    · by_cases hz0 : gz = 0
      · have hsh_eq : sh = M + 2 := ite_eq_left (Or.inr (Or.inr hz0))
        simp only [hsh_eq, hx0, hy0, hz0, ite_true, ite_false]
        have hzx : 0 < gx := by omega
        have hmz : ¬ (M < gx) := by omega
        simp only [hzx, hmz, ite_true, ite_false]
        by_cases hyx : gy < gx
        · simp only [hyx, ite_true]; rw [ite_eq_right (by omega)]; omega
        · simp only [hyx, ite_false]; rw [ite_eq_right (by omega)]; omega
      · have hsh_eq : sh = 0 := ite_eq_right (by tauto)
        simp only [hsh_eq, hx0, hy0, hz0, ite_false]
        rw [ite_eq_left (by split_ifs <;> omega)]
        omega

/-- **3-Run Fiber Bridge**: if a rooted simple walk `π` on `threeRayStepList a b c` places
`A`-step `τ 0` at `g_ext`, `τ 1` at `g₁`, and `τ 2` at `g₂` (pairwise distinct), then
`IsSimpleThreeInsertAssignment` holds for `(useMax, τ)`. -/
lemma isSimpleThreeInsert_of_rooted_threeRun {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (π : Equiv.Perm (Fin (nB + nC + 3)))
    (h0 : (π ⟨0, by omega⟩).val < nB + nC)
    (hsimp : (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π)
    (g_max g_min g₁ g₂ : Fin (nB + nC)) (useMax : Bool) (τ : Equiv.Perm (Fin 3))
    (h01 : (if useMax then g_max else g_min) ≠ g₁)
    (h02 : (if useMax then g_max else g_min) ≠ g₂)
    (h12 : g₁ ≠ g₂)
    (hg0 : gapOfA (by omega : 0 < nB + nC) π (τ 0) = if useMax then g_max else g_min)
    (hg1 : gapOfA (by omega : 0 < nB + nC) π (τ 1) = g₁)
    (hg2 : gapOfA (by omega : 0 < nB + nC) π (τ 2) = g₂) :
    IsSimpleThreeInsertAssignment (residualSteps b c (residualPerm π))
      (residualSteps_u_pos hb hc _) (residualSteps_sum_u hb_sum hc_sum _)
      (residualSteps_sum_v hb_sum hc_sum _) g_max g_min g₁ g₂ ha ha_sum useMax τ := by
  have hm : 0 < nB + nC := by omega
  let _ : NeZero (nB + nC + 3) := ⟨by omega⟩
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let σ := residualPerm π
  let r := residualSteps b c σ
  set g₀ := if useMax then g_max else g_min
  have hsum3 : a (τ 0) + a (τ 1) + a (τ 2) = 1 := by
    have h := Equiv.sum_comp τ a; rw [Fin.sum_univ_three] at h; exact h.trans ha_sum
  let s3 := threeInsertStepList r (residualSteps_u_pos hb hc _)
    (residualSteps_sum_u hb_sum hc_sum _)
    (residualSteps_sum_v hb_sum hc_sum _) (ha (τ 0)) (ha (τ 1)) (ha (τ 2)) hsum3
  let π3 := threeInsertPerm g₀ g₁ g₂
  let sh_nat : ℕ := if g₀.val = 0 ∨ g₁.val = 0 ∨ g₂.val = 0 then nB + nC + 2 else 0
  let sh : Fin (nB + nC + 3) := ⟨sh_nat, by dsimp [sh_nat]; split_ifs <;> omega⟩
  let π_sh : Equiv.Perm (Fin (nB + nC + 3)) := π * addShiftPerm sh
  have hsimp_sh : s.IsSimpleWalk π_sh := (isSimpleWalk_comp_addShift s π sh).mpr hsimp
  -- Compute positions of the 3 `A`-steps in `π`
  have hbc_mono : ∀ x y : Fin (nB + nC + 3), x.val < y.val →
      bcCountBefore π x ≤ bcCountBefore π y := fun x y hxy ↦
    Finset.card_le_card fun q hq ↦ by
      simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact ⟨lt_trans hq.1 hxy, hq.2⟩
  have hA_cmp : ∀ x y : Fin 3, x ≠ y →
      ((π.symm ⟨nB + nC + (τ x).val, by omega⟩).val <
        (π.symm ⟨nB + nC + (τ y).val, by omega⟩).val ↔
       (if (gapOfA hm π (τ x)).val = 0 then nB + nC else (gapOfA hm π (τ x)).val) <
       (if (gapOfA hm π (τ y)).val = 0 then nB + nC else (gapOfA hm π (τ y)).val)) := by
    intro x y hxy
    have hcx := (gapOfA_eq_iff hm π h0 (τ x) (gapOfA hm π (τ x))).mp rfl
    have hcy := (gapOfA_eq_iff hm π h0 (τ y) (gapOfA hm π (τ y))).mp rfl
    dsimp only at hcx hcy
    have hne_g : gapOfA hm π (τ x) ≠ gapOfA hm π (τ y) := by
      have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
      have hy3 : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp
      rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
      · exact absurd rfl hxy
      · rw [hg0, hg1]; exact h01
      · rw [hg0, hg2]; exact h02
      · rw [hg1, hg0]; exact Ne.symm h01
      · exact absurd rfl hxy
      · rw [hg1, hg2]; exact h12
      · rw [hg2, hg0]; exact Ne.symm h02
      · rw [hg2, hg1]; exact Ne.symm h12
      · exact absurd rfl hxy
    have hne_c : (if (gapOfA hm π (τ x)).val = 0 then nB + nC else (gapOfA hm π (τ x)).val) ≠
        (if (gapOfA hm π (τ y)).val = 0 then nB + nC else (gapOfA hm π (τ y)).val) := by
      split_ifs with hx0 hy0
      · exact absurd (Fin.ext (hx0.trans hy0.symm)) hne_g
      · have := (gapOfA hm π (τ y)).isLt; omega
      · have := (gapOfA hm π (τ x)).isLt; omega
      · exact fun h ↦ hne_g (Fin.ext h)
    have hne_p : (π.symm ⟨nB + nC + (τ x).val, by omega⟩).val ≠
        (π.symm ⟨nB + nC + (τ y).val, by omega⟩).val := fun hv ↦ by
      have heq := π.symm.injective (Fin.ext hv)
      have hv' := congrArg Fin.val heq; dsimp at hv'
      exact hxy (τ.injective (Fin.ext (by omega)))
    constructor
    · intro hlt; have := hbc_mono _ _ hlt; omega
    · intro hlt; by_contra hge
      have := hbc_mono _ _ (show (π.symm ⟨nB + nC + (τ y).val, by omega⟩).val <
        (π.symm ⟨nB + nC + (τ x).val, by omega⟩).val by omega); omega
  have hA_val : ∀ x : Fin 3,
      (π.symm ⟨nB + nC + (τ x).val, by omega⟩).val =
      (if (gapOfA hm π (τ x)).val = 0 then nB + nC else (gapOfA hm π (τ x)).val) +
      (Finset.univ.filter fun y : Fin 3 ↦
        (if (gapOfA hm π (τ y)).val = 0 then nB + nC else (gapOfA hm π (τ y)).val) <
        (if (gapOfA hm π (τ x)).val = 0 then nB + nC else (gapOfA hm π (τ x)).val)).card := by
    intro x
    rw [symm_A_val_eq π (τ x)]
    have hcx := (gapOfA_eq_iff hm π h0 (τ x) (gapOfA hm π (τ x))).mp rfl
    dsimp only at hcx
    rw [hcx]
    congr 1
    refine Finset.card_bij (fun j _ ↦ τ.symm j) ?_ ?_ ?_
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hne : τ.symm j ≠ x := fun h ↦ by
        have : j = τ x := by rw [← h, Equiv.apply_symm_apply]
        rw [this] at hlt; exact lt_irrefl _ hlt
      have h := (hA_cmp (τ.symm j) x hne).mp (by simpa only [Equiv.apply_symm_apply] using hlt)
      simpa only [Equiv.apply_symm_apply] using h
    · intro j₁ _ j₂ _ h; exact τ.symm.injective h
    · intro y hy
      have hlt := (Finset.mem_filter.mp hy).2
      have hne : y ≠ x := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      refine ⟨τ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA_cmp y x hne).mpr hlt⟩,
        Equiv.symm_apply_apply τ y⟩
  have hbc_pos : ∀ i : Fin (nB + nC),
      (bcPos π i).val = i.val + (if g₀.val ≠ 0 ∧ g₀.val ≤ i.val then 1 else 0) +
        (if g₁.val ≠ 0 ∧ g₁.val ≤ i.val then 1 else 0) +
        (if g₂.val ≠ 0 ∧ g₂.val ≤ i.val then 1 else 0) := by
    intro i
    rw [bcPos_val_eq hm π h0 i]
    have huniv : (Finset.univ : Finset (Fin 3)) = {τ 0, τ 1, τ 2} := by
      ext j; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      have h3 := fin3_eq_cases (τ.symm j)
      rcases h3 with h | h | h <;> [left; right; right]
      · rw [← h, Equiv.apply_symm_apply]
      · left; rw [← h, Equiv.apply_symm_apply]
      · right; rw [← h, Equiv.apply_symm_apply]
    have ht01 : τ 0 ≠ τ 1 := fun h ↦ absurd (τ.injective h) (by decide)
    have ht02 : τ 0 ≠ τ 2 := fun h ↦ absurd (τ.injective h) (by decide)
    have ht12 : τ 1 ≠ τ 2 := fun h ↦ absurd (τ.injective h) (by decide)
    rw [Finset.card_filter, huniv, Finset.sum_insert (by simp [ht01, ht02]),
      Finset.sum_insert (by simp [ht12]), Finset.sum_singleton, hg0, hg1, hg2]
    dsimp only; omega
  -- Verify `s3.steps (π3 k) = s.steps (π_sh k)` for every `k : Fin (nB + nC + 3)`
  have hsteps : ∀ k : Fin (nB + nC + 3), s3.steps (π3 k) = s.steps (π_sh k) := by
    intro k
    have hadd_sh : π_sh k = π ⟨(k.val + sh_nat) % (nB + nC + 3), Nat.mod_lt _ (by omega)⟩ := rfl
    set x := π3 k
    by_cases hxm : x.val < nB + nC
    · let i : Fin (nB + nC) := ⟨x.val, hxm⟩
      have hπ3 := threeInsertPerm_apply_step h01 h02 h12 i
      have hk_eq : k.val = i.val + insCount g₀ g₁ g₂ (i.val + 1) := by
        have hx_eq : x = ⟨i.val, by omega⟩ := Fin.ext rfl
        exact congrArg Fin.val (π3.injective (hx_eq.trans hπ3.symm))
      have hidx : (k.val + sh_nat) % (nB + nC + 3) = (bcPos π i).val := by
        rw [hk_eq, hbc_pos i]
        have h := threeInsert_shift_idx_step i.isLt g₀.isLt g₁.isLt g₂.isLt
          (fun h ↦ h01 (Fin.ext h)) (fun h ↦ h02 (Fin.ext h)) (fun h ↦ h12 (Fin.ext h))
        simpa only [insCount, sh_nat, add_assoc] using h
      rw [hadd_sh]
      have hfin : (⟨(k.val + sh_nat) % (nB + nC + 3), Nat.mod_lt _ (by omega)⟩ :
          Fin (nB + nC + 3)) = bcPos π i := Fin.ext hidx
      rw [hfin]
      have hlt_bc : (π (bcPos π i)).val < nB + nC := bcPos_lt_m π i
      have hxs : s3.steps x = r i := by simp [s3, threeInsertStepList, hxm, i]
      have hss : s.steps (π (bcPos π i)) = r i := by
        simp only [s, threeRayStepList, dite_eq_left hlt_bc, r, residualSteps, σ, residualPerm]; rfl
      rw [hxs, hss]
    · by_cases hxm0 : x.val = nB + nC
      · have hπ3 := threeInsertPerm_apply_ins0 h01 h02
        have hk_eq : k.val = g₀.val + insCount g₀ g₁ g₂ g₀.val := by
          have hx_eq : x = ⟨nB + nC, by omega⟩ := Fin.ext hxm0
          exact congrArg Fin.val (π3.injective (hx_eq.trans hπ3.symm))
        have hidx : (k.val + sh_nat) % (nB + nC + 3) =
            (π.symm ⟨nB + nC + (τ 0).val, by omega⟩).val := by
          rw [hk_eq, hA_val 0, hg0]
          have hcard : (Finset.univ.filter fun y : Fin 3 ↦
              (if (gapOfA hm π (τ y)).val = 0 then nB + nC else (gapOfA hm π (τ y)).val) <
              (if g₀.val = 0 then nB + nC else g₀.val)).card =
            (if (if g₁.val = 0 then nB + nC else g₁.val) <
                (if g₀.val = 0 then nB + nC else g₀.val) then 1 else 0) +
            (if (if g₂.val = 0 then nB + nC else g₂.val) <
                (if g₀.val = 0 then nB + nC else g₀.val) then 1 else 0) := by
            rw [Finset.card_filter, Fin.sum_univ_three, hg0, hg1, hg2]; simp
          rw [hcard]
          have hins : insCount g₀ g₁ g₂ g₀.val =
              (if g₁.val < g₀.val then 1 else 0) + (if g₂.val < g₀.val then 1 else 0) := by
            unfold insCount; simp
          rw [hins]
          have h := threeInsert_shift_idx_ins g₀.isLt g₁.isLt g₂.isLt
            (fun h ↦ h01 (Fin.ext h)) (fun h ↦ h02 (Fin.ext h)) (fun h ↦ h12 (Fin.ext h))
          simpa only [sh_nat, add_assoc] using h
        rw [hadd_sh]
        have hfin : (⟨(k.val + sh_nat) % (nB + nC + 3), Nat.mod_lt _ (by omega)⟩ :
            Fin (nB + nC + 3)) = π.symm ⟨nB + nC + (τ 0).val, by omega⟩ := Fin.ext hidx
        rw [hfin, Equiv.apply_symm_apply]
        have hnotm : ¬ (nB + nC + (τ 0).val < nB + nC) := by omega
        have hsub : nB + nC + (τ 0).val - (nB + nC) = (τ 0).val := by omega
        simp [s3, threeInsertStepList, hxm0, s, threeRayStepList, hnotm, hsub]
      · by_cases hxm1 : x.val = nB + nC + 1
        · have hπ3 := threeInsertPerm_apply_ins1 h01 h12
          have hk_eq : k.val = g₁.val + insCount g₀ g₁ g₂ g₁.val := by
            have hx_eq : x = ⟨nB + nC + 1, by omega⟩ := Fin.ext hxm1
            exact congrArg Fin.val (π3.injective (hx_eq.trans hπ3.symm))
          have hidx : (k.val + sh_nat) % (nB + nC + 3) =
              (π.symm ⟨nB + nC + (τ 1).val, by omega⟩).val := by
            rw [hk_eq, hA_val 1, hg1]
            have hcard : (Finset.univ.filter fun y : Fin 3 ↦
                (if (gapOfA hm π (τ y)).val = 0 then nB + nC else (gapOfA hm π (τ y)).val) <
                (if g₁.val = 0 then nB + nC else g₁.val)).card =
              (if (if g₀.val = 0 then nB + nC else g₀.val) <
                  (if g₁.val = 0 then nB + nC else g₁.val) then 1 else 0) +
              (if (if g₂.val = 0 then nB + nC else g₂.val) <
                  (if g₁.val = 0 then nB + nC else g₁.val) then 1 else 0) := by
              rw [Finset.card_filter, Fin.sum_univ_three, hg0, hg1, hg2]; simp
            rw [hcard]
            have hins : insCount g₀ g₁ g₂ g₁.val =
                (if g₀.val < g₁.val then 1 else 0) + (if g₂.val < g₁.val then 1 else 0) := by
              unfold insCount; simp
            rw [hins]
            have h := threeInsert_shift_idx_ins g₁.isLt g₀.isLt g₂.isLt
              (fun h ↦ h01 (Fin.ext h.symm)) (fun h ↦ h12 (Fin.ext h)) (fun h ↦ h02 (Fin.ext h))
            have hor : (g₁.val = 0 ∨ g₀.val = 0 ∨ g₂.val = 0) ↔
                (g₀.val = 0 ∨ g₁.val = 0 ∨ g₂.val = 0) := by tauto
            simpa only [sh_nat, hor, add_assoc] using h
          rw [hadd_sh]
          have hfin : (⟨(k.val + sh_nat) % (nB + nC + 3), Nat.mod_lt _ (by omega)⟩ :
              Fin (nB + nC + 3)) = π.symm ⟨nB + nC + (τ 1).val, by omega⟩ := Fin.ext hidx
          rw [hfin, Equiv.apply_symm_apply]
          have hnotm : ¬ (nB + nC + (τ 1).val < nB + nC) := by omega
          have hsub : nB + nC + (τ 1).val - (nB + nC) = (τ 1).val := by omega
          simp [s3, threeInsertStepList, hxm1, s, threeRayStepList, hnotm, hsub]
        · have hxm2 : x.val = nB + nC + 2 := by have := x.isLt; omega
          have hπ3 := threeInsertPerm_apply_ins2 h02 h12
          have hk_eq : k.val = g₂.val + insCount g₀ g₁ g₂ g₂.val := by
            have hx_eq : x = ⟨nB + nC + 2, by omega⟩ := Fin.ext hxm2
            exact congrArg Fin.val (π3.injective (hx_eq.trans hπ3.symm))
          have hidx : (k.val + sh_nat) % (nB + nC + 3) =
              (π.symm ⟨nB + nC + (τ 2).val, by omega⟩).val := by
            rw [hk_eq, hA_val 2, hg2]
            have hcard : (Finset.univ.filter fun y : Fin 3 ↦
                (if (gapOfA hm π (τ y)).val = 0 then nB + nC else (gapOfA hm π (τ y)).val) <
                (if g₂.val = 0 then nB + nC else g₂.val)).card =
              (if (if g₀.val = 0 then nB + nC else g₀.val) <
                  (if g₂.val = 0 then nB + nC else g₂.val) then 1 else 0) +
              (if (if g₁.val = 0 then nB + nC else g₁.val) <
                  (if g₂.val = 0 then nB + nC else g₂.val) then 1 else 0) := by
              rw [Finset.card_filter, Fin.sum_univ_three, hg0, hg1, hg2]; simp
            rw [hcard]
            have hins : insCount g₀ g₁ g₂ g₂.val =
                (if g₀.val < g₂.val then 1 else 0) + (if g₁.val < g₂.val then 1 else 0) := by
              unfold insCount; simp
            rw [hins]
            have h := threeInsert_shift_idx_ins g₂.isLt g₀.isLt g₁.isLt
              (fun h ↦ h02 (Fin.ext h.symm)) (fun h ↦ h12 (Fin.ext h.symm))
              (fun h ↦ h01 (Fin.ext h))
            have hor : (g₂.val = 0 ∨ g₀.val = 0 ∨ g₁.val = 0) ↔
                (g₀.val = 0 ∨ g₁.val = 0 ∨ g₂.val = 0) := by tauto
            simpa only [sh_nat, hor, add_assoc] using h
          rw [hadd_sh]
          have hfin : (⟨(k.val + sh_nat) % (nB + nC + 3), Nat.mod_lt _ (by omega)⟩ :
              Fin (nB + nC + 3)) = π.symm ⟨nB + nC + (τ 2).val, by omega⟩ := Fin.ext hidx
          rw [hfin, Equiv.apply_symm_apply]
          have hnotm : ¬ (nB + nC + (τ 2).val < nB + nC) := by omega
          have hsub : nB + nC + (τ 2).val - (nB + nC) = (τ 2).val := by omega
          simp [s3, threeInsertStepList, hxm, hxm0, hxm1, s, threeRayStepList, hnotm, hsub]
  exact (isSimpleWalk_of_steps_eq s3 s π3 π_sh hsteps).mpr hsimp_sh

/-! ### Section 2: 3-Run Fiber Bound (Theorem C) -/

/-- Helper: on a finite set `S` with an injective real-valued function `f`, the number of
ordered pairs `(x, y) ∈ S × S` with `f x < f y` satisfies `2 * card = S.card * (S.card - 1)`. -/
lemma two_mul_card_ordered_pairs {α : Type*} (S : Finset α)
    (f : α → ℝ) (hf : Function.Injective f) :
    open Classical in
    2 * ((S ×ˢ S).filter fun p ↦ f p.1 < f p.2).card = S.card * (S.card - 1) := by
  classical
  let L := (S ×ˢ S).filter fun p ↦ f p.1 < f p.2
  let G := (S ×ˢ S).filter fun p ↦ f p.2 < f p.1
  let D := (S ×ˢ S).filter fun p ↦ p.1 = p.2
  have hLG : L.card = G.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [L, G, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨x, y⟩ hp
      simp only [L, G, mem_filter, mem_product] at hp ⊢
      exact ⟨(y, x), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hD : D.card = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 h
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact Prod.ext h (by rw [← e1, ← e2, h])
    · intro x hx; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
  have hunion : S ×ˢ S = L ∪ G ∪ D := by
    ext ⟨x, y⟩
    simp only [L, G, D, mem_union, mem_filter, mem_product]
    constructor
    · intro h
      rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
      · left; left; exact ⟨h, hlt⟩
      · right; exact ⟨h, hf heq⟩
      · left; right; exact ⟨h, hgt⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdLG : Disjoint L G := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [L, G, mem_filter] at h1 h2; linarith
  have hdLGD : Disjoint (L ∪ G) D := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [L, G, D, mem_union, mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> rw [h2.2] at h1 <;> exact lt_irrefl _ h1.2
  have htot := congrArg Finset.card hunion
  rw [Finset.card_product, Finset.card_union_of_disjoint hdLGD,
    Finset.card_union_of_disjoint hdLG, hLG, hD] at htot
  cases hc : S.card with
  | zero =>
    have hSe : S = ∅ := Finset.card_eq_zero.mp hc
    subst hSe; simp
  | succ k => rw [hc] at htot; simp only [Nat.add_sub_cancel]; nlinarith

/-- **3-Run Fiber Bound (Theorem C)**: for generic weights (`nB, nC ≥ 2`), every residual fiber `σ`
with `k = runCount nB nC σ` satisfies
`2 * (fiberR hm s σ 3).card ≤ 6 * ((m - 2k)(m - 2k - 1) + (2k - 2)(2k - 3))`. -/
theorem card_fiberR3_le {nB nC : ℕ} (hB : 2 ≤ nB) (hC : 2 ≤ nC) [NeZero (nB + nC)]
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) (σ : Equiv.Perm (Fin (nB + nC))) :
    2 * (fiberR (by omega : 0 < nB + nC)
      (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) σ 3).card ≤
      6 * ((nB + nC - 2 * runCount nB nC σ) * (nB + nC - 2 * runCount nB nC σ - 1) +
        (2 * runCount nB nC σ - 2) * (2 * runCount nB nC σ - 3)) := by
  classical
  have hm : 0 < nB + nC := by omega
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let r := residualSteps b c σ
  let hr_u := residualSteps_u_pos hb hc σ
  let hr_sum_u := residualSteps_sum_u hb_sum hc_sum σ
  let hr_sum_v := residualSteps_sum_v hb_sum hc_sum σ
  have hinj : Function.Injective (gapHeight r) := gapHeight_residualSteps_inj hgen σ
  obtain ⟨g_max, _, hmax_⟩ := Finset.exists_max_image Finset.univ (gapHeight r)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨g_min, _, hmin_⟩ := Finset.exists_min_image Finset.univ (gapHeight r)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmax : ∀ x, gapHeight r x ≤ gapHeight r g_max := fun x ↦ hmax_ x (Finset.mem_univ x)
  have hmin : ∀ x, gapHeight r g_min ≤ gapHeight r x := fun x ↦ hmin_ x (Finset.mem_univ x)
  have hmax_BC : isBCGap σ g_max := isBCGap_of_max_gapHeight hb hc hb_sum hc_sum σ g_max hmax
  have hmin_CB : isCBGap σ g_min := isCBGap_of_min_gapHeight hb hc hb_sum hc_sum σ g_min hmin
  have hmax_ne_min : g_max ≠ g_min := fun h ↦ by
    rw [h] at hmax_BC; have := hmax_BC.1; have := hmin_CB.1; omega
  -- Define interior gaps `I` and non-extremal transition gaps `E`
  let I : Finset (Fin (nB + nC)) := Finset.univ.filter fun g ↦ ¬ isTransGap σ g
  let E : Finset (Fin (nB + nC)) :=
    (Finset.univ.filter (isTransGap σ)).filter fun g ↦ g ≠ g_max ∧ g ≠ g_min
  have hI_card : I.card = nB + nC - 2 * runCount nB nC σ := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (nB + nC)))) (p := isTransGap σ)
    rw [card_isTransGap_eq_two_mul_runCount] at hcomp
    simp only [Finset.card_univ, Fintype.card_fin] at hcomp
    change (2 * runCount nB nC σ) + I.card = nB + nC at hcomp
    omega
  have hE_card : E.card = 2 * runCount nB nC σ - 2 := by
    have hsub : ({g_max, g_min} : Finset (Fin (nB + nC))) ⊆ Finset.univ.filter (isTransGap σ) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl
      · exact Or.inl hmax_BC
      · exact Or.inr hmin_CB
    have hE_eq : E = (Finset.univ.filter (isTransGap σ)) \ {g_max, g_min} := by
      ext x; simp [E, mem_sdiff, mem_insert, mem_singleton]
    rw [hE_eq, Finset.card_sdiff_of_subset hsub, card_isTransGap_eq_two_mul_runCount,
      Finset.card_pair hmax_ne_min]
  -- Height-ordered parity-valid pairs `P = P_I ∪ P_E`
  let P_I := (I ×ˢ I).filter fun q ↦ gapHeight r q.1 < gapHeight r q.2
  let P_E := (E ×ˢ E).filter fun q ↦ gapHeight r q.1 < gapHeight r q.2
  let P := P_I ∪ P_E
  have hP_disj : Disjoint P_I P_E := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have hI1 : ¬ isTransGap σ q.1 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
    have hE1 : isTransGap σ q.1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).1).2
    exact hI1 hE1
  have h2P : 2 * P.card =
      (nB + nC - 2 * runCount nB nC σ) * (nB + nC - 2 * runCount nB nC σ - 1) +
      (2 * runCount nB nC σ - 2) * (2 * runCount nB nC σ - 3) := by
    rw [Finset.card_union_of_disjoint hP_disj, mul_add,
      two_mul_card_ordered_pairs I (gapHeight r) hinj,
      two_mul_card_ordered_pairs E (gapHeight r) hinj, hI_card, hE_card]
    rw [Nat.sub_sub (2 * runCount nB nC σ) 2 1]
  have hP_valid : ∀ q ∈ P, q.1 ≠ g_max ∧ q.1 ≠ g_min ∧ q.2 ≠ g_max ∧ q.2 ≠ g_min ∧
      gapHeight r q.1 < gapHeight r q.2 := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp h1
      obtain ⟨h1I, h2I⟩ := Finset.mem_product.mp hp
      have n1 : ¬ isTransGap σ q.1 := (Finset.mem_filter.mp h1I).2
      have n2 : ¬ isTransGap σ q.2 := (Finset.mem_filter.mp h2I).2
      exact ⟨fun h ↦ n1 (h ▸ Or.inl hmax_BC), fun h ↦ n1 (h ▸ Or.inr hmin_CB),
        fun h ↦ n2 (h ▸ Or.inl hmax_BC), fun h ↦ n2 (h ▸ Or.inr hmin_CB), hlt⟩
    · obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp h2
      obtain ⟨h1E, h2E⟩ := Finset.mem_product.mp hp
      have e1 := (Finset.mem_filter.mp h1E).2
      have e2 := (Finset.mem_filter.mp h2E).2
      exact ⟨e1.1, e1.2, e2.1, e2.2, hlt⟩
  -- Target set `T` of valid `((g₁, g₂), (useMax, τ))` passing `IsSimpleThreeInsertAssignment`
  let T : Finset ((Fin (nB + nC) × Fin (nB + nC)) × (Bool × Equiv.Perm (Fin 3))) :=
    (P ×ˢ (Finset.univ : Finset (Bool × Equiv.Perm (Fin 3)))).filter fun t ↦
      IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min t.1.1 t.1.2
        ha ha_sum t.2.1 t.2.2
  have hT_le : T.card ≤ 6 * P.card := by
    have hT_eq : T.card = ∑ q ∈ P, (Finset.univ.filter fun p : Bool × Equiv.Perm (Fin 3) ↦
        IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min q.1 q.2
          ha ha_sum p.1 p.2).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun q _ ↦ by rw [Finset.card_filter]
    rw [hT_eq]
    exact sum_card_simple_threeInsert_le (by omega : 4 ≤ nB + nC) r hr_u hr_sum_u hr_sum_v hinj
      g_max g_min hmax_ne_min hmax hmin ha ha_sum P hP_valid
  -- Map each `π ∈ fiberR hm s σ 3` to a witness `t ∈ T`
  have hex_tup : ∀ π ∈ fiberR hm s σ 3,
      ∃ t : (Fin (nB + nC) × Fin (nB + nC)) × (Bool × Equiv.Perm (Fin 3)),
        t ∈ T ∧
        gapOfA hm π (t.2.2 0) = (if t.2.1 then g_max else g_min) ∧
        gapOfA hm π (t.2.2 1) = t.1.1 ∧
        gapOfA hm π (t.2.2 2) = t.1.2 := by
    intro π hπ
    rw [mem_fiberR] at hπ
    obtain ⟨h0, hres, hcard3, hsimp⟩ := hπ
    have hA := usedGaps_theoremA (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen
      π h0 hsimp g_max g_min (by rw [hres]; exact hmax) (by rw [hres]; exact hmin)
    dsimp only at hA
    -- Extract `useMax`, `g₁, g₂` with `gapHeight r g₁ < gapHeight r g₂` and `(g₁, g₂) ∈ P`
    have huse : ∃ (useMax : Bool) (g₁ g₂ : Fin (nB + nC)),
        (g₁, g₂) ∈ P ∧ usedGaps hm π = {if useMax then g_max else g_min, g₁, g₂} := by
      have hfrom_ext : ∀ (useMax : Bool),
          let g_ext := if useMax then g_max else g_min
          let g_oth := if useMax then g_min else g_max
          g_ext ∈ usedGaps hm π → g_oth ∉ usedGaps hm π →
          (((usedGaps hm π).filter (isBCGap σ)).card : ℤ) -
            (((usedGaps hm π).filter (isCBGap σ)).card : ℤ) = (if useMax then 1 else -1) →
          ∃ g₁ g₂ : Fin (nB + nC), (g₁, g₂) ∈ P ∧ usedGaps hm π = {g_ext, g₁, g₂} := by
        intro useMax g_ext g_oth hext hoth hdiff
        let R := (usedGaps hm π).erase g_ext
        have hR_card : R.card = 2 := by rw [Finset.card_erase_of_mem hext, hcard3]
        obtain ⟨u, v, huv, hR_eq⟩ := Finset.card_eq_two.mp hR_card
        have hU_eq : usedGaps hm π = {g_ext, u, v} := by
          rw [← Finset.insert_erase hext]; exact congrArg (insert g_ext) hR_eq
        have hu_ne : u ≠ g_ext := fun h ↦ by
          have : g_ext ∈ R := by rw [hR_eq, h]; simp
          exact (Finset.mem_erase.mp this).1 rfl
        have hv_ne : v ≠ g_ext := fun h ↦ by
          have : g_ext ∈ R := by rw [hR_eq, h]; simp
          exact (Finset.mem_erase.mp this).1 rfl
        have hu_oth : u ≠ g_oth := fun h ↦ hoth (by rw [hU_eq, h]; simp)
        have hv_oth : v ≠ g_oth := fun h ↦ hoth (by rw [hU_eq, h]; simp)
        have hpar : isTransGap σ u ↔ isTransGap σ v := by
          -- Total transition gaps in `{g_ext, u, v}` has parity `|BC| - |CB| = ±1` (odd)
          have hdisj_bc : Disjoint ((usedGaps hm π).filter (isBCGap σ))
              ((usedGaps hm π).filter (isCBGap σ)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [mem_filter] at h1 h2; have := h1.2.1; have := h2.2.1; omega
          have hunion_t : (usedGaps hm π).filter (isTransGap σ) =
              (usedGaps hm π).filter (isBCGap σ) ∪ (usedGaps hm π).filter (isCBGap σ) := by
            ext x; simp [isTransGap, and_or_left]
          have htot_odd : ((usedGaps hm π).filter (isTransGap σ)).card = 1 ∨
              ((usedGaps hm π).filter (isTransGap σ)).card = 3 := by
            have hsum_t : ((usedGaps hm π).filter (isTransGap σ)).card =
                ((usedGaps hm π).filter (isBCGap σ)).card +
                ((usedGaps hm π).filter (isCBGap σ)).card := by
              rw [hunion_t, Finset.card_union_of_disjoint hdisj_bc]
            have hle3 : ((usedGaps hm π).filter (isTransGap σ)).card ≤ 3 :=
              (Finset.card_filter_le _ _).trans (by omega)
            cases useMax <;> simp at hdiff <;> omega
          have hsum_ind : ((usedGaps hm π).filter (isTransGap σ)).card =
              (if isTransGap σ g_ext then 1 else 0) +
              (if isTransGap σ u then 1 else 0) + (if isTransGap σ v then 1 else 0) := by
            rw [hU_eq, Finset.card_filter,
              Finset.sum_insert (by simp [Ne.symm hu_ne, Ne.symm hv_ne]),
              Finset.sum_insert (by simp [huv]), Finset.sum_singleton]; ring
          have hext_T : isTransGap σ g_ext := by
            cases useMax <;> simp [g_ext, isTransGap, hmax_BC, hmin_CB]
          rw [hsum_ind, ite_eq_left hext_T] at htot_odd
          by_cases huT : isTransGap σ u <;> by_cases hvT : isTransGap σ v <;>
            simp [huT, hvT] at htot_odd ⊢
        have hmk : ∀ x y : Fin (nB + nC), x ≠ g_ext → y ≠ g_ext → x ≠ g_oth → y ≠ g_oth →
            (isTransGap σ x ↔ isTransGap σ y) → gapHeight r x < gapHeight r y → (x, y) ∈ P := by
          intro x y hxe hye hxo hyo hxy hlt
          by_cases hxT : isTransGap σ x
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hlt⟩)
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩, ?_⟩
              cases useMax <;>
                simp only [g_ext, g_oth, ite_true, ite_false, Bool.false_eq_true] at hxe hxo
              · exact ⟨hxo, hxe⟩
              · exact ⟨hxe, hxo⟩
            · refine Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.mp hxT⟩, ?_⟩
              cases useMax <;>
                simp only [g_ext, g_oth, ite_true, ite_false, Bool.false_eq_true] at hye hyo
              · exact ⟨hyo, hye⟩
              · exact ⟨hye, hyo⟩
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hlt⟩)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hxT (hxy.mpr h)⟩
        rcases lt_or_gt_of_ne (fun h ↦ huv (hinj h)) with hlt | hgt
        · exact ⟨u, v, hmk u v hu_ne hv_ne hu_oth hv_oth hpar hlt, hU_eq⟩
        · refine ⟨v, u, hmk v u hv_ne hu_ne hv_oth hu_oth hpar.symm hgt, ?_⟩
          rw [hU_eq, Finset.pair_comm u v]
      rcases hA with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨g₁, g₂, hP, hU⟩ := hfrom_ext true h1 h2 (by rw [← hres]; exact h3)
        exact ⟨true, g₁, g₂, hP, hU⟩
      · obtain ⟨g₁, g₂, hP, hU⟩ := hfrom_ext false h1 h2 (by rw [← hres]; exact h3)
        exact ⟨false, g₁, g₂, hP, hU⟩
    obtain ⟨useMax, g₁, g₂, hP_mem, hU_eq⟩ := huse
    set g_ext := if useMax then g_max else g_min
    have ⟨h1max, h1min, h2max, h2min, hlt12⟩ := hP_valid (g₁, g₂) hP_mem
    have h01 : g_ext ≠ g₁ := by cases useMax <;> simp [g_ext, Ne.symm h1max, Ne.symm h1min]
    have h02 : g_ext ≠ g₂ := by cases useMax <;> simp [g_ext, Ne.symm h2max, Ne.symm h2min]
    have h12 : g₁ ≠ g₂ := fun h ↦ by rw [h] at hlt12; exact lt_irrefl _ hlt12
    -- Construct `τ : Equiv.Perm (Fin 3)` sending `0 ↦ g_ext`, `1 ↦ g₁`, `2 ↦ g₂`
    have hex0 : ∃ i : Fin 3, gapOfA hm π i = g_ext := by
      have : g_ext ∈ usedGaps hm π := by rw [hU_eq]; simp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this; exact ⟨i, hi⟩
    have hex1 : ∃ i : Fin 3, gapOfA hm π i = g₁ := by
      have : g₁ ∈ usedGaps hm π := by rw [hU_eq]; simp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this; exact ⟨i, hi⟩
    have hex2 : ∃ i : Fin 3, gapOfA hm π i = g₂ := by
      have : g₂ ∈ usedGaps hm π := by rw [hU_eq]; simp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this; exact ⟨i, hi⟩
    obtain ⟨i0, hi0⟩ := hex0
    obtain ⟨i1, hi1⟩ := hex1
    obtain ⟨i2, hi2⟩ := hex2
    have hi01 : i0 ≠ i1 := fun h ↦ h01 (by rw [← hi0, h, hi1])
    have hi02 : i0 ≠ i2 := fun h ↦ h02 (by rw [← hi0, h, hi2])
    have hi12 : i1 ≠ i2 := fun h ↦ h12 (by rw [← hi1, h, hi2])
    let τ_fn : Fin 3 → Fin 3 := fun x ↦ if x = 0 then i0 else if x = 1 then i1 else i2
    have hτ_inj : Function.Injective τ_fn := by
      intro x y hxy
      rcases fin3_eq_cases x with rfl | rfl | rfl <;>
        rcases fin3_eq_cases y with rfl | rfl | rfl
      · rfl
      · exact absurd (by simpa [τ_fn] using hxy) hi01
      · exact absurd (by simpa [τ_fn] using hxy) hi02
      · exact absurd (by simpa [τ_fn] using hxy) (Ne.symm hi01)
      · rfl
      · exact absurd (by simpa [τ_fn] using hxy) hi12
      · exact absurd (by simpa [τ_fn] using hxy) (Ne.symm hi02)
      · exact absurd (by simpa [τ_fn] using hxy) (Ne.symm hi12)
      · rfl
    let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective τ_fn (Finite.injective_iff_bijective.mp hτ_inj)
    have hτ0 : τ 0 = i0 := by simp [τ, τ_fn]
    have hτ1 : τ 1 = i1 := by simp [τ, τ_fn]
    have hτ2 : τ 2 = i2 := by simp [τ, τ_fn]
    have hsimp3 : IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min g₁ g₂
        ha ha_sum useMax τ := by
      have hraw := isSimpleThreeInsert_of_rooted_threeRun (by omega) (by omega) a b c ha hb hc
        ha_sum hb_sum hc_sum π h0 hsimp g_max g_min g₁ g₂ useMax τ h01 h02 h12
        (by rw [hτ0]; exact hi0) (by rw [hτ1]; exact hi1) (by rw [hτ2]; exact hi2)
      subst hres; exact hraw
    refine ⟨((g₁, g₂), (useMax, τ)),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP_mem, Finset.mem_univ _⟩, hsimp3⟩,
      by rw [hτ0]; exact hi0, by rw [hτ1]; exact hi1, by rw [hτ2]; exact hi2⟩
  -- Inject `fiberR hm s σ 3` into `T`
  let f : Equiv.Perm (Fin (nB + nC + 3)) →
      (Fin (nB + nC) × Fin (nB + nC)) × (Bool × Equiv.Perm (Fin 3)) := fun π ↦
    if h : π ∈ fiberR hm s σ 3 then Classical.choose (hex_tup π h)
    else ((⟨0, hm⟩, ⟨0, hm⟩), (true, 1))
  have hf_mem : ∀ π ∈ fiberR hm s σ 3, f π ∈ T := by
    intro π hπ; dsimp only [f]; rw [dite_eq_left hπ]
    exact (Classical.choose_spec (hex_tup π hπ)).1
  have hf_inj : Set.InjOn f (fiberR hm s σ 3) := by
    intro π₁ h1 π₂ h2 hEq
    have h1m : π₁ ∈ fiberR hm s σ 3 := h1
    have h2m : π₂ ∈ fiberR hm s σ 3 := h2
    dsimp only [f] at hEq
    rw [dite_eq_left h1m, dite_eq_left h2m] at hEq
    have hsp1 := Classical.choose_spec (hex_tup π₁ h1m)
    have hsp2 := Classical.choose_spec (hex_tup π₂ h2m)
    generalize Classical.choose (hex_tup π₁ h1m) = t₁ at hEq hsp1
    generalize Classical.choose (hex_tup π₂ h2m) = t₂ at hEq hsp2
    subst hEq
    have h1' := (mem_fiberR hm s σ 3 π₁).mp h1m
    have h2' := (mem_fiberR hm s σ 3 π₂).mp h2m
    have hgap_eq : gapOfA hm π₁ = gapOfA hm π₂ := by
      ext j
      have hj : j = t₁.2.2 0 ∨ j = t₁.2.2 1 ∨ j = t₁.2.2 2 := by
        have h3 := fin3_eq_cases (t₁.2.2.symm j)
        rcases h3 with h | h | h
        · left; rw [← h, Equiv.apply_symm_apply]
        · right; left; rw [← h, Equiv.apply_symm_apply]
        · right; right; rw [← h, Equiv.apply_symm_apply]
      rcases hj with rfl | rfl | rfl
      · rw [hsp1.2.1, hsp2.2.1]
      · rw [hsp1.2.2.1, hsp2.2.2.1]
      · rw [hsp1.2.2.2, hsp2.2.2.2]
    have hgap_inj : Function.Injective (gapOfA hm π₁) := by
      have hP1 : t₁.1 ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hsp1.1).1).1
      have ⟨h1max, h1min, h2max, h2min, hlt12⟩ := hP_valid t₁.1 hP1
      have h01 : (if t₁.2.1 then g_max else g_min) ≠ t₁.1.1 := by
        cases t₁.2.1 <;> simp [Ne.symm h1max, Ne.symm h1min]
      have h02 : (if t₁.2.1 then g_max else g_min) ≠ t₁.1.2 := by
        cases t₁.2.1 <;> simp [Ne.symm h2max, Ne.symm h2min]
      have h12 : t₁.1.1 ≠ t₁.1.2 := fun h ↦ by rw [h] at hlt12; exact lt_irrefl _ hlt12
      intro i j hij
      apply t₁.2.2.symm.injective
      set x := t₁.2.2.symm i; set y := t₁.2.2.symm j
      have hi : i = t₁.2.2 x := (Equiv.apply_symm_apply _ _).symm
      have hj : j = t₁.2.2 y := (Equiv.apply_symm_apply _ _).symm
      rw [hi, hj] at hij
      rcases fin3_eq_cases x with hx | hx | hx <;> rcases fin3_eq_cases y with hy | hy | hy <;>
        rw [hx, hy] at hij ⊢
      · rw [hsp1.2.1, hsp1.2.2.1] at hij; exact absurd hij h01
      · rw [hsp1.2.1, hsp1.2.2.2] at hij; exact absurd hij h02
      · rw [hsp1.2.2.1, hsp1.2.1] at hij; exact absurd hij (Ne.symm h01)
      · rw [hsp1.2.2.1, hsp1.2.2.2] at hij; exact absurd hij h12
      · rw [hsp1.2.2.2, hsp1.2.1] at hij; exact absurd hij (Ne.symm h02)
      · rw [hsp1.2.2.2, hsp1.2.2.1] at hij; exact absurd hij (Ne.symm h12)
    have hdiff_gap : ∀ (π : Equiv.Perm (Fin (nB + nC + 3))), (π ⟨0, by omega⟩).val < nB + nC →
        ∀ i j : Fin 3, gapOfA hm π i ≠ gapOfA hm π j →
        ((π.symm ⟨nB + nC + i.val, by omega⟩).val < (π.symm ⟨nB + nC + j.val, by omega⟩).val ↔
          (if (gapOfA hm π i).val = 0 then nB + nC else (gapOfA hm π i).val) <
          (if (gapOfA hm π j).val = 0 then nB + nC else (gapOfA hm π j).val)) := by
      intro π h0π i j hne_g
      have hci := (gapOfA_eq_iff hm π h0π i (gapOfA hm π i)).mp rfl
      have hcj := (gapOfA_eq_iff hm π h0π j (gapOfA hm π j)).mp rfl
      dsimp only at hci hcj
      have hmono : ∀ x y : Fin (nB + nC + 3), x.val < y.val →
          bcCountBefore π x ≤ bcCountBefore π y := fun x y hxy ↦
        Finset.card_le_card fun q hq ↦ by
          simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact ⟨lt_trans hq.1 hxy, hq.2⟩
      have hne_c : (if (gapOfA hm π i).val = 0 then nB + nC else (gapOfA hm π i).val) ≠
          (if (gapOfA hm π j).val = 0 then nB + nC else (gapOfA hm π j).val) := by
        split_ifs with h1 h2
        · exact absurd (Fin.ext (h1.trans h2.symm)) hne_g
        · have := (gapOfA hm π j).isLt; omega
        · have := (gapOfA hm π i).isLt; omega
        · exact fun h ↦ hne_g (Fin.ext h)
      constructor
      · intro hlt; have := hmono _ _ hlt; omega
      · intro hlt
        by_contra hge
        have hne_p : (π.symm ⟨nB + nC + i.val, by omega⟩).val ≠
            (π.symm ⟨nB + nC + j.val, by omega⟩).val := fun hv ↦ by
          have heq := π.symm.injective (Fin.ext hv)
          have hv' := congrArg Fin.val heq; dsimp at hv'
          exact hne_g (congrArg (gapOfA hm π) (Fin.ext (by omega)))
        have := hmono _ _ (show (π.symm ⟨nB + nC + j.val, by omega⟩).val <
          (π.symm ⟨nB + nC + i.val, by omega⟩).val by omega)
        omega
    have hord_eq : ∀ i j : Fin 3,
        (π₁.symm ⟨nB + nC + i.val, by omega⟩).val < (π₁.symm ⟨nB + nC + j.val, by omega⟩).val ↔
        (π₂.symm ⟨nB + nC + i.val, by omega⟩).val < (π₂.symm ⟨nB + nC + j.val, by omega⟩).val := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne_g : gapOfA hm π₁ i ≠ gapOfA hm π₁ j := fun h ↦ hij (hgap_inj h)
        rw [hdiff_gap π₁ h1'.1 i j hne_g, hdiff_gap π₂ h2'.1 i j (by rwa [← hgap_eq]), hgap_eq]
    exact rooted_perm_eq_of_data hm h1'.1 h2'.1 (h1'.2.1.trans h2'.2.1.symm) hgap_eq hord_eq
  have hle : (fiberR hm s σ 3).card ≤ 6 * P.card :=
    (Finset.card_le_card_of_injOn f hf_mem hf_inj).trans hT_le
  change 2 * (fiberR hm s σ 3).card ≤ _
  rw [← h2P]
  omega

end Rwd
