/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.GiantStep.PolylogBand
public import Rwd.ThreeRay.Synthesis

/-!
# All-Depth Full-`δ` Closure for Bounded-Spread Giant-Step Three-Ray Walks

Combines:
1. `Rwd.ThreeRay.Synthesis` (`d = 3` and the quadratic-unbalanced regime `4 d^3 ≤ m`), and
2. `Rwd.GiantStep.PolylogBand` (the polylogarithmic-to-linear depth band
   `10^{10} R^8 (log (n + 2))^2 ≤ d` up to `HighDepth`, across all `δ ∈ (0, 1)`).

Because `4 · (10^{10} R^8 (log (n + 2))^2)^3 ≪ n / 3 ≤ n - 2 d` for all `n ≥ N₀(R)`, these two
regimes **completely overlap**, establishing the exact conjectured bound
`treatProb ≤ 2 / (n - 1)` for **every depth** `3 ≤ d ≤ n / 3`, all positive bounded-spread
weights `(a, b, c, b0)` with spread `≤ R`, and **every** `δ ∈ (0, 1)` (unconstrained giant step
`b0`). Together with `Rwd.DepthTwo` (`d ≤ 2`), this closes every depth `d ≤ n / 3` of the
bounded-spread giant-step three-ray family for all sufficiently large `n`.

## Main Results

* `Rwd.GiantStepAllDepth.generalGiantStep_treatProb_le_of_four_d_cube`: Bridges
  `generalGiantStepList` into `Rwd.ThreeRay.Synthesis` whenever `d = 3` or `4 * d ^ 3 ≤ m`.
* `Rwd.GiantStepAllDepth.generalGiantStep_treatProb_le_all_depth`: **Main Theorem** — for any
  fixed ray-spread `R ≥ 1`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, **all** `d : ℕ`
  with `3 ≤ d` and `3 * d ≤ n`, all positive bounded-spread ray weights `(a, b, c, b0)` with
  spread `≤ R`, and **every** `δ ∈ (0, 1)`, `treatProb ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepAllDepth

open scoped BigOperators
open StepList GiantStepModel GiantStepGeneralModel GiantStepPolylogBand

private lemma treatProb_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (s : StepList n₂) :
    ({ steps := fun i => s.steps (Fin.cast h i),
       sum_eq_zero := by subst h; exact s.sum_eq_zero,
       nonzero := fun i => s.nonzero (Fin.cast h i) } : StepList n₁).treatProb = s.treatProb := by
  subst h; rfl

/-- Bridge from `generalGiantStepList` to `Rwd.ThreeRay.Synthesis`:
for any `m, d` with `3 ≤ d ≤ m`, arbitrary positive weights `(a, b, c, b0)` (no spread bound
needed!), if `d = 3` or `4 * d ^ 3 ≤ m`, then `treatProb ≤ 2 / (m + 2 * d - 1)`. -/
theorem generalGiantStep_treatProb_le_of_four_d_cube {m d : ℕ}
    (hm : 1 ≤ m) (hd : 3 ≤ d) (_hdm : d ≤ m)
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (hcond : d = 3 ∨ 4 * d ^ 3 ≤ m) :
    (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).treatProb ≤
      2 / (((m + 2 * d : ℕ) : ℝ) - 1) := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  have hlen : d + m + d = m + 2 * d := by omega
  -- Transport `s` from `StepList (m + 2 * d)` to `StepList (d + m + d)` preserving `treatProb`
  let s' : StepList (d + m + d) :=
    { steps := fun i => s.steps (Fin.cast hlen i)
      sum_eq_zero := by
        have hsum := s.sum_eq_zero
        rw [← Equiv.sum_comp (finCongr hlen) s.steps] at hsum
        exact hsum
      nonzero := fun i => s.nonzero (Fin.cast hlen i) }
  have hprob_eq : s'.treatProb = s.treatProb := treatProb_cast hlen s
  let bFull : Fin d → ℝ := fun j => if h : j.val = 0 then b0 else b ⟨j.val - 1, by omega⟩
  have hbFull : ∀ j, 0 < bFull j := fun j => by
    dsimp only [bFull]; split_ifs
    · exact hb0
    · exact hb _
  have hdet : det2 ((-1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
    unfold det2; norm_num
  have hs_eq : ∀ i : Fin (d + m + d),
      s'.steps (Equiv.refl _ i) =
        if h1 : i.val < d then (bFull ⟨i.val, h1⟩ • ((-1 : ℝ), (0 : ℝ)))
        else if h2 : i.val < d + m then (a ⟨i.val - d, by omega⟩ • ((0 : ℝ), (1 : ℝ)))
        else (c ⟨i.val - (d + m), by omega⟩ • ((1 : ℝ), (-1 : ℝ))) := by
    intro i
    change genGiantVec a b c b0 (Fin.cast hlen i) = _
    split_ifs with h1 h2
    · unfold genGiantVec bFull
      simp only [Fin.val_cast, h1, ↓reduceDIte]
      split_ifs with h0
      · ext <;> simp
      · ext <;> simp
    · unfold genGiantVec
      simp only [Fin.val_cast, show i.val ≠ 0 by omega, h1, h2, ↓reduceDIte]
      ext <;> simp
    · unfold genGiantVec
      simp only [Fin.val_cast, show i.val ≠ 0 by omega, h1, h2, ↓reduceDIte]
      ext <;> simp
  have hregime : d ≤ 3 ∨ d ≤ 3 ∨ m ≤ 3 ∨ 4 * d ^ 2 * d ≤ m ∨ 4 * d ^ 2 * m ≤ d ∨
      (162 : ℝ) / 65 * ((d + m + d : ℕ) : ℝ) * (((d + m + d : ℕ) : ℝ) - 1) *
          Real.log ((d + m + d : ℕ) : ℝ) ≤ ((d * d * m : ℕ) : ℝ) ∨
      4 * Real.sqrt (((d + m + d : ℕ) : ℝ) * Real.log ((d + m + d : ℕ) : ℝ)) ≤
        ((min d (min d m) : ℕ) : ℝ) := by
    rcases hcond with h3 | h4
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by nlinarith))))
  have hres := threeRay_stepList_treatProb_le_master (by omega : 1 ≤ d) (by omega : 1 ≤ d) hm
    hregime s' (1, -1) (-1, 0) (0, 1) hdet (Equiv.refl _) c bFull a hc hbFull ha hs_eq
  rw [hprob_eq] at hres
  have hcast : ((m + 2 * d : ℕ) : ℝ) = ((d + m + d : ℕ) : ℝ) := by exact_mod_cast hlen.symm
  rw [hcast]; push_cast at hres ⊢; exact hres

/-- **Main Theorem (All-Depth Full-`δ` Closure for Bounded-Spread Giant-Step Three-Ray Walks)**:
For any fixed ray-spread `R ≥ 1`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, **all**
`d : ℕ` with `3 ≤ d` and `3 * d ≤ n` (every depth from `d = 3` up to `⌊n / 3⌋`), all positive
ray weights `a : Fin (n - 2 * d) → ℝ`, `b : Fin (d - 1) → ℝ`, `c : Fin d → ℝ`, `b0 : ℝ` with
within-ray spread `≤ R`, and **every** `δ ∈ (0, 1)` (unconstrained `b0`), the exact conjectured
bound `treatProb ≤ 2 / (n - 1)` holds. -/
theorem generalGiantStep_treatProb_le_all_depth {R : ℝ} (hR : 1 ≤ R) :
    ∃ N₀ : ℕ, ∀ n d : ℕ, N₀ ≤ n → 3 ≤ d → 3 * d ≤ n →
      ∀ (hm : 1 ≤ n - 2 * d) (hd : 3 ≤ d)
        (a : Fin (n - 2 * d) → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
        (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
        (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k),
        (∀ i₁ i₂, a i₁ ≤ R * a i₂) →
        (∀ j₁ j₂, b j₁ ≤ R * b j₂) →
        (∀ k₁ k₂, c k₁ ≤ R * c k₂) →
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).treatProb ≤
          2 / (((n - 2 * d + 2 * d : ℕ) : ℝ) - 1) := by
  obtain ⟨N_pl, hpl⟩ := generalGiantStep_treatProb_le_polylog_band hR
  obtain ⟨C_R, hCR⟩ : ∃ C_R : ℕ, 12 * (10 ^ 10 * R ^ 8) ^ 3 * (24 ^ 6) ≤ (C_R : ℝ) :=
    exists_nat_ge (12 * (10 ^ 10 * R ^ 8) ^ 3 * (24 ^ 6))
  refine ⟨max (max N_pl 100000) (C_R ^ 2), ?_⟩
  intro n d hn hd3 h3d hm hd a b c b0 ha hb hc hb0 hsumA hsumB hspA hspB hspC
  have hn_pl : N_pl ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_100k : 100000 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_CR2 : C_R ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hR8_ge1 : 1 ≤ R ^ 8 := one_le_pow₀ hR
  by_cases hpoly : 10 ^ 10 * R ^ 8 * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (d : ℝ)
  · -- Polylog-to-linear band: verify `2 * d + ⌈4 √(n log n)⌉₊ ≤ n` from `3 * d ≤ n` & `n ≥ 100000`
    have h2d_ceil : 2 * d + Nat.ceil (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ n := by
      have hceil_le : Nat.ceil (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ n / 3 := by
        refine Nat.ceil_le.mpr ?_
        have hlog4 : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
          rw [Real.log_rpow hn_pos] at h1; linarith
        have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 * (n : ℝ) ^ (5 / 8 : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (5 / 4 : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlog4 hn_pos.le
            have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]; norm_num
            linarith
          have hpow : (2 * (n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ (5 / 4 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (5 / 8 : ℝ)) 2,
              ← Real.rpow_mul hn_pos.le]; norm_num
          linarith
        have hn38 : (32 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
          have hpow : (32 : ℝ) ^ (8 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := by
            -- `32^8 = 2^40 = 1099511627776`, while `100000^3 = 10^15`!
            have hn1e5 : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_100k
            have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100000) hn1e5 3
            norm_num at h3 ⊢; linarith
          have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [← Real.rpow_natCast (32 : ℝ) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32),
            ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le] at hr
          norm_num at hr; exact hr
        have h8 : 8 * (n : ℝ) ^ (5 / 8 : ℝ) ≤ (n : ℝ) / 4 := by
          have hprod : (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hnn : 0 ≤ (n : ℝ) ^ (5 / 8 : ℝ) := by positivity
          nlinarith only [hn38, hprod, hnn]
        have hdiv3 : (n : ℝ) / 4 ≤ ((n / 3 : ℕ) : ℝ) := by
          have hnat : n ≤ 4 * (n / 3) := by omega
          have hnatR : (n : ℝ) ≤ 4 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        linarith only [hsq, h8, hdiv3]
      omega
    exact hpl n d hn_pl hpoly h2d_ceil hm hd a b c b0 ha hb hc hb0 hsumA hsumB hspA hspB hspC
  · -- Sub-polylog band: `d < 10^{10} * R^8 * (log(n + 2))^2` ⇒ `4 * d^3 ≤ n - 2 * d`!
    push Not at hpoly
    have h4d3 : 4 * d ^ 3 ≤ n - 2 * d := by
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ 24 * ((n : ℝ) + 2) ^ (1 / 24 : ℝ) := by
        have hpos : 0 < (n : ℝ) + 2 := by linarith
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 24 : ℝ))
        rw [Real.log_rpow hpos] at h1; linarith
      have hlog6 : (Real.log ((n : ℝ) + 2)) ^ 6 ≤ 24 ^ 6 * (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := by
        have hn2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          linarith
        have h1 : Real.log ((n : ℝ) + 2) ≤ 24 * (2 * (n : ℝ)) ^ (1 / 24 : ℝ) :=
          le_trans hlog_le (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) hn2 (by norm_num)) (by norm_num))
        have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
        have h6 := pow_le_pow_left₀ hlog_nn h1 6
        rw [mul_pow, ← Real.rpow_natCast ((2 * (n : ℝ)) ^ (1 / 24 : ℝ)) 6,
          ← Real.rpow_mul (by linarith)] at h6
        norm_num at h6 ⊢; exact h6
      have hCR_le : (C_R : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (C_R : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn_CR2
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (C_R : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
        norm_num at h2; exact h2
      have h2_14 : (2 * (n : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hn_pos.le]
        have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
        exact mul_le_mul_of_nonneg_right h2le (by positivity)
      have hd3_R : (4 * (d : ℝ) ^ 3) ≤ (n : ℝ) / 3 := by
        have hd3_lt : (d : ℝ) ^ 3 ≤
            (10 ^ 10 * R ^ 8) ^ 3 * (Real.log ((n : ℝ) + 2)) ^ 6 := by
          have h3 := pow_le_pow_left₀ (Nat.cast_nonneg d) hpoly.le 3
          have hrew : (10 ^ 10 * R ^ 8 * (Real.log ((n : ℝ) + 2)) ^ 2) ^ 3 =
              (10 ^ 10 * R ^ 8) ^ 3 * (Real.log ((n : ℝ) + 2)) ^ 6 := by ring
          linarith only [h3, hrew]
        have hstep1 : 12 * (d : ℝ) ^ 3 ≤ (C_R : ℝ) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          have h1 : 12 * (d : ℝ) ^ 3 ≤
              (12 * (10 ^ 10 * R ^ 8) ^ 3 * 24 ^ 6) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            have h6' : (Real.log ((n : ℝ) + 2)) ^ 6 ≤ 24 ^ 6 * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
              le_trans hlog6 (mul_le_mul_of_nonneg_left h2_14 (by positivity))
            have hmul := mul_le_mul_of_nonneg_left h6'
              (by positivity : 0 ≤ 12 * (10 ^ 10 * R ^ 8) ^ 3)
            have hrew : 12 * (10 ^ 10 * R ^ 8) ^ 3 * (24 ^ 6 * (2 * (n : ℝ) ^ (1 / 4 : ℝ))) =
                12 * (10 ^ 10 * R ^ 8) ^ 3 * 24 ^ 6 * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
            nlinarith only [hd3_lt, hmul, hrew]
          have h2 := mul_le_mul_of_nonneg_right hCR (by positivity : 0 ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ))
          linarith only [h1, h2]
        have hstep2 : (C_R : ℝ) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) := by
          have h1 : (C_R : ℝ) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
              (n : ℝ) ^ (1 / 2 : ℝ) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hCR_le (by positivity)
          have hpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hn14 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
            have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by
              have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 ≤ n)
              norm_num; linarith
            have hr := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr
            norm_num at hr; exact hr
          have hprod : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hnn : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
          nlinarith only [h1, hpow, hn14, hprod, hnn]
        linarith only [hstep1, hstep2]
      have hnat : 4 * d ^ 3 ≤ n / 3 := by
        have h1 : ((4 * d ^ 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by push_cast; exact hd3_R
        have h2 : ((12 * d ^ 3 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
        have h3 : 12 * d ^ 3 ≤ n := by exact_mod_cast h2
        omega
      omega
    exact generalGiantStep_treatProb_le_of_four_d_cube hm hd (by omega : d ≤ n - 2 * d)
      a b c b0 ha hb hc hb0 hsumA hsumB (Or.inr h4d3)

end GiantStepAllDepth

end Rwd
