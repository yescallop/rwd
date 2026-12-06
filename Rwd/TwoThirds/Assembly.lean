/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.ProtectedCorner
public import Rwd.LowDepth

/-!
# Two-Thirds Bound Assembly: Optimization, Pair Counting, and Corner-Rectangle Capture

This module formalizes three core components of the unconditional `O(n^{-2/3} (1 + log n)^3)`
bound from `notes/2026-12-03/049-two-thirds-bound.md` and
`notes/2026-12-03/050-two-thirds-handoff.md`:

1. **Five-term optimization to `n^{-2/3} (1 + log n)^3`** (`five_term_to_log_cube`):
   Choosing `t = ⌈n^{2/3} / L⌉` and `h = ⌈n^{1/3} L^2⌉` (`L = 1 + log n`) in the five-term
   estimate `C₀ * (n⁻¹ + L^2 / k + (k / n)^2 * L^5 + h / n + (k / n) * L^5 / h)` yields
   `C * n^{-2/3} (1 + log n)^3` for all `n ≥ 3`.
2. **Pair-counting and harmonic rank-summation lemmas** (`sum_pair_inv_max_rank_le`,
   `adjacent_empty_sum_le`, `unflagged_nonempty_sum_le`):
   Reusing `Rwd.harmonicSum_le_one_add_log`, bounds the `2k`-to-1 rank sum over pairs in the
   adjacent-empty branch by `O((e / k)^2 (1 + log k)^5)` and the unflagged two-nonempty-neighbor
   sum by `O(D_sum (1 + log k)^4 / h)`.
3. **Affine-coordinate 1D-IVT corner-rectangle capture lemma**
   (`exists_captured_neighbor_of_isSimpleWalk`):
   At a protected corner `(u, v)` with `det2 u v > 0`, if the preceding and following tail words
   lie in `cone(-u, -v)` and the walk is simple, then at least one of the two neighboring words
   is captured in `[0, 1] • u + [0, 1] • v`. The proof uses affine `(u, v)`-coordinates and
   1D IVT along the `x + y` diagonal.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Five-term optimization to `n^{-2/3} (1 + log n)^3` -/

/-- Auxiliary real-power bound: for `n ≥ 1`, `n^(1/3) * n^(2/3) = n`. -/
private lemma rpow_one_third_mul_two_third {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
  rw [← Real.rpow_add' hx (by norm_num)]
  norm_num

/-- Auxiliary real-power bound: for `x ≥ 1`, `x^(-1 : ℝ) ≤ x^(-2/3 : ℝ)`. -/
private lemma rpow_neg_one_le_neg_two_third {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(1 : ℝ)) ≤ x ^ (-(2 : ℝ) / 3) :=
  Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

/-- **Five-term estimate to optimized `n^{-2/3} (1 + log n)^3` bound**:
if `f : ℕ → ℝ` satisfies `f n ≤ 1` for all `n` and, for `n ≥ N₀` with `L = 1 + log n`,
`t = ⌈n^(2/3) / L⌉`, `h = ⌈n^(1/3) * L^2⌉`, `k = d n + 2 * t` (where `d n ≤ C_d * √(n * L)`),
we have `f n ≤ C₀ * (n⁻¹ + L^2 / k + (k / n)^2 * L^5 + h / n + (k / n) * L^5 / h)`,
then there exists `C > 0` such that `f n ≤ C * n^(-2/3) * (1 + log n)^3` for all `n ≥ 3`. -/
theorem five_term_to_log_cube {f : ℕ → ℝ} {d : ℕ → ℕ} {C₀ C_d : ℝ} {N₀ : ℕ}
    (hC₀ : 0 < C₀) (hCd : 0 ≤ C_d)
    (hf_le_one : ∀ n : ℕ, f n ≤ 1)
    (hd_le : ∀ n : ℕ, N₀ ≤ n → (d n : ℝ) ≤ C_d * Real.sqrt ((n : ℝ) * (1 + Real.log (n : ℝ))))
    (hf_five : ∀ n : ℕ, N₀ ≤ n →
      let L : ℝ := 1 + Real.log (n : ℝ)
      let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L)
      let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2)
      let k : ℕ := d n + 2 * t
      f n ≤ C₀ * ((n : ℝ)⁻¹ + L ^ 2 / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 +
        (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      f n ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) * (1 + Real.log (n : ℝ)) ^ 3 := by
  -- Choose `N₁ ≥ max N₀ 3` large enough so that `n^(2/3) / L ≥ 1`, `d n ≤ n^(2/3) / L`,
  -- and `n^(1/3) * L^2 ≥ 1`. Actually, `k ≥ 2t ≥ 2 * n^(2/3) / L` ALWAYS holds!
  -- And `L ≤ 6 * n^(1/6)` holds for all `n ≥ 1`, so `d n / (n^(2/3) / L) = O(n^(-1/6) L^(3/2))`
  -- is bounded by a constant for ALL `n ≥ 3`!
  -- For `n ≥ N₁`, `L ≤ 13 * n^(1/12)` and `d n ≤ t`.
  -- Absorb `n < N₁` into `C₁ = N₁^(2/3)`.
  let N₁ : ℕ := max N₀ (max 1000 (Nat.ceil ((50 * (C_d + 1)) ^ 24)))
  let C : ℝ := max ((N₁ : ℝ) ^ ((2 : ℝ) / 3)) (C₀ * 100)
  refine ⟨C, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set L : ℝ := 1 + Real.log (n : ℝ)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_1
  have hL_ge_1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hL3_ge_1 : 1 ≤ L ^ 3 := one_le_pow₀ hL_ge_1
  -- Case 1: `n < N₁`
  by_cases hn_small : n < N₁
  · have hn_le_N1 : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hn_small.le
    have hpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (N₁ : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hn_pos.le hn_le_N1 (by norm_num)
    have hmul : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hC_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ C := le_trans hpow_le (le_max_left _ _)
    calc f n ≤ 1 := hf_le_one n
      _ = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) * 1 := by rw [hmul, mul_one]
      _ ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hL3_ge_1
            zero_le_one (by positivity)
  -- Case 2: `N₁ ≤ n`
  push Not at hn_small
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn_small
  have hfive := hf_five n hn_N₀
  dsimp only at hfive
  set t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L)
  set h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2)
  set k : ℕ := d n + 2 * t
  have hn_ge_1000 : (1000 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_small
  -- Bound `L ≤ 6 * n^(1/12)` (actually `log n = 12 * log(n^(1/12)) ≤ 12 * n^(1/12)`!)
  have hL_le_pow : L ≤ 13 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
    have hr_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hn_pos _
    have h12 : ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hlog_eq : Real.log (n : ℝ) = 12 * Real.log ((n : ℝ) ^ ((1 : ℝ) / 12)) := by
      calc Real.log (n : ℝ) = Real.log (((n : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ)) := by rw [h12]
        _ = 12 * Real.log ((n : ℝ) ^ ((1 : ℝ) / 12)) := by rw [Real.log_pow]; norm_num
    have hlog_le := Real.log_le_sub_one_of_pos hr_pos
    have hr_ge_1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := Real.one_le_rpow hn_ge_1 (by norm_num)
    linarith
  have ht_ge : (n : ℝ) ^ ((2 : ℝ) / 3) / L ≤ (t : ℝ) := Nat.le_ceil _
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_ge
  have ht_lt : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) / L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh_ge : (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2 ≤ (h : ℝ) := Nat.le_ceil _
  have hh_pos : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le (by positivity) hh_ge
  have hh_lt : (h : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  -- Show `1 ≤ n^(2/3) / L` and `1 ≤ n^(1/3) * L^2`.
  have h1_le_n13 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hn_ge_1 (by norm_num)
  have h1_le_n12 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := Real.one_le_rpow hn_ge_1 (by norm_num)
  have hL_le_n23 : L ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h13_le : (13 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 12) := by
      have h1000_r : (1000 : ℝ) ^ ((7 : ℝ) / 12) ≤ (n : ℝ) ^ ((7 : ℝ) / 12) :=
        Real.rpow_le_rpow (by norm_num) hn_ge_1000 (by norm_num)
      have h13_le_1000 : (13 : ℝ) ≤ (1000 : ℝ) ^ ((7 : ℝ) / 12) := by
        rw [← Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 13) (by positivity)
          (by norm_num : (0 : ℝ) < 12)]
        have h1000_pow : ((1000 : ℝ) ^ ((7 : ℝ) / 12)) ^ (12 : ℝ) = (1000 : ℝ) ^ (7 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        rw [h1000_pow]
        norm_num
      exact le_trans h13_le_1000 h1000_r
    have hprod : (n : ℝ) ^ ((7 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 12) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith
  have ht_le_2 : (t : ℝ) ≤ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) := by
    have h1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / L := (one_le_div hL_pos).mpr hL_le_n23
    linarith
  have hh_le_2 : (h : ℝ) ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2) := by
    have h1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2 := by nlinarith [sq_nonneg L]
    linarith
  -- Show `d n ≤ t`: from `d n ≤ C_d * √(n * L)` and `N₁ ≥ (C_d + 1)^6 * 10^9`.
  have hd_le_t : (d n : ℝ) ≤ (t : ℝ) := by
    have hd1 := hd_le n hn_N₀
    have hN1_Cd : (50 * (C_d + 1)) ^ 24 ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((50 * (C_d + 1)) ^ 24) ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_small
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hn24 : 50 * (C_d + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 24) := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity)
        (by norm_num : (0 : ℝ) < 24)]
      have hpow24 : ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ (24 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_mul hn_pos.le]; norm_num
      have h50 : (50 * (C_d + 1)) ^ (24 : ℝ) = (50 * (C_d + 1)) ^ (24 : ℕ) := by norm_cast
      rw [hpow24, h50]; exact hN1_Cd
    -- `C_d * √(n * L) * L ≤ C_d * n^(1/2) * L^2 ≤ C_d * 169 * n^(2/3)`? Even better:
    -- `L^3 ≤ 2197 * n^(1/4)` and `n^(1/3) ≥ 2500 * (C_d + 1)^2 * n^(1/4)`.
    have hn12 : (50 * (C_d + 1)) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
      have hsq : ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) hn24 2
    have hL3_le : L ^ 3 ≤ 2197 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h13 : L ^ 3 ≤ (13 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 :=
        pow_le_pow_left₀ hL_pos.le hL_le_pow 3
      have hpow3 : ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      calc L ^ 3 ≤ 13 ^ 3 * ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 := by linarith [h13]
        _ = 2197 * (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [hpow3]; norm_num
    have hCdL3 : C_d ^ 2 * L ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h13 : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 12) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h2500 : C_d ^ 2 * 2197 ≤ (50 * (C_d + 1)) ^ 2 := by nlinarith
      calc C_d ^ 2 * L ^ 3
          ≤ C_d ^ 2 * (2197 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hL3_le (sq_nonneg C_d)
        _ = (C_d ^ 2 * 2197) * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (le_trans h2500 hn12) (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [mul_comm, h13]
    have hdL_le : (d n : ℝ) * L ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsq : (C_d * Real.sqrt ((n : ℝ) * L) * L) ^ 2 ≤ ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
        have hsq_sqrt : (Real.sqrt ((n : ℝ) * L)) ^ 2 = (n : ℝ) * L := Real.sq_sqrt (by positivity)
        have hpow43 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          calc (n : ℝ) ^ ((2 : ℝ) / 3 * 2) = (n : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 3) := by norm_num
            _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_add hn_pos _ _
            _ = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
        calc (C_d * Real.sqrt ((n : ℝ) * L) * L) ^ 2
            = C_d ^ 2 * (Real.sqrt ((n : ℝ) * L)) ^ 2 * L ^ 2 := by ring
          _ = (n : ℝ) * (C_d ^ 2 * L ^ 3) := by rw [hsq_sqrt]; ring
          _ ≤ (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left hCdL3 hn_pos.le
          _ = ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := hpow43.symm
      have hle_prod : C_d * Real.sqrt ((n : ℝ) * L) * L ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
        le_of_sq_le_sq hsq (by positivity)
      calc (d n : ℝ) * L ≤ (C_d * Real.sqrt ((n : ℝ) * L)) * L :=
            mul_le_mul_of_nonneg_right hd1 hL_pos.le
        _ ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := hle_prod
    exact le_trans ((le_div_iff₀ hL_pos).mpr hdL_le) ht_ge
  -- Now bound `k`: `2 * t ≤ k ≤ 3 * t`.
  have hk_ge : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) / L ≤ (k : ℝ) := by
    have h1 : (2 : ℝ) * (t : ℝ) ≤ (k : ℝ) := by
      dsimp only [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (d n)]
    have h2 : 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) ≤ 2 * (t : ℝ) := by linarith
    have h3 : 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) = 2 * (n : ℝ) ^ ((2 : ℝ) / 3) / L := by ring
    linarith
  have hk_le : (k : ℝ) ≤ 6 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) := by
    have : (k : ℝ) ≤ 3 * (t : ℝ) := by dsimp only [k]; push_cast; linarith
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
  -- Bound each of the 5 terms by `O(n^(-2/3) * L^3)`:
  have hterm1 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
    rw [← Real.rpow_neg_one]
    calc (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := rpow_neg_one_le_neg_two_third hn_ge_1
      _ = (n : ℝ) ^ (-(2 : ℝ) / 3) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := mul_le_mul_of_nonneg_left hL3_ge_1 (by positivity)
  have hterm2 : L ^ 2 / (k : ℝ) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
    rw [div_le_iff₀ hk_pos]
    have hmul : (n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc L ^ 2 = (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) := by
          have : L ≠ 0 := hL_pos.ne'
          calc L ^ 2 = 1 * (L ^ 3 / L) := by field_simp
            _ = ((n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) * (L ^ 3 / L) := by rw [hmul]
            _ = _ := by ring
      _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3) / L) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / L := by positivity
          calc (n : ℝ) ^ ((2 : ℝ) / 3) / L ≤ 2 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L) := by linarith
            _ = 2 * (n : ℝ) ^ ((2 : ℝ) / 3) / L := by ring
      _ ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk_ge (by positivity)
  have hterm3 : ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 ≤ 36 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
    have hk_div_n : (k : ℝ) / (n : ℝ) ≤ 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L := by
      rw [div_le_div_iff₀ hn_pos hL_pos]
      have hpow : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hmul : (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        calc (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ)
            = (n : ℝ) ^ (-(1 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
              rw [hpow]
          _ = ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) *
              (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
          _ = 1 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hn_pos]; norm_num
          _ = (n : ℝ) ^ ((2 : ℝ) / 3) := one_mul _
      calc (k : ℝ) * L ≤ (6 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L)) * L :=
            mul_le_mul_of_nonneg_right hk_le hL_pos.le
        _ = 6 * (n : ℝ) ^ ((2 : ℝ) / 3) := by field_simp [hL_pos.ne']
        _ = 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) := by rw [mul_assoc, hmul]
    have hsq : ((k : ℝ) / (n : ℝ)) ^ 2 ≤ (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_div_n 2
    have hpow2 : ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    calc ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5
        ≤ (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L) ^ 2 * L ^ 5 :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 36 * ((n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 * (L ^ 5 / L ^ 2) := by
          field_simp [hL_pos.ne']; ring
      _ = 36 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
          rw [hpow2]; field_simp [hL_pos.ne']
  have hterm4 : (h : ℝ) / (n : ℝ) ≤ 2 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
    rw [div_le_iff₀ hn_pos]
    have hmul : (n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : (n : ℝ) ^ (-(2 : ℝ) / 3) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) =
          (n : ℝ) ^ ((1 : ℝ) / 3) := by
        calc _ = ((n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) *
            (n : ℝ) ^ ((1 : ℝ) / 3) := by
              ring
          _ = 1 * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hn_pos]; norm_num
          _ = (n : ℝ) ^ ((1 : ℝ) / 3) := one_mul _
      rwa [mul_comm ((n : ℝ) ^ ((2 : ℝ) / 3)), rpow_one_third_mul_two_third hn_pos.le] at h1
    calc (h : ℝ) ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2) := hh_le_2
      _ ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 3) := by
          have : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) by positivity]
      _ = 2 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ)) * L ^ 3 := by rw [hmul]; ring
      _ = 2 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 * (n : ℝ) := by ring
  have hterm5 : ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ) ≤ 6 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
    rw [div_le_iff₀ hh_pos]
    have hpow : (n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hk_div_n : (k : ℝ) / (n : ℝ) ≤ 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L := by
      rw [div_le_div_iff₀ hn_pos hL_pos]
      have hmul : (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 := rpow_one_third_mul_two_third hn_pos.le
        calc (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ)
            = (n : ℝ) ^ (-(1 : ℝ) / 3) *
                ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
              rw [h1]
          _ = ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) *
              (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
          _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hn_pos]; norm_num
      calc (k : ℝ) * L ≤ (6 * ((n : ℝ) ^ ((2 : ℝ) / 3) / L)) * L :=
            mul_le_mul_of_nonneg_right hk_le hL_pos.le
        _ = 6 * (n : ℝ) ^ ((2 : ℝ) / 3) := by field_simp [hL_pos.ne']
        _ = 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) := by rw [mul_assoc, hmul]
    calc ((k : ℝ) / (n : ℝ)) * L ^ 5
        ≤ (6 * (n : ℝ) ^ (-(1 : ℝ) / 3) / L) * L ^ 5 :=
          mul_le_mul_of_nonneg_right hk_div_n (by positivity)
      _ = 6 * (n : ℝ) ^ (-(1 : ℝ) / 3) * L ^ 4 := by field_simp [hL_pos.ne']
      _ = 6 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3) * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2) / L := by
          rw [← hpow]; ring_nf; field_simp [hL_pos.ne']
      _ ≤ 6 * ((n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3) * ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2) := by
          exact div_le_self (by positivity) hL_ge_1
      _ ≤ 6 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 * (h : ℝ) := by
          calc _ = 6 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 *
              ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2) := by ring
            _ ≤ 6 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 * (h : ℝ) :=
                mul_le_mul_of_nonneg_left hh_ge (by positivity)
  have hsum5 :
      (n : ℝ)⁻¹ + L ^ 2 / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 +
        (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ) ≤
      100 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 by positivity]
  calc f n
      ≤ C₀ * ((n : ℝ)⁻¹ + L ^ 2 / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 +
          (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ)) := hfive
    _ ≤ C₀ * (100 * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3) :=
        mul_le_mul_of_nonneg_left hsum5 hC₀.le
    _ = (C₀ * 100) * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by ring
    _ ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) * L ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Section 2: Pair-counting and harmonic rank-summation lemmas -/

/-- **Harmonic pair-rank summation**: if `S` is a finite set of pairs, `r : α → ℕ` satisfies
`1 ≤ r p ≤ k` on `S`, and at most `M` elements of `S` share any given rank `m ∈ Icc 1 k`, then
`∑ p ∈ S, (1 : ℝ) / (r p) ≤ M * (1 + Real.log k)`. -/
theorem sum_pair_inv_rank_le {α : Type*} (S : Finset α) (r : α → ℕ) (k M : ℕ) (hk : 1 ≤ k)
    (hr_ge : ∀ p ∈ S, 1 ≤ r p) (hr_le : ∀ p ∈ S, r p ≤ k)
    (hfiber : ∀ m ∈ Finset.Icc 1 k, (S.filter fun p => r p = m).card ≤ M) :
    ∑ p ∈ S, (1 : ℝ) / (r p : ℝ) ≤ (M : ℝ) * (1 + Real.log (k : ℝ)) := by
  classical
  have hpart : ∑ p ∈ S, (1 : ℝ) / (r p : ℝ) =
      ∑ m ∈ Finset.Icc 1 k, ∑ p ∈ S.filter (fun p => r p = m), (1 : ℝ) / (r p : ℝ) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hp; exact ⟨r p, ⟨hr_ge p hp, hr_le p hp⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  rw [hpart]
  have hterm : ∀ m ∈ Finset.Icc 1 k,
      ∑ p ∈ S.filter (fun p => r p = m), (1 : ℝ) / (r p : ℝ) ≤ (M : ℝ) / (m : ℝ) := by
    intro m hm
    have hcongr : ∑ p ∈ S.filter (fun p => r p = m), (1 : ℝ) / (r p : ℝ) =
        ∑ _p ∈ S.filter (fun p => r p = m), (1 : ℝ) / (m : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hfiber m hm) (by positivity)
  have hsum_le : ∑ m ∈ Finset.Icc 1 k, (M : ℝ) / (m : ℝ) =
      (M : ℝ) * harmonicSum k := by
    simp only [div_eq_mul_inv, ← Finset.mul_sum]
    congr 1
    unfold harmonicSum
    refine Finset.sum_bij (fun m _ => m - 1)
      (fun m hm => by
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_range]; omega)
      (fun m₁ hm₁ m₂ hm₂ h => by
        simp only [Finset.mem_Icc] at hm₁ hm₂
        omega)
      (fun j hj => by
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun m hm => by
        simp only [Finset.mem_Icc] at hm
        rw [one_div]
        congr 1
        norm_cast
        omega)
  calc ∑ m ∈ Finset.Icc 1 k, ∑ p ∈ S.filter (fun p => r p = m), (1 : ℝ) / (r p : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 k, (M : ℝ) / (m : ℝ) := Finset.sum_le_sum hterm
    _ = (M : ℝ) * harmonicSum k := hsum_le
    _ ≤ (M : ℝ) * (1 + Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonicSum_le_one_add_log hk) (by positivity)

/-- **Adjacent-empty branch sum**: summing `C * (1 + log k)^4 * (1 / r₀ p + 1 / r₁ p)` weighted
by `e * (e - 1) / (k * (k - 1)^2)` over pairs `p ∈ S` where each rank `r₀, r₁ ∈ [1, k]` has fiber
size at most `2 * k` yields at most `4 * C * e * (e - 1) / (k - 1)^2 * (1 + log k)^5`. -/
theorem adjacent_empty_sum_le {α : Type*} (S : Finset α) (r₀ r₁ : α → ℕ)
    (k e : ℕ) (hk : 2 ≤ k) {C : ℝ} (hC : 0 ≤ C)
    (hr₀_ge : ∀ p ∈ S, 1 ≤ r₀ p) (hr₀_le : ∀ p ∈ S, r₀ p ≤ k)
    (hr₁_ge : ∀ p ∈ S, 1 ≤ r₁ p) (hr₁_le : ∀ p ∈ S, r₁ p ≤ k)
    (hfiber₀ : ∀ m ∈ Finset.Icc 1 k, (S.filter fun p => r₀ p = m).card ≤ 2 * k)
    (hfiber₁ : ∀ m ∈ Finset.Icc 1 k, (S.filter fun p => r₁ p = m).card ≤ 2 * k) :
    ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
      ∑ p ∈ S, C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ)) ≤
    4 * C * ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) * (1 + Real.log (k : ℝ)) ^ 5 := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hL_nn : 0 ≤ 1 + Real.log (k : ℝ) := by linarith
  have hs₀ := sum_pair_inv_rank_le S r₀ k (2 * k) hk1 hr₀_ge hr₀_le hfiber₀
  have hs₁ := sum_pair_inv_rank_le S r₁ k (2 * k) hk1 hr₁_ge hr₁_le hfiber₁
  have hsum :
      ∑ p ∈ S, C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ)) ≤
      4 * C * (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 5 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hadd : ∑ p ∈ S, (1 : ℝ) / (r₀ p : ℝ) + ∑ p ∈ S, (1 : ℝ) / (r₁ p : ℝ) ≤
        4 * (k : ℝ) * (1 + Real.log (k : ℝ)) := by
      push_cast at hs₀ hs₁
      linarith
    calc C * (1 + Real.log (k : ℝ)) ^ 4 *
          (∑ p ∈ S, (1 : ℝ) / (r₀ p : ℝ) + ∑ p ∈ S, (1 : ℝ) / (r₁ p : ℝ))
        ≤ C * (1 + Real.log (k : ℝ)) ^ 4 * (4 * (k : ℝ) * (1 + Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = 4 * C * (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 5 := by ring
  by_cases he0 : e = 0
  · subst he0; simp
  · have he_ge_1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he0
    have hwt_nn : 0 ≤ (e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2) := by
      have : 0 ≤ (e : ℝ) - 1 := by linarith
      positivity
    calc ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          ∑ p ∈ S, C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))
        ≤ ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) *
          (4 * C * (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 5) :=
          mul_le_mul_of_nonneg_left hsum hwt_nn
      _ = 4 * C * ((e : ℝ) * ((e : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) *
          (1 + Real.log (k : ℝ)) ^ 5 := by
          field_simp [hk_pos.ne']

/-- **Unflagged two-nonempty-neighbor branch sum**: when every unflagged pair `p ∈ S` satisfies
`h ≤ r₀ p` and `h ≤ r₁ p`, summing `w p * C * (1 + log k)^4 * (1 / r₀ p + 1 / r₁ p)` yields at
most `2 * C * (∑ p ∈ S, w p) * (1 + log k)^4 / h`. -/
theorem unflagged_nonempty_sum_le {α : Type*} (S : Finset α) (w : α → ℝ) (r₀ r₁ : α → ℕ)
    (k h : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ p ∈ S, 0 ≤ w p)
    (hr₀ : ∀ p ∈ S, h ≤ r₀ p) (hr₁ : ∀ p ∈ S, h ≤ r₁ p) :
    ∑ p ∈ S, w p * (C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))) ≤
      2 * C * (∑ p ∈ S, w p) * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hL4_nn : 0 ≤ (1 + Real.log (k : ℝ)) ^ 4 := by positivity
  have hterm : ∀ p ∈ S,
      w p * (C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))) ≤
      w p * (2 * C * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by
    intro p hp
    refine mul_le_mul_of_nonneg_left ?_ (hw p hp)
    have h0 : 1 / (r₀ p : ℝ) ≤ 1 / (h : ℝ) :=
      one_div_le_one_div_of_le hh_pos (by exact_mod_cast hr₀ p hp)
    have h1 : 1 / (r₁ p : ℝ) ≤ 1 / (h : ℝ) :=
      one_div_le_one_div_of_le hh_pos (by exact_mod_cast hr₁ p hp)
    calc C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))
        ≤ C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (h : ℝ) + 1 / (h : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
      _ = 2 * C * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) := by ring
  calc ∑ p ∈ S, w p * (C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ)))
      ≤ ∑ p ∈ S, w p * (2 * C * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ S, w p) * (2 * C * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) := by
        rw [← Finset.sum_mul]
    _ = 2 * C * (∑ p ∈ S, w p) * (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) := by ring

/-! ### Section 3: Affine-coordinate 1D-IVT corner-rectangle capture lemma -/

/-- A point `z` is captured in the `(u, v)`-rectangle `[0, 1] • u + [0, 1] • v` if
`-z = lam • u + mu • v` with `0 ≤ lam ≤ 1` and `0 ≤ mu ≤ 1`. -/
def IsCapturedInRect (u v z : Plane) : Prop :=
  ∃ lam mu : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ mu ∧ mu ≤ 1 ∧ -z = lam • u + mu • v

/-- In the `(u, v)` basis (`D = det2 u v > 0`), `affineCoord u v p = (det2 p v / D, det2 u p / D)`
satisfies `p = x • u + y • v`. -/
noncomputable def affineCoord (u v p : Plane) : Plane :=
  (det2 p v / det2 u v, det2 u p / det2 u v)

lemma affineCoord_reconstruct {u v : Plane} (hD : det2 u v ≠ 0) (p : Plane) :
    p = (affineCoord u v p).1 • u + (affineCoord u v p).2 • v := by
  have hD' : u.1 * v.2 - u.2 * v.1 ≠ 0 := by simpa [det2] using hD
  have hD'' : v.2 * u.1 - v.1 * u.2 ≠ 0 := fun h => hD' (by linarith)
  ext
  · simp only [affineCoord, Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]
    field_simp [hD'']; ring
  · simp only [affineCoord, Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2]
    field_simp [hD'']; ring

lemma affineCoord_add (u v p q : Plane) :
    affineCoord u v (p + q) = affineCoord u v p + affineCoord u v q := by
  ext <;> simp [affineCoord, det2_add_left, det2_add_right, add_div]

lemma affineCoord_sub (u v p q : Plane) :
    affineCoord u v (p - q) = affineCoord u v p - affineCoord u v q := by
  ext <;> simp [affineCoord, sub_div, det2] <;> ring

lemma affineCoord_smul (u v : Plane) (c : ℝ) (p : Plane) :
    affineCoord u v (c • p) = c • affineCoord u v p := by
  ext <;> simp [affineCoord, det2_smul_left, det2_smul_right, mul_div_assoc]

lemma isCapturedInRect_iff_affineCoord {u v z : Plane} (hD : det2 u v ≠ 0) :
    IsCapturedInRect u v z ↔
      0 ≤ (affineCoord u v (-z)).1 ∧ (affineCoord u v (-z)).1 ≤ 1 ∧
      0 ≤ (affineCoord u v (-z)).2 ∧ (affineCoord u v (-z)).2 ≤ 1 := by
  constructor
  · rintro ⟨lam, mu, h0, h1, h2, h3, hcap⟩
    have hrec : -z = lam • u + mu • v := hcap
    have hx : (affineCoord u v (-z)).1 = lam := by
      rw [hrec]
      simp only [affineCoord, det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero]
      field_simp [hD]
    have hy : (affineCoord u v (-z)).2 = mu := by
      rw [hrec]
      simp only [affineCoord, det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add]
      field_simp [hD]
    rw [hx, hy]; exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨_, _, h0, h1, h2, h3, affineCoord_reconstruct hD (-z)⟩

/-- **Affine-coordinate 1D-IVT corner-rectangle capture lemma**:
suppose `π` is a simple walk for `s : StepList n` with `n ≥ 4`, and at index `m` (`1 ≤ m`,
`m + 2 < n`, or after cyclically shifting so the corner is at `(m, m + 1)`), steps `u = s_{π m}`
and `v = s_{π (m+1)}` satisfy `det2 u v > 0`. Suppose the `L ≥ 1` consecutive steps before `m`
(indices `m - L .. m - 1`) and the `R ≥ 1` consecutive steps after `m + 1` (`m + 2 .. m + 1 + R`)
all lie in `cone(-u, -v)` (each step `z` has `affineCoord u v (-z)` with both coordinates `≥ 0`).
Then at least one of the two neighboring word displacements `W_L = ∑_{i=m-L}^{m-1} s_{π i}` or
`W_R = ∑_{i=m+2}^{m+1+R} s_{π i}` is captured in `[0, 1] • u + [0, 1] • v`. -/
theorem exists_captured_neighbor_of_isSimpleWalk {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (m L R : ℕ)
    (hmL : L ≤ m) (hL : 1 ≤ L) (hR : 1 ≤ R) (hmR : m + 2 + R ≤ n)
    (hD : 0 < det2 (s.steps (π ⟨m, by omega⟩)) (s.steps (π ⟨m + 1, by omega⟩)))
    (hconeL : ∀ j : Fin n, m - L ≤ j.val → j.val < m →
      0 ≤ (affineCoord (s.steps (π ⟨m, by omega⟩)) (s.steps (π ⟨m + 1, by omega⟩))
        (-s.steps (π j))).1 ∧
      0 ≤ (affineCoord (s.steps (π ⟨m, by omega⟩)) (s.steps (π ⟨m + 1, by omega⟩))
        (-s.steps (π j))).2)
    (hconeR : ∀ j : Fin n, m + 2 ≤ j.val → j.val < m + 2 + R →
      0 ≤ (affineCoord (s.steps (π ⟨m, by omega⟩)) (s.steps (π ⟨m + 1, by omega⟩))
        (-s.steps (π j))).1 ∧
      0 ≤ (affineCoord (s.steps (π ⟨m, by omega⟩)) (s.steps (π ⟨m + 1, by omega⟩))
        (-s.steps (π j))).2)
    (hsimp : s.IsSimpleWalk π) :
    IsCapturedInRect (s.steps (π ⟨m, by omega⟩)) (s.steps (π ⟨m + 1, by omega⟩))
        (∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j)) ∨
      IsCapturedInRect (s.steps (π ⟨m, by omega⟩)) (s.steps (π ⟨m + 1, by omega⟩))
        (∑ j : Fin n with m + 2 ≤ j.val ∧ j.val < m + 2 + R, s.steps (π j)) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnotL, hnotR⟩
  have hn0 : 0 < n := by omega
  have hinj := (s.isSimpleWalk_iff_injOn_Ico hn0 π).mp hsimp
  let u : Plane := s.steps (π ⟨m, by omega⟩)
  let v : Plane := s.steps (π ⟨m + 1, by omega⟩)
  let Φ : Plane → Plane := affineCoord u v
  have hΦ_inj : ∀ p q : Plane, Φ p = Φ q → p = q := fun p q h => by
    rw [affineCoord_reconstruct hD.ne' p, affineCoord_reconstruct hD.ne' q]
    dsimp only [Φ] at h
    rw [h]
  let O : Plane := s.waypoint π (m + 1)
  let B : ℝ → Plane := fun τ => Φ (s.walk π ((m : ℝ) - τ) - O)
  let F : ℝ → Plane := fun t => Φ (s.walk π ((m : ℝ) + 2 + t) - O)
  have hwalkB : Continuous (fun τ : ℝ => s.walk π ((m : ℝ) - τ) - O) :=
    ((s.continuous_walk π).comp (continuous_const.sub continuous_id)).sub continuous_const
  have hwalkF : Continuous (fun t : ℝ => s.walk π ((m : ℝ) + 2 + t) - O) :=
    ((s.continuous_walk π).comp (continuous_const.add continuous_id)).sub continuous_const
  have hB_cont : Continuous B := Continuous.prodMk
    (((hwalkB.fst.mul continuous_const).sub (hwalkB.snd.mul continuous_const)).div_const _)
    (((continuous_const.mul hwalkB.snd).sub (continuous_const.mul hwalkB.fst)).div_const _)
  have hF_cont : Continuous F := Continuous.prodMk
    (((hwalkF.fst.mul continuous_const).sub (hwalkF.snd.mul continuous_const)).div_const _)
    (((continuous_const.mul hwalkF.snd).sub (continuous_const.mul hwalkF.fst)).div_const _)
  have hΦu : Φ u = (1, 0) := by
    ext
    · dsimp only [Φ, affineCoord]; exact div_self hD.ne'
    · simp [Φ, affineCoord, det2_self]
  have hΦv : Φ v = (0, 1) := by
    ext
    · simp [Φ, affineCoord, det2_self]
    · dsimp only [Φ, affineCoord]; exact div_self hD.ne'
  -- Initial values: `B 0 = (-1, 0)` and `F 0 = (0, 1)`.
  have hwalk_at : ∀ k : ℕ, k ≤ n → s.walk π (k : ℝ) = s.waypoint π k := fun k hk => by
    by_cases hkn : k = n
    · subst hkn; rw [s.walk_n, s.waypoint_self]
    · have hklt : k < n := lt_of_le_of_ne hk hkn
      have hmem : (k : ℝ) ∈ Set.Icc (((⟨k, hklt⟩ : Fin n).val : ℝ))
          (((⟨k, hklt⟩ : Fin n).val : ℝ) + 1) := by simp
      rw [s.walk_eq_on_Icc π ⟨k, hklt⟩ hmem]
      simp
  have hB0 : B 0 = (-1, 0) := by
    have hwp : s.waypoint π m - O = -u := by
      have h := s.waypoint_succ π ⟨m, by omega⟩
      dsimp only [O, u] at *; rw [h]; abel
    have hwalk : s.walk π ((m : ℝ) - 0) = s.waypoint π m := by
      rw [sub_zero, hwalk_at m (by omega)]
    have hneg_u : Φ (-u) = (-1, 0) := by
      dsimp only [Φ]
      rw [show -u = (-1 : ℝ) • u by simp, affineCoord_smul,
        show affineCoord u v u = (1, 0) from hΦu]
      ext <;> simp
    simp only [B, hwalk, hwp]; exact hneg_u
  have hF0 : F 0 = (0, 1) := by
    have hwp : s.waypoint π (m + 2) - O = v := by
      have h := s.waypoint_succ π ⟨m + 1, by omega⟩
      dsimp only [O, v] at *; rw [h]; abel
    have hwalk : s.walk π ((m : ℝ) + 2 + 0) = s.waypoint π (m + 2) := by
      rw [add_zero]
      have : (m : ℝ) + 2 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [this, hwalk_at (m + 2) (by omega)]
    simp only [F, hwalk, hwp]
    exact hΦv
  -- Monotonicity of `B` on `[0, L]` and `F` on `[0, R]`!
  -- First, on each unit interval `τ ∈ [k, k + 1]` (`k < L`), `B τ` interpolates linearly with
  -- nonnegative direction `-Φ(s_{π (m - 1 - k)})`, and strictly positive sum of coordinates!
  have hB_step : ∀ (k : ℕ) (hk : k < L) {τ : ℝ} (hτ0 : (k : ℝ) ≤ τ) (hτ1 : τ ≤ k + 1),
      B τ = B k + (τ - k) • Φ (-s.steps (π ⟨m - 1 - k, by omega⟩)) := by
    intro k hk τ hτ0 hτ1
    let idx : Fin n := ⟨m - 1 - k, by omega⟩
    have hm_sub : (m : ℝ) - τ ∈ Set.Icc (idx.val : ℝ) ((idx.val : ℝ) + 1) := by
      have hidx : (idx.val : ℝ) = (m : ℝ) - 1 - k := by
        dsimp [idx]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hidx]; constructor <;> linarith
    have hwalk_τ := s.walk_eq_on_Icc π idx hm_sub
    have hm_k : (m : ℝ) - k ∈ Set.Icc (idx.val : ℝ) ((idx.val : ℝ) + 1) := by
      have hidx : (idx.val : ℝ) = (m : ℝ) - 1 - k := by
        dsimp [idx]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hidx]; constructor <;> linarith
    have hwalk_k := s.walk_eq_on_Icc π idx hm_k
    have hdiff : s.walk π ((m : ℝ) - τ) - s.walk π ((m : ℝ) - k) =
        (τ - k) • (-s.steps (π idx)) := by
      rw [hwalk_τ, hwalk_k]
      have hsub : ((m : ℝ) - τ - idx.val) - ((m : ℝ) - k - idx.val) = -(τ - k) := by ring
      ext <;> simp [smul_eq_mul] <;> nlinarith
    have hBdiff : B τ - B k = (τ - k) • Φ (-s.steps (π idx)) := by
      dsimp only [B, Φ]
      rw [← affineCoord_sub, show (s.walk π ((m : ℝ) - τ) - O) - (s.walk π ((m : ℝ) - k) - O) =
        s.walk π ((m : ℝ) - τ) - s.walk π ((m : ℝ) - k) by abel, hdiff, affineCoord_smul]
    exact eq_add_of_sub_eq' hBdiff
  have hF_step : ∀ (k : ℕ) (hk : k < R) {t : ℝ} (ht0 : (k : ℝ) ≤ t) (ht1 : t ≤ k + 1),
      F t = F k + (t - k) • (-Φ (-s.steps (π ⟨m + 2 + k, by omega⟩))) := by
    intro k hk t ht0 ht1
    let idx : Fin n := ⟨m + 2 + k, by omega⟩
    have hm_add : (m : ℝ) + 2 + t ∈ Set.Icc (idx.val : ℝ) ((idx.val : ℝ) + 1) := by
      have hidx : (idx.val : ℝ) = (m : ℝ) + 2 + k := by dsimp [idx]; push_cast; ring
      rw [hidx]; constructor <;> linarith
    have hwalk_t := s.walk_eq_on_Icc π idx hm_add
    have hm_k : (m : ℝ) + 2 + k ∈ Set.Icc (idx.val : ℝ) ((idx.val : ℝ) + 1) := by
      have hidx : (idx.val : ℝ) = (m : ℝ) + 2 + k := by dsimp [idx]; push_cast; ring
      rw [hidx]; constructor <;> linarith
    have hwalk_k := s.walk_eq_on_Icc π idx hm_k
    have hdiff : s.walk π ((m : ℝ) + 2 + t) - s.walk π ((m : ℝ) + 2 + k) =
        (t - k) • s.steps (π idx) := by
      rw [hwalk_t, hwalk_k]
      ext <;> simp [smul_eq_mul] <;> ring
    have hFdiff : F t - F k = (t - k) • (-Φ (-s.steps (π idx))) := by
      dsimp only [F, Φ]
      rw [← affineCoord_sub,
        show (s.walk π ((m : ℝ) + 2 + t) - O) - (s.walk π ((m : ℝ) + 2 + k) - O) =
        s.walk π ((m : ℝ) + 2 + t) - s.walk π ((m : ℝ) + 2 + k) by abel, hdiff,
        affineCoord_smul]
      have hneg_step : affineCoord u v (s.steps (π idx)) = -affineCoord u v (-s.steps (π idx)) := by
        rw [show s.steps (π idx) = (-1 : ℝ) • (-s.steps (π idx)) by simp, affineCoord_smul]
        ext <;> simp
      rw [hneg_step, smul_neg]
    exact eq_add_of_sub_eq' hFdiff
  -- Monotonicity of `B` and `F` on `[0, L]` and `[0, R]`:
  have hB_mono : ∀ ⦃τ₁ τ₂ : ℝ⦄, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ L →
      (B τ₁).1 ≤ (B τ₂).1 ∧ (B τ₁).2 ≤ (B τ₂).2 ∧
      ((τ₁ < τ₂) → (B τ₁).1 + (B τ₁).2 < (B τ₂).1 + (B τ₂).2) := by
    -- Helper for a single integer interval `[k, k+1]`
    have hunit : ∀ (k : ℕ) (hk : k < L) {a b : ℝ},
        (k : ℝ) ≤ a → a ≤ b → b ≤ k + 1 →
        (B a).1 ≤ (B b).1 ∧ (B a).2 ≤ (B b).2 ∧
        ((a < b) → (B a).1 + (B a).2 < (B b).1 + (B b).2) := by
      intro k hk a b ha hab hb
      rw [hB_step k hk ha (le_trans hab hb), hB_step k hk (le_trans ha hab) hb]
      have hcone := hconeL ⟨m - 1 - k, by omega⟩ (by simp; omega) (by simp; omega)
      have hne : Φ (-s.steps (π ⟨m - 1 - k, by omega⟩)) ≠ 0 := by
        intro h0
        have hstep0 : -s.steps (π ⟨m - 1 - k, by omega⟩) = 0 := by
          have h0' : Φ 0 = 0 := by ext <;> simp [Φ, affineCoord, det2]
          exact hΦ_inj _ 0 (h0.trans h0'.symm)
        exact s.nonzero _ (neg_eq_zero.mp hstep0)
      have hsum_pos : 0 < (Φ (-s.steps (π ⟨m - 1 - k, by omega⟩))).1 +
          (Φ (-s.steps (π ⟨m - 1 - k, by omega⟩))).2 := by
        by_contra hle; push Not at hle
        have hx0 : (Φ (-s.steps (π ⟨m - 1 - k, by omega⟩))).1 = 0 := by linarith [hcone.1, hcone.2]
        have hy0 : (Φ (-s.steps (π ⟨m - 1 - k, by omega⟩))).2 = 0 := by linarith [hcone.1, hcone.2]
        exact hne (Prod.ext hx0 hy0)
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine ⟨?_, ?_, fun hlt => ?_⟩
      · nlinarith [hcone.1]
      · nlinarith [hcone.2]
      · nlinarith [hsum_pos]
    -- Induction on `d = ⌊τ₂⌋ - ⌊τ₁⌋` or `Nat.floor τ₂`
    have hrec : ∀ (M : ℕ), M ≤ L → ∀ (τ₁ τ₂ : ℝ), 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ M →
        (B τ₁).1 ≤ (B τ₂).1 ∧ (B τ₁).2 ≤ (B τ₂).2 ∧
        ((τ₁ < τ₂) → (B τ₁).1 + (B τ₁).2 < (B τ₂).1 + (B τ₂).2) := by
      intro M
      induction M with
      | zero =>
        intro _ τ₁ τ₂ h0 h12 hM
        push_cast at hM
        have h1 : τ₁ = 0 := by linarith
        have h2 : τ₂ = 0 := by linarith
        subst h1 h2; exact ⟨le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩
      | succ M ih =>
        intro hML τ₁ τ₂ h0 h12 hM
        by_cases hτ₂ : τ₂ ≤ (M : ℝ)
        · exact ih (by omega) τ₁ τ₂ h0 h12 hτ₂
        · push Not at hτ₂
          by_cases hτ₁ : (M : ℝ) ≤ τ₁
          · exact hunit M (by omega) hτ₁ h12 (by push_cast at hM ⊢; exact hM)
          · push Not at hτ₁
            have h1 := ih (by omega) τ₁ (M : ℝ) h0 hτ₁.le le_rfl
            have h2 := hunit M (by omega) le_rfl hτ₂.le (by push_cast at hM ⊢; exact hM)
            exact ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1,
              fun _ => lt_trans (h1.2.2 hτ₁) (h2.2.2 hτ₂)⟩
    exact hrec L le_rfl
  have hF_mono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ R →
      (F t₂).1 ≤ (F t₁).1 ∧ (F t₂).2 ≤ (F t₁).2 ∧
      ((t₁ < t₂) → (F t₂).1 + (F t₂).2 < (F t₁).1 + (F t₁).2) := by
    have hunit : ∀ (k : ℕ) (hk : k < R) {a b : ℝ},
        (k : ℝ) ≤ a → a ≤ b → b ≤ k + 1 →
        (F b).1 ≤ (F a).1 ∧ (F b).2 ≤ (F a).2 ∧
        ((a < b) → (F b).1 + (F b).2 < (F a).1 + (F a).2) := by
      intro k hk a b ha hab hb
      rw [hF_step k hk ha (le_trans hab hb), hF_step k hk (le_trans ha hab) hb]
      have hcone := hconeR ⟨m + 2 + k, by omega⟩ (by simp) (by simp; omega)
      have hne : Φ (-s.steps (π ⟨m + 2 + k, by omega⟩)) ≠ 0 := by
        intro h0
        have hstep0 : -s.steps (π ⟨m + 2 + k, by omega⟩) = 0 := by
          have h0' : Φ 0 = 0 := by ext <;> simp [Φ, affineCoord, det2]
          exact hΦ_inj _ 0 (h0.trans h0'.symm)
        exact s.nonzero _ (neg_eq_zero.mp hstep0)
      have hsum_pos : 0 < (Φ (-s.steps (π ⟨m + 2 + k, by omega⟩))).1 +
          (Φ (-s.steps (π ⟨m + 2 + k, by omega⟩))).2 := by
        by_contra hle; push Not at hle
        have hx0 : (Φ (-s.steps (π ⟨m + 2 + k, by omega⟩))).1 = 0 := by linarith [hcone.1, hcone.2]
        have hy0 : (Φ (-s.steps (π ⟨m + 2 + k, by omega⟩))).2 = 0 := by linarith [hcone.1, hcone.2]
        exact hne (Prod.ext hx0 hy0)
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
        Prod.snd_neg, smul_eq_mul]
      refine ⟨?_, ?_, fun hlt => ?_⟩
      · nlinarith [hcone.1]
      · nlinarith [hcone.2]
      · nlinarith [hsum_pos]
    have hrec : ∀ (M : ℕ), M ≤ R → ∀ (t₁ t₂ : ℝ), 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ M →
        (F t₂).1 ≤ (F t₁).1 ∧ (F t₂).2 ≤ (F t₁).2 ∧
        ((t₁ < t₂) → (F t₂).1 + (F t₂).2 < (F t₁).1 + (F t₁).2) := by
      intro M
      induction M with
      | zero =>
        intro _ t₁ t₂ h0 h12 hM
        push_cast at hM
        have h1 : t₁ = 0 := by linarith
        have h2 : t₂ = 0 := by linarith
        subst h1 h2; exact ⟨le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩
      | succ M ih =>
        intro hMR t₁ t₂ h0 h12 hM
        by_cases ht₂ : t₂ ≤ (M : ℝ)
        · exact ih (by omega) t₁ t₂ h0 h12 ht₂
        · push Not at ht₂
          by_cases ht₁ : (M : ℝ) ≤ t₁
          · exact hunit M (by omega) ht₁ h12 (by push_cast at hM ⊢; exact hM)
          · push Not at ht₁
            have h1 := ih (by omega) t₁ (M : ℝ) h0 ht₁.le le_rfl
            have h2 := hunit M (by omega) le_rfl ht₂.le (by push_cast at hM ⊢; exact hM)
            exact ⟨le_trans h2.1 h1.1, le_trans h2.2.1 h1.2.1,
              fun _ => lt_trans (h2.2.2 ht₂) (h1.2.2 ht₁)⟩
    exact hrec R le_rfl
  -- Endpoint values: `B L = (-1, 0) + Φ(-W_L)` and `F R = (0, 1) - Φ(-W_R)`.
  have hBL_end : B L = (-1, 0) +
      Φ (-(∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j))) := by
    have hwalk : s.walk π ((m : ℝ) - L) = s.waypoint π (m - L) := by
      have : (m : ℝ) - L = ((m - L : ℕ) : ℝ) := by rw [Nat.cast_sub hmL]
      rw [this, hwalk_at (m - L) (by omega)]
    have hwp : s.waypoint π (m - L) - O =
        -u - ∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j) := by
      have h1 : s.waypoint π m = s.waypoint π (m - L) +
          ∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j) := by
        unfold StepList.waypoint
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.val < m - L)
            (Finset.univ.filter fun j : Fin n => m - L ≤ j.val ∧ j.val < m) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          omega
        rw [← Finset.sum_union hdisj]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      have h2 := s.waypoint_succ π ⟨m, by omega⟩
      dsimp only [O, u] at *; rw [h2, h1]; abel
    have hneg : ∀ p : Plane, Φ (-p) = -Φ p := fun p => by
      dsimp only [Φ]; rw [show -p = (-1 : ℝ) • p by simp, affineCoord_smul]; ext <;> simp
    dsimp only [B]
    rw [hwalk, hwp, sub_eq_add_neg]
    dsimp only [Φ] at hneg ⊢
    rw [affineCoord_add, hneg u, show affineCoord u v u = (1, 0) from hΦu]
    ext <;> simp
  have hFR_end : F R = (0, 1) -
      Φ (-(∑ j : Fin n with m + 2 ≤ j.val ∧ j.val < m + 2 + R, s.steps (π j))) := by
    have hwalk : s.walk π ((m : ℝ) + 2 + R) = s.waypoint π (m + 2 + R) := by
      have : (m : ℝ) + 2 + R = ((m + 2 + R : ℕ) : ℝ) := by push_cast; ring
      rw [this, hwalk_at (m + 2 + R) hmR]
    have hwp : s.waypoint π (m + 2 + R) - O =
        v + ∑ j : Fin n with m + 2 ≤ j.val ∧ j.val < m + 2 + R, s.steps (π j) := by
      have h1 : s.waypoint π (m + 2 + R) = s.waypoint π (m + 2) +
          ∑ j : Fin n with m + 2 ≤ j.val ∧ j.val < m + 2 + R, s.steps (π j) := by
        unfold StepList.waypoint
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.val < m + 2)
            (Finset.univ.filter fun j : Fin n => m + 2 ≤ j.val ∧ j.val < m + 2 + R) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          omega
        rw [← Finset.sum_union hdisj]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      have h2 := s.waypoint_succ π ⟨m + 1, by omega⟩
      dsimp only [O, v] at *; rw [h1, h2]; abel
    simp only [F, hwalk, hwp, Φ, affineCoord_add, hΦv]
    have hneg : ∀ p : Plane, Φ p = -Φ (-p) := fun p => by
      dsimp only [Φ]; rw [show p = (-1 : ℝ) • (-p) by simp, affineCoord_smul]; ext <;> simp
    dsimp only [Φ] at hneg ⊢
    rw [hneg (∑ j : Fin n with m + 2 ≤ j.val ∧ j.val < m + 2 + R, s.steps (π j))]
    abel
  -- Since neither word is captured, `B L` has `.1 > 0 ∨ .2 > 1` and `F R` has `.1 < -1 ∨ .2 < 0`.
  have hBL_out : 0 < (B L).1 ∨ 1 < (B L).2 := by
    rw [isCapturedInRect_iff_affineCoord hD.ne'] at hnotL
    have hnnL : 0 ≤ (Φ (-(∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j)))).1 ∧
        0 ≤ (Φ (-(∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j)))).2 := by
      rw [← Finset.sum_neg_distrib]
      dsimp only [Φ]
      have hsum : ∀ (S : Finset (Fin n)), (∀ j ∈ S, 0 ≤ (affineCoord u v (-s.steps (π j))).1 ∧
          0 ≤ (affineCoord u v (-s.steps (π j))).2) →
          0 ≤ (affineCoord u v (∑ j ∈ S, -s.steps (π j))).1 ∧
          0 ≤ (affineCoord u v (∑ j ∈ S, -s.steps (π j))).2 := by
        intro S hS
        classical
        induction S using Finset.induction_on with
        | empty => simp [affineCoord, det2]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, affineCoord_add]
          have haS := hS a (Finset.mem_insert_self _ _)
          have hSS := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
          exact ⟨add_nonneg haS.1 hSS.1, add_nonneg haS.2 hSS.2⟩
      exact hsum _ (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hconeL j hj.1 hj.2)
    rw [hBL_end, Prod.fst_add, Prod.snd_add]
    dsimp only [Φ] at hnnL
    by_contra hle; push Not at hle
    exact hnotL ⟨hnnL.1, by linarith, hnnL.2, by linarith⟩
  have hFR_out : (F R).1 < -1 ∨ (F R).2 < 0 := by
    rw [isCapturedInRect_iff_affineCoord hD.ne'] at hnotR
    have hnnR : 0 ≤ (Φ (-(∑ j : Fin n with m + 2 ≤ j.val ∧ j.val < m + 2 + R, s.steps (π j)))).1 ∧
        0 ≤ (Φ (-(∑ j : Fin n with m + 2 ≤ j.val ∧ j.val < m + 2 + R, s.steps (π j)))).2 := by
      rw [← Finset.sum_neg_distrib]
      dsimp only [Φ]
      have hsum : ∀ (S : Finset (Fin n)), (∀ j ∈ S, 0 ≤ (affineCoord u v (-s.steps (π j))).1 ∧
          0 ≤ (affineCoord u v (-s.steps (π j))).2) →
          0 ≤ (affineCoord u v (∑ j ∈ S, -s.steps (π j))).1 ∧
          0 ≤ (affineCoord u v (∑ j ∈ S, -s.steps (π j))).2 := by
        intro S hS
        classical
        induction S using Finset.induction_on with
        | empty => simp [affineCoord, det2]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, affineCoord_add]
          have haS := hS a (Finset.mem_insert_self _ _)
          have hSS := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
          exact ⟨add_nonneg haS.1 hSS.1, add_nonneg haS.2 hSS.2⟩
      exact hsum _ (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hconeR j hj.1 hj.2)
    rw [hFR_end, Prod.fst_sub, Prod.snd_sub]
    dsimp only [Φ] at hnnR
    by_contra hle; push Not at hle
    exact hnotR ⟨hnnR.1, by linarith, hnnR.2, by linarith⟩
  -- Helper: hitting `v` at `B τ = (0, y)` (`0 ≤ y ≤ 1`, `0 ≤ τ ≤ L`) contradicts `IsSimpleWalk`.
  have hit_v : ∀ τ : ℝ, 0 ≤ τ → τ ≤ L → (B τ).1 = 0 → 0 ≤ (B τ).2 → (B τ).2 ≤ 1 → False := by
    intro τ hτ0 hτL hx hy0 hy1
    have hB_eq : B τ = Φ ((B τ).2 • v) := by
      dsimp only [Φ]; rw [affineCoord_smul, show affineCoord u v v = (0, 1) from hΦv]
      ext <;> simp [hx]
    have hv_walk : s.walk π ((m : ℝ) + 1 + (B τ).2) - O = (B τ).2 • v := by
      have hmem : (m : ℝ) + 1 + (B τ).2 ∈ Set.Icc (((⟨m + 1, by omega⟩ : Fin n).val : ℝ))
          (((⟨m + 1, by omega⟩ : Fin n).val : ℝ) + 1) := by
        simp only [Nat.cast_add, Nat.cast_one, Set.mem_Icc]; constructor <;> linarith
      rw [s.walk_eq_on_Icc π ⟨m + 1, by omega⟩ hmem]
      have hsub : (m : ℝ) + 1 + (B τ).2 - ((⟨m + 1, by omega⟩ : Fin n).val : ℝ) = (B τ).2 := by
        push_cast; ring
      rw [hsub]; dsimp only [O, v]; abel
    have hwalk_eq : s.walk π ((m : ℝ) - τ) = s.walk π ((m : ℝ) + 1 + (B τ).2) := by
      have h := hΦ_inj _ _ (hB_eq.trans (congrArg Φ hv_walk.symm))
      exact sub_left_inj.mp h
    have ht1 : (m : ℝ) - τ ∈ Set.Ico (0 : ℝ) n := by
      have : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmL
      have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : m < n)
      exact ⟨by linarith, by linarith⟩
    by_cases htop : (m : ℝ) + 1 + (B τ).2 = (n : ℝ)
    · have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) n := ⟨le_rfl, by exact_mod_cast hn0⟩
      have hwalk0 : s.walk π ((m : ℝ) - τ) = s.walk π 0 := by
        rw [hwalk_eq, htop, s.walk_n, s.walk_zero]
      have heq0 := hinj ht1 h0_mem hwalk0
      have hτ_eq_m : τ = (m : ℝ) := by linarith
      have hm_eq_L : (m : ℝ) = (L : ℝ) := by
        have h1 : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmL
        linarith
      have hBL_eq : B L = (0, 1) := by
        have hBy : (B τ).2 = 1 := by
          have hmn : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n)
          linarith
        rw [← hm_eq_L, ← hτ_eq_m]; exact Prod.ext hx hBy
      have hW_cap : IsCapturedInRect u v
          (∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j)) := by
        rw [isCapturedInRect_iff_affineCoord hD.ne']
        have hBL_x : (B L).1 = 0 := by rw [hBL_eq]
        have hBL_y : (B L).2 = 1 := by rw [hBL_eq]
        rw [hBL_end] at hBL_x hBL_y; simp only [Prod.fst_add, Prod.snd_add] at hBL_x hBL_y
        dsimp only [Φ] at hBL_x hBL_y
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact hnotL (by
        rw [isCapturedInRect_iff_affineCoord hD.ne'] at hW_cap ⊢
        exact hW_cap)
    · have ht2 : (m : ℝ) + 1 + (B τ).2 ∈ Set.Ico (0 : ℝ) n := by
        have hmn : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n)
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
        exact ⟨by linarith, lt_of_le_of_ne (by linarith) htop⟩
      have := hinj ht1 ht2 hwalk_eq
      linarith
  -- Helper: hitting `u` at `F t = (x, 0)` (`-1 ≤ x ≤ 0`, `0 ≤ t ≤ R`) contradicts `IsSimpleWalk`.
  have hit_u : ∀ t : ℝ, 0 ≤ t → t ≤ R → (F t).2 = 0 → -1 ≤ (F t).1 → (F t).1 ≤ 0 → False := by
    intro t ht0 htR hy hx0 hx1
    have hF_eq : F t = Φ ((F t).1 • u) := by
      dsimp only [Φ]; rw [affineCoord_smul, show affineCoord u v u = (1, 0) from hΦu]
      ext <;> simp [hy]
    have hu_walk : s.walk π ((m : ℝ) + 1 + (F t).1) - O = (F t).1 • u := by
      have hmem : (m : ℝ) + 1 + (F t).1 ∈ Set.Icc (((⟨m, by omega⟩ : Fin n).val : ℝ))
          (((⟨m, by omega⟩ : Fin n).val : ℝ) + 1) := by
        simp only [Set.mem_Icc]; constructor <;> linarith
      rw [s.walk_eq_on_Icc π ⟨m, by omega⟩ hmem]
      have hsub : (m : ℝ) + 1 + (F t).1 - ((⟨m, by omega⟩ : Fin n).val : ℝ) = (F t).1 + 1 := by ring
      rw [hsub]
      have hwp : s.waypoint π m + ((F t).1 + 1) • u - O = (F t).1 • u := by
        have h := s.waypoint_succ π ⟨m, by omega⟩
        dsimp only [O, u] at *; rw [h]
        ext <;> (simp; ring)
      exact hwp
    have hwalk_eq : s.walk π ((m : ℝ) + 2 + t) = s.walk π ((m : ℝ) + 1 + (F t).1) := by
      have h := hΦ_inj _ _ (hF_eq.trans (congrArg Φ hu_walk.symm))
      exact sub_left_inj.mp h
    have ht1 : (m : ℝ) + 2 + t ∈ Set.Ico (0 : ℝ) n := by
      have hmn : (m : ℝ) + 2 + (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmR
      by_cases htop : (m : ℝ) + 2 + t = (n : ℝ)
      · exfalso
        have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) n := ⟨le_rfl, by exact_mod_cast hn0⟩
        have hm1_mem : (m : ℝ) + 1 + (F t).1 ∈ Set.Ico (0 : ℝ) n := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          have hmn2 : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n)
          exact ⟨by linarith, by linarith⟩
        have hwalk0 : s.walk π ((m : ℝ) + 2 + t) = s.walk π 0 := by
          rw [htop, s.walk_n, s.walk_zero]
        rw [hwalk0] at hwalk_eq
        have heq0 := hinj h0_mem hm1_mem hwalk_eq
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      · exact ⟨by linarith, lt_of_le_of_ne (by linarith) htop⟩
    have ht2 : (m : ℝ) + 1 + (F t).1 ∈ Set.Ico (0 : ℝ) n := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hmn : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n)
      exact ⟨by linarith, by linarith⟩
    have := hinj ht1 ht2 hwalk_eq
    linarith
  -- Find `τ₁ ∈ [0, L]` with `(B τ₁).2 = 1` and `(B τ₁).1 < 0` (or hit `v`),
  -- and `t₁ ∈ [0, R]` with `(F t₁).1 = -1` and `0 < (F t₁).2` (or hit `u`).
  have hB_exit : ∃ τ₁ ∈ Set.Icc (0 : ℝ) L, (B τ₁).2 = 1 ∧ (B τ₁).1 < 0 := by
    by_cases hBy : 1 < (B L).2
    · obtain ⟨τ₁, hτ₁, hτ₁_eq⟩ := intermediate_value_Icc (Nat.cast_nonneg L)
        hB_cont.snd.continuousOn ⟨by rw [hB0]; norm_num, hBy.le⟩
      by_cases hBx : 0 ≤ (B τ₁).1
      · obtain ⟨τ₀, hτ₀, hτ₀_eq⟩ := intermediate_value_Icc hτ₁.1
          hB_cont.fst.continuousOn ⟨by rw [hB0]; norm_num, hBx⟩
        have hmono := hB_mono hτ₀.1 hτ₀.2 hτ₁.2
        exfalso; exact hit_v τ₀ hτ₀.1 (le_trans hτ₀.2 hτ₁.2) hτ₀_eq
          (by
            have hb := (hB_mono le_rfl hτ₀.1 (le_trans hτ₀.2 hτ₁.2)).2.1
            rw [hB0] at hb; exact hb)
          (by linarith [hmono.2.1, hτ₁_eq])
      · exact ⟨τ₁, hτ₁, hτ₁_eq, not_le.mp hBx⟩
    · have hBx : 0 < (B L).1 := by rcases hBL_out with h | h <;> [exact h; exact absurd h hBy]
      obtain ⟨τ₀, hτ₀, hτ₀_eq⟩ := intermediate_value_Icc (Nat.cast_nonneg L)
        hB_cont.fst.continuousOn ⟨by rw [hB0]; norm_num, hBx.le⟩
      have hmono0 := hB_mono le_rfl hτ₀.1 hτ₀.2
      have hmonoL := hB_mono hτ₀.1 hτ₀.2 le_rfl
      rw [hB0] at hmono0
      exfalso; exact hit_v τ₀ hτ₀.1 hτ₀.2 hτ₀_eq hmono0.2.1 (by linarith [hmonoL.2.1, hBy])
  have hF_exit : ∃ t₁ ∈ Set.Icc (0 : ℝ) R, (F t₁).1 = -1 ∧ 0 < (F t₁).2 := by
    by_cases hFx : (F R).1 < -1
    · obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc' (Nat.cast_nonneg R)
        hF_cont.fst.continuousOn ⟨hFx.le, by rw [hF0]; norm_num⟩
      by_cases hFy : (F t₁).2 ≤ 0
      · obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' ht₁.1
          hF_cont.snd.continuousOn ⟨hFy, by rw [hF0]; norm_num⟩
        have hmono := hF_mono ht₀.1 ht₀.2 ht₁.2
        have hmono0 := hF_mono le_rfl ht₀.1 (le_trans ht₀.2 ht₁.2)
        rw [hF0] at hmono0
        exfalso; exact hit_u t₀ ht₀.1 (le_trans ht₀.2 ht₁.2) ht₀_eq
          (by linarith [hmono.1, ht₁_eq]) hmono0.1
      · exact ⟨t₁, ht₁, ht₁_eq, not_le.mp hFy⟩
    · have hFy : (F R).2 < 0 := by rcases hFR_out with h | h <;> [exact absurd h hFx; exact h]
      obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc' (Nat.cast_nonneg R)
        hF_cont.snd.continuousOn ⟨hFy.le, by rw [hF0]; norm_num⟩
      have hmono0 := hF_mono le_rfl ht₀.1 ht₀.2
      have hmonoR := hF_mono ht₀.1 ht₀.2 le_rfl
      rw [hF0] at hmono0
      exfalso; exact hit_u t₀ ht₀.1 ht₀.2 ht₀_eq (by linarith [hmonoR.1, hFx]) hmono0.1
  rcases hB_exit with ⟨τ₁, hτ₁, hBτ₁_y, hBτ₁_x⟩
  rcases hF_exit with ⟨t₁, ht₁, hFt₁_x, hFt₁_y⟩
  -- Now `B([0, τ₁])` and `F([0, t₁])` cross along the diagonal `c = x + y`!
  let dB : ℝ → ℝ := fun τ => (B τ).1 + (B τ).2
  let dF : ℝ → ℝ := fun t => (F t).1 + (F t).2
  have hdB_cont : Continuous dB := hB_cont.fst.add hB_cont.snd
  have hdF_cont : Continuous dF := hF_cont.fst.add hF_cont.snd
  let a : ℝ := dF t₁
  let b : ℝ := dB τ₁
  have ha_eq : a = -1 + (F t₁).2 := by simp [a, dF, hFt₁_x]
  have hb_eq : b = (B τ₁).1 + 1 := by simp [b, dB, hBτ₁_y]
  have hBτ₁_x_ge : -1 ≤ (B τ₁).1 := by
    have := (hB_mono le_rfl hτ₁.1 hτ₁.2).1; rw [hB0] at this; exact this
  have hFt₁_y_le : (F t₁).2 ≤ 1 := by
    have := (hF_mono le_rfl ht₁.1 ht₁.2).2.1; rw [hF0] at this; exact this
  have hab_le : a ≤ b := by linarith
  -- By IVT, for every `c ∈ [a, b]`, there exist `τ(c) ∈ [0, τ₁]` with `dB(τ(c)) = c` and
  -- `t(c) ∈ [0, t₁]` with `dF(t(c)) = c`. Because `dB` is strictly increasing and `dF` is strictly
  -- decreasing, `τ(c)` and `t(c)` are continuous!
  -- Actually, even simpler: `B([0, τ₁])` and `F([0, t₁])` are compact, or we can define `τ(c)` via
  -- `sInf` and prove continuity from strict monotonicity!
  let τ_of : ℝ → ℝ := fun c => sInf {τ ∈ Set.Icc (0 : ℝ) τ₁ | c ≤ dB τ}
  let t_of : ℝ → ℝ := fun c => sInf {t ∈ Set.Icc (0 : ℝ) t₁ | dF t ≤ c}
  have hdB0 : dB 0 = -1 := by simp [dB, hB0]
  have hdF0 : dF 0 = 1 := by simp [dF, hF0]
  have hτ_mem_and_eq : ∀ c ∈ Set.Icc a b, τ_of c ∈ Set.Icc (0 : ℝ) τ₁ ∧ dB (τ_of c) = c := by
    intro c hc
    have hca : -1 ≤ c := by linarith [hc.1]
    have hcb : c ≤ dB τ₁ := hc.2
    obtain ⟨τc, hτc, hτc_eq⟩ := intermediate_value_Icc hτ₁.1 hdB_cont.continuousOn
      ⟨by rw [hdB0]; exact hca, hcb⟩
    have hsub : ∀ τ ∈ Set.Icc (0 : ℝ) τ₁, c ≤ dB τ ↔ τc ≤ τ := fun τ hτ => by
      constructor
      · intro hcτ
        by_contra hlt; push Not at hlt
        have := (hB_mono hτ.1 hlt.le (le_trans hτc.2 hτ₁.2)).2.2 hlt
        dsimp only [dB] at hτc_eq
        linarith
      · intro hle
        by_cases heq : τc = τ
        · rw [← heq, hτc_eq]
        · have := (hB_mono hτc.1 hle (le_trans hτ.2 hτ₁.2)).2.2 (lt_of_le_of_ne hle heq)
          dsimp only [dB] at hτc_eq
          linarith
    have hset : {τ ∈ Set.Icc (0 : ℝ) τ₁ | c ≤ dB τ} = Set.Icc τc τ₁ := by
      ext τ; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h0, h1⟩, hcτ⟩
        exact ⟨(hsub τ ⟨h0, h1⟩).mp hcτ, h1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨le_trans hτc.1 h0, h1⟩, (hsub τ ⟨le_trans hτc.1 h0, h1⟩).mpr h0⟩
    have hτ_eq : τ_of c = τc := by
      dsimp only [τ_of]; rw [hset, csInf_Icc hτc.2]
    rw [hτ_eq]
    exact ⟨hτc, hτc_eq⟩
  have ht_mem_and_eq : ∀ c ∈ Set.Icc a b, t_of c ∈ Set.Icc (0 : ℝ) t₁ ∧ dF (t_of c) = c := by
    intro c hc
    have hca : dF t₁ ≤ c := hc.1
    have hcb : c ≤ 1 := by linarith [hc.2]
    obtain ⟨tc, htc, htc_eq⟩ := intermediate_value_Icc' ht₁.1 hdF_cont.continuousOn
      ⟨hca, by rw [hdF0]; exact hcb⟩
    have hsub : ∀ t ∈ Set.Icc (0 : ℝ) t₁, dF t ≤ c ↔ tc ≤ t := fun t ht => by
      constructor
      · intro htc_le
        by_contra hlt; push Not at hlt
        have := (hF_mono ht.1 hlt.le (le_trans htc.2 ht₁.2)).2.2 hlt
        dsimp only [dF] at htc_eq
        linarith
      · intro hle
        by_cases heq : tc = t
        · rw [← heq, htc_eq]
        · have := (hF_mono htc.1 hle (le_trans ht.2 ht₁.2)).2.2 (lt_of_le_of_ne hle heq)
          dsimp only [dF] at htc_eq
          linarith
    have hset : {t ∈ Set.Icc (0 : ℝ) t₁ | dF t ≤ c} = Set.Icc tc t₁ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h0, h1⟩, htc_le⟩
        exact ⟨(hsub t ⟨h0, h1⟩).mp htc_le, h1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨le_trans htc.1 h0, h1⟩, (hsub t ⟨le_trans htc.1 h0, h1⟩).mpr h0⟩
    have ht_eq : t_of c = tc := by
      dsimp only [t_of]; rw [hset, csInf_Icc htc.2]
    rw [ht_eq]
    exact ⟨htc, htc_eq⟩
  -- Continuity of `τ_of` and `t_of` on `Set.Icc a b` (monotone bijection onto a compact interval).
  have hτ_cont : ContinuousOn τ_of (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro c hc ε hε
    obtain ⟨hτc_mem, hτc_eq⟩ := hτ_mem_and_eq c hc
    let η : ℝ := ε / 2
    have hη : 0 < η := by positivity
    let τ_lo : ℝ := max 0 (τ_of c - η)
    let τ_hi : ℝ := min τ₁ (τ_of c + η)
    let δ₁ : ℝ := if τ_of c = 0 then 1 else c - dB τ_lo
    let δ₂ : ℝ := if τ_of c = τ₁ then 1 else dB τ_hi - c
    have hδ₁ : 0 < δ₁ := by
      dsimp only [δ₁]
      split_ifs with h0
      · exact zero_lt_one
      · have hlt : τ_lo < τ_of c := max_lt (lt_of_le_of_ne hτc_mem.1 (Ne.symm h0)) (by linarith)
        have hd : dB τ_lo < dB (τ_of c) :=
          (hB_mono (le_max_left _ _) hlt.le (le_trans hτc_mem.2 hτ₁.2)).2.2 hlt
        linarith [hτc_eq]
    have hδ₂ : 0 < δ₂ := by
      dsimp only [δ₂]
      split_ifs with h1
      · exact zero_lt_one
      · have hlt : τ_of c < τ_hi := lt_min (lt_of_le_of_ne hτc_mem.2 h1) (by linarith)
        have hd : dB (τ_of c) < dB τ_hi :=
          (hB_mono hτc_mem.1 hlt.le (le_trans (min_le_left _ _) hτ₁.2)).2.2 hlt
        linarith [hτc_eq]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c' hc' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    obtain ⟨hτc'_mem, hτc'_eq⟩ := hτ_mem_and_eq c' hc'
    have hlt_lo : τ_of c - ε < τ_of c' := by
      by_cases h0 : τ_of c = 0
      · linarith [hτc'_mem.1]
      · have hδ1_eq : δ₁ = c - dB τ_lo := ite_eq_right_iff.mpr fun h => absurd h h0
        have hc'gt : dB τ_lo < dB (τ_of c') := by
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1
          linarith [hδ1_eq, hτc'_eq]
        have hlt : τ_lo < τ_of c' := by
          by_contra hle; push Not at hle
          have hτlo_le : τ_lo ≤ L := le_trans (max_le hτ₁.1 (by linarith [hτc_mem.2])) hτ₁.2
          have := (hB_mono hτc'_mem.1 hle hτlo_le).2.2
          by_cases heq : τ_of c' = τ_lo
          · rw [heq] at hc'gt; exact lt_irrefl _ hc'gt
          · exact absurd (this (lt_of_le_of_ne hle heq)) (not_lt.mpr hc'gt.le)
        have hτlo_ge : τ_of c - η ≤ τ_lo := le_max_right _ _
        dsimp only [η] at *
        linarith
    have hlt_hi : τ_of c' < τ_of c + ε := by
      by_cases h1 : τ_of c = τ₁
      · linarith [hτc'_mem.2]
      · have hδ2_eq : δ₂ = dB τ_hi - c := ite_eq_right_iff.mpr fun h => absurd h h1
        have hc'lt : dB (τ_of c') < dB τ_hi := by
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2
          linarith [hδ2_eq, hτc'_eq]
        have hlt : τ_of c' < τ_hi := by
          by_contra hle; push Not at hle
          have hτhi_ge0 : 0 ≤ τ_hi := le_min hτ₁.1 (by linarith [hτc_mem.1])
          have := (hB_mono hτhi_ge0 hle (le_trans hτc'_mem.2 hτ₁.2)).2.2
          by_cases heq : τ_hi = τ_of c'
          · rw [heq] at hc'lt; exact lt_irrefl _ hc'lt
          · exact absurd (this (lt_of_le_of_ne hle heq)) (not_lt.mpr hc'lt.le)
        have hτhi_le : τ_hi ≤ τ_of c + η := min_le_right _ _
        dsimp only [η] at *
        linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have ht_cont : ContinuousOn t_of (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro c hc ε hε
    obtain ⟨htc_mem, htc_eq⟩ := ht_mem_and_eq c hc
    let η : ℝ := ε / 2
    have hη : 0 < η := by positivity
    let t_lo : ℝ := max 0 (t_of c - η)
    let t_hi : ℝ := min t₁ (t_of c + η)
    let δ₁ : ℝ := if t_of c = 0 then 1 else dF t_lo - c
    let δ₂ : ℝ := if t_of c = t₁ then 1 else c - dF t_hi
    have hδ₁ : 0 < δ₁ := by
      dsimp only [δ₁]
      split_ifs with h0
      · exact zero_lt_one
      · have hlt : t_lo < t_of c := max_lt (lt_of_le_of_ne htc_mem.1 (Ne.symm h0)) (by linarith)
        have hd : dF (t_of c) < dF t_lo :=
          (hF_mono (le_max_left _ _) hlt.le (le_trans htc_mem.2 ht₁.2)).2.2 hlt
        linarith [htc_eq]
    have hδ₂ : 0 < δ₂ := by
      dsimp only [δ₂]
      split_ifs with h1
      · exact zero_lt_one
      · have hlt : t_of c < t_hi := lt_min (lt_of_le_of_ne htc_mem.2 h1) (by linarith)
        have hd : dF t_hi < dF (t_of c) :=
          (hF_mono htc_mem.1 hlt.le (le_trans (min_le_left _ _) ht₁.2)).2.2 hlt
        linarith [htc_eq]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c' hc' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    obtain ⟨htc'_mem, htc'_eq⟩ := ht_mem_and_eq c' hc'
    have hlt_lo : t_of c - ε < t_of c' := by
      by_cases h0 : t_of c = 0
      · linarith [htc'_mem.1]
      · have hδ1_eq : δ₁ = dF t_lo - c := ite_eq_right_iff.mpr fun h => absurd h h0
        have hc'lt : dF (t_of c') < dF t_lo := by
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).2
          linarith [hδ1_eq, htc'_eq]
        have hlt : t_lo < t_of c' := by
          by_contra hle; push Not at hle
          have htlo_le : t_lo ≤ R := le_trans (max_le ht₁.1 (by linarith [htc_mem.2])) ht₁.2
          have := (hF_mono htc'_mem.1 hle htlo_le).2.2
          by_cases heq : t_of c' = t_lo
          · rw [heq] at hc'lt; exact lt_irrefl _ hc'lt
          · exact absurd (this (lt_of_le_of_ne hle heq)) (not_lt.mpr hc'lt.le)
        have htlo_ge : t_of c - η ≤ t_lo := le_max_right _ _
        dsimp only [η] at *
        linarith
    have hlt_hi : t_of c' < t_of c + ε := by
      by_cases h1 : t_of c = t₁
      · linarith [htc'_mem.2]
      · have hδ2_eq : δ₂ = c - dF t_hi := ite_eq_right_iff.mpr fun h => absurd h h1
        have hc'gt : dF t_hi < dF (t_of c') := by
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).1
          linarith [hδ2_eq, htc'_eq]
        have hlt : t_of c' < t_hi := by
          by_contra hle; push Not at hle
          have hthi_ge0 : 0 ≤ t_hi := le_min ht₁.1 (by linarith [htc_mem.1])
          have := (hF_mono hthi_ge0 hle (le_trans htc'_mem.2 ht₁.2)).2.2
          by_cases heq : t_hi = t_of c'
          · rw [heq] at hc'gt; exact lt_irrefl _ hc'gt
          · exact absurd (this (lt_of_le_of_ne hle heq)) (not_lt.mpr hc'gt.le)
        have hthi_le : t_hi ≤ t_of c + η := min_le_right _ _
        dsimp only [η] at *
        linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- Apply 1D IVT to `g c = (B (τ_of c)).1 - (F (t_of c)).1` on `[a, b]`.
  let g : ℝ → ℝ := fun c => (B (τ_of c)).1 - (F (t_of c)).1
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (hB_cont.fst.comp_continuousOn hτ_cont).sub (hF_cont.fst.comp_continuousOn ht_cont)
  have hga : 0 ≤ g a := by
    obtain ⟨hτa_mem, _⟩ := hτ_mem_and_eq a ⟨le_rfl, hab_le⟩
    obtain ⟨hta_mem, hta_eq⟩ := ht_mem_and_eq a ⟨le_rfl, hab_le⟩
    have hta_eq_t1 : t_of a = t₁ := by
      by_contra hne
      have hlt : t_of a < t₁ := lt_of_le_of_ne hta_mem.2 hne
      have := (hF_mono hta_mem.1 hlt.le ht₁.2).2.2 hlt
      dsimp only [dF, a] at hta_eq this; linarith
    have hB_ge : -1 ≤ (B (τ_of a)).1 := by
      have := (hB_mono le_rfl hτa_mem.1 (le_trans hτa_mem.2 hτ₁.2)).1
      rw [hB0] at this; exact this
    dsimp only [g]; rw [hta_eq_t1, hFt₁_x]; linarith
  have hgb : g b ≤ 0 := by
    obtain ⟨hτb_mem, hτb_eq⟩ := hτ_mem_and_eq b ⟨hab_le, le_rfl⟩
    obtain ⟨htb_mem, htb_eq⟩ := ht_mem_and_eq b ⟨hab_le, le_rfl⟩
    have hτb_eq_τ1 : τ_of b = τ₁ := by
      by_contra hne
      have hlt : τ_of b < τ₁ := lt_of_le_of_ne hτb_mem.2 hne
      have := (hB_mono hτb_mem.1 hlt.le hτ₁.2).2.2 hlt
      dsimp only [dB, b] at hτb_eq this; linarith
    have hF_le : (F (t_of b)).2 ≤ 1 := by
      have := (hF_mono le_rfl htb_mem.1 (le_trans htb_mem.2 ht₁.2)).2.1
      rw [hF0] at this; exact this
    dsimp only [g]; rw [hτb_eq_τ1]
    have hBx : (B τ₁).1 = b - 1 := by linarith [hb_eq]
    have hFx : (F (t_of b)).1 = b - (F (t_of b)).2 := by
      dsimp only [dF] at htb_eq; linarith
    rw [hBx, hFx]; linarith
  obtain ⟨cstar, hcstar, hgcstar⟩ := intermediate_value_Icc' hab_le hg_cont ⟨hgb, hga⟩
  obtain ⟨hτs_mem, hτs_eq⟩ := hτ_mem_and_eq cstar hcstar
  obtain ⟨hts_mem, hts_eq⟩ := ht_mem_and_eq cstar hcstar
  have hBx_eq : (B (τ_of cstar)).1 = (F (t_of cstar)).1 := sub_eq_zero.mp hgcstar
  have hBy_eq : (B (τ_of cstar)).2 = (F (t_of cstar)).2 := by
    dsimp only [dB, dF] at hτs_eq hts_eq; linarith
  have hBF_eq : B (τ_of cstar) = F (t_of cstar) := Prod.ext hBx_eq hBy_eq
  have hwalk_eq : s.walk π ((m : ℝ) - τ_of cstar) = s.walk π ((m : ℝ) + 2 + t_of cstar) := by
    have h := hΦ_inj _ _ hBF_eq
    exact sub_left_inj.mp h
  have ht1 : (m : ℝ) - τ_of cstar ∈ Set.Ico (0 : ℝ) n := by
    have : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmL
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : m < n)
    exact ⟨by linarith [hτs_mem.2, hτ₁.2], by linarith [hτs_mem.1]⟩
  by_cases htop : (m : ℝ) + 2 + t_of cstar = (n : ℝ)
  · have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) n := ⟨le_rfl, by exact_mod_cast hn0⟩
    have hwalk0 : s.walk π ((m : ℝ) - τ_of cstar) = s.walk π 0 := by
      rw [hwalk_eq, htop, s.walk_n, s.walk_zero]
    have := hinj ht1 h0_mem hwalk0
    have hτ_le_L : τ_of cstar ≤ L := le_trans hτs_mem.2 hτ₁.2
    have hL_le_m : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmL
    have hm_eq_L : (m : ℝ) = (L : ℝ) := by linarith
    have hτ_eq_L : τ_of cstar = (L : ℝ) := by linarith
    -- If `m = L` and `τ_of cstar = L`, then `t_of cstar = R` and `m + 2 + R = n`.
    -- If `m = L` and `m + 2 + R = n`, then `B L = F R = (-1, 1)`, so `W_L = -v` is captured.
    have hB_end_eq : (B L).1 = -1 ∧ (B L).2 = 1 := by
      have hτ₁_eq_L : τ₁ = L := le_antisymm hτ₁.2 (hτ_eq_L ▸ hτs_mem.2)
      have hts_eq_t1 : t_of cstar = t₁ := by
        have h1 : (m : ℝ) + 2 + (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmR
        linarith [hts_mem.2, ht₁.2]
      have h1 : B L = F t₁ := by rw [← hτ_eq_L, hBF_eq, hts_eq_t1]
      exact ⟨by rw [h1, hFt₁_x], by rw [← hτ₁_eq_L, hBτ₁_y]⟩
    exfalso; rcases hBL_out with h | h <;> linarith [hB_end_eq.1, hB_end_eq.2]
  · have ht2 : (m : ℝ) + 2 + t_of cstar ∈ Set.Ico (0 : ℝ) n := by
      have hmn : (m : ℝ) + 2 + (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmR
      have ht_le_R : t_of cstar ≤ R := le_trans hts_mem.2 ht₁.2
      exact ⟨by linarith [hts_mem.1], lt_of_le_of_ne (by linarith) htop⟩
    have := hinj ht1 ht2 hwalk_eq
    linarith [hτs_mem.1, hts_mem.1]

end Rwd
