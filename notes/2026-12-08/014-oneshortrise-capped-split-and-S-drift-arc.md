# Track 1: 3-Line Capped Split & `S`-Aware Drift-Arc Closure (`hL23` Repaired)

**Date**: 2026-12-08  
**Status**: `PROVED` (Stage 1+2 verified in exact `__int128` C++ across `87,060` evals, `k = 5..20`; `0` violations on `L1`, `L2`, `L4`, `L5`, `L6`, `HasLeftDriftArcS`, `HasRightDriftArcS`)  
**Scratch directory**: `scratch/osr_S_shifted_arc/`

## 1. Counterexample to Old 50/50 `wL2_Fsym_OSR` / `wR2_Fsym_OSR` Split

Attacking `|G^+_L|, |G^+_R| ≥ 2` under huge negative `x(S)` (equivalently `x(t₁) + x(t₂) > 0`, i.e. `x(S) + ∑ tallX < 0`) uncovered an explicit counterexample to `|G^+_R| ≤ 1` (`L4`) and `L6` under the original 50/50 split (`verify_L4_ce.py`, `test_k9_3valleys.py`, `verify_k9_axioms.py`, all verified against all 6 `NormOneShortRise` axioms in exact `Fraction` arithmetic):
- **`k = 6`**: `F = [2, 8, -14, 2, 8, -14]` gives `T_50/50 = [-10, 2, -28, -10, 2, -28]` (`G^+_R = {1, 4}`, `|G^+_R| = 2`).
- **`k = 9` (and `k = 3m`)**: `F = [2, 8, -14]^m` gives `T_50/50 = [-10, 2, -28]^m`, so `|G^+_R| = m` and `∑_{g ∈ G^+} T_50/50[g] = 2m > 40` for `m ≥ 21`, while `∑ F = -4m ≪ 20`.
- **Root cause**: `F[2] = -14` wastes `-10` on `F[3] = +2` under a 50/50 split instead of sending only `-4 = -2 * F[3]` to `g = 3` and the remaining `-24` to `F[1] = +8`.

## 2. Exact 3-Line Reversal-Symmetric Capped Split Fix

In the `fg < 0 ∧ 0 < fl ∧ 0 < fr` branch, cap each side's absorption at `-2 * fl` (resp. `-2 * fr`) when one positive neighbor is smaller than `-fg / 2` and the other is larger:
- `wL2_cap_OSR`:
  `if 2 * fl ≤ -fg ∧ -fg < 2 * fr then -2 * fl else if 2 * fr ≤ -fg ∧ -fg < 2 * fl then 2 * fg + 2 * fr else fg`
- `wR2_cap_OSR`:
  `if 2 * fr ≤ -fg ∧ -fg < 2 * fl then -2 * fr else if 2 * fl ≤ -fg ∧ -fg < 2 * fr then 2 * fg + 2 * fl else fg`

All Step-0 lemmas (`≤ 0`, `wL2_cap + wR2_cap = 2 * fg` on `fg < 0`, `reflectX` invariance, and `revResOrderOSR` symmetry `wL2_cap ↔ wR2_cap`) hold verbatim by 1-line `split_ifs <;> omega` / `simp`. On `F = [2, 8, -14]^m`, `wL2_cap(2) = -24, wR2_cap(2) = -4`, giving `T_cap = [0, -8, -28]^m` and `G^+_cap = ∅`.

## 3. Exact `S`-Aware Drift-Arc Predicates (`HasLeftDriftArcS` / `HasRightDriftArcS`)

When `Rb(g)/Rn(g)` witnesses only the `S`-shifted negative forward arc (`v₂ ∈ L(Rb/Rn)` or `v₃ ∈ L(Rn)`), `v₀ ∈ L(Lp/Lg)` (or `v_{-1} ∈ L(Lp)` + Peak `0 < tallX[g]`) simultaneously witnesses the `S`-shifted positive backward arc `0 < x(S) + bwd(g, t)` for `2 ≤ t ≤ k - 2`:
- `HasLeftDriftArcS T σ g := HasLeftDriftArcOSR T σ g ∨ (((∀ t ∈ [2, k-2], xS + fwd(g+1, t) < 0) ∨ (∀ t ∈ [1, k-3], xS + fwd(g+2, t) < 0)) ∧ ∀ t ∈ [2, k-2], 0 < xS + bwd(g, t))`
- `HasRightDriftArcS T σ g`: exact reversal dual under `revResOrderOSR`.

## 4. Unconditional Proof of `|S_L| ≤ 1` and `|S_R| ≤ 1`

1. If `0 ≤ xS`, any `S`-shifted negative forward arc immediately implies pure `HasLeftDriftArcOSR`, reducing to `card_le_one_of_peak_and_leftDriftArc`.
2. If `xS < 0`, for any two distinct Peaks `g₁, g₂ ∈ S`, `d := (g₂ - g₁).val ∈ [2, k - 2]` and `d' := (g₁ - g₂).val = k - d ∈ [2, k - 2]`, with `fwd(g₁ + 1, d) = bwd(g₂, d)` and `fwd(g₁ + 2, d - 1) = bwd(g₂, d - 1)`:
   - Pure vs Pure: `card_le_one_of_peak_and_leftDriftArc` on `{g₁, g₂}`.
   - Pure(`x`) vs `S`-bwd(`y`): `xS < 0` gives `bwd(y, t) > 0`, contradicting `fwd(x + 1, d) < 0` or `fwd(x + 2, d - 1) < 0` (and for `d = 2`, `fwd(x + 2, 1) = tallX[y] < 0` contradicts Peak at `y`).
   - `S`-shifted vs `S`-shifted: since `d + d' = k ≥ 5`, `max(d, d') ≥ 3`, so `xS + fwd(x + 1, d) < 0 < xS + bwd(y, d)` or `xS + fwd(x + 2, d - 1) < 0 < xS + bwd(y, d - 1)` is an immediate contradiction.
3. `card_le_one_of_valley_and_rightDriftArcS` follows in 5 lines via `revResOrderOSR`.

## 5. Exact `__int128` Verification (`stress_test_capped_k20.cpp`, `k = 5..20`, `87,060` Evals)

- Old `HasLeftDriftArcOSR` / `HasRightDriftArcOSR` violations: `586`.
- Repaired `HasLeftDriftArcS` (`vNewL`) & `HasRightDriftArcS` (`vNewR`): **`0` violations**.
- `L2` (Peak/Valley): **`0` violations**.
- `L4` (`|G^+_L| ≤ 1, |G^+_R| ≤ 1`): **`0` violations** (`maxGL = 1, maxGR = 1`).
- `L5` (`T_cap ≤ 20`): **`0` violations** (`maxT = 20`).
- `L6` (`∑ T_cap ≤ 40`): **`0` violations** (`maxSumT = 24`).
