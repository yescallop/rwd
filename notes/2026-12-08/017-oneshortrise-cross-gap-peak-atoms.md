# Track 1: Minimal Cross-Gap Proof Atoms for the 4 Peak `F > 10` Subcases (`hL1`–`hL4`)

**Date**: 2026-12-08  
**Status**: `PROVED` (Stage 1+2 verified in exact `__int128` C++ across `24,379` instances for `k = 5..20`, including `10,448` with `x(S) < -∑ tallX` and `5,806` with `x(S) > ∑ tallX`; `0` violations on all atoms)  
**Scratch directory**: `scratch/osr_cross_gap_peak/`

## 1. Two False Over-Tightenings Caught in `hL4` (1-Line Fixes)

1. **`hL4.1` (`++-+`, `x(S) < 0`, `10 < F(g)`)**: `L1PairOSR (g - 1) ≤ 0` fails at `k = 5` (`L1PairOSR (g - 1) = 2 > 0`). Replace `F(g) ≤ 20 ∧ L1PairOSR (g - 1) ≤ 0` with **`F_sym_OSR g + L1PairOSR (g - 1) ≤ 20`** (`0/458` violations, `max = 17`).
2. **`hL4.5` (`++-+`, `0 < x(S)`, `10 < F(g)`, `F(g - 2) ≤ 0`, `F(g + 1) ≤ 0`)**: `2 * L1PairOSR (g - 1) + F(g + 1) ≤ 20` fails at `k = 5` (`24 > 20`). Replace with **`2 * F(g) + 2 * F(g - 1) + F(g + 1) ≤ 20`** (keeping one edge exact; `0/151` violations, `max = 20`).

## 2. Reversal-Mirror Locality (Cuts Lean Formalization in Half)

Under `T.reflectX` + `revResOrderOSR σ` + `revGapOSR g` (`x(S) ↦ -x(S)`, `L1PairOSR g ↔ L1PairOSR (g - 1)`), the following leaves are **purely local** (hold without `0 < ∑ tallX`), so each right-side branch is a 1-line mirror of its left-side twin:
- `hL1.1` (`-+-+ ⇒ F(g) ≤ 12`), `hL1.2 ↔ hL1.3`, `hL2_1`, `hL2_2a ↔ hL2_2b`, `hL3.4/3.5 ↔ hL4.4/4.5`, and `hL4.1 ↔ hL3.1` (`F(g) + L1PairOSR g ≤ 20` on `-+-- ∧ 0 < x(S)`).
- Only `hL3.2` (`-+--`, `x(S) < 0`, `0 < F(g+2)`) and `hL4.2` (`++-+`, `0 < x(S)`, `0 < F(g-2)`) genuinely require `0 < ∑ tallX`.

## 3. Minimal Proof Atoms (All `0` Violations, `k = 5..20`)

- **`hL1` (`-+-+`, purely local `x(S) < 0`, mirror for `0 < x(S)`)**:
  - `A1.1`: `card(Lg) ≤ 2` (`0/21,792` viol; 5-line `near_local_step_same_side_bwd_OSR` kills `v_{-1} ∈ L(Lg)` via `tallX(g-1) < 0`).
  - `A1.2–A1.3`: `card(Lg) + card(M) ≤ 5` ⇒ `raw5(g, ord) ≤ 6` (`0/34,666` viol).
  - `A1.4–A1.6`: Case split on `B(g-1, 0), B(g-1, 1)`: unless both `< 0`, `F(g) ≤ 10`; when both `< 0`, `r5(g, 0) + r5(g, 1) - A(g, 0) - A(g, 1) ≤ 8` (`0/716` viol) ⇒ **`F(g) ≤ 12`** (`hL1.1`).
  - `A1.7`: `10 < F(g)` forces `sa(g-1, 0) ∧ sa(g-1, 1)` ⇒ `B(g-2, q) ≥ 0` and `r5(g-1, q) ≤ 0` (`0/2,884` viol) ⇒ **`L1PairOSR(g-1) ≤ 8`** (`hL1.2`, mirror `hL1.3`).
- **`hL2_1` (`++-`, purely local contrapositive)**:
  - `A2.1–A2.2`: `0 < F(g-1)` forces `card(g, ord, sPos) ≤ 2` for ALL 5 near slots (`0/170` viol) ⇒ `raw5(g, ord) ≤ 0` ⇒ `F(g) ≤ 4 ≤ 10`.
- **`hL2_2` (`++--`, per-`ord` + mirror)**:
  - `A2.4`: `x(S) < 0 ⇒ ft(g-1, ord) + ft(g, ord) + l1n(ord) ≤ 10` (`0/2,240` viol), mirror `A2.5` (`0/1,358` viol).
- **`hL3` (`-+--`) & `hL4` (`++-+`)**:
  - `S0`: Peak `+-`, `10 < F(g) ⇒ HasLeftDriftArcS g` (`0/3,526` viol).
  - `hL3.2`: `tallX(g+3) > 0` (`hmono_neg`), `¬ HasRightDriftArcS(g-1)` (`A3.3`, `0/122` viol) ⇒ `F(g-1) ≤ 0` (`A3.4`, `0/122` viol).
  - `hL4.2`: `+++-` `0 < x(S)` `HasLeftDriftArcS g ⇒ F(g-2) ≤ 0` (`A4.3`, `0/1,631` viol) ⇒ `g-2` Valley with `HasRightDriftArcS` (`A4.4`, `0/58` viol) ⇒ `¬ HasRightDriftArcS(g+1)` (`L4_S`) ⇒ `F(g+1) ≤ 0` (`A4.5`, `0/58` viol).
  - `U1–U4`: Unified per-`ord` `r5(g) + r5(g±1)` ceilings (`≤ 8, 7, 12, 10`; `0/10,470` viol).
