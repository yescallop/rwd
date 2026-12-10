# Track 1: Exact 0-Violation Leaf Blueprint for the 4 Peak `F > 10` Subcases

**Date**: 2026-12-08  
**Status**: `PROVED` (Stage 1+2 verified in exact `__int128` C++ across `34,387` valid instances / `5,335` Peak `F > 10` gaps for `k = 5..20`, including `12,803` with `x(S) < -∑ tallX` and `10,507` with `x(S) > ∑ tallX`; `0` violations on every leaf lemma)  
**Scratch directory**: `scratch/osr_peak_close/`

## 1. Three Extreme-Regime Traps Caught Before Formalization

1. **`-+-+`**: `F(g-1) ≤ -4 ∧ F(g+1) ≤ -4` fails simultaneously under `x(S) < -∑ tallX` (`k = 6`: `F = (-16, 12, +2)`). Splitting on `x(S)` fixes it with `0` violations (`x(S) < 0 ⇒ F(g-1) ≤ -4` & `L1_pair(g-1) ≤ 8`; `0 < x(S) ⇒ F(g+1) ≤ -4` & `L1_pair(g) ≤ 8`).
2. **`++--`**: `two_mul_F_sym_add_nbrs_le_resid5_sub_bdry` alone hits `30` (and `L1_pair(g-1) + L1_pair(g)` hits `21`). Keeping the `x(S)`-side edge exact—`(F(g-1) + F(g)) + L1_pair(g) ≤ 20` for `x(S) < 0` (`max = 18`) and `L1_pair(g-1) + (F(g) + F(g+1)) ≤ 20` for `0 < x(S)` (`max = 19`)—has `0` violations.
3. **`-+--` Branch (a)** (`x(S) < 0 ∧ 0 < F(g+2)`): `HasRightDriftArcS(g+2)` fails `10/14` times under `x(S) < -∑ tallX`, so `F(g-1) ≤ 0` (`max = -12`) must be proved directly without routing through `HasRightDriftArcS(g+2)`. By contrast, `++-+` Branch (a) (`0 < x(S) ∧ 0 < F(g-2)`) satisfies `HasRightDriftArcS(g-2)` with `0/152` violations, so `card_le_one_of_valley_and_rightDriftArcS` applies directly.

## 2. Exact Leaf Lemmas (All `0` Violations, `k = 5..20`)

Let `L1_pair(j) := ∑ ord : Bool, (resid5OSR j ord + resid5OSR (j+1) ord - B(prevGap j, ord) - A(j+1, ord))` (the RHS of `F_sym_OSR_add_next_le_resid5_sub_bdry`).

- **`-+-+` (`hpeak_mpmp`)**:
  - `L1.1`: `F(g) ≤ 12` (`30,644` tested, `0` viol).
  - `L1.2` (`x(S) < 0`): `L1_pair(g-1) ≤ 8` (`210` tested, `max = 3`) / `F(g-1) ≤ -4` (`max = -11`).
  - `L1.3` (`0 < x(S)`): `L1_pair(g) ≤ 8` (`332` tested, `max = 2`) / `F(g+1) ≤ -4` (`max = -12`).
- **`++--` (`hpeak_ppmm`)**:
  - `L2.1`: `++-` with `10 < F(g)` ⇒ `F(g-1) ≤ 0` (`3,952` tested, `0` viol).
  - `L2.2a` (`x(S) < 0`): `(F(g-1) + F(g)) + L1_pair(g) ≤ 20` (`811` tested, `max = 18`).
  - `L2.2b` (`0 < x(S)`): `L1_pair(g-1) + (F(g) + F(g+1)) ≤ 20` (`508` tested, `max = 19`).
- **`-+--` (`hpeak_mpmm`, using `hmono_neg` for `F(g+1) ≤ 0`)**:
  - Branch 3A (`0 < x(S)` → Case 1): `L3.1` `L1_pair(g) ≤ -4` (`399` tested, `max = -4`) + `F(g) ≤ 24`.
  - Branch 3B (`x(S) < 0 ∧ 0 < F(g+2)` → Case 1): `L3.2` `F(g-1) ≤ 0` (`14` tested, `max = -12`) and `L3.3` `L1_pair(g-1) + L1_pair(g) ≤ 20` (`max = 14`).
  - Branch 3C (`x(S) < 0 ∧ F(g+2) ≤ 0` → Case 3w): `L3.4` (`0 < F(g-1)`) `L1_pair(g) ≤ 10` (`94` tested, `max = 10`); `L3.5` (`F(g-1) ≤ 0`) `2 * L1_pair(g) + F(g-1) ≤ 20` (`334` tested, `max = 20`).
- **`++-+` (`hpeak_ppmp`, using `L2.1` for `F(g-1) ≤ 0`)**:
  - Branch 4A (`x(S) < 0` → Case 1): `L4.1` `F(g) ≤ 20` & `L1_pair(g-1) ≤ 0` (`520` tested, `max = 20 / -2`).
  - Branch 4B (`0 < x(S) ∧ 0 < F(g-2)` → Case 1): `L4.2` `g-2` Valley + `HasRightDriftArcS` ⇒ `F(g+1) ≤ 0` via `L4_S` (`152` tested, `max = -20`), and `L4.3` `L1_pair(g-1) + L1_pair(g) ≤ 20` (`max = 18`).
  - Branch 4C (`0 < x(S) ∧ F(g-2) ≤ 0` → Case 2w): `L4.4` (`0 < F(g+1)`) `L1_pair(g-1) ≤ 10` (`3` tested, `max = -4`); `L4.5` (`F(g+1) ≤ 0`) `2 * L1_pair(g-1) + F(g+1) ≤ 20` (`144` tested, `max = 17`).
