# Track 1: Minimal Cross-`ord` & Cross-Gap Proof Atoms for `hMM`, `hPP_ceil`, `hPP_nbr`, `hPK`

**Date**: 2026-12-08  
**Status**: `PROVED` (Stage 1+2 verified in exact `__int128` C++ across `17,016` instances for `k = 5..20`, including `6,018` with `x(S) < -∑ tallX` and `4,817` with `x(S) > ∑ tallX`, plus 5-mode adversarial hill-climbing; `0` violations on all atoms)  
**Scratch directory**: `scratch/osr_cross_ord_mono/`

## 1. Three Tempting Sub-Routes Refuted Before Formalization

1. **`hPP_ceil` crossing branch (`sum_r5 ≤ 6`) is FALSE**: `k = 6`, `x(S) > 0`, `c0 = c1 = (4,4,4,0,3)` gives `sum_r5 = 8 > 6` (while `F_sym = 4 ≤ 10`). Replaced by single-`ord` **`F_sym_term_OSR T σ g ord ≤ 5`** (`0/65,754` viol, `max = 4`).
2. **`0 < x(S) ⇒ F(g) ≤ 0` on `++` is FALSE** (`F(g) = +4` occurs). Both `2 * F(g) + min 0 F(g-1) + min 0 F(g+1) ≤ 0` (`hPP_nbr`) and `min(F(g), ltri(g), rtri(g)) ≤ 0` (`N2`) hold with `0/32,877` violations.
3. **`hPK` left-only triple (`F(g) ≤ 0 ∨ ltri(g) ≤ 0`) is FALSE** (`k = 5`, `ltri = +10`). Replaced by symmetric **`F(g) ≤ 0 ∨ ltri(g) ≤ 0 ∨ rtri(g) ≤ 0`** (`0/20,210` viol), which feeds directly into `splitTermFsymCapOSR_nonpos_of_three_cases`.

## 2. Minimal Lean-4-Ready Proof Atoms (All `0` Violations, `k = 5..20`)

- **`hMM` (`--`, `F_sym_OSR ≤ 0`, `0/20,609` viol)**:
  - `M1`: `card ≤ 3` on all 5 near slots (`0/20,609` viol).
  - `M2`: No-crossing ⇒ `rawResid5OSR(true) + rawResid5OSR(false) ≤ 0` (`0/16,785` viol) ⇒ `F_sym_OSR ≤ 0` via `F_sym_OSR_le_resid5_of_not_crossing`.
  - `M3`: Crossing ⇒ `rawResid5OSR(true) + rawResid5OSR(false) ≤ -4` (`0/3,824` viol, `max = -5`) ⇒ `F_sym_OSR ≤ 0` via `F_sym_OSR_le_resid5_add_four`.
- **`hPP_ceil` (`++`, `F_sym_OSR ≤ 10`, `0/32,877` viol)**:
  - `P1`: Single-`ord` `card(Lg) + card(M) + card(Rb) ≤ 9` and `card(Lp) + card(Rn) ≤ 7` ⇒ `rawResid5OSR ≤ 5`, `resid5OSR ≤ 4` (`0/65,754` viol).
  - `P2`: `¬ (sA(g, ord) < 0 ∧ sB(g-1, ord) < 0)` ⇒ `sA + sB ≥ -2` (`0/65,754` viol).
  - `P3`: `3 ≤ resid5OSR(g, ord) ⇒ 0 ≤ sA(g, ord) + sB(g-1, ord)` (`0/172` viol).
  - `P4`: 3-line assembly ⇒ `F_sym_term_OSR ≤ 5` ⇒ `F_sym_OSR ≤ 10`.
- **`hPP_nbr` (`++`) & `hPK` (`Peak ∧ ¬ HasLeftDriftArcS`)**:
  - `N1`/`N2`: `2*F(g) + min 0 F(g-1) + min 0 F(g+1) ≤ 0` and `min(F(g), ltri(g), rtri(g)) ≤ 0` (`0/32,877` viol).
  - `K1` (`x(S) < 0 ∧ ¬ HasSFwd`): `F(g) ≤ 0` (`0/3,697` viol).
  - `K2` (`0 < x(S) ∧ ¬ HasSBwdPos`): `F(g) ≤ 0` (`0/1,150` viol, `max = -15`).
  - `K3` (`x(S) < 0 ∧ ¬ HasSBwdPos`): `min(F(g), ltri(g), rtri(g)) ≤ 0` (`0/11,399` viol).
  - `K4` (`0 < x(S) ∧ ¬ HasSFwd`): `min(F(g), rtri(g)) ≤ 0` (`0/8,348` viol).
