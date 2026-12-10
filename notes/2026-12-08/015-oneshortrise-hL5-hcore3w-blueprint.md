# Track 1: `hL5` (`splitTermFsymCapOSR ≤ 20`) Complete Proof Blueprint (`hcore_3w`)

**Date**: 2026-12-08  
**Status**: `PROVED` (Stage 1+2 verified in exact `__int128` C++ across `40,541` instances / `7,210` gaps with `F_sym > 10` for `k = 5..20`; `0` violations)  
**Scratch directory**: `scratch/osr_hcore_L5/`

## 1. Counterexample to Strict `hcore` & 1-Line Fix (`hcore_3w`)

On a valid `k = 6` instance with `0 < ∑ tallX` and sign pattern `(g-2..g+3) = --+---`, `F_sym(g-2..g+2) = (-24, -12, 24, -10, -4)` violates all three strict cases of `hcore` (`48 - 12 - 10 = 26 > 20`, `24 - 12 = 12 > 10`, `24 - 10 = 14 > 10`), yet `splitTermFsymOSR(g) = 4 ≤ 20`.

Retaining the opposite-side `min 0` term in Cases 2 and 3 yields **`hcore_3w`** (`0` violations across `40,541` instances / `7,210` `F > 10` gaps for `k = 5..20`):
- **Case 1**: `2 * F(g) + min 0 (F(g - 1)) + min 0 (F(g + 1)) ≤ 20`
- **Case 2w**: `2 * F(g) + 2 * min 0 (F(g - 1)) + min 0 (F(g + 1)) ≤ 20 ∧ F(g - 2) ≤ 0`
- **Case 3w**: `2 * F(g) + min 0 (F(g - 1)) + 2 * min 0 (F(g + 1)) ≤ 20 ∧ F(g + 2) ≤ 0`

Crucially, `hcore_3w` implies **`splitTermFsymCapOSR T σ g ≤ 20`** directly by `split_ifs <;> omega`, because for `F(g) > 0` and `F(g ± 1) < 0`, either `wR2_cap(g-1) = -2 * F(g)` (giving `splitTermFsymCapOSR ≤ 0 ≤ 20`) or `wR2_cap(g-1) ≤ min 0 (F(g-1))` (and `= 2 * F(g-1)` when `F(g-2) ≤ 0`), and symmetrically for `wL2_cap(g+1)`.

## 2. Complete Sign-Pattern Classification (`0 < ∑ tallX`)

1. **Monotone `--`**: `F_sym_OSR T σ g ≤ 0` (`max F_sym = 0`, `0` violations).
2. **Monotone `++`**: `F_sym_OSR T σ g ≤ 8 ≤ 10` (`max F_sym = 8`, `0` violations). Every slot has `card ≤ 4` via `W₆` sign barriers, and Left/Right mutual exclusion caps `F_sym_term(g, ord) ≤ 4` per `ord`.
3. **Valley (`-+`)**: Reduces identically to Peak (`+-`) via `revResOrderOSR` (preserving `0 < ∑ tallX`, `F_sym_OSR`, `splitTermFsymCapOSR`, Case 1, and swapping Case 2w ↔ Case 3w).
4. **Peak (`+-`) — 4 Subcases on `(tallX[g-1], tallX[g+2])`**:
   - **`++--`**: `F(g-1) ≤ 0`, `F(g+1) ≤ 0`, and `L1` edge cancellation gives **Case 1** (`≤ 20`).
   - **`-+--`**: `F(g+1) ≤ 0`; if `0 < F(g+2)`, `L4` forces `F(g-1) ≤ 0` giving **Case 1** (`≤ 6`); if `F(g+2) ≤ 0`, `2(A(g)+B(g)) ≥ 0` gives **Case 3w** (`≤ 16`).
   - **`++-+`**: `F(g-1) ≤ 0`; if `0 < F(g-2)`, **Case 1** (`≤ 14`); if `F(g-2) ≤ 0`, `2(A(g-1)+B(g-1)) ≥ 0` gives **Case 2w** (`≤ 20`).
   - **`-+-+`**: `nearLeft_card_le_four_of_alt_sign_OSR` + `M` counterpart gives `F(g) ≤ 12` and `F(g±1) ≤ -4`, yielding **Case 1** (`≤ 16`).
