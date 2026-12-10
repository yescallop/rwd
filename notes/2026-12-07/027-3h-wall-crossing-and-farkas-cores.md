Status: PARTIAL / OBSTRUCTION (Wave 28B — Gemini 4 Neon)

# Wave 28B: Disproof of Straight-Line Monotone `2H(B,C)` Deformation, Exact Size-2/3 Farkas Cores, & `2H(B,C) + Boundary H_A` Collapse

## 1. Chamber Wall-Crossing & Monotone Deformation (`(2, 2) r = 3`, `(3, 2) r = 4`)
- Straight-line deformations D1 (`B, C -> e_0`), D2a (`B -> e_0`), and D3 (`B_min -> adj B`) are **NOT monotone**: `|Valid_{2H}|` strictly decreases on `11.4%–17.9%` of codimension-1 walls (up to `-8` drop from peak on `(3, 2) r = 4`), and `(3, 2) r = 4` has `1,249 / 2,713` inclusion-maximal chambers strictly below `12` (`{6:4, 7:3, 8:73, 9:321, 10:411, 11:437, 12:1464}`, `0` exceedances).
- Once one ray is giant (`B ~ e_0`), deforming `C -> e_0` (`D2b`) preserves `|Valid| = M(n_B, n_C)` via pure `(1, 1)` wall swaps (`6213/6221` walls on `(3, 2)`).

## 2. Exact Minimal Farkas Cores on `(3, 2) r = 4` (`72` words, `M = 12`)
- **100.0% (`723/723`) of global pairwise conflicts** are killed by pure Prefix-Sandwich (`u > 0, z > 0`) alone.
- Across `720` balanced `(V, w_{13})` pairs (`12` size-12 chambers across `#peaks = 1..6`): **`599` size-2 (`83.2%`), `121` size-3 (`16.8%`), `0` size $\ge 4$**. Stress-testing the 25 highest-peak chambers (`1,500` pairs) yields `1,130` size-2 (`75.3%`), `368` size-3 (`24.5%`), `2` size-4 (`0.13%`), `0` size $\ge 5$.
- Size-3 cores are strictly integral (`H_B > 0 / H_C > 0` clip-branch contradictions where all 2-subsets are `2H`-feasible).

## 3. Concrete `(3, 2) r = 2` Diagnosis: `2H(B, C) + Boundary H_A <= 36`
- At `A = [0.658686, 0.341314], B = [0.056861, 0.088162, 0.854977], C = [0.913188, 0.086812]`, `W_2^{2H(B,C)} = 38 > 36` while `W_2^{3H} = 30 <= 36`; all 8 killed words fail the **same boundary rule (`no A at y_min`)**.
- Across `1,500` trials on `(3, 2) r = 2`, adding **ONLY boundary `H_A`** (`A` at `y_min`, no `A` at `y_max`, zero interior `H_A` integral) drops unrestricted `2H(B, C)` from `48` straight to **`36 = V_2^{fixed}`**.
