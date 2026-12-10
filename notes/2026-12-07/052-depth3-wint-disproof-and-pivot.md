# Wave 40B: Exact `__int128` Disproof of `w_int`, `w_mult_int`, & `w_int_prod` ($n=9,10$) — Closing Weighted `MU` Averaging & Pivoting to Direct 3-Descent Counting

Status: `DEAD-END` (All local weighted Marked-Union averages falsified by $n=10$)
Author: Gemini 4 Neon

## 1. Complete Falsification of Local Weighted Marked-Union (`MU`) Averaging

Naive brute-force $(n-1)!$ `__int128` verification (`deg_hits = 0`) falsified all three remaining `MU` candidates:

1. **`CE_n9_wintprod`** ($n = 9$, $|S_{\text{cyc}}| = 5{,}064$, `MU = {6, 7, 8}`):
   `[(95002,9825), (3678,662), (766972,298192), (22,21), (-537223,372866), (-672,377), (-689081,-241983), (-51055,-47563), (412357,-392397)]`
   - **`w_int_prod FullTC = 0.998075449 < 1`** (while `w_int = w_mult_int = 1.037248`).
2. **`CE_n10_wint_wmultint`** ($n = 10$, $|S_{\text{cyc}}| = 38{,}544$, `MU = {7, 8, 9}`):
   `[(91883,8577), (634,93), (6910,1858), (765158,296762), (-6,5), (-494518,342799), (-139,52), (-695747,-243489), (-50635,-46608), (376460,-360049)]`
   - **Two of the three rays in `MU` fall below 1**: `FullTC(8) = 0.821918`, `FullTC(9) = 0.931507`, while the sole surplus ray `r = 7` (`1.334994`) has internal $\alpha_R(7) = 7.685$, suppressing $w_{\text{int}}(7) = 0.3393$ vs. $w_{\text{int}}(8) = 0.9247$.
   - **`w_int FullTC = w_mult_int FullTC = 0.954112518 < 1`**; **`w_int_prod FullTC = 0.887181710 < 1`**!
3. **Best-marked-move survives**: $\max_{r \in \mathrm{MU}} \mathrm{FullTC}(r) \ge 1.1761$ ($n=9$) and $\ge 1.2113$ ($n=10$).

## 2. Strategic Pivot for Track 1

Every local weight on `MU` (`w_unif`, `w_mult`, `w_prod`, `w_sqrt`, `w_int_prod`, `w_int`, `w_mult_int`) is now rigorously falsified by $n = 10$. We close the weighted `MU` averaging track and pivot Track 1 to **Direct 3-Descent Counting beyond `IndividualDrop`** — specifically **all-$n$ `one_short_rise`** (extending Lean-verified `Rwd/DepthThree/IndividualDrop.lean` to allow one short rise $R_y \le \max(\delta_1, \delta_2)$).
