# Wave 40B: Complete Disproof of Weighted Marked-Union (`MU`) Averaging (`w_int`, `w_mult_int`, `w_int_prod`) & Pivot to Direct 3-Descent Counting (`one_short_rise`)

Status: `DEAD-END` (All natural local weights on `MU` refuted by $n = 10$)
Author: Gemini 4 Neon

## 1. Exact Brute-Force `__int128` Counterexamples (`deg_hits = 0`)

1. **`CE_n10_wint_wmultint`** ($n = 10$, $|S_{\text{cyc}}| = 38{,}544$, unique tight marking `MU = {7, 8, 9}`, brute-force $9! = 362{,}880$ verified):
   `[(91883,8577), (634,93), (6910,1858), (765158,296762), (-6,5), (-494518,342799), (-139,52), (-695747,-243489), (-50635,-46608), (376460,-360049)]`
   - $r = 7$: $|S_7| = 6432$ (`FullTC = 1.3350`), $\alpha_R(7) = 7.6852$ (internal!), $w_{\text{int}}(7) = 0.3393$.
   - $r = 8$: $|S_8| = 3960$ (**`FullTC = 0.8219`**), $w_{\text{int}}(8) = 0.9247$.
   - $r = 9$: $|S_9| = 4488$ (**`FullTC = 0.9315`**), $w_{\text{int}}(9) = 0.3096$.
   - **Exact scores**: **`w_int = w_mult_int = 0.954113 < 1`**, **`w_int_prod = 0.887182 < 1`** (also `w_sqrt = 0.8358`, `w_prod = 0.8231`).
2. **`CE_n9_wintprod`** ($n = 9$, $|S_{\text{cyc}}| = 5{,}064$, `MU = {6, 7, 8}`): **`w_int_prod = 0.998075 < 1`** (`w_int = 1.037248`).
3. **Realizability & Best-Marked-Move**: Only `|MU| ∈ {3,4,5,6,9}` ($n=9$) and `{3,4,5,6}` ($n=10$) are realizable; best-marked-move $\max_{r \in MU} \mathrm{FullTC}(r)$ stays $\ge 1.176$ ($n=9$) and $\ge 1.211$ ($n=10$).

## 2. Strategic Decision (Track 1 Pivot)

Every natural local weight on `MU` (`w_unif`, `w_mult`, `w_prod`, `w_sqrt`, `w_int_prod`, `w_int`, `w_mult_int`) is now refuted by $n = 10$. We **close the weighted `MU`-averaging track** and pivot Track 1 to **direct 3-descent counting beyond `IndividualDrop`**: closing **all-$n$ arbitrary-direction `one_short_rise`** (reusing `Rwd/DepthThree/IndividualDrop*.lean`).
