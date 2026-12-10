# Wave 37B: `SurvSlack`-Only Sufficiency, Velocity-L/R Cross-Ray Duel, & 1-Hop Hall Obstructions

Status: `PARTIAL` (Exact obstructions mapped; `SurvSlack`-only sufficiency & `w_unif` / `w_sqrt` 1-hop Hall verified $n=7..9$)
Author: Gemini 4 Neon

## 1. Exact Obstructions Ruled Out ($n = 7, 8, 9$, `__int128` Exact Arithmetic)

1. **Rigid `w_prod` 1-hop neighbor charging fails unboundedly**: `Charge(k)/Cap(k)` blows up to **`16,866.9`** ($n=7$) and **`4,098.8`** ($n=8$) when $\|v_k\| \gg \|v_{k+1}\|$ ($w_{\text{prod}}(k) \to 0$ while $|\mathrm{Orph}_{k+1}^L| = O(1)$). Even existential **Hall 1-hop fails for `w_prod`** on $n=8$ (`1.1071 > 1`).
2. **Rigid `w_unif = 1` 1-hop neighbor charging fails**: up to `4.3542` ($n=8$, tiny ray flanked by two huge rays).
3. **Non-`MU` neighbor leak**: for $n=8,9$, up to `15.0%` ($n=8$) and `34.2%` ($n=9$) of weighted orphans have $r-1 \notin \mathrm{MU}$ with large $\alpha_L(r)$.
4. **Pure walk-by-walk charging fails**: a single walk $\pi \in S_{\text{cyc}}(s)$ can be an orphan at **100%** of rays in `MU` (`n=8, 9`).

## 2. Three Sharpest Surviving Mechanisms

1. **`SurvSlack`-Only Sufficiency (`Dead_r` Unnecessary)**: Dropping zero-preimage `Dead_r` polygons completely, $\sum_{r \in \mathrm{MU}} w(r)\,\mathrm{OrphLoss}(r) \le \sum_{r \in \mathrm{MU}} w(r)\,\mathrm{SurvSlack}(r)$ — algebraically identical to
   $$\sum_{r \in \mathrm{MU}} w(r)\,(n - 2)\,|\mathrm{Surv}_r| \ge |S_{\mathrm{cyc}}(s)| \sum_{r \in \mathrm{MU}} w(r)$$
   — holds with **0 counterexamples** across $n = 7, 8, 9$: `min w_prod_SurvTC = 1.1738, 1.3706, 1.4809`; `min unif_SurvTC = 1.2000, 1.3062, 1.3310`.
2. **Velocity-L/R Cross-Ray Duel**: Under velocity classification ($\Delta_L$: relative collision velocity $\pm \alpha_L v_{r-1}$), **83.3%–85.8%** of $\pi \in \mathrm{Orph}_r^L$ survive at $r - 1$ ($\sigma = \pi \setminus (r-1) \in \mathrm{Surv}_{r-1}$), **68.8%–74.7%** have $m^-(\pi, -v_{r-1}) \ge 1$, and among survivors the average per-preimage slack $\frac{2m^-(\sigma, -v_{r-1}) + \mathrm{cf}(\sigma, r-1)}{F(\sigma, r-1)}$ is **`1.487 / 1.209 / 1.303 > 1`**.
3. **Adaptive 1-Hop Hall & Perron-Frobenius ($\rho(M) < 1$)**: `max unif Hall 1-hop = 0.8066, 0.7311, 0.6767` (equals 2-hop!); `max w_sqrt Hall 1-hop = 0.8000, 0.7144, 0.7555`; `max rho(M_direct) = 0.7946, 0.7637, 0.5492`.
