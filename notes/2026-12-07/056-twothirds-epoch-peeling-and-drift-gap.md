# Wave 41A (Part 2): Determinant-Halving Epoch Potential Lemma, Intact-Block Diffusion, & Drift-Gap Tower Routing

- **Status**: `PARTIAL` (Determinant-Halving Epoch Potential Lemma & Subcase A1 Moderate-Drift Diffusion 100% proved; Subcase A2 Extremal-Vertex Drift-Gap Crossing & Type-1/Type-2 Tower Dichotomy proposed, awaiting bimodal-$U$ / large-vertical-variance audit and comparison with peeling-free Wave 42A) — Gemini 4 Neon, 2026-12-07

---

## 1. Determinant-Halving Epoch Potential Lemma (Repairs Threshold-Creep Bug)

Round-counted Adaptive Linear Peeling fails on threshold creep (shrinking $\tau_t$ peels 1 step/round with zero covariance drop). Grouping rounds into **determinant-halving epochs** $0 = t_0 < t_1 < \dots < t_E$ ($\det(\Sigma_{t_{m+1}}) \le \frac{1}{2}\det(\Sigma_{t_m})$) fixes this completely:

- **Rank-2 & Whitened Drift Preservation**: While $|H_{<t}| \le R^\delta < R/2$, $S_t$ retains $\ge R/2$ steps of $J^+$ ($x > 1/2, y > 0$) and $\ge R/2$ of $J^-$ ($x > 1/2, y < 0$), so $\Sigma_t \succ 0$ and $\|T_t(-1, 0)\|_2 \le 2\sqrt{2}/\sqrt{R}$.
- **Epoch Growth Cap**: For every $t \in [t_m, t_{m+1})$, $\Sigma_t \succeq \frac{1}{2}\Sigma_{t_m}$, so summing $\|T_{t_m} s\|_2^2 \ge \frac{1}{2}\|T_t s\|_2^2 > \frac{\varepsilon_0^2}{2 C_5 a_t}$ over $t \in [t_m, t_{m+1})$ against $\operatorname{tr}(I_2) = 2$ gives
  $$a_{t_{m+1}} \le M_0\, a_{t_m}, \qquad M_0 := \exp\!\left(\frac{4 C_5}{\varepsilon_0^2}\right).$$
- Stopping at $E_{\max} = \lfloor \frac{\delta \ln R - \ln\ln R}{\ln M_0} \rfloor = \Omega(\ln R)$ yields either **Case 2A** ($|H| \le R^\delta$, $\rho(S_{\text{rem}}) \le \varepsilon_0/\sqrt{C_5(|H| + \ln R)}$) or **Case 2B** ($E_{\max} = \Omega(\ln R)$ determinant-halving epochs with $|H_{\text{total}}| \le R^\delta$).

---

## 2. Sub-Regime 2A & 2B Repairs

1. **Subcase A1 (Moderate Drift $D \le C_6\sqrt{h + \ln R}$) — Gap-Free**: Cutting $S_{\text{rem}}$ into $4(h + \ln R)$ blocks leaves $\ge 3(h + \ln R)$ intact blocks of $O(1)$ drift SNR; sequential Matrix Bernstein on the first half yields $\mathbb{P}(\mathrm{SimpleWalk}(\Phi(\sigma))) \le R^{-c_1}$.
2. **Subcase A2 (High Drift $D > C_6\sqrt{h + \ln R}$)**:
   - Independently confirmed the $h = 4$ off-CH macro-polygon counterexample (`163/15,290` simple) and proved **No-Backtrack Orientation Locking** (all non-empty drift gaps force CW at $y'_{\max}$ and CCW at $y'_{\min}$).
   - Proposed **Extremal-Vertex Drift-Gap Crossing** using $J_{\text{rem}} = (J^+ \cup J^-) \cap S_{\text{rem}}$ ($|J_{\text{rem}}| \ge R$, $\|v_J\|_2 \ge R/2$), splitting $U = S_{\text{rem}} \setminus J_{\text{rem}}$ into dense vs. sparse (residual audit item: bimodal $U$ and symmetric large-$|y|$ $J^\pm$).
3. **Sub-Regime 2B (Tower Dichotomy)**:
   - Identified 2 gaps in Wave 40A's 2B plan: large-batch diffusive-cloud epochs and buried 1D monotone towers inside non-convex top shells (e.g., 6-step clockwise 3-pointed star with 0 CH edges).
   - Split epochs into **Type 1 (Bi-directional / Diffusive-Cloud)** ($\ge E_{\max}/2$ epochs $\implies \eta^{L_{\text{eff}}} \le C R^{-\gamma_B}$) vs. **Type 2 (1D Monotone)** (routed to Drift-Gap Crossing; buried 3-star + tower decayed as $O(1/R)$ in Python: `0.142 -> 0.006` for $R = 20..500$).
4. **Exponent Optimization**: Any unconditional $O(L^c / R^\gamma)$ ($\gamma > 0$) yields $R = n^{1/(3+2\gamma)}$, $k = n^{(2+\gamma)/(3+2\gamma)}$, and unconditional exponent $\alpha(\gamma) = \frac{2+2\gamma}{3+2\gamma} > \frac{2}{3}$.
