# Wave 48A: Falsification of Sharp Ewens(2) Extremality (`N >= 6`), Online Martingale Failure, & `U_cw(P)` Scaling

- **Status**: `REFUTED` (sharp Ewens(2) extremality `E[2^{-|CH|}] <= 1/(4(N-1))` for all `N >= 6`, online decreasing-norm supermartingale, and monotone wall-crossing deformation); `SURVIVED` (`P(|CH| = 3) <= 2/((N-1)(N-2))` across `N = 5..9` and `E[2^{-U_cw(P)}] ~ C m^{-0.43..0.50}` across both Regular `2m`-gon and Exact Lacunary) — Gemini 4 Neon, 2026-12-07

---

## 1. Exact `__int128` Counterexamples to $\mathbb{E}[2^{-|\mathrm{CH}|}] \le \frac{1}{4(N-1)}$ ($N = 6, 7, 8, 9$)

All witnesses passed strict $3^N$ general-position checks and brute-force $(N-1)!$ exact `__int128` enumeration:
- **$N = 5$**: Exact equality $\mathbb{E}[2^{-|\mathrm{CH}|}] = \frac{11}{192} + \frac{1}{32} P(|\mathrm{CH}| = 3) \le 1/16$ (since $\mathbb{E}[|\mathrm{CH}|] = 2 H_{N-1}$ is invariant).
- **$N = 6$ (2-digit witness, exact `193/3840` vs `1/20`, excess `+1/3840`, ratio `1.00521`)**:
  `S' = [(25, 63), (-5, -15), (89, 26), (-52, -87), (-20, -19), (-37, 32)]`
  Histogram `3:12, 4:46, 5:44, 6:18` vs Exact Lacunary `12, 44, 48, 16`: mean-preserving spread $(+2, -4, +2)$ increases $\mathrm{Var}(|\mathrm{CH}|)$ by `+1/30` and lifts $\mathbb{E}[2^{-|\mathrm{CH}|}]$ by convexity of $2^{-h}$.
- **$N = 7$**: `967/23040` vs `1/24` (excess `+7/23040`, ratio `1.00729`); 3-digit witness `161/3840`.
- **$N = 8$**: `181/5040` vs `1/28` (excess `+1/5040`, ratio `1.00556`).
- **$N = 9$**: `161353/5160960` vs `1/32` (excess `+73/5160960`, ratio `1.00045`).
- **$P(|\mathrm{CH}| = 3) \le \frac{2}{(N-1)(N-2)}$**: **0 violations** across all adversarial SA runs at $N = 5, 6, 7, 8, 9$.

---

## 2. Online Decreasing-Norm Martingale & Wall-Crossing Refutation

- On the $N = 6$ 2-digit counterexample at $k = 5 \to 6$, inserting the smallest step `(-5, -15)` into `perm = (0, 2, 1, 3, 4)` (`|CH_5| = 5`) gives `|CH_6| = [6, 4, 5, 4, 5]` (swallowing an old hull vertex in 2/5 gaps), yielding conditional ratio **`1.3000 > 1`** (and Regular Hexagon hits `1.125` at $4 \to 5$ and `1.200` at $5 \to 6$).
- Linear wall-crossing deformation $S'(t) = (1-t) S'_0 + t S'_{\text{lac}}$ is strictly non-monotone (`7` rises, `9` drops from $w_6$; `7` rises, `2` drops from Regular Hexagon).

---

## 3. Pair-Swap CCW Protrusion `U_cw(P)` Scaling

Define $U_{\mathrm{cw}}(P) := |\{j \in [m] : w_j^{\mathrm{CCW}} \notin \mathrm{CH}(V_{\mathrm{even}} \cup W_{\mathrm{cw}})\}|$ (rigorously satisfying $\mathbb{P}(\text{CH-Turns} \mid P) \le 2^{-U_{\mathrm{cw}}(P)}$):
- **Ordering flips vs $|\mathrm{CH}|$**: Exact Lacunary is **angle-dependent** and far **below** the maximum (`0.250–0.271` at $N=6$, `0.220–0.231` at $N=8$); **isotropic / equal-norm** configurations are the hardest (`Regular` `0.292–0.309`, SA max `0.3625` at $N=6$; `Regular` `0.291–0.300`, SA max `0.3121` at $N=8$).
- **Asymptotic scaling (MC up to $m = 32, N = 64$)**:
  - Exact Lacunary: $\mathbb{E}[2^{-U_{\mathrm{cw}}}] \sim C m^{-1/2}$ (Ewens(1)-like, $\mathbb{E}[U_{\mathrm{cw}}] \approx \ln m$).
  - Regular $2m$-gon: `0.300 (m=4) -> 0.233 (m=8) -> 0.174 (m=16) -> 0.128 (m=32)`, clean power law **`~ C m^{-0.43}`** (while $\mathbb{E}[2^{-U_{\mathrm{even}}}] \sim C m^{-0.68}$).
