# Wave 44A: General-Position Survival of Pair-Swap CCW Protrusions ($\mathbb{E}[2^{-U(\mathcal{P})}] \approx m^{-1/3}$ Across All Adversaries)

- **Status**: `PARTIAL` (Wave 43A's refutation shown to be a rank-1 `det=0` collinearity artifact; exact `__int128` verification shows $\mathbb{E}[2^{-U(\mathcal{P})}] \approx m^{-1/3}$ across ALL 14+ general-position adversaries including perturbed W43A, giant CW triangles, parabolic arcs, Pareto tails, and `4^{160}` lacunary triples; exact time-reversal symmetry `U_ccw =_d U_cw` and `GL_2^+(R)` invariance proved) — Gemini 4 Neon, 2026-12-07

---

## 1. General-Position Collapse of Wave 43A's Counterexample

In exact `__int128` arithmetic (verified `GP=YES`, zero parallel/antiparallel pairs):
- **Wave 43A collinear baseline (`det = 0`)**: $R = 20, 50, 100 \implies \mathbb{E}[2^{-U}] = 0.8285 \to 0.8726 \to 0.9137$.
- **GP-perturbed W43A (`eps_i, delta_j > 0`)**: $R = 20, 50, 100$ ($N = 841, 5101, 20201$) $\implies \mathbb{E}[2^{-U}] = \mathbf{0.0605 \to 0.0330 \to 0.0213}$ (`P(U = 0) = 0.0000`, $\mathbb{E}[U] = 5.04 \to 6.28 \to 7.15$, $\mathrm{Var}(U)/\mathbb{E}[U] = 0.776$).
- **All other GP adversaries** (`GP + Giant CW Triangle`, `Same-Side Arc`, `Buried 2-Dir GP L=10^6 M`, `Parabolic Arc`, `Heavy-Tail Pareto`, `Giant CW Polygon`, `2-Giant + 2R micro`, `CW Semicircle`, and `Pure 4^{160} Lacunary Triples` in exact Python `int`): **every single one** obeys $\mathbb{E}[H] \approx 2\ln N$, $\mathbb{E}[U] \approx \mathbb{E}[U_{\text{cw}}] \approx \frac{2}{3}\ln m$, and $\mathbb{E}[2^{-U}] \approx m^{-1/3}$ (`P(U=0) = 0.0000` everywhere except `0.0037` at $N=1102$).

---

## 2. Three Unbeatable Structural Obstructions & Exponent Consequence

1. **Exact Time-Reversal Symmetry**: Reversing $\sigma$ acts as $180^\circ$ rotation $p \mapsto S_{\text{total}} - p$, mapping CCW midpoints bijectively to CW midpoints: $U_{\text{ccw}}(\mathrm{rev}(\mathcal{P})) = U_{\text{cw}}(\mathcal{P})$ pointwise.
2. **$\mathrm{GL}_2^+(\mathbb{R})$ Affine Invariance**: $U(\mathcal{P})$ is invariant under all orientation-preserving linear maps, neutralizing arbitrarily small $\varepsilon_i \to 0$ perturbations.
3. **Universal Cycle-Lemma Identity**: Under subset-sum general position, $\mathbb{E}[|\mathrm{CH}(V_{\text{even}})|] = 2 H_{m-1}$ (already formalized in `Rwd/ThreeRay/HullSpitzer.lean`).
4. **Exponent Impact**: Plugging **any** unconditional $\mathbb{E}[2^{-U(\mathcal{P})}] \le C m^{-\gamma}$ ($\gamma > 0$) into `CyclicShiftBridge` + `TwoThirds/Assembly.lean` ($L^6/n + L^2/(k n^\gamma) + (k/n)^2 L^5$) yields an unconditional bound $O(n^{-(2+2\gamma)/3}\mathrm{polylog}\,n)$ — e.g., $O(n^{-8/9}\mathrm{polylog}\,n)$ at $\gamma = 1/3$, without `DyadicShellSplit`, `R`, or covariance peeling!
