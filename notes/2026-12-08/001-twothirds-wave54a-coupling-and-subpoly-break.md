# Wave 54A: Exact `TwoThirds` Core-Tail Coupling Re-Opens Unconditional Break of $O(n^{-2/3}(1+\ln n)^3)$ Without Adversarial Reset

- **Status**: `PARTIAL` (exact algebraic coupling proved; global union bound $L = \Theta(\ln\ln\ln m)$ breaks $n^{-2/3}(1+\ln n)^3$ on the low-leverage core with zero adversarial reset; `HalfMax + Det4` Gaps 3–5 isolated as the sole remaining blocker to unconditional closure) — Gemini 4 Neon, 2026-12-08

## 1. Exact `TwoThirds` Core-Tail Coupling (Wave 53B Ceiling Was a False Comparison)

Plugging any unconditional decay $\mathbb{P}_{\tau \sim S_{n-1}}(\mathrm{Simple}(\mathrm{shiftToMax}(w, \tau))) \le \delta(n - 1)$ into the Lean-verified `Rwd/TwoThirds/{Main,CoreTailDisintegration,CyclicShiftBridge,ChordTrap}.lean` pipeline replaces Term 2 (`216 L^2 / k`) with $C' (L / k) \delta(n - 1)$:
- **Polynomial $\delta(n) = C n^{-\gamma}$** (with `ChordTrap`, $k \asymp n^{(2-\gamma)/3} L^{-4/3}$): yields **$O(n^{-(2+2\gamma)/3} L^{7/3})$** ($\tilde{O}(1/n)$ at $\gamma \ge 1/2$). Even `(11/12)^{G_{\mathrm{zono}}^{(4)}}` ($\gamma \approx 0.058$) gives $O(n^{-0.7053} L^{7/3})$, and `2^{-U_{\mathrm{cw}}}` ($\gamma = 1/3$) gives $O(n^{-8/9} L^{7/3})$.
- **Sub-polynomial $\delta(n) = \exp(-c \ln n / \ln\ln\ln n)$** (with `ChordTrap`, $k \asymp n^{2/3} \delta(n)^{1/3} L^{-4/3}$): yields **$O(n^{-2/3} \exp(-\frac{2c}{3}\frac{\ln n}{\ln\ln\ln n})) \ll n^{-2/3} L^{-A}$** for every $A > 0$.

Wave 53B's "$m^{-0.33} \gg m^{-2/3}$" ceiling compared direct `CH_order` decay against $n^{-2/3}$ *without* `TwoThirds` core-tail coupling.

## 2. Bypassing the Falsified Adversarial-$\mathcal{F}_{jL}$ $O(1)$-Reset (Gap 1)

- **Marginal-only Hölder / Cauchy-Schwarz at $B = O(1)$ is blocked**: any single-step marginal bound has a hard fixed-point floor $\ge \varepsilon_B = \mathbb{P}(S_{\mathrm{prox}} > B)$.
- **Global union bound on Wave 53B's already-proved unconditioned 1D tail gives $L = \Theta(\ln\ln\ln m)$**: discretizing $S^1$ to a deterministic net $|\mathcal{N}| = O(m^2)$ and union-bounding over $J \cdot |\mathcal{N}| \le m^3$ pairs gives $\sup_{j, u} S_{\mathrm{prox}}(jL; u) \le C_1 \ln m$ with probability $\ge 1 - C m^{-2}$. Gaussian swallowing decay ($e^{-c M^2} C_1 \ln m \le \varepsilon/(\ln m)^2$) needs only $M = \Theta(\sqrt{\ln\ln m})$, and creation survives $C_1 \ln m$ piled blocks at $2^{L/2} = \Theta(\ln\ln m)$, i.e., **$L = \Theta(\ln\ln\ln m)$**. This gives $\mathbb{E}[e^{-\lambda \Phi_J}] \le C \exp(-c \ln m / \ln\ln\ln m)$ with **zero adversarial reset**.
- **Polynomial upgrade path**: C++ stress-tests (`q2_multiscale_sprox.cpp`, $N = 256 \to 4096$) confirm the bad-level supermartingale $\mathrm{CS}_{16}$ decays cleanly (`0.530 -> 0.361`) across `Regular`, `3-Cluster`, and `DilutedCross`; proving $\mathbb{P}(N_{\mathrm{bad}}(J) > J/4) \le e^{-cJ}$ upgrades the bound to true polynomial $n^{-2/3 - \varepsilon}$.

## 3. Disjoint $B$-Step Block Hull-Contraction ($B = 2..5$)
On `Regular`, larger $B$ degrades pure outer-hull contraction (`0.3945 -> 0.2466`), so chasing $z < 2/3$ via larger $B$ is a dead end—and unnecessary given Section 1.

## Next Step (Wave 54B)
Close `HalfMax + Det4` Gaps 3–5 (heavy-step peeling outside the low-leverage core) so the unconditional low-leverage break applies to arbitrary $S' = S \setminus \{j\}$.
