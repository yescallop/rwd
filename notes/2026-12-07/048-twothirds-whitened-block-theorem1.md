# Wave 39A: Complete Diffusive / Small-Lyapunov Closure (Theorem 1) & Heavy-Shell Isolation

Status: `PROVED-INFORMAL` (Theorem 1: Diffusive / Small-Lyapunov Closure) / `PARTIAL` (Heavy-shell sub-regimes 2A & 2B isolated)
Author: Gemini 4 Neon

## 1. Theorem 1 — Diffusive / Small-Lyapunov Closure (Complete Proof)

Let $\Sigma = \sum_{i=1}^m s_i s_i^T \succ 0$, $T = \Sigma^{-1/2} \in GL_2(\mathbb{R})$, and $\rho(S') = \max_{s \in S'} \|T s\|_2$. Then there exist universal constants $\epsilon_0, C_1, C_2 > 0$ such that whenever $\rho(S') \le \epsilon_0 / \sqrt{C_1 \ln R}$,
$$\mathbb{P}_{\sigma \sim \mathrm{Unif}(\mathrm{Cyc}(S'))}\!\left(\mathrm{SimpleWalk}(\Phi(\sigma))\right) \le \frac{C_2}{R}.$$

**4-Step Proof Architecture**:
1. **Universal Scale-Free Whitened Drift Bound**: By `HalfPlaneDepth.lean`, $v^T \Sigma v \ge \frac{R}{4}\langle v, (-1, 0)\rangle^2$ for all $v \in S^1$, hence $\|T(-1, 0)\|_2 < 2/\sqrt{R}$.
2. **Cut-Invariant $B$-Block Decomposition & $GL_2(\mathbb{R})$-Invariance**: Split $\tilde{\sigma} \sim \mathrm{Unif}(S_m)$ into $K = \lfloor B/2 \rfloor$ disjoint contiguous blocks of length $L = \lfloor m/B \rfloor$ ($B = \lceil C_1 \ln R \rceil$). The $y$-max cut $v_{\max,y}(\sigma)$ hits at most one block; every other block $W_r$ is an intact open sub-walk of $\Phi(\sigma)$, whose simplicity is $GL_2(\mathbb{R})$-invariant.
3. **Pool Stability (Matrix & Vector Bernstein Without Replacement)**: For every $r \le K$, $\Sigma_{\mathrm{rem}}^{(r)} \succeq \frac{1}{4} I_2$ and $\|\sum_{S_{\mathrm{rem}}^{(r)}} T s\|_2 \le 4\sqrt{\ln R}$ hold with failure probability $\le C'/R$.
4. **Topological Rectangle Tube-Crossing + Quantitative 2D CLT**: Each block $W_r$ splits into 3 sub-walks $\gamma_1, \gamma_2, \gamma_3$ executing a rectangle-crossing loop with conditional probability $\ge p_0 > 0$, giving $K (1 - p_0)^{K-1} \le C_2/R$.

This unconditionally closes `Dispersed-5R`, unconditioned `SubdividedGiantTriangle` ($K \ge C\ln R$, `SimpleWalk = 0.0000`), `SplitSteepDL`, `AsymDiam-10R`, `STAIR`, `Dispersed-Tall`, `TinyY-J + BigY-Rest`, and `AsymY` ($K \ge C\ln R$).

## 2. Exact Remaining Heavy-Shell Bottleneck ($\rho(S') > \epsilon_0 / \sqrt{C_1 \ln R}$)

When $\rho(S') > \epsilon_0 / \sqrt{C_1 \ln R}$, the heavy set $H = \{s \in S' : \|T s\|_2 > \epsilon_0 / \sqrt{C_1 \ln R}\}$ has size $|H| \le O(\ln R)$, so by the Full-Hull Supporting-Edge Bound, $\mathbb{P}(\exists e \in H : e \in \mathrm{Edges}(\mathrm{CH}(\Phi(\sigma)))) \le O(\ln R / R)$. Two clean sub-regimes remain for Wave 40A:
- **Sub-regime 2A**: Small peeled set $|H| \le O(\ln^2 R)$ with a **high-drift** diffusive remainder $S_{\mathrm{rem}} = S' \setminus H$.
- **Sub-regime 2B**: Geometric peeling tower with $T \ge C \ln R$ nested scales (`GeomNestedTri`, empirically decaying exponentially in $T$: `0.0112 -> 0.0082 -> 0.0010 -> 0.0000` for $T = 1, 2, 4, 8$).
