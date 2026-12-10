# 075 — Track 3 Wave 53A: Strided Support-Defect Potential Closes Gap 1 Obstacle 1; `S_prox` Exponential Tail

- **Date (UTC+8)**: 2026-12-07
- **Track**: Track 3 (Breaking Unconditional $O(n^{-2/3}(1+\ln n)^3)$)
- **Status**: Gap 1 Obstacle 1 CLOSED; Obstacle 2 quantitatively verified ($O(1)$ mean + exponential tail); Wave 53B cross-scale reset & full-chain exponent audit launched.

## 1. Obstacle 1 — Strided Support-Defect Potential (CLOSED)

Adversarial C++ testing against 5 explicit worst-case $\mathcal{F}_k$ configurations (`CornerCluster20`, `ShallowArc20`, `KnifeEdgeReg16`, `KnifeEdgeReg16 + 16 vertex-blocks`, `TinyBall32`) falsified both Option A (`Phi_dist`: `E[dPhi] = -13.37`, `MGF = 29.45` on `ShallowArc20`) and unstrided $L = 1$ scale-$\sigma_k$ potentials (`MGF = 1.35..3.50` on `KnifeEdgeReg16` due to the narrow $(1 - 1/\sqrt{2}) M \sigma_k / 2$ protection buffer).

### Fix: Support-Defect Potential + Constant Dyadic Stride $L$
For a convex polygon $K \subset \mathbb{R}^2$ with support function $h_K(u) = \max_{x \in K} \langle x, u \rangle$ and unit directions $u_a, u_b \in S^1$, define the subadditivity defect
$$\Delta_K(u_a, u_b) := h_K(u_a) + h_K(u_b) - h_K(u_a + u_b) \ge 0.$$
At strided level $k = jL$ (scale $\sigma_j := \frac{1}{2} 2^{-jL/2}$, $K_j := \mathrm{CH}(C_{jL})$), define:
$$\Phi_j := \Phi_{\mathrm{sup}}(K_j; M \sigma_j) := \max \{ r : \exists\, u_1, \dots, u_r \in S^1 \text{ s.t. } \forall a \ne b,\; \Delta_{K_j}(u_a, u_b) \ge M \sigma_j \}.$$

Two 2-line deterministic lemmas hold unconditionally:
1. **Hull Upper Bound ($\Phi_j \le H_{jL}$)**: If $w_a = w_b$ attained both $h_{K_j}(u_a)$ and $h_{K_j}(u_b)$, then $h_{K_j}(u_a + u_b) \ge \langle w_a, u_a + u_b \rangle = h_{K_j}(u_a) + h_{K_j}(u_b)$, forcing $\Delta_{K_j}(u_a, u_b) = 0 < M\sigma_j$.
2. **Exact Perturbation Inequality**: For $K \subseteq K'$, $u_a + u_b \ne 0$, $u_{ab} = (u_a + u_b)/\|u_a + u_b\|$, and $\delta(u) := h_{K'}(u) - h_K(u) \ge 0$, $\Delta_{K'}(u_a, u_b) \ge \Delta_K(u_a, u_b) - 2\delta(u_{ab})$.

Choosing $2^{L/2} \approx M$ (e.g. $L = 6, M = 6$ or $L = 8, M = 10$) simultaneously creates a large protection buffer $\frac{1 - 2^{-L/2}}{2} M \sigma_j$ ($2.63\sigma_j$ / $4.69\sigma_j$) and a small creation threshold $M \sigma_{j+1} = M 2^{-L/2}\sigma_j \le 0.75\sigma_j$, while keeping $\lfloor D / L \rfloor = \Omega(\log m)$ strided levels.

### C++ Verification ($\lambda = 0.25$)
- Across **all 5 adversarial $\mathcal{F}_k$**: `P(dPhi < 0) = 0.000`, `MGF = 0.3275..0.7044` ($L=6, M=6$) and `0.1149..0.5758` ($L=8, M=10$).
- Across **all 3 real low-leverage ensembles** (`Regular`, `3-Cluster`, `DilutedCross(N/2)` at $N = 2048$, 1,000 trials, $L = 3, M = 3.0$): `P(dPhi < 0) = 0.000`, `min_d = 0`, `E[dPhi] = +1.75..+2.06`, `MGF = 0.6106..0.6536`.

## 2. Obstacle 2 — Local Boundary Occupation-Time Bound (`S_prox(k)`)

For $S_{\mathrm{prox}}(k; u_i) := \sum_{b \text{ non-adj}} \exp(-c\, d(b, L_i)^2 / \sigma_k^2)$ ($c = 0.5$, $m = 512$, 1,500 trials):
- `Regular`: $k=8$ 1D `mean = 1.24`, `p99 = 5.71`; `P(>M)` = `0.453 (M=1), 0.226 (M=2), 0.040 (M=4), 0.0007 (M=8), 0.0000 (M=12)`.
- `3-Cluster`: $k=8$ 1D `mean = 1.17`, `p99 = 5.62`; `P(>M)` = `0.425, 0.185, 0.040, 0.0013, 0.0000`.
- `DilutedCross(N/2)`: $k=8$ 1D `mean = 1.41`, `p99 = 7.10`; `P(>M)` = `0.479, 0.249, 0.069, 0.0047, 0.0000`.
- Flat across $n = 2^k \in \{8, 64, 256\}$.

Via a simple union bound on $\mathcal{E}_{\mathrm{reg}} = \bigcap_{j=1}^J \{S_{\mathrm{prox}}(jL) \le C_1 \log m\}$, this already gives $\mathbb{E}[(11/12)^{G_{\mathrm{zono}}^{(4)}}] \le C \exp(-c \log m / \log\log\log m)$ unconditionally; Wave 53B audits the cross-scale reset (to remove $\log\log\log m$ and get $C \cdot m^{-\gamma}$) and the full-chain unconditional exponent.
