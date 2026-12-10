Status: PROVED-INFORMAL / PARTIAL (Wave 30B — Gemini 4 Neon)

# Wave 30B: Plücker Adjacent-Absorption Reciprocity (`α_R(r) α_L(r+1) < 1`), Disproof of Explicit Local Charging & Unbounded `1/α`, & Bounded Weight Breakthrough (`w_1 = m/(1+α)`)

## 1. Exact 2D Geometric Identity: Plücker Adjacent-Absorption Reciprocity (All Depth $\ge 3$)
For every generic planar list $s = (v_0, \dots, v_{n-1})$ of closed Tukey depth $\ge 3$ (sorted CCW):
- **Four-ray half-plane lemma**: $\det(v_{r-1}, v_{r+2}) > 0$ for every $r \in \mathbb{Z}/n\mathbb{Z}$.
- **Plücker Adjacent-Absorption Reciprocity**:
  $$\alpha_R(r)\,\alpha_L(r+1) = 1 - \frac{\det(v_{r-1}, v_{r+2})\det(v_r, v_{r+1})}{\det(v_{r-1}, v_{r+1})\det(v_r, v_{r+2})} < 1 \qquad \forall r \in \mathbb{Z}/n\mathbb{Z}.$$
- **Global cyclic product**: $\prod_{r=0}^{n-1}\alpha_L(r) = \prod_{r=0}^{n-1}\alpha_R(r) < 1$, and $\min(\alpha_R(r), \alpha_L(r+1)) < 1$ for every adjacent pair.

## 2. Sharp Dichotomy on Alternative Weights `wt(r)` (`MarkedRayFiber.lean`)
- **Explicit local charging (`W0–W2`, blind & winner-filtered)**: **Falsified** at $n = 7, 8$ (`Load/Cap` up to `99.2` / `100.0`).
- **Unbounded weights `w_2 = m/(\alpha_L+\alpha_R)` and `w_3 = 1/(\alpha_L+\alpha_R)`**: **Falsified at $n = 7$** (`R = 0.9766 < 1`, exact integer CE where ray `r=2` has $\alpha_L+\alpha_R = 0.0204$ yet loses $\Delta(2) = -6$ and grabs 94% of total weight).
- **Bounded inverse-absorption weights (`w_1`, `w_4`) — Best Survivors**:
  - `w_1(r) = m(r)/(1 + \alpha_L(r) + \alpha_R(r))`: SA min $R_{w_1} = \mathbf{1.0797, 1.0983, 1.1645}$ ($n = 7, 8, 9$), Pure `FiberSlack/OrphLoss` SA min $= \mathbf{1.186, 1.195, 1.635}$ (+18.6% to +63.5% margin!).
  - `w_4(r) = 1/(1 + \alpha_L(r) + \alpha_R(r))`: Pure `FiberSlack/OrphLoss` SA min $= \mathbf{1.207, 1.282, 1.526}$.
- **Structural surprise**: `0 / 82,928 (0.0000%)` of surviving fibers `Surv_r` have both extremal insertions simple (`bothExt`), whereas `17.06%` of `Orph_r` do; `OrphLoss/|S|` has no $O(\alpha)$ pointwise upper bound (`max = 0.3968` even for $\alpha < 0.1$).
