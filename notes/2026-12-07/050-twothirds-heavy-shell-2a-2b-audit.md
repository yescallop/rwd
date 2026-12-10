# Wave 40A: Heavy-Shell Sub-Regime 2A/2B Audit — Adaptive Linear Peeling, Topmost-Vertex Obstruction, & Giant-Pair Decay

Status: `PARTIAL` (Two obstructions found & repaired; complete end-to-end synthesis & skeptical audit in Wave 41A)
Author: Gemini 4 Neon

## 1. Adversarial Audit Across Sub-Regimes 2A-high & 2B

- **Sub-regime 2A-high (`SmallH + HighDriftDiffusive`)**: Every single tested adversary decays at $O(1/R)$ (`1H_collinear` through `10H_arch`: `0/150,000+` off-CH simple walks; `3H_Pinwheel`, `4H_Diamond`, `5H_Dented`, `2A_SparseY_DenseX`, `2H_Asym`, `3H_Asym`, `3H_Hybrid`: clean $O(1/R)$ decay for $R = 25 \to 400$).
- **Sub-regime 2B (Geometric Peeling Towers)**:
  - Cancelling towers (`GeomNestedTri`, `GeomNestedPairs`, `2B_HorizPairs`) decay exponentially as $2^{-(T-1)}$ (`0.497 -> 0.252 -> 0.123 -> 0.036 -> 0.014 -> 0.0036` for $T = 2..10$).
  - **Obstruction 1 (Naive $e^{-cT}$ is FALSE)**: 1D monotone towers (`GeomNestedCollinear_1` stays $\Theta(1/R)$ across $T=1..8$, killed by Full-Hull Supporting-Edge Bound with `0` off-CH walks; `2B_Collin1+TopPair` stays `0.00030` across $T=1..8$, $O(1/R^2)$ from the $J^\pm$ core).
  - **Repair**: Split 2B scales into cancelling / bi-directional shells (exponential decay via Giant-Pair Insertion Decay) vs. 1D monotone towers (routed to 2A-high / CH-bound closure).
- **Obstruction 2 (Fixed-threshold peeling $|H| \gg B$) & Repair**:
  - **Adaptive Linear Peeling**: $B_0 = C_5 \ln R$, $\tau_t = \varepsilon_0/\sqrt{B_t}$, $B_{t+1} = C_5(|H_{\le t}| + \ln R)$. Running up to $T_{\max} = \lfloor \frac{\ln R}{4 \ln C''} \rfloor = \Omega(\ln R)$ rounds keeps $|H| \le R^{1/4}$ (so the Full-Hull Supporting-Edge Bound gives $\le 2 C_0 / R^{3/4}$!) while guaranteeing $\rho(S_{\mathrm{rem}}) \le \varepsilon_0/\sqrt{B}$ whenever peeling stops early.
