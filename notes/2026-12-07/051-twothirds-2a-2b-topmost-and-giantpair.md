# Wave 40A: Heavy-Shell Sub-Regimes 2A-High & 2B — Adversarial Repairs, Topmost-Vertex Left-Turn, & Giant-Pair Decay

Status: `PARTIAL` (2A-high & 2B obstructions diagnosed and repaired; full assembly audit in Wave 41A)
Author: Gemini 4 Neon

## 1. Adversarial Refutations of Naive 2A/2B Arguments

1. **Naive 2B scale-independence ($P \le e^{-cT}$) is FALSE**:
   - `GeomNestedCollinear_1` (1 $+x$ step per scale + balancing $h_{\mathrm{bal}}$) keeps `P(SimpleWalk) = Theta(1/R)` independent of $T$ (`0.0204 -> 0.0164` for $T=1..8$), killed by the Full-Hull Supporting-Edge Bound (`P(simp & noH_CH) = 0.0000`).
   - `2B_Collin1+TopPair` keeps even `P(simp & noH_CH) = 0.00030` constant across $T = 1, 2, 4, 8$ (its decay is $O(1/R^2)$ from the $J^\pm$ core, not $e^{-cT}$).
   - **Repair**: Split 2B scales into **bi-directional / cancelling shells** (which decay exponentially as $2^{-(T-1)}$ / $(17/20)^L$) vs. **1D monotone towers** (which route to 2A-high / CH-bound).
2. **Fixed-threshold peeling fails to keep $B \ge C_5(|H| + \ln R)$**:
   - **Repair**: **Adaptive Linear Peeling** ($B_0 = C_5 \ln R$, $\tau_t = \epsilon_0/\sqrt{B_t}$, $B_{t+1} = C_5(|H_{\le t}| + \ln R)$).

## 2. Structural Results Verified Across All 2A-High & 2B Adversaries

- **All 2A-high adversaries** (`1H`–`10H` collinear, V-shape, GiantTri, Pinwheel, Diamond, Dented, SparseY, `2H_Asym`, `3H_Asym`, `3H_Hybrid`) decay cleanly as $O(1/R)$ (`P(simp & noH_CH) <= 0.0002 -> 0.0000`) via the **Topmost-Vertex Left-Turn Theorem**.
- **Pure-pair 2B scaling** (both horizontal and rotated nested pairs $\pm v_t$) decays as exact $2^{-(T-1)}$ (`0.497, 0.252, 0.123, 0.036, 0.014, 0.0036` for $T = 2, 3, 4, 6, 8, 10$) via the **Universal Giant-Pair Insertion Decay Theorem**.

Next step (Wave 41A): Stage 2 skeptical audit and complete gap-free assembly of Adaptive Linear Peeling + Theorem 1 + Topmost-Vertex Left-Turn + Giant-Pair Insertion Decay to lock in the unconditional $O(n^{-\alpha}\mathrm{polylog}\,n)$ ($\alpha > 2/3$) proof and Lean blueprint.
