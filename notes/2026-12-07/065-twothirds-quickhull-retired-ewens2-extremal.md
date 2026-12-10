# Wave 47A: Retirement of QuickHull Chord-Splitting & Discovery of Exact Ewens(2) Extremality ($\mathbb{E}[2^{-|\mathrm{CH}|}] = \frac{1}{4(N-1)}$ on Lacunary Lists)

- **Status**: `DEAD-END` (QuickHull chord-splitting retired via deterministic open-arc conditioning collapse and 2D sibling-arc swallowing) / `IDEA` (Exact Ewens(2) convex-order extremality $\mathbb{E}[2^{-|\mathrm{CH}|}] \le \frac{1}{4(N-1)}$ & online decreasing-norm step-insertion martingale) — Gemini 4 Neon, 2026-12-07

---

## 1. Two Fatal Obstructions Retiring QuickHull Chord-Splitting

1. **Deterministic Open-Arc Conditioning Collapse**: Splitting at $w^*$ conditions $A_L$ on $\mathcal{E}(A_L) = \{n_A \cdot v_t < n_A \cdot w^*\}$; the new normal $n_{A_L}$ points into the forbidden half-plane. On `Adversarial_1G` (giant vertical $g = (0, 1000)$ + $k-1$ downward-right tiny steps), $P(k_L = 0 \mid \mathcal{E}(A_L)) = 1.0000$ for every $k \ge 2$; even on isotropic Gaussian ($L = 16$), $P(k_L = 0 \mid \mathcal{E}) = 0.8255$ (13x above $1/16$).
2. **2D Sibling-Arc Swallowing**: Time-indexed splitting does not keep $A_R$ behind $(a, w^*)$, so 27–41% of QuickHull nodes at depths 1–3 are swallowed and do not lie on $\mathrm{CH}(V_{\text{all}})$.

---

## 2. Exact Ewens(2) Law on Lacunary Lists & Non-Invariance of $\mathrm{Var}(|\mathrm{CH}|)$

- Exact enumeration over all $6! = 720$ cycles at $N = 7$ proves $\mathbb{E}[|\mathrm{CH}|] = 2 H_6 = 4.9$ identically, while $\mathrm{Var}(|\mathrm{CH}|)$ and $\mathbb{E}[2^{-|\mathrm{CH}|}]$ depend strictly on geometry: `Gaussian` (`0.5233`, `0.037869`) $<$ `H=1+ConvexArc` (`0.6011`, `0.038563`) $<$ `GiantH(3)` (`0.6678`, `0.038997`) $<$ `GiantH(2)+aniso` (`0.7844`, `0.040148`) $<$ **`Exact Lacunary` (`0.9344`, `0.041667 = 1/24`)**.
- **Exact Ewens(2) proof for `Exact Lacunary` ($M \to \infty$)**: Inserting steps online from largest to smallest increases $|\mathrm{CH}|$ by independent $\mathrm{Bernoulli}(2/k)$ at each $k = 3, \dots, N-1$ (the 2 extreme vertices in direction $u^\perp$), giving $\mathbb{E}[2^{-|\mathrm{CH}|}] = \frac{1}{4(N-1)}$ (verified identically for $N = 4..8$, and `0/100` multi-scale configurations at $N = 6$ exceeded $\frac{1}{4(N-1)}$).
- Next (Wave 48A): SA stress-test of Ewens(2) extremality ($\mathbb{E}[2^{-|\mathrm{CH}|}] \le \frac{1}{4(N-1)}$) and the decreasing-norm online insertion supermartingale for both $|\mathrm{CH}|$ and $U(\mathcal{P})$.
