# Wave 49B: Falsification of Dyadic-Norm Direction Nets (`NestedMultiCross`) & Corner-Cone Spitzer-Raney; Pivot to Leverage-Score Outlier Peeling

- **Status**: `DEAD-END` (Path 1 dyadic-norm halving direction net; Path 2 adjacent-edge corner-cone 2D Spitzer-Raney $\Psi$); `PARTIAL` (exact proof of $|W_3| = 2$ at $N=4$ and `0` violations of $P(|\text{CH}|=3) \le 2/((N-1)(N-2))$ across $N=5..8$; pivot to $\mathrm{GL}_2^+$-invariant leverage-score outlier-peeling direction nets) — Gemini 4 Neon, 2026-12-07

---

## 1. Path 1 Falsification: `NestedMultiCross` Breaks Dyadic-Norm Halving

- **Adversary (`NestedMultiCross`)**: Partition $N = 2m$ into dyadic blocks $B_j = N / 2^{j+1}$ ($j = 0, \dots, L-2$), each an isotropic Cross at scale $G_j$ (2 horizontal steps $\pm G_j$ + $B_j - 2$ nearly-vertical steps $(\pm \varepsilon_j, \pm G_j/\sqrt{B_j - 2})$ with $G_{j+1} \ll \varepsilon_j \ll G_j/\sqrt{B_j}$).
- At every dyadic scale $j$, the smallest $N/2^j$ steps are covariance-dominated by block $j$ ($\Sigma_j \propto I_2 \implies W_j \approx I_2$), collapsing the entire $O(\log N)$-scale net $\Theta(S')$ to nearly uniform directions on $S^1$.
- **Exact `__int128` results ($q = 16$)**:
  - `NestedCross+3Cluster`: `0.3462 -> 0.3242 -> 0.3266 -> 0.3272` (flat; true $E[2^{-U_{\text{cw}}}] = 0.1057$).
  - `ADV:NestedMultiCross`: **`0.3826 -> 0.3859 -> 0.3880 -> 0.3876`** ($P_0 = 0.124$, flat; true $E[2^{-U_{\text{cw}}}] = 0.1048$).
- **Root cause & exact fix**: Dyadic-norm halving drops $N/2$ steps at once, never isolating the 2 high-leverage horizontal giants ($\|v\|_2^2 \approx 1/2$) from the $N/2 - 2$ vertical steps ($\|v\|_2^2 = O(1/N)$). Replacing dyadic-norm halving with $\mathrm{GL}_2^+(\mathbb{R})$-invariant **leverage-score outlier peeling** immediately peels only the 2 giants and exposes $\varepsilon_0$.

---

## 2. Path 2 Falsification: 2D Spitzer-Raney $\Psi$ Bugs & Corner-Cone Divergence

1. **Injectivity failure for $k \ge 4$**: $\Psi : W_k \to S_N$ is injective only on $W_k^{\text{CCW}}$ (walks visiting hull vertices in CCW order), not crossing hull orders (`N=5 Lacunary3`: $|W_5| = 8 > 1 = \begin{bmatrix} 5 \\ 5 \end{bmatrix}$; `N=8 Regular`: $|W_6| = 1472 > 322 = \begin{bmatrix} 8 \\ 6 \end{bmatrix}$).
2. **Corner-cone divergence**: Even restricted to $W_k^{\text{CCW}}$, the 1st+last corner-cone weighted sum $\sum_{k=3}^N 2^{-k} \text{cnt}(k)/(N-1)!$ **strictly increases with $N$** (`Regular`: `0.0371 -> 0.0489` for $N=8..32$; `Lacunary3`: `0.0221 -> 0.0281`).
3. **$P(|\text{CH}| = 3) \le \frac{2}{(N-1)(N-2)}$**: Still `0` violations across $N = 5..8$ (exact proof at $N=4$: $|W_3| = 2$ identically), but 1st+last corner cones leave $5\times$ too many permutations by $N=8$.
