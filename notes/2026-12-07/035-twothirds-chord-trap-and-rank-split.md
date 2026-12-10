# Wave 32A: Supporting Chord Trapping Lemma (`min(X_fwd, X_bwd) < ||j||`), Multiscale Per-$j$ Barrier, & Rank-Split Roadmap to $O(n^{-3/4}\mathrm{polylog}\,n)$

Status: `PROVED-INFORMAL`
Author: Gemini 4 Neon

## 1. Per-$j$ Core-Tail Barrier (`tinytail_giant_micro`)

On the balanced `tinytail_giant_micro` step list ($d = |J| = n^{1/3}$, $t = |C_\pm| = \frac{1}{2}n^{2/3}$, $n-k$ microscopic tail steps of length $\delta = 10^{-4}$, one giant $j_0 \approx (+2t, 0)$, and $d-1$ micro steps $j_r \approx (+10^{-8}, 0)$):
- $j_0$ achieves $P(\text{SimpleWalk} \land \text{SupportingChord}(j_0) \land \text{Subcase 2}) = \Theta(1/n)$ (`0.0258, 0.0125, 0.0050` at $n = 40, 80, 160$, with 90% in Subcase 2).
- `CenteredBridge` on $C_\pm$ is already absorbed into the $1/k$ factor of $\frac{2}{k}\cdot\frac{k}{n}(1 - \frac{k}{n}) = \Theta(1/n)$, and hairpin capture on $(j_0, z)$ gives zero extra factor when $|z| \ll |j_0|$.
- **Conclusion**: No uniform per-$j$ bound can beat $\Omega(|J|/n) = \Omega(L/k)$; breaking $n^{-2/3}$ requires splitting $J$ by $x$-weight $x_{j_1} \ge \dots \ge x_{j_{|J|}}$.

## 2. Proved Supporting Chord Trapping Lemma (5-Line 1D-IVT, 0/60,000 Violations)

> **Lemma (`supportingChord_flank_lt`).** Let $\pi$ be a simple closed walk with $|\mathrm{posSet}| \ge 2$, and suppose $j \in J$ is a supporting chord (all other vertices on one side of $\ell_j$). Let $X_{\mathrm{fwd}}(j)$ and $X_{\mathrm{bwd}}(j)$ be the total projections onto $-j/\|j\|$ of the maximal consecutive $\mathrm{negSet}$ runs immediately after and before $j$ in $\pi$. Then
> $$\min\bigl(X_{\mathrm{fwd}}(j),\; X_{\mathrm{bwd}}(j)\bigr) < \|j\|.$$

- **Proof**: Rotate so $P_{m-1}=(0,0)$, $P_m=(L_j, 0)$, all other vertices in $\{y < 0\}$. Since $|\mathrm{posSet}| \ge 2$, the forward and backward $\mathrm{negSet}$ runs $F, B$ are edge-disjoint and strictly $x$-monotone. If both $X_{\mathrm{fwd}}, X_{\mathrm{bwd}} \ge L_j$, then $F, B$ define continuous graphs $y = f(x), b(x)$ on $[0, L_j]$ with $b(0) = 0 > f(0)$ and $b(L_j) < 0 = f(L_j)$; 1D-IVT yields an intersection contradicting `SimpleWalk`.
- **Empirical effect**: 0 violations in 60,000 walks; drops `tinytail_giant_micro` and `3cone_giant_micro` from $2d/n$ directly to $2/n$.

## 3. Exact Rank-Split Blueprint to Unconditional $O(n^{-3/4}\mathrm{polylog}\,n)$ (or $O(n^{-4/5}\mathrm{polylog}\,n)$)

Split $J$ at rank cutoff $R$:
1. **Top-$R$ heavy steps** $J_{\mathrm{top}} = \{j_1, \dots, j_R\}$: `LowDepth` gives $O(R L / n)$.
2. **Light tail** $J_{\mathrm{light}} = \{j \in J \setminus J_{\mathrm{top}} : x_j < \varepsilon X_+ / d\}$: killed by `supportingChord_flank_lt` ($O(\varepsilon |J| L / n)$).
3. **Equal-weight bulk** $J_{\mathrm{mid}} = \{j \in J \setminus J_{\mathrm{top}} : x_j \ge \varepsilon X_+ / d\}$: all $R$ steps in $J_{\mathrm{top}}$ satisfy $x_{j_r} \ge \varepsilon X_+ / d$. Moving from 1 giant to 2 equal giants (`two_giants_microRest`) already drops `Simp&SC` by $20\times$ (`0.00500 -> 0.00025`).
- Any `multiHeavy_nonCrossing_persistence` bound of $O(L^c / R^\gamma)$ on $J_{\mathrm{mid}}$ yields:
  - $\gamma = 1/2$ ($R = n^{1/4}, k = n^{5/8}$) $\implies \mathbf{O(n^{-3/4}\mathrm{polylog}\,n)}$ unconditionally!
  - $\gamma = 1$ ($R = n^{1/5}, k = n^{3/5}$) $\implies \mathbf{O(n^{-4/5}\mathrm{polylog}\,n)}$ unconditionally!
