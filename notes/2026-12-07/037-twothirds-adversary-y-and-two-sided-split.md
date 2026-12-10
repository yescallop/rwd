# Wave 33A: Adversary Y Disproof of One-Sided `multiHeavy` Persistence & Angular-Rank Split Rescue (`twoSided_multiHeavy_nonCrossing_persistence`)

Status: `PARTIAL`
Author: Gemini 4 Neon

## 1. Refutation of One-Sided `multiHeavy_nonCrossing_persistence` (Adversary Y)

Even under full Track 3 hypotheses (closed Tukey depth $= R + 1$, `badTripleCount` $B \le R^2 n \ll 3 n^2 L$, all $R + 1$ heavy steps $x_r \ge X_+ / d$), one-sided `multiHeavy_nonCrossing_persistence` is **FALSE**:
- **Adversary Y**: $j = (1, 0)$ ($0^\circ$), $J_{\text{heavy}} = \{j_1, \dots, j_R\}$ near $(1, 1)$ ($+45^\circ$, scale $1$), $P_{\text{micro}}$ ($d_0 = R$ steps at $-40^\circ$, scale $\delta_p = 10^{-7}$), $N_{\text{micro}}$ ($m = n - 2R - 2$ steps at $+150^\circ$, scale $\delta_- = 10^{-4}$), and $z_{\text{big}} \approx (-(R+1), -R)$.
- **Exact lower bound**: $\mathbb{P}(\mathrm{SimpleWalk}(\pi) \mid \mathrm{SupportingChord}(j)) \ge 1 - \frac{2 R d_0}{m} \to 1$ for $R = d_0 = n^{1/4}$ (verified numerically: rises from `0.0727` at $n=160, R=14$ to `0.1313` at $n=320, R=18$).

## 2. Zero-Cost Angular-Rank Split Rescue (`twoSided_multiHeavy_nonCrossing_persistence`)

Adversary Y succeeds **only** because $j$ sits at the angular extreme of $J_{\text{heavy}}$. Sorting the equal-weight bulk $J_{\text{mid}}$ by slope $y_i / x_i$ and peeling off the **top-$R$ and bottom-$R$ slope-extreme steps** ($2R$ steps, `LowDepth` cost $\le 2R / (n-1)$, matching the existing $O(R L / n)$ budget!) forces every remaining **angularly interior** step $j \in J_{\text{mid}}^{\text{int}}$ to have, in $j$'s rotated frame ($j = (L_j, 0)$):
$$|J^+| \ge R \quad (x_i \ge c_0,\; y_i > 0) \qquad \text{and} \qquad |J^-| \ge R \quad (x_i \ge c_0,\; y_i < 0).$$
- **Replacement target**: $\mathbb{P}(\mathrm{SimpleWalk}(\pi) \mid \mathrm{SupportingChord}(j)) \le O(L^c / R^\gamma)$ ($\gamma = 1/2 \implies O(n^{-3/4}\mathrm{polylog}\,n)$; $\gamma = 1 \implies O(n^{-4/5}\mathrm{polylog}\,n)$), attacked via macro-return (1D-IVT / Ballot against a macro `negSet` run) vs. micro-return (alternating $J^+ \to \text{negRun} \to J^-$ peak crossings).
