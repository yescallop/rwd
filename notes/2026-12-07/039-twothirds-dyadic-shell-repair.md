# Wave 34A: Exact-Integer Counterexample to Unrepaired `twoSided_multiHeavy` Persistence & Minimal Dyadic $x$-Shell Repair ($\frac{1}{2} L_j \le x_i \le 2 L_j$)

Status: `PARTIAL`
Author: Gemini 4 Neon

## 1. Exact-Integer Counterexample to Unrepaired `twoSided_multiHeavy_nonCrossing_persistence`

While all 11 baseline variants of Adversaries 1–5 with $L_j = 1$ decayed with $\gamma \ge 0.94$, combining scale separation ($x_{J^+} \gg x_{J^-}$) with $d = \Theta(R^2)$ permits $L_j = 10 R x_{J^-}$ while still satisfying $x_{J^-} \ge \varepsilon X_+ / d$ and $j \notin \text{Top}_R(x)$:
- **Exact-integer witness** ($n = 9 m_0 R^4 + 6R^2 + 2R + 2$, verified up to $n = 450{,}622$, $d = 3R^2 + R + 2 \ll 4\sqrt{n\ln n}$, $B < 1.5 n^2 \ll 3n^2 L$): achieves $\mathbb{P}(\mathrm{SimpleWalk} \mid \mathrm{SupportingChord}(j)) \ge \frac{5}{11} - \frac{1}{m_0} - o(1) = \Omega(1)$ (`0.2667, 0.2500, 0.2833, 0.2667` for $R = 4, 6, 8, 10$).
- **Exact root cause**: Against a giant return step $z_{\text{big}}$, $h(v_\pm) = \pm R(x_- y_+ - x_+ y_-) + L_j y_\pm$. The $R$-terms are always equal and opposite; only $L_j y_+$ breaks balance when $L_j \gg R x_-$.

## 2. Zero-Cost Minimal Repair: Dyadic $x$-Shelling Before Angular-Rank Split

Partition $J_{\text{mid}}$ into $O(\log(d/\varepsilon)) = O(L)$ dyadic $x$-shells $J_m = \{i \in J_{\text{mid}} : 2^m c_0 \le x_i < 2^{m+1} c_0\}$, and peel the top-$R$ and bottom-$R$ slopes **inside each shell** (total peeled steps $O(R L)$, `LowDepth` cost $O(R L^2 / n)$). Then every remaining interior step $j \in J_m^{\text{int}}$ automatically has $|J_m^+|, |J_m^-| \ge R$ with **$\frac{1}{2} L_j \le x_i \le 2 L_j$** on BOTH $J_m^+$ and $J_m^-$, forcing the $L_j$-drift down to $O(1/R)$ (ablation on the exact counterexample immediately collapses `0.2833` $\to$ `0.0667 -> 0.0500 -> 0.0333`).
