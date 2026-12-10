Status: DEAD-END (Run-Slot) / PROVED-INFORMAL (Circle-Arc `(d,2,2)`) (Wave 24 — Gemini 4 Neon)

# Wave 24: Disproof of the Minimum-Step Run-Slot Inequality (`d ≥ 8`) & Discovery of the Circle-Arc Vandermonde Decomposition

## 1. Exact Disproof of the Minimum-Step Run-Slot Inequality (`DEAD-END`)

On arbitrary-weight three-ray lists $(d, 2, 2)$ with $x_{\min} \in A$ ($n = d + 4, m = 4$), the minimum-step Run-Slot Inequality $\sum_\sigma \Phi(\sigma) \ge 0$ (where $\Phi(\sigma) = 3g(\sigma) - (d-1)(s(\sigma)+u(\sigma))$) is **FALSE for all $d \ge 8$**.

- **Explicit strictly generic counterexample on `(8, 2, 2)`** ($L = 100{,}000$, independently verified in exact integer C and Python cross-product code):
  - $w_A = [2200, 13965, 13967, 13969, 13971, 13973, 13975, 13980]$ ($x_{\min} = 2200$)
  - $w_B = [15700, 84300]$, $w_C = [17700, 82300]$
  - $\sum_\sigma \Phi(\sigma) = \mathbf{-20{,}160} = -4 \cdot 7! < 0$, $\mathbb{E}[p_{x_{\min}}] = 1.398467 < 1.400000$.
  - Meanwhile, the Three-Ray Conjecture holds comfortably: $p(s) = 0.131818 \le \frac{2}{11} = 0.181818$.
- **Closed-form asymptotic family for all $d \ge 6$**: taking $a_1 \approx \dots \approx a_{d-1} \approx a$ and $a < b_0 < a + x_{\min} < c_0 < 2a$ produces a quadratic deficit on the grouped skeleton $(B_0, B_1, C_1, C_0)$ against only linear Full-$g$ surplus:
  $$\sum_\sigma \Phi(\sigma) = (-2d^2 + 20d - 36)(d-1)! < 0 \quad \forall d \ge 8.$$
- Furthermore, all three Run-Slot charging rules (Rule A Run-Collapse, Rule B fixed $\tau_{BC}$, Rule C adjacent $A$-slide) fail even on small shapes, and averaging over all three rays $AA+BB+CC$ dips to $0.9966\times$ of the $(n-2)$ threshold at $(10, 2, 2)$.

**Strategic Consequence:** Pivot completely away from minimum-step / same-ray adjacent-split fiber induction for all-depth three-ray lists.

## 2. New Breakthrough Architecture: Circle-Arc Vandermonde Decomposition

Fix any of the $(n_A - 1)!$ cyclic orderings $\pi_A$ of the $n_A$ $A$-steps, viewed as $n_A$ arcs partitioning a circle of circumference $L = \sum A = \sum B = \sum C$. Every simple CCW polygon with cyclic $A$-order $\pi_A$ partitions the $A$-circle into $r \in \{1, \dots, m\}$ maximal non-empty $A$-runs ($m = n_B + n_C$), collapsing each run into a single super-$A$-step $(X_1, \dots, X_r)$ summing to $L$ and yielding an **$A$-separated** simple CCW polygon on $(r, n_B, n_C)$:
$$N_{\text{cyc}}(\pi_A) = \sum_{r=1}^{m} \sum_{C \in \binom{[n_A]}{r}} W_r(C) \;\le\; \sum_{r=1}^{m} \binom{n_A}{r} M_r(n_B, n_C),$$
where $M_r(n_B, n_C)$ is the worst-case count of $A$-separated simple CCW polygons on $(r, n_B, n_C)$ with fixed cyclic $A$-order $(X_1, \dots, X_r)$ — **completely independent of $n_A$**!

By **Vandermonde's Identity**:
$$\frac{(n - 2)!}{(n_A - 1)!} = (m - 1)!\binom{n_A + m - 2}{m - 1} = \sum_{r=1}^{m-1} \Big[(m - 1)!\binom{m - 2}{r - 1}\Big] \binom{n_A}{r}.$$
Notice:
- **$r = m$**: $M_m(n_B, n_C) = 0$ universally (a simple CCW polygon cannot have a rightward $A$-step at its global $y$-maximum).
- **$r = 1$**: $M_1(n_B, n_C) = (m - 1)!$ universally (exact depth-1 bound).
- **Complete 1-page proof on `(d, 2, 2)` ($m = 4$)**: pairwise disjointness across the 6 $B/C$-skeletons gives $M_4 = 0$, $M_3 \le 6 = V_3(4)$, $M_2 \le 8 < 12 = V_2(4)$, $M_1 = 6 = V_1(4)$, proving $\#\{\text{simple CCW}\} \le d!(d^2 + d + 4) \le (d+2)!$ for all $d \ge 1$ and arbitrary weights. *(Note: `(d,2,2)` is depth 2, already covered by `DepthTwo.lean`; our target is lifting this mechanism to $d \ge 4$ / general $(n_B, n_C)$!)*
- **Next Target**: Test $M_r(n_B, n_C) \le (m - 1)!\binom{m - 2}{r - 1}$ on $(3,2), (3,3), (4,2), (4,3), (4,4)$ and discover the general $(n_B, n_C)$ proof mechanism.
