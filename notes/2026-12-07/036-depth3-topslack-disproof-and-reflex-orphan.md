# Wave 33B: Disproof of Pure `TopSlack >= OrphLoss` & Discovery of Pointwise Reflex-Orphan Dominance (`0/576,828` Exceptions)

Status: `PARTIAL`
Author: Gemini 4 Neon

## 1. Pure Topological `TopSlack` Cannot Dominate `OrphLoss` Alone

Exact 128-bit integer multi-start SA across $n = 7, 8, 9, 10$ refutes pure `TopSlack(r) = 2 * ∑_{σ ∈ Surv_r} m^-(σ, v_r)` dominating `OrphLoss(r)` under all 4 tested weights (`w_prod`, `w_4`, `w_1`, `w_unif`):
- $\min \mathrm{Ratio}_{\mathrm{Top}}(w_{\mathrm{prod}}) = \mathbf{0.7185}$ ($n=7$), **$\mathbf{0.6415}$** ($n=8$), **$\mathbf{0.5586}$** ($n=9$), **$\mathbf{0.5758}$** ($n=10$). Even adding $(n-2)\mathrm{Born}_r$ stays $< 1$ (`0.931 -> 0.769 -> 0.614 -> 0.648`).
- **Root cause (asymptotic scaling over 574,706 random polygons)**:
  - $\mathbb{E}[2m^-(\sigma, v_r)] \approx 0.10\,n + 0.44$ grows slowly, while $|\mathrm{Surv}_r|/|S_{\mathrm{cyc}}| \sim 1.6/n$ decays as $1/n$ (because $\mathbb{E}[f_r] \sim 0.5\,n$).
  - Hence $\mathbb{E}[\mathrm{TopSlack}/|S_{\mathrm{cyc}}|]$ drops from `0.270` to `0.215`, staying below $\mathbb{E}[\mathrm{OrphLoss}/|S_{\mathrm{cyc}}|]$ (`0.299 -> 0.255`) even on average.
  - Meanwhile finite-length non-cone slack $\mathbb{E}[\mathrm{FinSlack}/|\mathrm{Surv}_r|] \approx 0.24\,n - 0.77$ grows $2.4\times$ faster and overtakes `TopSlack` by $n=9$.
- **All-ray vs marked-ray boundary**: Summing over ALL $n$ rays (without the minimum-marking filter), SA also finds an exact $n=8$ witness (`(-2158,2962), (-925,615), (-1167,603), (-150,-843), (-304,-2109), (691,-615), (926,-607), (3087,-6)`) where all-ray `FiberSlack / OrphLoss = 0.9529 < 1` (driven by a $1.89^\circ$ near-collinear pair), confirming the minimum-marking filter is genuinely essential.

## 2. Pointwise Per-Polygon Reflex-Orphan Dominance (`0 / 576,828` Exceptions)

For every simple polygon $\pi \in S_{\mathrm{cyc}}(s)$ across $n = 7, 8, 9, 10$ (including all adversarial witnesses):
1. **Pointwise Reflex-Orphan Dominance (`0 / 576,828` exceptions)**:
   $$\mathrm{Orph}(\pi) \le \sum_{r=0}^{n-1} 2 m^-(\pi, v_r),$$
   with average ratio growing linearly (`2.51x -> 3.09x -> 3.65x -> 4.09x`) and **0 / 586** convex polygons having any orphan ray (`Convex(π) => Orph(π) = 0`).
2. **Exact Non-Orphan Invariance (`0 / 574,706` exceptions)**:
   $$m^-(\pi, v_r) = m^-(\pi \setminus r, v_r) \qquad \text{whenever } \pi \setminus r \in \mathrm{Surv}_r,$$
   because cone-fail forbids $-v_r \in \mathrm{int}(\mathrm{cone}(u, w))$ at the insertion vertex and positive scaling of $v_L, v_R$ preserves all edge directions.
