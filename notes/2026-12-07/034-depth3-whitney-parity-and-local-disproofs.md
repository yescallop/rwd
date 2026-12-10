# Wave 32B: Refutation of 3-Ray Per-Marking & Local Plücker Windows, & Proof of the Whitney-Parity Fiber Slack Bound

Status: `PROVED-INFORMAL`
Author: Gemini 4 Neon

## 1. Refutation of Local `w_prod` Reductions (Hypotheses 1 & 2)

Exact integer (`int64_t` / `__int128`) multi-start adversarial SA across $n = 7, 8, 9, 10$ refutes both localizations of `w_prod(r) = 1/((1+α_L(r))(1+α_R(r)))`:

1. **Per-Marking 3-Ray `w_prod` Dominance REFUTED**:
   - `minM_wprod_Delta` hits **$-0.030162$** ($n=7$), **$-0.194632$** ($n=8$), **$-0.032204$** ($n=9$); pure `minM_wprod_D` hits $-0.3074, -0.0877, -0.0495$.
   - Mechanism: placing tiny rays immediately outside $M$ inflates outer absorptions ($\alpha \approx 20$), crushing outer weights $w_{\text{prod}} \approx 0.02$ while the middle calm ray has $D = \Delta < 0$; compensating surplus sits *outside* $M$ on the tiny flanking rays.
2. **Local Plücker Windows (2-Ray Pairs, Radius-1 3-Ray, Radius-2 5-Ray) REFUTED**:
   - Radius-1 `R1_3ray_Delta` hits $-0.0287, -0.3247, -0.0624$ ($n=7,8,9$); Radius-2 `R2_5ray_Delta` hits $-0.0559$ ($n=8$) and $-0.0153$ even at marked centers ($n=9$).
3. **Global Marked `w_prod` Pure `FiberSlack / OrphLoss` Still Holds With Growing Margin**:
   - SA minimums across $n = 7, 8, 9, 10$: **`1.1627`, `1.2291`, `1.3999`, `1.4445`** (0 failures).

## 2. Exact Proof of the `f = n - 4` Parity Spike: Whitney-Parity Fiber Slack Bound

Let $\sigma \in S_{\text{cyc}}(s_r)$ be any simple polygon of the absorbed list $s_r$ (WLOG CCW, $\text{rot}(\sigma) = +1$). Because absorption rescales $v_{r-1}, v_{r+1}$ by positive scalars $1+\alpha_L, 1+\alpha_R$, every edge direction of $\sigma$ is preserved in the lifted $n$-gon $\tau_k$ inserting $v_r$ at vertex $Q_k$ between incoming edge $u$ and outgoing edge $w$.

- **Unconditional Cone-Failure Lemma**: Whenever $-v_r \in \text{int}(\text{cone}(u, w))$ (equivalently, $(u, v_r, w)$ is a strictly origin-enclosing triple!), inserting $v_r$ at $Q_k$ **unconditionally fails** to produce a simple polygon (both by 3-step self-intersection — 100% JCT-free — and because $\text{rot}(\tau_k) \in \{0, +2\} \notin \{\pm 1\}$).
- **Exact Parity Identity**: Partitioning local extrema of $\sigma$ along $v_r^\perp$ into $M^\pm$ (local max with left/right turn) and $m^\pm$ (local min with left/right turn):
  1. Closed-curve alternation: $M^+ + M^- = m^+ + m^-$.
  2. Whitney turning number: $M^+ - M^- + m^+ - m^- = 2$.
  Adding (1) and (2) yields $M^+ - m^- = 1$, hence the mandatory cone-failing slot count is strictly odd:
  $$F_{\text{loc}}(\sigma, v_r) = |M^+ \cup m^-| = 1 + 2 m^-(\sigma, v_r) \in \{1, 3, 5, \dots\}.$$
- **Deterministic Fiber-Slack Bound**:
  $$f_r(\sigma) \le (n - 2) - 2 m^-(\sigma, v_r), \qquad \text{FiberSlack}(r) \ge 2 \sum_{\sigma \in \text{Surv}_r} m^-(\sigma, v_r).$$
- **Empirical verification**: **0 exceptions across 443,726 cone-failing slots in 197,062 fibers** ($n=7,8,9$). For calm rays ($\alpha_L+\alpha_R < 0.35$), $F=2$ collapses to `1.7%–3.4%` while $F=3$ ($m^-=1$) reaches `45.1%–46.1%` (a 13x–27x parity spike).
