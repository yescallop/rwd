# Wave 8 Breakthroughs: Pure 1D `3H` Smirnov Reduction & Sharp Non-Simple Fiber Theorem ($d_{x \to y}(\sigma) \le n - 3$)

- **Status**: `PROVED-INFORMAL` (Sharp Non-Simple Fiber Bound for all $n \ge 5$; 10-line `(3,2,2)` `HB & HC` zero-sum anti-symmetry proof); `DEAD-END` (per-$\pi_R$ `one_short_rise`, negative-only `max(R)` at $n=6$, $Q_1$ at $n=7$) — Gemini 4 Neon, 2026-12-07

---

## 1. Three-Ray All-Depth: Pure 1D `3H` & Tri-Separated Smirnov Reduction

Exact 128-bit SA ($W = 10^{22}$) confirmed **0 violations** of `3H` ($H_A > 0 \land H_B > 0 \land H_C > 0$) across every separated, un-separated, and tri-separated regime tested:
- **Separated $(\star)$**: `(5,3,3)` `30/30`, `(4,3,3)` `114/120`, `(3,3,3)` `159/180`, `(6,4,3)` `60/60`, `(4,4,3)` `538/600`, `(4,4,4)` `2202/2800`.
- **Un-separated symmetric `3H`** ($N_{\mathrm{3H}}^{\mathrm{CCW}} \le \frac{|\mathrm{orbit}|}{n-1}$): `(2,2,2)` `24/24`, `(3,3,3)` `552/630`, `(4,3,3)` `1394/1680`, `(4,4,4)` `12364/16800`.
- **Tri-Separated Möbius Reduction (Smirnov Words)**: Contracting all collinear runs of $A, B, C$ gives
  $$N_{\mathrm{3H}}^{\mathrm{CCW}}(d,a,b) = \sum_{r,p,q \ge 1} \binom{d}{r}\binom{a}{p}\binom{b}{q} N_{\mathrm{3H}}^{\mathrm{tri\text{-}sep}}(r,p,q),$$
  with Möbius-inverted targets $U(r,p,q)$ ($\sum U(r,p,q) u^r v^p w^q = \frac{uvw(1+u)(1+v)(1+w)}{(1-uv-uw-vw-2uvw)^2}$). Zero violations up to `(4,4,4)` (`184/272`), exact at `(2,2,2)` (`4/4`), `(3,2,2)` (`6/6`), `(4,3,2)` (`12/12`).
- **2-Axis vs. 3-Axis**: At the boundary $r = a+b-1$, 2-axis `HB & HC` alone hits exact $M(a,b)$ up to `(7,4,4)` (`140/140`), proved in 10 lines for `(3,2,2)` via **cross-axis zero-sum anti-symmetry** $f_b(i,j,k) + f_c(i+1,1-j,1-k) \equiv 0$ + parity-decoupled perfect matching. In the interior `(3,3,3)`, all 2-axis pairs fail (`182 > 180`), so all 3 axes (`3H`) are genuinely needed.

---

## 2. General Planar Lists: Sharp Non-Simple Fiber Theorem & Path A/B Refutations

1. **Theorem (Sharp Non-Simple Fiber Bound, All $n \ge 5$, Arbitrary Planar Lists)**:
   For every generic planar step list $s$ ($n \ge 5$), every pair $x, y \in s$, and every non-simple $\sigma \notin S_{\mathrm{cyc}}(s_{xy})$, $d_{x \to y}(\sigma) \le n - 3$. Proved via Case 1 (chain self-intersection $\implies$ at most $j - i \le n - 3$ insertions split it) and Case 2 (parallelogram $\Pi = ABCD$ analysis reducing to Universal Fiber Dichotomy $d = 2$ or forcing $\pi_0, \pi_1$ both non-simple).
2. **Falsifications**:
   - Per-$\pi_R$ bound $\#\mathrm{simple}(\pi_R) \le 2m(m+1)$ fails on `one_short_rise` at $n = 7$ (`42 > 40`) and $n = 8$ (`62 > 60`).
   - 1D/2D orthogonal X-rays ($H_y$ and $H_x \land H_y$) exceed $2/(n-1)$ on 49–97% of random general depth-3 lists.
   - Negative-only $\max(R_{ab}, R_{bc}, R_{ac}) \ge 1$ fails at $n = 6$ (`20/21` on a depth-2 3-negative list, where positive merges give `8/7`), `both_ext_simple` capacity is negligible for $n \ge 7$, and 2-step blend $Q_1$ fails at $n = 7$ (`0.99537`).
