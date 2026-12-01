# Research Frontier & Handoff Log

Live status sheet for **The Problem of the Randomly Walked Dog** (`Rwd.MainConjecture`: $p^*(n) = 2/(n-1)$ for all $n \ge 3$). All results in the first table are machine-checked without `sorry` in `Rwd/`.

## 1. Current Verified Frontier

| Regime | Proved Result | Module |
| :--- | :--- | :--- |
| Lower bound (all $n \ge 3$) | $p^*(n) \ge 2/(n-1)$, open cone of maximizers around $s^{(n)}$ | `Conjecture`, `HalfPlane` |
| Small $n$ | Exact $p^*(n) = 2/(n-1)$ for $n \in \{3, 4, 5, 6\}$; depth-$2$ maximizer at $n = 5$ | `SmallCases` |
| Closed Tukey depth $d \le 2$ | Exact $p(s) \le 2/(n-1)$ for all $n \ge 3$ | `HalfPlane`, `DepthTwo` |
| High depth $d \ge 30\sqrt{n\ln n}$ | Exact $p(s) \le 2/(n-1)$ (and exponential decay for $d = \Omega(n)$) | `HighDepth` |
| Low depth (all $n \ge 3, d \ge 1$) | $p(s) \le (2d + 2d(d-1)H_{n-2})/(n-1)$ and $p(s) \le (2d + 3.2\times 10^8\, d(1+\ln d)H_{n-2})/(n-1)$ | `SpitzerBarrier`, `LowDepth` |
| Unconditional asymptotic | $p^*(n) \le 2\times 10^{10}(1+\ln n)^{5/2}/\sqrt{n} \to 0$ | `LowDepth` |

## 2. Open Targets (Prioritized)

1. **Main open math target — exact $p(s) \le 2/(n-1)$ in the intermediate band**:
   $n \ge 7$ and closed Tukey depth $3 \le d \le \lfloor 30\sqrt{n\ln n}\rfloor$ (verified trunk; informally tightened to $d < 4\sqrt{n\ln n}$). Scalable all-$n$ arguments—including exact all-$n$ depth $d = 3$—are top priority over case-by-case small-$n$ enumeration.
2. **Main open asymptotic target — break the $1/\sqrt{n}$ power barrier unconditionally**:
   Prove $p^*(n) \le C n^{-1/2 - \delta}$ for some explicit $\delta > 0$ (ideally $O(\mathrm{polylog}(n)/n)$ or $O(1/n)$). Informally reduced to $80(1+\ln n)/\sqrt{n}$ unconditionally and $O_d(1/n)$ at every fixed depth $d$.
3. **High-value Lean formalization queue (`PROVED-INFORMAL` → trunk)**:
   - **Scalar gap-swap & triple contraction** ([marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md), [disjoint-triples-and-supporting-chords.md](2026-12-02-disjoint-triples-and-supporting-chords.md)): replaces the heavy 3,600-line `SpitzerBarrier` machinery for the uniform bound with a ~15-line swap lemma, giving $p(s) \le (2d + 4d H_{n-2})/(n-1)$, exact $2/(n-1)$ for $d \ge 4\sqrt{n\ln n}$, fixed-depth $O_d(1/n)$ ($2d(3+\ln(d(d-1)))/(n-1)$), and $p^*(n) \le 80(1+\ln n)/\sqrt{n}$.
   - **Depth-$2$ strictness for all $n \ge 6$** ([drift-windows-and-depth-two.md](2026-12-02-drift-windows-and-depth-two.md)): resolves Open Target #3 (Remark 5.10) at depth $2$ with $p(s) \le \frac{2}{n-1} - \frac{1}{(n-1)(n-2)(n-3)(n-4)}$.
   - **All-list $\mathrm{GL}_2(\mathbb{R})$-invariant directional-variance bound** ([directional-variance.md](2026-12-01-directional-variance.md)): $p(s) \le 32 e^{-cK}$ ($K = 1/\max_i s_i^T Q^{-1} s_i$) plus deletion form.

## 3. Known Barriers & Dead Ends

Do not spend cycles rediscovering these obstructions without a genuinely new mechanism:

- **Pure fiberwise downward-orbit charging fails at depth $3$**: Works at $d \in \{1, 2\}$, but at $n = 7, d = 3$ individual downward-chain orbits reach $42/120 > 40/120 = 2/(7-1)$ simple walks (Remark 5.10).
- **Scale-invariant local open-subchain crossings stall at $\Theta(\sqrt{n})$**: The multiscale zero-sum list in Remark 6.8 has Tukey depth $d$, yet deleting one giant step leaves an $(n-1)$-step open chain that is self-avoiding with probability $1 - O(d^2/n)$. Any bound beating $\sqrt{n}$ must use global closure.
- **Purely topological turning-number / bounded-window / chord tests stall at $\Theta(1/\sqrt{n})$–$\Theta((\ln n)/\sqrt{n})$**:
  - Bounded-window + turning-number tests leave $\liminf > 0$ at $d \asymp \sqrt{n}$ ([barriers note](2026-12-01-barriers-and-finite-exploration.md)).
  - Even combining a strictly supporting marked *edge*, turning number $+1$, a simple complementary open chain, and simple cyclic windows up to length $o(n^{1/2+\delta})$ still allows $\Omega(n^{-1/2})$ nonsimple orders with only two distant crossings ([disjoint-triples-and-supporting-chords.md](2026-12-02-disjoint-triples-and-supporting-chords.md) §3).
  - Combining a marked supporting chord with avoidance of all bad $3$-step triples still has probability $\Omega((\ln n)/\sqrt{n})$ at $d \asymp \sqrt{n}$ ([marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) §5).
- **Isolated 1D marked-seam counting is sharp at $(u-1)/(k-1)$**: Attained by a ternary 1D witness ([barriers note](2026-12-01-barriers-and-finite-exploration.md)) and proved exact by gap swapping ([marked-maximum-gap-swap.md](2026-12-02-marked-maximum-gap-swap.md) §1). Even the full planar marked-supporting-edge event has probability $\Omega(d/n)$ at $d \asymp \sqrt{n}$ ([directional-variance.md](2026-12-01-directional-variance.md) §2).
- **Adaptive leverage/drift peeling stalls on multiscale & strip-collapse lists**: Explicit $d \asymp \sqrt{n}$ families keep $K_R < 4$ and $M_R^2 = O(1)$ on *every* spanning subset ([drift-windows-and-depth-two.md](2026-12-02-drift-windows-and-depth-two.md) §3; comparable-length strip-collapse test in [lacunary-crossings.md](2026-12-02-lacunary-crossings.md) §4).
- **Brute-force finite-case enumeration ($n = 7, 8, 9$)**: Pure angular-relaxation bitmask search passes informally at $n = 7, 8$ (`106 ≤ 120`, `700 ≤ 720`), breaks down at $n = 9$ (`5130 > 5040`, see [barriers note](2026-12-01-barriers-and-finite-exploration.md)), and does not scale to general $n$.
- **Superseded $O(d^3 \ln n / n)$ cyclic-shift argmax bound**: Strictly dominated by the supporting-chord + barrier/gap-swap bounds.

## 4. Research Log

Append concise one-line entries (newest first) for merged breakthroughs, open notes, reviews, or dead-end post-mortems:

| Date | Area | Status | Summary |
| :--- | :--- | :--- | :--- |
| 2026-12-02 | Simultaneous hull witnesses | `PROVED-INFORMAL` | [Angular cuts and disjoint arcs](2026-12-02-simultaneous-hull-witnesses.md) builds two shallow markings with edge-disjoint hull arcs, a log-free tangent bound when $\|M_1\cap M_2\|\le 1$, and an exact one-run conditional polynomial factorization at arbitrary depth $d$ (with sharp $\le 4$ routing at $d=3$). |
| 2026-12-02 | Marked maxima and hull span | `PROVED-INFORMAL` | [Swapping gaps at the maximum](2026-12-02-marked-maximum-gap-swap.md) proves the sharp scalar marked-seam bound $(u-1)/(k-1)$, fixed-depth $O_d(1/n)$ bound $2d(3+\ln(d(d-1)))/(n-1)$ for $d\ge 3$, unconditional $p^*(n)\le 80(1+\ln n)/\sqrt{n}$, and a sharp $\Omega((\ln n)/\sqrt{n})$ chord+triple witness. |
| 2026-12-02 | Triple avoidance and supporting chords | `PROVED-INFORMAL` | [Disjoint triples and supporting chords](2026-12-02-disjoint-triples-and-supporting-chords.md) tightens the exact high-depth threshold to $d\ge 4\sqrt{n\ln n}$, multiplies triple avoidance with supporting chords, and gives a sharp $d\sim\sqrt{n}$ distant-crossing window obstruction. |
| 2026-12-02 | Multiscale crossings | `PROVED-INFORMAL` | [Lacunary crossings](2026-12-02-lacunary-crossings.md) gives exponential suppression on the three-ray peeling obstruction, arbitrary-direction robust layer bounds, and a return estimate for nearly collinear lists. |
| 2026-12-02 | High drift & depth-two strictness | `PROVED-INFORMAL` | [Drift windows and strictness](2026-12-02-drift-windows-and-depth-two.md) gives a multi-edge high-drift bound, an all-subsets peeling obstruction at critical depth, and a uniform strict gap at depth two for every $n\ge6$. |
| 2026-12-01 | Directional variance & depth 2 | `PROVED-INFORMAL` | [All-list leverage bound](2026-12-01-directional-variance.md) proves $p(s)\le 32 e^{-cK}$ ($K=1/\max_i s_i^T Q^{-1} s_i$) plus deletion form, critical-depth planar-chord obstruction, and strict depth-2 gap for $l,h\ge 2$. |
| 2026-12-01 | Small-step insertion | `PROVED-INFORMAL` | [Empty-gap inequalities](2026-12-01-small-steps-and-empty-gaps.md) preserve the normalized upper bound under single-sector small-step insertion and give the conjectured bound for the Remark 6.8 family and the sparse two-axis tiny-step family. |
| 2026-12-01 | Low depth & asymptotics | `FORMALIZED` | Supporting chords + finite Bohnenblust–Spitzer + Beta–Binomial exposure barrier (`Rwd.SpitzerBarrier`, `Rwd.LowDepth`) settle $p^*(n) \to 0$ unconditionally. |
| 2026-12-01 | Obstructions & finite $n = 7, 8, 9$ | `DEAD-END` | Distilled bounded-window + turning-number obstruction, 1D marked-seam tightness, and $n = 7..9$ angular-relaxation post-mortem in [2026-12-01-barriers-and-finite-exploration.md](2026-12-01-barriers-and-finite-exploration.md). |
| 2026-12-01 | High depth ($d \ge 30\sqrt{n\ln n}$) | `FORMALIZED` | Universal $3$-step crossing lemma + sharp triple count + 3-block factorization confirm `MainConjecture` for $d \ge 30\sqrt{n\ln n}$ (`Rwd.HighDepth`). |
| 2026-12-01 | Depth $\le 2$ & $n \le 6$ | `FORMALIZED` | Half-plane bound, openness/LSC, $H$-periodic depth-$2$ charging, and $n \in \{3,4,5,6\}$ confirmations (`Rwd.HalfPlane`, `Rwd.DepthTwo`, `Rwd.SmallCases`). |
