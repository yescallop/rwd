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

1. **Main target — exact $p(s) \le 2/(n-1)$ in the intermediate band** (`mainConjecture_iff_intermediate_depth`):
   $n \ge 7$ and closed Tukey depth $3 \le d \le \lfloor 30\sqrt{n\ln n}\rfloor$. Scalable all-$n$ arguments are top priority over case-by-case small-$n$ or fixed-$d$ analysis.
2. **Secondary — sharper uniform/low-depth bounds**:
   Tighten the barrier exponent/constant in `SpitzerBarrier`/`LowDepth`, push the high-depth threshold below $30\sqrt{n\ln n}$, or eliminate the $\ln d$ / $\ln n$ losses toward $O(1/n)$.
3. **Secondary — characterization of maximizers**:
   Determine whether $p(s) < 2/(n-1)$ holds strictly for all $n \ge 6$ at Tukey depth $\ge 2$ (see Remark 5.10 in `paper/rwd.tex`).

## 3. Known Barriers & Dead Ends

Do not spend cycles rediscovering these obstructions without a genuinely new mechanism:

- **Pure fiberwise downward-orbit charging fails at depth $3$**: Works at $d \in \{1, 2\}$, but at $n = 7, d = 3$ individual downward-chain orbits reach $42/120 > 40/120 = 2/(7-1)$ simple walks (Remark 5.10).
- **Scale-invariant local open-subchain crossings stall at $\Theta(\sqrt{n})$**: The multiscale zero-sum list in Remark 6.8 has Tukey depth $d$, yet deleting one giant step leaves an $(n-1)$-step open chain that is self-avoiding with probability $1 - O(d^2/n)$. Any bound beating $\sqrt{n}$ must use global closure.
- **Purely topological turning-number / bounded-window bounds fail**: Even combining turning number $\pm 1$ with simplicity of all cyclic windows of length $\le b$ leaves $\liminf > 0$ at depth $\Theta(\sqrt{n})$ (see [notes/2026-12-01-barriers-and-finite-exploration.md](2026-12-01-barriers-and-finite-exploration.md)), and fixed-vertex polygonalization bounds do not transfer when step order changes the vertex set.
- **Isolated 1D marked-seam counting cannot remove mark dependence**: A ternary 1D witness achieves probability $(u - 1)/(k - 1)$ on the isolated marked-seam event ([barriers note](2026-12-01-barriers-and-finite-exploration.md)), so pushing below $O(d \ln d \ln n / n)$ toward $O(1/n)$ needs additional 2D structure.
- **Brute-force finite-case enumeration ($n = 7, 8, 9$)**: Pure angular-relaxation bitmask search passes informally at $n = 7, 8$ (`106 ≤ 120`, `700 ≤ 720`), breaks down at $n = 9$ (`5130 > 5040`, see [barriers note](2026-12-01-barriers-and-finite-exploration.md)), and requires a Lean polygonal Hopf Umlaufsatz while not scaling to general $n$.
- **Superseded $O(d^3 \ln n / n)$ cyclic-shift argmax bound**: Strictly dominated by the supporting-chord + Bohnenblust–Spitzer barrier bounds now in `Rwd/LowDepth.lean`.

## 4. Research Log

Append concise one-line entries (newest first) for merged breakthroughs, open notes, reviews, or dead-end post-mortems:

| Date | Area | Status | Summary |
| :--- | :--- | :--- | :--- |
| 2026-12-01 | Low depth & asymptotics | `FORMALIZED` | Supporting chords + finite Bohnenblust–Spitzer + Beta–Binomial exposure barrier (`Rwd.SpitzerBarrier`, `Rwd.LowDepth`) settle $p^*(n) \to 0$ unconditionally. |
| 2026-12-01 | Obstructions & finite $n = 7, 8, 9$ | `DEAD-END` | Distilled bounded-window + turning-number obstruction, 1D marked-seam tightness, and $n = 7..9$ angular-relaxation post-mortem in [2026-12-01-barriers-and-finite-exploration.md](2026-12-01-barriers-and-finite-exploration.md). |
| 2026-12-01 | High depth ($d \ge 30\sqrt{n\ln n}$) | `FORMALIZED` | Universal $3$-step crossing lemma + sharp triple count + 3-block factorization confirm `MainConjecture` for $d \ge 30\sqrt{n\ln n}$ (`Rwd.HighDepth`). |
| 2026-12-01 | Depth $\le 2$ & $n \le 6$ | `FORMALIZED` | Half-plane bound, openness/LSC, $H$-periodic depth-$2$ charging, and $n \in \{3,4,5,6\}$ confirmations (`Rwd.HalfPlane`, `Rwd.DepthTwo`, `Rwd.SmallCases`). |
