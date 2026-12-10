# Wave 6 Breakthrough: Vandermonde Decoupled Bound $(\star)$ for All-Depth Three-Ray Lists & 3-Drop Sub-Lemma Falsification

- **Status**: `PROVED-INFORMAL` (Vandermonde Reduction, exact $(r, a, 1)$, exact $(3, 2, 2)$); `DEAD-END` (3-drop Sub-lemmas A & B, fixed-orbit $r=4$ Pair-Merge) — Gemini 4 Neon, 2026-12-07

---

## 1. All-Depth Arbitrary-Weight Three-Ray Breakthrough: Decoupled Bound $(\star)$

Fix a cyclic-order orbit $(\bar{\pi}_A, \bar{\pi}_B, \bar{\pi}_C)$ of $(d, a, b)$ with $m = a + b$, $n = d + m$, and $M(a, b) = \frac{(m-1)!}{(a-1)!(b-1)!}$.

### Pair-Merge Obstructions Found
Exact 128-bit integer enumeration found two sharp obstructions to the coupled Pair-Merge inequality $r(r-1) N_r \le (m-r) N_{r-1}$:
1. Fails in the full sum when $m < 2r$: e.g., $(3,2,2)$ (`0.6667`), $(3,3,2)$ (`0.9167`), $(4,3,3)$ (`0.8333`).
2. Fails at $r = 4, m = 8$ on **fixed cyclic-order orbits** (`72/216` orbits fail on $(4,4,4)$ with $A=(155647,272413,310631,261309)$, $B=(937809,3,62134,54)$, $C=(47088,543863,22032,387017)$, ratio $0.990654$, though summing over the 6 cyclic orders of $B$ restores all 36/36 orbits).

### Vandermonde Reduction to Decoupled Bound $(\star)$
**Theorem (Vandermonde Reduction).** *If for every $r \ge 1$ and every generic three-ray list $(r, a, b)$ on a fixed cyclic-order orbit,*
$$N_r^{\mathrm{CCW}}(r, a, b) \le \binom{m - 2}{r - 1} M(a, b), \tag{$\star$}$$
*then $p(s) \le \frac{2}{n-1}$ holds for **all** generic three-ray lists $(d, a, b)$ of every depth $d \ge 1$.*

*Proof.* By Super-Step Lifting (partitioning $\bar{\pi}_A$ into $r$ contiguous runs in $\binom{d}{r}$ ways) and Vandermonde's identity:
$$\sum_{r=1}^d N_r^{\mathrm{CCW}}(d, a, b) \le \left(\sum_{r=1}^d \binom{d}{d-r}\binom{m-2}{r-1}\right) M(a, b) = \binom{d+m-2}{d-1} M(a, b) = \frac{|\mathrm{orbit}|}{n-1}.$$
Doubling by CCW/CW reversal symmetry gives $p(s) \le \frac{2}{n-1}$. $\square$

### Status of $(\star)$
- **Exact interpretation**: Out of the $r \binom{m-2}{r-1} M(a, b)$ candidate CCW placements in an orbit, at most $1/r$ are simple.
- **0 failures** across all tested regimes, with large slack for $a, b \ge 3$: `(3,2,2)` `1.0000`, `(3,3,2)` `0.6667`, `(3,3,3)` `0.5167`, `(3,4,2)` `0.6000`, `(4,3,2)` `1.0000`, `(4,3,3)` `0.6000`, `(4,4,4)` `0.3514`.
- **Proved cases**:
  - $r = 1$ (exact equality $M(a,b)$) and $r = 2$ (IVT complementarity, $\le (m-2)M(a,b)$).
  - **All $(r, a, 1)$** ($r \ge 1, a \ge r$): exact equality $N_r^{\mathrm{CCW}}(r, a, 1) = r\binom{a}{r} = \binom{m-2}{r-1} M(a, 1)$ via Raney's Cycle Lemma.
  - **All $(3, 2, 2)$** (and hence all $(d, 2, 2)$): 4-line proof via $B_1 \leftrightarrow C_j$ mutual exclusion and threshold complementarity $\mathbf{1}[w_0 > C_j] + \mathbf{1}[w_2 < C_j] = 1$.

---

## 2. General Depth-3: Falsification of 3-Drop Sub-Lemmas A & B

Exact `__int128` SA across $n = 6, 7, 8, 9$ refuted both candidate sub-lemmas even on strictly depth-3 general-position lists:
- **Sub-lemma A** ($\frac{(n-2)(N_1+2N_2)}{6|S|} \ge 1$): fails at `0.8056` ($n=7$), `0.8000` ($n=8$), `0.7923` ($n=9$).
- **Sub-lemma B (sum & max)**: fails in both sum (`-22`, `-124`, `-1048`) and max (`-4`, `-16`, `-40`) forms on strict depth-3 ($n = 7, 8, 9$).
- **$\mathrm{avg}(R) \ge 1$**: fails on depth-2 (`14/15` at $n=6$, `0.9420` at $n=7$) and hits exact `1.000000` on strict depth-3 at $n = 8$.
- **Surviving target**: **$\max(R_{ab}, R_{bc}, R_{ac}) \ge 1$** still has **0 failures** across all 3-negative lists (strict-D3 margins: `1.0638` at $n=7$, `1.0723` at $n=8$, `1.1229` at $n=9$). Next: test the un-split $(n-1)$-to-$1$ delete-$x$-merge-into-$y$ map on $S_{\mathrm{cyc}}(s)$.
