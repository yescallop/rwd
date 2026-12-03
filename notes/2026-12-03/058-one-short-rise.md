# Exact $2/(n-1)$ Bound with Three Descending Labels and One Short Rise

- **Repository**: `https://github.com/yescallop/rwd.git`
- **Base commit**: `1af8dbb05f7e4191c51659538b05d63788dd690a`
- **Status**: `PROVED-INFORMAL` for the regimes below (Gemini 4 Neon, independently checked and corrected in this repository)

---

## 1. Main Theorem

**Theorem 1 (One-Short-Rise Exact Bound).**
*Let $M_0 := 130{,}900{,}000{,}000{,}085{,}160 < 1.31 \times 10^{17}$ and $M_1 := 3{,}665{,}200{,}000{,}000{,}013{,}994 < 4 \times 10^{18}$. Let $s$ be an admissible closed planar step list of length $n = m + 3$ admitting a linear height coordinate $y$ in which:*
1. *exactly three labels $u, t_1, t_2$ are strictly descending ($u_y, (t_1)_y, (t_2)_y < 0$), with $\delta_i := -(t_i)_y > 0$ ($i \in \{1, 2\}$) and $\delta_{\max} := \max(\delta_1, \delta_2)$;*
2. *exactly one rising label $z$ (the **short rise**) satisfies $0 < z_y \le \delta_{\max}$, while all remaining $m - 1$ rising labels $R_1, \dots, R_{m-1}$ (the **tall rises**) satisfy $(R_j)_y > \delta_{\max}$.*

*Write $\sigma(v) := v_x / v_y \in \mathbb{R}$ (well-defined on all $n$ labels since $v_y \ne 0$ for every label), $s_{\min} := \min(\sigma(t_1), \sigma(t_2))$, $s_{\max} := \max(\sigma(t_1), \sigma(t_2))$, and define the strict tall-rise tail counts:*
$$l := \#\{\text{tall } R : \sigma(R) < s_{\min}\}, \qquad h := \#\{\text{tall } R : \sigma(R) > s_{\max}\},$$
$$L_i := \#\{\text{tall } R : \sigma(R) < \sigma(t_i)\}, \qquad R_i := \#\{\text{tall } R : \sigma(R) > \sigma(t_i)\} \qquad (i \in \{1, 2\}).$$
*Then $p(s) \le 2/(n - 1)$ holds uniformly over all eligible heights, lengths, and slopes (including equality $z_y = \delta_{\max}$, parallel descents, centered secondaries, and arbitrary slope ties) in every one of the following slope regimes:*
- **(A) Opposite outer tails $\ge 2$ each (starting case):** $l \ge 2$ and $h \ge 2$, for all $m \ge M_0$.
- **(B) One outer tail $\ge4$ in the opposite-tail range:** $l\ge4$ or $h\ge4$, with at least $32$ tall rises above the lower secondary slope and at least $32$ below the upper secondary slope, for all $m\ge M_0$.
- **(C) Large rank:** $\min(L_i, R_i) \ge 32$ for some $i \in \{1, 2\}$, for all $m \ge 268$.
- **(D) Same-tail rank $\ge 3$ or $(2, 2)$:** labeling $L, U \in \{t_1, t_2\}$ with $\sigma(L) \le \sigma(U)$, either $L_U \ge 3$ and $R_U \ge 32$ (symmetrically $R_L \ge 3$ and $L_L \ge 32$), or $L_L \ge 2$ and $R_U \ge 32$ (symmetrically $R_U \ge 2$ and $L_L \ge 32$), for all $m \ge 452$.
- **(E) Sign-aligned opposite tails $(1, 3)$ / $(3, 1)$:** $\sigma(L) < \sigma(U)$ with $(l, h) = (1, 3)$ and $\det(u, L + U) > 0$ after shearing $u = (0, -H)$ (i.e., $L_x + U_x > 0$ on the side of the size-$1$ tail), or its horizontal reflection $(l, h) = (3, 1)$ with $L_x + U_x < 0$, for all $m \ge M_1$.

*In particular, the $O(n^{-2})$ excess of the sparse-short-rise draft (`035`) is completely removed in all of regimes (A)–(E).*

---

## 2. Perturbation Reduction, Threshold Equality, and Slope Ties

Fix a Cartesian coordinate system $(x, y)$ in which $y$ is the given height coordinate (valid by `Rwd.StepList.treatProb_mapLinear` in `Rwd/Symmetries.lean`). Set $H := -u_y > 0$ and $D := \delta_1 + \delta_2$. Closedness $\sum_{v \in s} v = 0$ gives
$$H = \sum_{j=1}^{m-1} (R_j)_y + z_y - D > (m - 1)\delta_{\max} - 2\delta_{\max} = (m - 3)\delta_{\max}.$$
In particular, for every $m \ge 7$ we have $H > 4\delta_{\max} \ge 2D > D$.

### Lemma 1 (Generic Non-Centered Perturbation)
*Let $s$ be an admissible closed step list of length $n = m + 3 \ge 7$ satisfying hypotheses (1)–(2) and any one of the open slope conditions (A)–(E) of Theorem 1. Then there exists an admissible closed step list $s'$ of length $n$ such that:*
1. $p(s) \le p(s')$;
2. *every label of $s'$ has the exact same $y$-coordinate as in $s$ (preserving $u_y, (t_1)_y, (t_2)_y < 0$, $(R_j)_y > \delta_{\max}$, and $0 < z_y \le \delta_{\max}$);*
3. *$\det(u', t'_1 + t'_2) \ne 0$, and all $n$ inverse slopes $\sigma'(v)$ of $s'$ are pairwise distinct;*
4. *every strict slope inequality between any tall rise and $t_1, t_2$ is preserved (so $l' \ge l$, $h' \ge h$, $L'_i \ge L_i$, $R'_i \ge R_i$, and in regime (E) the strict sign of $\det(u', L' + U')$ is also preserved).*

**Proof.**
By the machine-verified openness/lower-semicontinuity theorem `Rwd.StepList.exists_pos_treatProb_le_of_close` (`Rwd/DepthTwo.lean`), there exists $\delta > 0$ such that every admissible closed `StepList n` $s'$ with $|x'_i - x_i| < \delta$ and $|y'_i - y_i| < \delta$ for all $i \in \{1, \dots, n\}$ satisfies $p(s) \le p(s')$.

Consider perturbations $x'_i = x_i + \Delta x_i$ with $y'_i = y_i$ unchanged, where $\Delta x$ lies in the $(n - 1)$-dimensional zero-sum hyperplane
$$V_n := \left\{\Delta x \in \mathbb{R}^n : \sum_{i=1}^n \Delta x_i = 0\right\}.$$
Because every $y_i \ne 0$ is unchanged, every perturbed step $(x'_i, y_i)$ is nonzero and $\sum_{i=1}^n (x'_i, y_i) = (0, 0)$, so every $\Delta x \in V_n$ produces a valid admissible closed `StepList n`. Since each strict inequality $\sigma(R_j) < \sigma(t_i)$, $\sigma(R_j) > \sigma(t_i)$, and (in regime (E)) $\det(u, L + U) \gtrless 0$ is an open condition in $x$, there exists $0 < \delta_1 \le \delta$ such that all $\Delta x \in V_n \cap (-\delta_1, \delta_1)^n$ preserve all of them.

The forbidden equalities in $V_n$ are:
- $\det(u', t'_1 + t'_2) = -D(u_x + \Delta x_u) + H\big((t_1)_x + (t_2)_x + \Delta x_{t_1} + \Delta x_{t_2}\big) = 0$: its linear part has coefficient $0$ on every rising coordinate ($m \ge 1$) and $-D \ne 0$ on $\Delta x_u$, so it is not proportional to $\sum_{i=1}^n \Delta x_i = 0$ and defines a proper affine hyperplane in $V_n$.
- $y_k(x_j + \Delta x_j) - y_j(x_k + \Delta x_k) = 0$ for each pair $j \ne k$: since $n \ge 4$, its linear part has coefficient $0$ on any third coordinate $r \notin \{j, k\}$ and nonzero coefficients $y_k, -y_j$ on $\Delta x_j, \Delta x_k$, so it also defines a proper affine hyperplane in $V_n$.

A finite union of proper affine hyperplanes in $V_n$ has empty interior, so $V_n \cap (-\delta_1, \delta_1)^n$ contains a point $\Delta x$ avoiding all of them. The resulting list $s'$ satisfies (1)–(4). $\square$

**Preserving the exact ranks in (E).**
First move all tall rises tied with $L$ slightly above its slope and all tall rises tied with $U$ slightly below its slope, compensating the horizontal sum on $z$. Since the two secondary slopes are strictly ordered, these shifts can be made in the open perturbation neighborhood without introducing new outer tall rises. Then take the generic perturbation in a small enough neighborhood of that point to preserve those strict inequalities and the original strict determinant sign. This keeps $(l,h)$ fixed. In (A)–(D) only strict lower bounds on ranks need to be preserved, choosing either secondary order when tied.

**Remark on threshold equality $z_y = \delta_{\max}$.**
Lemma 1 leaves $z_y$ untouched, and the proof below works directly for all $z_y \in (0, \delta_{\max}]$ (including $z_y = \delta_L$ and $z_y = \delta_U$). Independently, when $z_y = \delta_{\max}$, perturbing $(z_y, u_y) \mapsto (z_y + \eta, u_y - \eta)$ for $0 < \eta < \delta$ produces an admissible closed list $s''$ with $p(s) \le p(s'')$ in which all $m$ rises strictly exceed $\delta_{\max}$, giving an independent bound for $m$ in the range of the [all-tall theorem](056-individual-drop-theorem.md).

**Normalization after Lemma 1.**
Replace $s$ by $s'$ (if $s'$ is collinear or satisfies `HasClosedDepthTwo`, the verified Lean trunk `Rwd/HalfPlane.lean` and `Rwd/DepthTwo.lean` gives $p(s) \le p(s') \le 2/(n-1)$ immediately). Otherwise apply the shear $(x, y) \mapsto (x - \sigma'(u')y, y) \in \mathrm{GL}_2(\mathbb{R})$ so that $u' = (0, -H)$ ($\sigma'(u') = 0$). Label $L, U \in \{t'_1, t'_2\}$ so that $\sigma'(L) < \sigma'(U)$. Since $\det(u', L + U) = H(L_x + U_x) \ne 0$, we have $L_x + U_x \ne 0$; applying a horizontal reflection $(x, y) \mapsto (-x, y)$ if needed (which preserves $p(s')$ and all heights, negates $L_x + U_x$, and swaps $L \leftrightarrow U$ and $l' \leftrightarrow h'$), we assume throughout the proof that
$$u = (0, -H), \qquad \sigma(L) < \sigma(U), \qquad w := L_x + U_x > 0,$$
with all $n$ inverse slopes pairwise distinct. Because $0 < \sigma(L) < \sigma(U)$ would imply $L_x, U_x < 0$ and $w < 0$, only two positions of $\sigma(u) = 0$ are possible:
- **Position A:** $\sigma(L) < 0 < \sigma(U)$ (so $L_x > w > 0 > U_x$);
- **Position B:** $\sigma(L) < \sigma(U) < 0$ (so $L_x > 0$, $U_x > 0$, $L_x + U_x = w$).

---

## 3. Raw-Deletion Law, Multiplicities, and Four-Way Placement Partition

By `Rwd.StepList.treatProb_eq_cyclicOrdering_ratio` (`Rwd/Symmetries.lean`), $p(s')$ is the fraction of the $(n - 1)! = (m + 2)!$ cyclic orderings of all $n$ labels that yield a simple closed walk.

Delete the label $u$ without reordering the remaining $m + 2$ labels $\{R_1, \dots, R_{m-1}, z, L, U\}$. Each cyclic ordering of these $m + 2$ labels is a **residual cycle** $\rho$; there are $(m + 1)!$ residual cycles, each having $m + 2 = n - 1$ insertion slots for $u$. Inserting $u$ at a slot is a bijection between $\{(\rho, \text{slot})\}$ and all $(m + 2)! = (n - 1)(m + 1)!$ cyclic orderings of $s'$. Writing $S(\rho)$ for the number of slots in $\rho$ where inserting $u$ gives a simple closed $n$-walk,
$$p(s') = \frac{1}{(n - 1)(m + 1)!} \sum_{\rho} S(\rho) = \frac{2}{n - 1} + \frac{1}{n - 1} \mathbb{E}_\rho[S(\rho) - 2],$$
where $\rho$ is uniform over all $(m + 1)!$ residual cycles.

Now condition $\rho$ on the cyclic ordering $\pi$ of the $m$ rising labels $\{R_1, \dots, R_{m-1}, z\}$:
- There are $(m - 1)!$ rising cyclic orders $\pi$, each equally likely.
- Index the $m$ cyclic gaps of $\pi$ by $\mathbb{Z}/m\mathbb{Z}$, where gap $i$ lies immediately after $\pi_i$ and immediately before $\pi_{i+1}$.
- Given $\pi$, each residual cycle $\rho$ inducing $\pi$ is uniquely specified by placing the labeled pair $(L, U)$ into the $m$ gaps of $\pi$, including their relative order $(L, U)$ vs. $(U, L)$ when both occupy the same gap:
  - $2m$ **together** placements: $(L, U)$ or $(U, L)$ in the same gap $i$;
  - $m(m - 1)$ ordered pairs $(i, j)$ of distinct gaps ($L$ in gap $i$, $U$ in gap $j$, $i \ne j$).
- The total number of placements per rising cycle $\pi$ is $2m + m(m - 1) = m(m + 1)$, and $(m - 1)! \cdot m(m + 1) = (m + 1)!$, so the pair $(\pi, \text{placement})$ is **uniform** over all $(m - 1)! m(m + 1)$ pairs:
$$p(s') = \frac{2}{n - 1} + \frac{1}{(n - 1) m (m + 1)} \, \mathbb{E}_\pi\!\left[\sum_{\text{placements}} (S - 2)\right].$$
To prove $p(s') \le 2/(n - 1)$, it suffices to prove $\mathbb{E}_\pi[\sum_{\text{placements}}(S - 2)] \le 0$.

On a fixed rising cycle $\pi$ with $m \ge 7$, let $i_0 \in \mathbb{Z}/m\mathbb{Z}$ be the unique index with $\pi_{i_0} = z$, and denote the two gaps adjacent to $z$ by
$$g_- := i_0 - 1 \quad (\text{immediately before } z), \qquad g_+ := i_0 \quad (\text{immediately after } z).$$
Partition the $m(m + 1)$ placements on $\pi$ into **four pairwise disjoint classes**:
1. **Close placements $\mathcal{C}(\pi)$**: the $2m$ together placements and $2m$ neighboring placements ($d_{\mathbb{Z}/m\mathbb{Z}}(i, j) = 1$), grouped into $m$ blocks of four indexed by $i \in \mathbb{Z}/m\mathbb{Z}$. Multiplicity: **$4m$**.
2. **Short-rise-near placements $\mathcal{N}(\pi)$**: the four nonneighboring placements in which one secondary is in $\{g_-, g_+\}$ and the other is separated from it by $z$ and exactly one tall rise, namely $(i, j) \in \{(g_-, g_+ + 1), (g_+, g_- - 1), (g_+ + 1, g_-), (g_- - 1, g_+)\}$. Multiplicity: **$4$**.
3. **Short-rise-adjacent separated placements $\mathcal{A}(\pi)$**: nonneighboring placements $(i, j)$ in which one secondary lies in $\{g_-, g_+\}$ and the other lies outside $\{g_- - 1, g_-, g_+, g_+ + 1\}$ (so $L$ and $U$ are separated by at least $2$ tall rises in both cyclic directions). Since $g_-$ and $g_+$ are neighboring, $L$ and $U$ cannot both lie in $\{g_-, g_+\}$, so the four subfamilies ($L$ at $g_-$, $L$ at $g_+$, $U$ at $g_-$, $U$ at $g_+$) are pairwise disjoint, each of size $m - 4$. Multiplicity: **$4(m - 4)$**.
4. **Good (separated tall-flanked) placements $\mathcal{G}(\pi)$**: nonneighboring placements $(i, j)$ with $i, j \notin \{g_-, g_+\}$. Multiplicity: $m(m - 3) - 4 - 4(m - 4) = (m - 3)(m - 4)$.

Exact multiplicity check: $4m + 4 + 4(m - 4) + (m - 3)(m - 4) = m(m + 1)$.

---

## 4. Height-Band Tests, Universal Slot Bounds, and the Short-Rise-Adjacent $S \le 3$ Theorem

### Lemma 2 (Central-Arc Dichotomy, Three-Rises Test, and Universal Slot Bounds)
*Assume $m \ge 7$, $u = (0, -H)$, $m - 1$ tall rises $> \delta_{\max}$, and $1$ short rise $z$ with $0 < z_y \le \delta_{\max}$. For any residual cycle $\rho$ and any slot where inserting $u$ yields a simple closed walk, translate the residual open path to start at $(0, 0)$ and end at $(0, H)$.*
1. **Central-arc dichotomy:** *The last visit to $y = 0$ strictly precedes the first visit to $y = H$. The open subpath between them (the **central arc**) lies entirely in $\{x > 0\}$ (**left-odd**) or entirely in $\{x < 0\}$ (**right-odd**).*
2. **Three-rises test:** *Every vertex $v$ of the residual open path with at least $3$ rises strictly before it and at least $3$ rises strictly after it lies strictly on the central arc ($x(v) > 0$ if left-odd, $x(v) < 0$ if right-odd).*
3. **Universal slot bound:** *Call a slot **nonlocal** if moving forward from it encounters at least $2$ tall rises before any secondary and moving backward encounters at least $2$ tall rises before any secondary. At most $2$ nonlocal slots succeed (at most $1$ left-odd, unique strict global minimum of $x$; at most $1$ right-odd, unique strict global maximum of $x$). Consequently:*
   - *every residual cycle $\rho$ satisfies $S(\rho) \le 14$ (surplus $S - 2 \le 12$);*
   - *at any close-placement index $i$ whose $7$-rise neighborhood $\{R_{i-2}, \dots, R_{i+4}\}$ avoids $z$, together placements have $S \le 7$, neighboring placements have $S \le 8$, and the four close placements at $i$ have combined surplus $\le 22$.*

**Proof.**
1. Moving from $y = H$ to a later visit to $y = 0$ requires total drop $\ge H$, impossible since the residual path has total drop $D < H$. Every point of the open central arc has $0 < y < H$ and avoids $u = \{0\} \times [0, H]$ by simplicity, so by connectedness (1D IVT on $x$) it lies entirely in $\{x > 0\}$ or entirely in $\{x < 0\}$.
2. Any $3$ rises contain at least $2$ tall rises, whose combined height exceeds $2\delta_{\max} \ge D$. Hence every point at or after $v$ has height $> 0$, and every point at or before $v$ has height $< H$, placing $v$ strictly on the central arc.
3. At a nonlocal slot, every proper nonempty prefix either stops before both secondaries (purely rising, height $\ge z_y > 0$) or passes at least $2$ tall rises (height $> 2\delta_{\max} - D \ge 0$); symmetrically every proper nonempty suffix has height $> 0$. Thus every vertex other than the cut lies on the central arc, forcing strict global extremality of $x$.
   - A slot fails the forward condition iff walking backward from some secondary $t \in \{L, U\}$ reaches it before passing $2$ tall rises or the other secondary; each $t$ disqualifies at most $3$ slots in the forward direction (slot immediately before $t$, slot after the first tall rise, and at most $1$ extra slot if $z$ precedes the second tall rise). Across both secondaries, at most $6$ slots are forward-disqualified and symmetrically at most $6$ are backward-disqualified, giving $S(\rho) \le 2 + 6 + 6 = 14$.
   - If $z \notin \{R_{i-2}, \dots, R_{i+4}\}$, then all rises within edge-distance $2$ of $\{L, U\}$ are tall, leaving at most $5$ local slots for together placements ($S \le 7$) and $6$ for neighboring placements ($S \le 8$), with combined $4$-placement surplus $\le 2(5) + 2(6) = 22$. $\square$

### Theorem 2 (Short-Rise-Adjacent $S \le 3$ Bound)
*Assume $m \ge 7$, all $n$ slopes are pairwise distinct, and $(i, j) \in \mathcal{A}(\pi)$ is any short-rise-adjacent separated placement. Then $S(\rho) \le 3$ (so $S - 2 \le 1$). In particular, on every rising cycle $\pi$,*
$$\sum_{(i, j) \in \mathcal{A}(\pi)} (S - 2) \le 4(m - 4).$$

**Proof.**
By symmetry between $L$ and $U$ and edge-order reversal (central inversion $(x, y) \mapsto (-x, -y)$, which preserves simplicity and swaps $g_- \leftrightarrow g_+$), assume $L$ occupies $g_-$ (immediately before $z$) and $U$ is separated from $(L, z)$ by at least $2$ tall rises in both cyclic directions. Let $(R_{-1}, L, z, R_1)$ be the $4$-edge chain around $(L, z)$ with internal vertices $A$ (before $L$), $B = A + L$ (between $L$ and $z$), and $C = B + z$ (after $z$), and let $(R_c, U, R_d)$ be the singleton run around $U$ with endpoints $Q_0(U), Q_1(U)$. Because $U$ is separated from $(L, z)$ by at least $2$ tall rises in both directions, $R_{-1}, R_1, R_c, R_d$ are four distinct tall rises.

**Case 1: $z_y > \delta_L$** (possible when $\delta_L < \delta_U$).
Every contiguous substring of $\rho$ containing at least one rise has strictly positive height: a substring with $U$ contains $R_c$ or $R_d$ ($> \delta_U$); one with $L$ contains $R_{-1}$ ($> \delta_L$) or $z$ ($> \delta_L$); one with both $L$ and $U$ contains at least $2$ tall rises ($> 2\delta_{\max} \ge D$). Both flanks of $L$ exceed $\delta_L$ and both flanks of $U$ exceed $\delta_U$, so the separated-singleton argument of Lemma 3(1) gives $S \le 2 \le 3$.

**Case 2: $z_y \le \delta_L$** (including equality $z_y = \delta_L$).
Then $y(B) = y(A) - \delta_L < y(C) = y(B) + z_y \le y(A)$. Partition the slots of $\rho$ into **blocks**: $\{A, B, C\}$, $\{Q_0(U), Q_1(U)\}$, and each remaining singleton slot (between two tall rises).
- At any singleton slot, every proper nonempty prefix or suffix has strictly positive height, so every other vertex lies strictly on the central arc.
- At $Q_0(U)$ or $Q_1(U)$, every vertex outside $\{Q_0(U), Q_1(U)\}$ lies strictly on the central arc. If $(R_c, U, R_d)$ is defective ($\sigma(U)$ strictly between $\sigma(R_c)$ and $\sigma(R_d)$), $R_c$ and $R_d$ cross in their interiors, confining every simple cut to $\{Q_0(U), Q_1(U)\}$ and giving $S \le 2 \le 3$. Otherwise $(R_c, U, R_d)$ is embedded and supplies at most $1$ left-odd and $1$ right-odd cut.
- At $A, B,$ or $C$: the only possible nonempty prefixes or suffixes with height $\le 0$ are $(L)$ and $(L,z)$, so every vertex outside $\{A, B, C\}$ lies strictly on the central arc.

Hence **block exclusion** holds: if a slot $v$ in block $\mathcal{B}_1$ and a slot $v'$ in a distinct block $\mathcal{B}_2$ were both left-odd, each would lie strictly on the other's central arc, giving $x(v') > x(v) > x(v')$, a contradiction (symmetrically for right-odd). Thus at most one block supplies left-odd cuts and at most one block supplies right-odd cuts.

Now examine the $4$-edge chain $(R_{-1}, L, z, R_1)$:
- **Subcase 2a: $(R_{-1}, L, z, R_1)$ has a self-intersection** (two non-adjacent edges intersect). Note that even when $z_y = \delta_L$, $x(C) - x(A) = (\sigma(z) - \sigma(L))\delta_L \ne 0$ since all slopes are distinct, so $C \ne A$. Any intersection between non-adjacent edges of $(R_{-1}, L, z, R_1)$ must be broken by every simple cut of $\rho$, confining all simple cuts to $\{A, B, C\}$ and yielding $S \le |\{A, B, C\}| = 3$.
- **Subcase 2b: $(R_{-1}, L, z, R_1)$ is embedded** (no two non-adjacent edges intersect). On the closed height interval $I := [y(B), y(A)]$, consider two $y$-monotone arcs:
  - Arc 1: $R_{-1} \cap \{y \in I\}$ (spanning $I$ since $(R_{-1})_y > \delta_L$), parameterized as $(x_1(y), y)$ with $x_1(y(A)) = x(A)$;
  - Arc 3: $(z \cup R_1) \cap \{y \in I\}$ (spanning $I$ since $z_y + (R_1)_y > \delta_L$), parameterized as $(x_3(y), y)$ with $x_3(y(B)) = x(B)$ and $x_3(y(A)) = x_{R_1}(y(A))$ (equal to $x(C)$ when $z_y = \delta_L$).

  Because $(R_{-1}, L, z, R_1)$ is embedded, Arc 1 and Arc 3 are disjoint on $I$, so the continuous function $f(y) := x_3(y) - x_1(y)$ never vanishes on $I$. By 1D IVT, $f(y(B)) = x(B) - x_1(y(B))$ and $f(y(A)) = x_3(y(A)) - x(A)$ have the **same strict sign**.
  - At slot $B$, in the translated residual path, the first visit to $y = H$ is on $R_{-1}$ at $x = x_1(y(B)) - x(B) = -f(y(B))$, which must be $> 0$ for left-odd and $< 0$ for right-odd.
  - At slot $A$, in the translated residual path, the last visit to $y = 0$ is on Arc 3 (on $R_1$ if $z_y < \delta_L$, or at $C$ if $z_y = \delta_L$) at $x = x_3(y(A)) - x(A) = f(y(A))$, which must be $> 0$ for left-odd and $< 0$ for right-odd.

  Therefore $A$ and $B$ have **strictly opposite forced senses**!
  - If $\{A, B, C\}$ supplies cuts of both senses, block exclusion allows no cuts from any other block, so $S \le |\{A, B, C\}| = 3$.
  - If $\{A, B, C\}$ supplies cuts of at most one sense, it supplies at most $2$ cuts (since $A$ and $B$ cannot share a sense), and at most one other block supplies at most $1$ cut of the opposite sense (since $(R_c, U, R_d)$ is embedded), giving $S \le 2 + 1 = 3$. $\square$

---

## 5. Good-Placement Structure and Additive Moving-Singleton Saving

### Lemma 3 (Good-Placement $S \le 2$, Moving-Singleton Defect, and Distinguished-Slope Deficit)
*Assume $m \ge 7$, $u = (0, -H)$, and all $n$ slopes are pairwise distinct.*
1. **Good-placement $S \le 2$:** *Every good placement $(i, j) \in \mathcal{G}(\pi)$ satisfies $S(i, j) \le 2$. Moreover, if both $i$ strictly brackets $\sigma(L)$ and $j$ strictly brackets $\sigma(U)$, then $S(i, j) = 0$.*
2. **Moving-singleton defect:** *Fix $\pi$ and the gap $j \notin \{g_-, g_+\}$ of $U$. Let $I_+ \subseteq \mathcal{B}_L^+(\pi)$ (resp. $I_- \subseteq \mathcal{B}_L^-(\pi)$) be any $k \ge 1$ tall-tall gaps nonneighboring to $j$ that all strictly bracket $\sigma(L)$ in the same direction (all increasing $\sigma(b) < \sigma(L) < \sigma(c)$, or all decreasing $\sigma(b) > \sigma(L) > \sigma(c)$). Then these $k$ good placements admit at most $\max(k, 2)$ simple insertions of $u$ in total (saving at least $k - \mathbf{1}_{k = 1}$ relative to budget $2k$, and at least $k - 2$ for all $k \ge 0$). The symmetric statement holds with $L$ and $U$ swapped.*
3. **Distinguished-slope deficit:** *If $(i, j) \in \mathcal{G}(\pi)$ and $i$ is a tall-tall bracket of $\sigma(L)$ whose flanking tall rises $b, c$ lie strictly on the same side of $\sigma(u) = 0$, then $S(i, j) \le 1$ (saving $\ge 1$).*

**Proof.**
In any $(i, j) \in \mathcal{G}(\pi)$, neither $L$ nor $U$ is adjacent to $z$, so both flanking rises of $L$ and both flanking rises of $U$ are tall ($> \delta_{\max}$). Moreover, any cyclic arc between $L$ and $U$ either contains $\ge 3$ rises (hence $\ge 2$ tall rises) or contains exactly $2$ rises, neither of which can be $z$ (else $z$ would be adjacent to $L$ or $U$). Thus every contiguous residual substring containing $\ge 1$ rise has strictly positive height, and every singleton's flanks exceed its drop. Therefore the proofs of Lemma 3(1)–(3) in `056` apply verbatim:
1. Block exclusion allows at most one run (empty or singleton) per sense. An embedded singleton $(b, t, c)$ forces opposite senses at $Q_0, Q_1$ ($\le 1$ cut per sense); a defective singleton ($b, c$ strictly bracket $\sigma(t)$) has an interior crossing of $b$ and $c$, confining all cuts to $\{Q_0, Q_1\}$ (so $S \le 2$, and $S = 0$ if both singletons are defective), with both $Q_0, Q_1$ left-odd for increasing brackets and right-odd for decreasing brackets.
2. For $k$ increasing brackets of $\sigma(L)$ (negate $x$ for decreasing), delete $L$ from the cycle (keeping $\pi$ and $U$ fixed) so the $L$-deleted cycle has $x$-period $-L_x$. For any two candidate gaps with lifted $x$-coordinates $F$ and $G$ in forward order, if the first has $2$ left-odd cuts ($F + \max(0, L_x) < G + L_x$) and the second has $\ge 1$ left-odd cut ($G + \min(0, L_x) < F$), summing yields $F + G + L_x < F + G + L_x$, contradiction. Hence either at most one gap succeeds ($\le 2$ cuts) or each gap has $\le 1$ cut ($\le k$ cuts).
3. In a defective increasing bracket $\sigma(b) < \sigma(L) < \sigma(c)$, both cuts are left-odd, requiring $\sigma(b) < 0$ at $Q_0$ and $\sigma(c) > 0$ at $Q_1$; symmetrically for decreasing brackets. Same-sign $\sigma(b), \sigma(c)$ therefore rules out at least one of $Q_0, Q_1$, giving $S \le 1$. $\square$

### Lemma 4 (Additive Moving-Singleton Saving on $\mathcal{G}(\pi)$)
*Let $\mathcal{B}_L(\pi) = \mathcal{B}_L^+(\pi) \cup \mathcal{B}_L^-(\pi)$ and $\mathcal{B}_U(\pi) = \mathcal{B}_U^+(\pi) \cup \mathcal{B}_U^-(\pi)$ denote the sets of tall-tall gaps of $\pi$ strictly bracketing $\sigma(L)$ and $\sigma(U)$, with sizes $a_L = a_L^+ + a_L^-$ and $a_U = a_U^+ + a_U^-$. Assume $m \ge 10$.*
1. **Large-rank bound:** *For either secondary $t_i \in \{L, U\}$ with $r_i := \min(L_i, R_i)$,*
   $$\mathbb{E}_\pi\!\left[\sum_{\mathcal{G}(\pi)} (2 - S)\right] \ge (m - 2)\left(\frac{2 L_i R_i}{m - 1} - 5\right).$$
2. **Single-secondary bound:** *If $2 \le r_i \le m - 3$,*
   $$\mathbb{E}_\pi\!\left[\sum_{\mathcal{G}(\pi)} (2 - S)\right] \ge (m - 8)\frac{2 r_i (m - 1 - r_i)}{m - 1} - \frac{8 m}{m - 2}.$$
3. **Additive two-secondary bound:** *If $2 \le l \le m - 3$ and $2 \le h \le m - 3$ (where $l = L_1, h = R_2$),*
   $$\mathbb{E}_\pi\!\left[\sum_{\mathcal{G}(\pi)} (2 - S)\right] \ge (m - 8)\left(\frac{2 l (m - 1 - l)}{m - 1} + \frac{2 h (m - 1 - h)}{m - 1}\right) - \frac{16 m}{m - 2}.$$
4. **Hybrid bound (moving-singleton on $U$ + distinguished-slope on $L$):** *If $2 \le h \le m - 3$ and $J_L$ counts ordered pairs of distinct tall rises $(b, c)$ strictly bracketing $\sigma(L)$ on the same side of $0$,*
   $$\mathbb{E}_\pi\!\left[\sum_{\mathcal{G}(\pi)} (2 - S)\right] \ge (m - 8)\frac{2 h (m - 1 - h)}{m - 1} - \frac{8 m}{m - 2} + \frac{(m - 5) J_L}{m - 1}.$$

**Proof.**
In a uniform cyclic order $\pi$ of the $m$ rises, any ordered pair $(b, c)$ of distinct tall rises is adjacent with probability $\frac{1}{m - 1}$, so $\mathbb{E}_\pi[a_L] = \frac{2 L_1 R_1}{m - 1}$ and $\mathbb{E}_\pi[a_U] = \frac{2 L_2 R_2}{m - 1}$.

For (1), fix $j \notin \{g_-, g_+\}$ ($m - 2$ choices). Excluding $j$ and its two neighbors leaves $K = K_+ + K_- \ge a_L - 3$ brackets in $\mathcal{B}_L(\pi)$ forming good placements; Lemma 3(2) saves at least $(K_+ - 1) + (K_- - 1) = K - 2 \ge a_L - 5$. Summing over all $m - 2$ choices of $j$ and taking expectation gives (1).

For (2)–(4), partition $\mathcal{G}(\pi)$ into four disjoint sets:
$$\mathcal{G}_{11} = \{(i, j) \in \mathcal{G} : i \in \mathcal{B}_L,\, j \in \mathcal{B}_U\}, \qquad \mathcal{G}_{10} = \{(i, j) \in \mathcal{G} : i \in \mathcal{B}_L,\, j \notin \mathcal{B}_U\},$$
$$\mathcal{G}_{01} = \{(i, j) \in \mathcal{G} : i \notin \mathcal{B}_L,\, j \in \mathcal{B}_U\}, \qquad \mathcal{G}_{00} = \{(i, j) \in \mathcal{G} : i \notin \mathcal{B}_L,\, j \notin \mathcal{B}_U\}.$$
- On $\mathcal{G}_{11}$, Lemma 3(1) gives $2 - S(i, j) = 2 = 1 + 1$.
- On $\mathcal{G}_{10}$, for each fixed $j \notin \mathcal{B}_U \cup \{g_-, g_+\}$, Lemma 3(2) gives $\sum_{i : (i, j) \in \mathcal{G}_{10}} (2 - S) \ge K_+(j) + K_-(j) - \mathbf{1}_{K_+(j)=1} - \mathbf{1}_{K_-(j)=1}$. Summing over $j$ gives $|\mathcal{G}_{10}| - E_L(\pi)$, where $E_L(\pi) := E_L^+ + E_L^- := \sum_{j \notin \mathcal{B}_U \cup \{g_-, g_+\}} (\mathbf{1}_{K_+(j)=1} + \mathbf{1}_{K_-(j)=1})$.
- On $\mathcal{G}_{01}$, symmetrically $\sum_{\mathcal{G}_{01}} (2 - S) \ge |\mathcal{G}_{01}| - E_U(\pi)$.
- On $\mathcal{G}_{00}$, Lemma 3(1) gives $2 - S \ge 0$.

Summing all four disjoint sets gives the **additive identity**:
$$\sum_{\mathcal{G}(\pi)} (2 - S) \ge (|\mathcal{G}_{11}| + |\mathcal{G}_{10}|) + (|\mathcal{G}_{11}| + |\mathcal{G}_{01}|) - E_L(\pi) - E_U(\pi).$$
Each $i \in \mathcal{B}_L(\pi)$ avoids $\{g_-, g_+\}$ automatically and has at least $m - 5$ valid gaps $j \notin \{i - 1, i, i + 1, g_-, g_+\}$, so $|\mathcal{G}_{11}| + |\mathcal{G}_{10}| \ge (m - 5)a_L$; symmetrically $|\mathcal{G}_{11}| + |\mathcal{G}_{01}| \ge (m - 5)a_U$.

To bound $\mathbb{E}_\pi[E_L^+]$ when $2 \le l \le m - 3$: if $a_L^+ \ge 2$, then $K_+(j) = 1$ requires $j$ to lie within cyclic distance $\le 1$ of some $i \in \mathcal{B}_L^+$, which occurs for at most $3 a_L^+$ gaps $j$; if $a_L^+ \le 1$, trivially $E_L^+ \le m$. Hence $E_L^+ \le 3 a_L^+ + m \cdot \mathbf{1}_{a_L^+ \le 1}$. Deleting $z$ from $\pi$ produces a uniform cyclic order $\pi'$ of the $m - 1$ tall rises; re-inserting $z$ into a uniform gap of $\pi'$ destroys at most $1$ increasing bracket of $\sigma(L)$. Thus $a_L^+ \le 1$ occurs only if either $\pi'$ has just $1$ increasing bracket (all $l$ low tall rises contiguous in $\pi'$, probability $\frac{m - 1}{\binom{m - 1}{l}} \le \frac{2}{m - 2}$) or $\pi'$ has $2$ increasing brackets and $z$ lands in one of them (conditional probability $\frac{2}{m - 1}$). Therefore
$$\Pr_\pi(a_L^+ \le 1) \le \frac{2}{m - 2} + \frac{2}{m - 1} < \frac{4}{m - 2},$$
and symmetrically for $a_L^-$, yielding $\mathbb{E}_\pi[E_L] \le 3 \mathbb{E}_\pi[a_L] + \frac{8 m}{m - 2}$. Plugging this and the symmetric bound for $E_U$ into the additive identity proves (3); dropping the $L$ term proves (2). For (4), replace Lemma 3(2) on $\mathcal{G}_{10}$ by Lemma 3(3) (each same-sign bracket $i \in \mathcal{B}_L^{\text{same}}$ saves $\ge 1$ on $\mathcal{G}_{10}$ and $1$ of the $2$ on $\mathcal{G}_{11}$, with zero error term, contributing $\ge (m - 5) a_L^{\text{same}}$ with expectation $\frac{(m - 5) J_L}{m - 1}$). $\square$

---

## 6. Proof of Theorem 1 Across All Regimes (A)–(E)

By Lemma 1 and the normalization of Section 2, we work on the perturbed generic non-centered list $s'$ with $u = (0, -H)$, $\sigma(L) < \sigma(U)$, $w = L_x + U_x > 0$ (Position A or Position B), and `¬ s'.HasClosedDepthTwo`. On every rising cycle $\pi$:
- $\sum_{\mathcal{N}(\pi)} (S - 2) \le 4 \cdot 12 = 48$ (Lemma 2(3));
- $\sum_{\mathcal{A}(\pi)} (S - 2) \le 4(m - 4) = 4m - 16$ (Theorem 2).
Their combined surplus is at most $4m + 32$ deterministically on every $\pi$.

### 6.1. Regime (C): Large Rank ($\min(L_i, R_i) \ge 32$, $m \ge 268$)
Suppose $r_i := \min(L_i, R_i) \ge 32$ for some $i \in \{1, 2\}$.
- **Close surplus:** At most $7$ indices $k$ have $z \in \{R_{k-2}, \dots, R_{k+4}\}$, each contributing $\le 4 \cdot 12 = 48$; all remaining $m - 7$ indices avoid $z$ in their $7$-rise neighborhood and contribute $\le 22$ each (Lemma 2(3)). Thus $\sum_{\mathcal{C}(\pi)} (S - 2) \le 7 \cdot 48 + (m - 7) \cdot 22 = 22m + 182$.
- **Total exceptional surplus:** $\le (22m + 182) + (4m + 32) = 26m + 214$.
- **Good-placement saving:** Since $L_i + R_i = m - 1$ and $32 \le r_i \le (m - 1)/2$, we have $\frac{2 L_i R_i}{m - 1} \ge r_i \ge 32$, so Lemma 4(1) gives $\mathbb{E}_\pi[\sum_{\mathcal{G}} (2 - S)] \ge 27(m - 2) = 27m - 54$.
- **Comparison:** $26m + 214 - (27m - 54) = 268 - m \le 0$ for all $m \ge 268$. $\square$

### 6.2. Regime (D): Same-Tail Bounded Ranks ($m \ge 452$)
By Regime (C) we may assume $\min(L_i, R_i) \le 31$ for both $i$. Under hypothesis (D) (up to horizontal reflection), $s'$ has both secondary tails on the low end: $L_1 \le L_2 \le 31$ and $R_1 \ge R_2 \ge m - 32 \ge 32$, with either $r := L_2 \in [3, 31]$ or $(L_1, L_2) = (2, 2)$.
- **Close surplus via outer-sector support (`056` Lemma 5(2)):** At any close-placement index $k$ whose $7$-rise neighborhood $\{R_{k-2}, \dots, R_{k+4}\}$ avoids both $z$ and all $r$ low tall rises, all $7$ local rises are tall and have slope $> \sigma(U) > \sigma(L)$. Because the first two rises after and last two rises before any local slot are tall (combined height $> D$), the outer-sector support proof of `056` Lemma 5(2) applies verbatim: every simple insertion at any local slot is strictly supporting (unique strict global minimum or maximum of $x$), so $S \le 2$ on all four close placements at $k$ (zero surplus). At most $7$ indices contain $z$ (surplus $\le 336$) and at most $7r$ other indices contain a low tall rise (surplus $\le 154r$), giving $\sum_{\mathcal{C}(\pi)} (S - 2) \le 154r + 336$.
- **Total exceptional surplus:** $\le 4m + 154r + 368$.
- **Comparison:**
  - If $3 \le r \le 31$, Lemma 4(2) on $U$ gives saving $\ge (m - 8)\frac{2 r (m - 1 - r)}{m - 1} - \frac{8 m}{m - 2}$, which is $\ge 4m + 154r + 368$ at $m=452$ for each integer $3\le r\le31$ (checked in exact arithmetic by the reproduction script). For larger $m$, the difference from $4m+154r+368$ increases. Rewrite the saving as $2r(m-8-r+7r/(m-1))-8m/(m-2)$, whose one-step increment is at least $2r(1-7r/[m(m-1)])>4$.
  - If $(L_1, L_2) = (2, 2)$ ($r = 2$), Lemma 4(3) gives saving $\ge (m - 8)\frac{8(m - 3)}{m - 1} - \frac{16 m}{m - 2} \ge 4m + 676$ at $m=193$. The same increment argument with twice the bracket term and twice the error term gives the inequality for all $m\ge193$. $\square$

### 6.3. Regimes (A), (B), and (E): Opposite Outer Tails
Exclude (C). Under the rank hypotheses in (B), this forces $l\le31$ and $h\le31$. For (A), if there are fewer than $32$ tall rises above the lower secondary slope, both secondaries have at least $2$ tall rises above them (since $h\ge2$) and at least $32$ below them. The reflected case of (D) applies. If there are fewer than $32$ below the upper secondary slope, (D) applies directly using $l\ge2$. Otherwise the same reduction as in (B) applies. For (E) the two outer counts are fixed by perturbation. In all remaining cases $b:=l+h\le62$.

**Close-placement toolkit with one short rise.**
We use Lemmas 6–7 of [056](056-individual-drop-theorem.md).
When $z$ lies outside the seven-rise neighborhood, all crossings and level returns computed there use tall rises. In the neighboring-placement support test for an exterior slot, any prefix or suffix through the cluster contains a tall exterior flank before the first secondary. If it contains both secondaries, it also contains the tall middle rise. At an interior slot, any excursion past an end level is confined to the indicated local flank: after the first two tall rises the total height gained exceeds $D$, and the same reasoning applies backward from the other end. The only distant comparisons are the ones for the centered gap bands and for the rare cut types, where the three-rises test supplies strict central-arc membership.
On a rising cycle $\pi$, let $v_r := (\pi_r)_x$ (so $\sum_{r=0}^{m-1} v_r = -w$) and define periodic centered gap coordinates $F_0 = 0$, $F_r - F_{r-1} = v_r + w/m$ ($F_m = 0$). Set $K_- := \#\{k : F_k \le \min F + w\}$ and $K_+ := \#\{k : F_k \ge \max F - w\}$.
1. **Near-extremal close surplus (`056` Lemma 6(1)):** Fix a minimizer $j_{\min}$ and maximizer $j_{\max}$ of $F$. At any index $k$ at distance $> 8$ from $\{j_{\min}, j_{\max}\}$ whose $7$-rise neighborhood $\{R_{k-2}, \dots, R_{k+4}\}$ avoids $z$ and all $b$ outer tall rises, all $7$ local rises are tall and lie in $(\sigma(L), \sigma(U))$, and every local gap $r \in \{k-1, k, k+1, k+2\}$ is at distance $\ge 7 \ge 3$ from $j_{\min}, j_{\max}$ (so the **three-rises test** of Lemma 2(2) places $j_{\min}, j_{\max}$ strictly on the central arc!). Thus any positive close surplus at $k$ requires a successful local cut with underlying gap in one of the two bands counted by $K_-$ and $K_+$ in both Positions A and B, identically to `056` Lemma 6(1). Charging $\le 48$ to the $\le 7$ indices containing $z$ ($336$) and $\le 22$ to the remaining $\le 7b + 34 + 7(K_- + K_+)$ affected indices gives
   $$\sum_{\mathcal{C}(\pi)} (S - 2) \le 336 + 22\big[7b + 34 + 7(K_- + K_+)\big] = 154b + 1084 + 154(K_- + K_+).$$
2. **Boolean-chain small-ball bound (`056` Lemma 6(2)):** Purely a 1D statement on the $m$ real numbers $v_r$; holds verbatim. If there exist $g$ disjoint rising pairs $\{a_t, b_t\}$ with $|v_{b_t} - v_{a_t}| \ge w/8$ ($\gamma = 1/8$, $M_{\text{ch}} = 1 + \lfloor 2/\gamma \rfloor = 17$), then for $m \ge 6$,
   $$\frac{\mathbb{E}_\pi[K_\pm]}{m} < 2\sqrt{17}\,(g + 1)^{-1/4}, \qquad 154\,\mathbb{E}_\pi[K_- + K_+] < 616\sqrt{17}\,(g + 1)^{-1/4} m.$$
3. **Middle-sector close crossings & wrong-sense rarity (`056` Lemma 7):** At any index $k$ whose $7$-rise neighborhood avoids $z$ and all $b$ outer tall rises and satisfies $|v_r| < w/4$, all $7$ local rises are tall and in $(\sigma(L), \sigma(U))$, so `056` Lemma 7(1)–(2) hold verbatim: $|UL(k)| \le 3$, $|LU(k)| \le 3$, neighboring $S \le 2$ unless slot $3$ is left-odd or slot $0$ is right-odd, and in Position A slot $0$ left-odd of $(U, L)$ requires $(R_k)_x < 0$ while slot $2$ right-odd of $(L, U)$ requires $(R_{k+1})_x < 0$. By the three-rises test (Lemma 2(2)), two indices of the same rare together type cannot lie at cyclic distance $\ge 5$ ($\le 9$ per type, $\le 36$ total), and two indices of the same rare neighboring type cannot lie at cyclic distance $> 8$ ($\le 17$ per type, $\le 68$ total).

Let $g$ be the maximum size of a disjoint matching of rising pairs with $|v_{b_t} - v_{a_t}| \ge w/8$.

#### Proof of Regimes (A) ($2 \le l, h \le 31$) and (B) ($\max(l, h) \ge 4$, $b \le 62$)
Set $G_0 := 5 \times 10^{13}$, so $616^4 \cdot 17^2 = 41{,}612{,}201{,}365{,}504 < G_0 + 1$ and $616\sqrt{17}(G_0 + 1)^{-1/4} < 1$.
- **Good-placement saving:** In Regime (A), Lemma 4(3) gives $\ge (m - 8)\frac{8(m - 3)}{m - 1} - \frac{16m}{m - 2} \ge 8m - 97$ for $m \ge 100$. In Regime (B) (with $4 \le r \le 31$), Lemma 4(2) gives $\ge (m - 8)\frac{8(m - 5)}{m - 1} - \frac{8m}{m - 2} \ge 8m - 105$ for $m \ge 100$. These inequalities follow by expanding the bracket terms and using $m/(m-2)=1+2/(m-2)$. The rank expression $r(m-1-r)$ is increasing up to $(m-1)/2$, which includes $2\le r\le31$ here. Thus in both regimes the good-placement saving is at least $8m - 105$.
- **Case 1 ($g \ge G_0$):** Close surplus $\le 154(62) + 1084 + m = 10632 + m$. Total expected surplus $\le (10632 + m) + (4m + 32) - (8m - 105) = 10769 - 3m \le 0$ for all $m \ge 3590$.
- **Case 2 ($g < G_0$, some unmarked rise has $|v_j| \ge w/4$):** Mark the $\le 2G_0$ matching endpoints, the $b \le 62$ outer tall rises, and $z$ ($k \le 2G_0 + 63$ marked rises). All unmarked rises lie in an interval of length $< w/8$, so all have $|v_j| > w/8$ of common sign, and for $m \ge 16$, $|v_j + w/m| > w/16$ of common sign. Partitioning the $m$ gaps into $k$ monotone blocks between marked rises puts $\le 17$ gaps of each block in $K_-$ and $\le 17$ in $K_+$, so $K_- + K_+ \le 34(2G_0 + 63)$ deterministically. Total expected surplus $\le 10632 + 5236(2G_0 + 63) + (4m + 32) - (8m - 105) = 5236(2G_0 + 63) + 10769 - 4m \le 0$ for all $m \ge M_0 = 130{,}900{,}000{,}000{,}085{,}160$.
- **Case 3 ($g < G_0$, every unmarked rise has $|v_j| < w/4$):** Mark the $\le 2G_0 + 63$ rises as above. Charging $\le 48$ to the $\le 7$ indices containing $z$ ($336$), $\le 22$ to the $\le 7(2G_0 + 62)$ other marked-neighborhood indices and $\le 68$ rare wrong-sense neighboring indices ($1496$), and $\le 2$ to every remaining index gives close surplus $\le 2m + 154(2G_0 + 62) + 1832$. Total expected surplus $\le 154(2G_0 + 62) + 1969 - 2m \le 0$ for all $m \ge 7{,}700{,}000{,}000{,}005{,}759 < M_0$. $\square$

#### Proof of Regime (E) (Sign-Aligned $(1, 3)$, $b = 4$, $m \ge M_1$)
After normalization (with $w > 0$), we have $l = 1$, $h = 3$, $b = 4$. Set $G_1 := 7 \times 10^{14}$, so $(2 \cdot 616)^4 \cdot 17^2 < G_1 + 1$ and $616\sqrt{17}(G_1 + 1)^{-1/4} < 1/2$.
- **Base saving from $U$ ($h = 3$):** Lemma 4(2) gives $\ge (m - 8)\frac{6(m - 4)}{m - 1} - \frac{8m}{m - 2} \ge 6m - 75$ for $m \ge 100$.
- **Case 1 ($g \ge G_1$):** Close surplus $\le 154(4) + 1084 + m/2 = 1700 + m/2$. Total $\le 1807 - 1.5 m \le 0$ for $m \ge 1205$.
- **Case 2 ($g < G_1$, some unmarked rise has $|v_j| \ge w/4$):** $K_- + K_+ \le 34(2G_1 + 5)$, giving total $\le 5236(2G_1 + 5) + 1807 - 2m \le 0$ for all $m \ge M_1 = 3{,}665{,}200{,}000{,}000{,}013{,}994$.
- **Case 3 ($g < G_1$, every unmarked rise has $|v_j| < w/4$):** Let $m_-$ count middle tall rises with $\sigma(R) \in (\sigma(L), 0)$ (in Position B, $m_- = m - 5$).
  - *Subcase 3a ($m_- \ge m/4$):* The unique low tall rise ($l = 1$) pairs with all $m_-$ negative middle tall rises in both orders, giving $J_L = 2 m_-$. By Lemma 4(4), $L$ adds $\frac{(m - 5) \cdot 2 m_-}{m - 1} \ge 2 m_- - 8 \ge m/2 - 8$ to the good-placement saving (total saving $\ge 6.5 m - 83$). Close surplus is $\le 2m + 154(2G_1 + 4) + 1832$, giving total $\le 154(2G_1 + 4) + 1947 - 0.5 m \le 0$ for all $m \ge 431{,}200{,}000{,}000{,}005{,}126 < M_1$.
  - *Subcase 3b ($m_- < m/4$):* Forces Position A. At every index $k$ avoiding the $7$-rise neighborhoods of all $\le 2G_1 + 5$ marked rises and the $\le 36 + 68 = 104$ rare wrong-sense indices of Lemma 7(3), `056` Lemma 7(1)–(2) gives close surplus $\le \mathbf{1}_{(R_k)_x < 0} + \mathbf{1}_{(R_{k+1})_x < 0}$, summing over all $k$ to at most $2(m_- + 1 + 1) \le m/2 + 4$. Non-ordinary close surplus is $\le 336 + 154(2G_1 + 4) + 22(104) = 154(2G_1 + 4) + 2624$. Total expected surplus $\le 154(2G_1 + 4) + 2735 - 1.5 m \le 0$ for all $m \ge 143{,}733{,}333{,}333{,}335{,}568 < M_1$. $\square$

---

## 7. Remaining Open Regimes & Isolated Missing Counting Inequality

Our proof closes all slope regimes where good-placement saving minus close-placement surplus exceeds the deterministic $4(m - 4)$ budget of Theorem 2 on $\mathcal{A}(\pi)$. At the time of this proof the following low-rank regimes were open. The [subsequent paired-cut proof](../2026-12-04/003-one-short-rise-one-one.md) settles item 1 for sufficiently large lists.
1. Opposite outer tails $(l, h) \in \{(1, 1), (1, 2), (2, 1)\}$, and non-sign-aligned $(1, 3)$ / $(3, 1)$;
2. Opposite outer tails $(0, h)$ or $(l, 0)$ with $\max(l, h) \le 3$ (possible when $z$ supplies the missing outer rise so `¬ HasClosedDepthTwo` still holds);
3. Same-tail bounded ranks with $(L_L, L_U) \in \{(0, 0), (0, 1), (0, 2), (1, 1), (1, 2)\}$ (or its horizontal reflection).

A next step is to bound the averaged short-rise-adjacent surplus
$$\mathbb{E}_\pi\!\left[\sum_{(i,j)\in\mathcal{A}(\pi)}(S-2)\right].$$
The pointwise bound allows a linear surplus, even though a single placement can already attain $S=3$. In the smallest-rank cases, any improved estimate must still be combined with a close-placement saving or cancellation for lists containing the short rise.

## 8. Reproduction and integration checks

Run `python3 notes/scripts/one-short-rise/verify_one_short_rise.py` from the repository root. The script checks the constants and enumerates all $5{,}040$ residual cycles for each of seven nine-step fixtures. The fixture checks concern the slot and saving bounds. The asymptotic conclusions use the inequalities in Sections 4–6.

The incoming statement of (B) also included configurations where both secondary slopes are near the same end and the smaller tail has at most two tall rises. Its proof used bounded opposite outer ranks there without establishing them. The rank hypotheses in (B) now ensure the reduction, and (D) separately covers the stated same-tail regimes. The check also corrected the determinant sign after shearing, made the perturbation in (E) preserve exact ranks, and supplied the monotonicity argument for the same-tail thresholds.
