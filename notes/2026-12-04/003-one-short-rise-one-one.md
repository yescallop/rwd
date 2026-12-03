# Exact $2/(n-1)$ Bound for Three Descents, One Short Rise, and Opposite Tall-Rise Tails $(1, 1)$

- **Repository**: `https://github.com/yescallop/rwd.git`
- **Base commit**: `74b213e7cdd7cd99630180762cc77b73ee8014c2`
- **Status**: PROVED-INFORMAL for the one-short-rise results. Section 9 is an unverified two-short-rise extension. Gemini 4 Neon handoff, independently checked and corrected in this repository.

---

## 1. Main Theorem

**Theorem 1 (One-Short-Rise Opposite-Tail $(1, 1)$ Exact Bound).**
*Set $G := 5 \times 10^{13}$ and*
$$M_* := 2618(2G + 3) + 731 = 261{,}800{,}000{,}000{,}008{,}585 \;<\; 2.62 \times 10^{17}.$$
*Let $s$ be an admissible closed planar step list of length $n = m + 3$ with $m \ge M_*$ admitting a linear height coordinate $y$ in which:*
1. *exactly three labels $u, t_1, t_2$ are strictly descending ($u_y, (t_1)_y, (t_2)_y < 0$), with $\delta_i := -(t_i)_y > 0$ ($i \in \{1, 2\}$) and $\delta_{\max} := \max(\delta_1, \delta_2)$;*
2. *exactly one rising label $z$ (the **short rise**) satisfies $0 < z_y \le \delta_{\max}$, while all remaining $m - 1$ rising labels $R_1, \dots, R_{m-1}$ (the **tall rises**) satisfy $(R_j)_y > \delta_{\max}$;*
3. *writing $\sigma(v) := v_x / v_y \in \mathbb{R}$, $s_{\min} := \min(\sigma(t_1), \sigma(t_2))$, and $s_{\max} := \max(\sigma(t_1), \sigma(t_2))$, the strict tall-rise tail counts satisfy*
   $$l := \#\{\text{tall } R : \sigma(R) < s_{\min}\} = 1, \qquad h := \#\{\text{tall } R : \sigma(R) > s_{\max}\} = 1.$$

*Then*
$$p(s) \le \frac{2}{n - 1}.$$
*The threshold $M_*$ is completely uniform over all eligible heights, lengths, and slopes, including height equalities ($z_y = \delta_{\max}$, $z_y = \delta_1$, $z_y = \delta_2$), parallel or centered descents ($\sigma(t_1) = \sigma(t_2)$, $\det(u, t_1 + t_2) = 0$), and arbitrary slope ties.*

**Key new mechanisms.**
1. **Coupled Short-Rise Pair Theorem (Theorem 2)**: On a fixed tall-rise cyclic order $\tau$, pairing the two internal orders $(t, z)$ and $(z, t)$ inside each separated tall-tall gap $g$ (for $t \in \{L, U\}$) gives the pointwise bound $S(t, z; g) + S(z, t; g) \le 4$ whenever $g$ is not adjacent to the outer tall rises $E_-, E_+$. Averaging over the $m - 1$ insertion gaps of $z$ collapses the short-rise-adjacent separated surplus $\mathbb{E}_\pi[\sum_{\mathcal{A}(\pi)} (S - 2)]$ from the pointwise $4(m - 4)$ bound of `058-one-short-rise.md` down to strictly less than $8$.
2. **Position B Two-Edge Coupled Exclusion (Lemma 6)**: Unlike the all-tall $(1, 1)$ regime where `¬ HasClosedDepthTwo` forces $\sigma(L) < \sigma(u) < \sigma(U)$ (Position A), a short rise $z$ in an outer tail allows $\sigma(L) < \sigma(U) < \sigma(u)$ (Position B) where $-(E_-)_x > L_x$ need not exceed $w = L_x + U_x$. However, every bulk tall rise $R^*$ satisfies $-(R^*)_x > U_x$, so any $2$-edge subpath $(E_-, R^*)$ or $(R^*, E_-)$ has horizontal drop $> L_x + U_x = w$, restoring coupled together-order exclusion $|UL(i)| + |LU(i)| \le 4$ at all ordinary gaps on all but an $O(m^{-2})$ fraction of rising cycles.

**Other positive outer ranks.** For distinct secondary slopes, Theorem 2 and Corollary 1 extend to any positive tall-rise outer ranks: fix one tall rise below $L$ and one above $U$. The proof only uses these two labels to bound the exceptional gaps and to compare $-(E_-)_x$ with $t_x$ (or the reflected inequality). The rank-preserving perturbation below also applies, moving all boundary ties inward and compensating on the selected outer label.

For the cases $(1,2),(2,1),(1,3),(3,1)$, the secondary with larger outer rank saves at least $4m-O(1)$ on good placements by Lemma 4(2) of [058](../2026-12-03/058-one-short-rise.md). The close-placement bounds in its Section 6.3 give expected surplus at most $2m+O(1)$: the large-matching case costs at most $m+O(1)$, the small-matching monotone-block case costs $O(1)$, and the small-projection case costs $2m+O(1)$. The short-rise-near and paired short-rise-adjacent placements contribute at most $56$ together. This gives the exact bound for all sufficiently large $m$ in these cases, with a uniform threshold.

If the secondary slopes coincide, move $L$ and $U$ apart by an arbitrarily small amount, keeping all originally tied bulk tall rises strictly between them. Compensate the horizontal displacement on an outer rise to retain closure and the original outer counts. This perturbation can preserve every original simple order by openness, so the distinct-slope proof suffices in all four cases.

---

## 2. Parallel Secondaries, Two-Stage Perturbation, and Normalization

Fix a Cartesian coordinate system $(x, y)$ in which $y$ is the given height coordinate (valid by `Rwd.StepList.treatProb_mapLinear` in `Rwd/Symmetries.lean`). Set $H := -u_y > 0$ and $D := \delta_1 + \delta_2$. Closedness $\sum_{v \in s} v = 0$ gives
$$H = \sum_{j=1}^{m-1} (R_j)_y + z_y - D > (m - 1)\delta_{\max} - 2\delta_{\max} = (m - 3)\delta_{\max}.$$
In particular, for every $m \ge 7$ we have $H > 4\delta_{\max} \ge 2D > D$.

Let $E_-$ be the unique tall rise with $\sigma(E_-) < s_{\min}$ and $E_+$ be the unique tall rise with $\sigma(E_+) > s_{\max}$. All remaining $m - 3$ tall rises (the **bulk tall rises**) satisfy $s_{\min} \le \sigma(R) \le s_{\max}$.

### Lemma 1 (Parallel Secondaries Automatically Have Closed Depth $\le 2$)
*Under the hypotheses of Theorem 1, if $\sigma(t_1) = \sigma(t_2)$, then $s$ satisfies `HasClosedDepthTwo` and hence $p(s) \le 2/(n - 1)$ for all $n \ge 3$.*

**Proof.**
Write $s_0 := \sigma(t_1) = \sigma(t_2) = s_{\min} = s_{\max}$. Then every bulk tall rise $R$ satisfies $\sigma(R) = s_0$, so the linear functional $\ell(x, y) := x - s_0 y$ vanishes on $t_1, t_2,$ and all $m - 3$ bulk tall rises, while $\ell(E_+) > 0$ and $\ell(E_-) < 0$.
- If $\sigma(u) \ge s_0$, then $\ell(u) = u_y(\sigma(u) - s_0) \le 0$, so $\{v \in s : \ell(v) > 0\} \subseteq \{E_+, z\}$ has size $1$ or $2$.
- If $\sigma(u) < s_0$, then $(-\ell)(u) < 0$ and $\{v \in s : (-\ell)(v) > 0\} \subseteq \{E_-, z\}$ has size $1$ or $2$.

In either case, a nonzero linear functional is strictly positive on at least $1$ and at most $2$ labels of $s$, so `s.HasClosedDepthTwo` holds. By the machine-verified theorem `Rwd.StepList.treatProb_le_of_closedDepthTwo` (`Rwd/DepthTwo.lean`), $p(s) \le 2/(n - 1)$. $\square$

Henceforth assume $\sigma(t_1) \ne \sigma(t_2)$ strictly, and label $L, U \in \{t_1, t_2\}$ so that $\sigma(L) < \sigma(U)$.

### Lemma 2 (Exact Rank-Preserving Generic Non-Centered Perturbation)
*Let $s$ satisfy the hypotheses of Theorem 1 with $m \ge 7$ and $\sigma(L) < \sigma(U)$. Then there exists an admissible closed step list $s'$ of length $n = m + 3$ such that:*
1. $p(s) \le p(s')$;
2. *every label of $s'$ has the exact same $y$-coordinate as in $s$ (preserving $u_y, L_y, U_y < 0$, $(R_j)_y > \delta_{\max}$, and $0 < z_y \le \delta_{\max}$, including any height equality $z_y = \delta_L, \delta_U, \delta_{\max}$);*
3. *$\det(u', L' + U') \ne 0$, and all $n$ inverse slopes $\sigma'(v)$ are pairwise distinct;*
4. *the strict tall-rise tail counts $(l', h') = (1, 1)$ are preserved verbatim:*
   $$\sigma'(E_-) < \sigma'(L) < \sigma'(R_{\text{bulk}}) < \sigma'(U) < \sigma'(E_+)$$
   *for every bulk tall rise $R_{\text{bulk}} \notin \{E_-, E_+\}$.*

**Proof.**
By the machine-verified openness/lower-semicontinuity theorem `Rwd.StepList.exists_pos_treatProb_le_of_close` (`Rwd/DepthTwo.lean`), there exists $\delta > 0$ such that every admissible closed `StepList n` $s'$ within $\ell_\infty$-distance $\delta$ of $s$ satisfies $p(s) \le p(s')$.

**Stage 1 (Break boundary slope ties of bulk tall rises while preserving closure).**
Let $\mathcal{T}_L := \{\text{bulk tall } R : \sigma(R) = \sigma(L)\}$ and $\mathcal{T}_U := \{\text{bulk tall } R : \sigma(R) = \sigma(U)\}$. Since $\sigma(L) < \sigma(U)$, these sets are disjoint. Choose $\eta > 0$ such that $\eta < \frac{\delta}{2(m + 2)}$ and $\frac{\eta}{R_y} < \sigma(U) - \sigma(L)$ for every $R \in \mathcal{T}_L \cup \mathcal{T}_U$. Define $x^{(1)}_v := x_v + \Delta^{(1)}_v$ (leaving all $y_v$ unchanged) by:
- $\Delta^{(1)}_R = +\eta$ for $R \in \mathcal{T}_L$, and $\Delta^{(1)}_R = -\eta$ for $R \in \mathcal{T}_U$;
- $\Delta^{(1)}_v = 0$ for $u, L, U, z$ and all other bulk tall rises;
- letting $S_1 := (|\mathcal{T}_L| - |\mathcal{T}_U|)\eta$ (so $|S_1| \le (m - 3)\eta < \delta / 2$), set $\Delta^{(1)}_{E_-} = -S_1$, $\Delta^{(1)}_{E_+} = 0$ if $S_1 \ge 0$, and $\Delta^{(1)}_{E_+} = -S_1$, $\Delta^{(1)}_{E_-} = 0$ if $S_1 < 0$.

Then $\sum_{v} \Delta^{(1)}_v = 0$, every $y_v \ne 0$ is unchanged (so $s^{(1)}$ is an admissible closed step list), $\|s^{(1)} - s\|_\infty \le \max(\eta,|S_1|) < \delta / 2$, and every bulk tall rise now satisfies $\sigma^{(1)}(L) < \sigma^{(1)}(R) < \sigma^{(1)}(U)$ strictly, while $\sigma^{(1)}(E_-) \le \sigma(E_-) < \sigma^{(1)}(L)$ and $\sigma^{(1)}(E_+) \ge \sigma(E_+) > \sigma^{(1)}(U)$.

**Stage 2 (Generic non-centered perturbation in an open ball around $s^{(1)}$).**
Let $V_n := \{\Delta x \in \mathbb{R}^n : \sum_{i=1}^n \Delta x_i = 0\}$. Because all $2(m - 1)$ strict inequalities $\sigma^{(1)}(E_-) < \sigma^{(1)}(L) < \sigma^{(1)}(R_{\text{bulk}}) < \sigma^{(1)}(U) < \sigma^{(1)}(E_+)$ are open in $x$, there exists $0 < \delta_2 \le \delta / 2$ such that every $\Delta^{(2)} \in V_n \cap (-\delta_2, \delta_2)^n$ preserves all of them. Inside $V_n$:
- $\det(u', L' + U') = -D(x^{(1)}_u + \Delta^{(2)}_u) + H(x^{(1)}_L + x^{(1)}_U + \Delta^{(2)}_L + \Delta^{(2)}_U) = 0$ has coefficient $0$ on all $m \ge 1$ rising coordinates and $-D \ne 0$ on $\Delta^{(2)}_u$, hence defines a proper affine hyperplane in $V_n$;
- $y_k(x^{(1)}_j + \Delta^{(2)}_j) - y_j(x^{(1)}_k + \Delta^{(2)}_k) = 0$ ($j \ne k$) has coefficient $0$ on any third coordinate $r \notin \{j, k\}$ ($n \ge 4$) and nonzero coefficients $y_k, -y_j$, hence also defines a proper affine hyperplane in $V_n$.

A finite union of proper affine hyperplanes has empty interior in $V_n$, so $V_n \cap (-\delta_2, \delta_2)^n$ contains a point $\Delta^{(2)}$ avoiding all of them. Setting $s' := s^{(1)} + (\Delta^{(2)}, 0)$ gives $\|s' - s\|_\infty < \delta / 2 + \delta / 2 = \delta$ and satisfies (1)–(4). $\square$

**Normalization.**
Replace $s$ by $s'$. If $s'$ is collinear (`Rwd/HalfPlane.lean`) or satisfies `HasClosedDepthTwo` (`Rwd/DepthTwo.lean`), then $p(s) \le p(s') \le 2/(n - 1)$ immediately. Otherwise apply the shear $(x, y) \mapsto (x - \sigma'(u')y, y) \in \mathrm{GL}_2(\mathbb{R})$ so that $u = (0, -H)$ ($\sigma(u) = 0$). Since $\det(u, L + U) = H(L_x + U_x) \ne 0$, we have $w := L_x + U_x \ne 0$; applying the horizontal reflection $(x, y) \mapsto (-x, y)$ if needed (which preserves $p(s')$, all heights, $u = (0, -H)$, and $l = h = 1$, while swapping $L \leftrightarrow U$ and $E_- \leftrightarrow E_+$), we assume throughout:
$$u = (0, -H), \qquad \sigma(E_-) < \sigma(L) < \sigma(R_{\text{bulk}}) < \sigma(U) < \sigma(E_+), \qquad w := L_x + U_x > 0,$$
with all $n$ inverse slopes pairwise distinct. Since $0 < \sigma(L) < \sigma(U)$ would force $L_x, U_x < 0$ and $w < 0$, only two positions of $\sigma(u) = 0$ can occur:
- **Position A:** $\sigma(L) < 0 < \sigma(U)$ (so $L_x > w > 0 > U_x$);
- **Position B:** $\sigma(L) < \sigma(U) < 0$ (so $L_x > 0$, $U_x > 0$, $L_x + U_x = w$).

In both positions, $L_x > 0$ and $(E_-)_y > \delta_{\max} \ge \delta_L$ give:
- **In Position A:** $-(E_-)_x = -\sigma(E_-)(E_-)_y > -\sigma(L)\delta_L = L_x = w - U_x > w$, and $(E_+)_x = \sigma(E_+)(E_+)_y > \sigma(U)\delta_U = -U_x > 0$.
- **In Position B:** $-(E_-)_x > -\sigma(L)\delta_L = L_x > 0$, $-(E_-)_x > -\sigma(U)\delta_U = U_x > 0$, and for **every** bulk tall rise $R_{\text{bulk}}$ ($\sigma(R_{\text{bulk}}) < \sigma(U) < 0$, $(R_{\text{bulk}})_y > \delta_{\max} \ge \delta_U$):
  $$-(R_{\text{bulk}})_x = -\sigma(R_{\text{bulk}})(R_{\text{bulk}})_y > -\sigma(U)\delta_U = U_x > 0,$$
  hence $-(E_-)_x - (R_{\text{bulk}})_x > L_x + U_x = w$.

---

## 3. Raw-Deletion Identity, Multiplicities, and Four-Way Placement Partition

By `Rwd.StepList.treatProb_eq_cyclicOrdering_ratio` (`Rwd/Symmetries.lean`), $p(s')$ is the fraction of the $(n - 1)! = (m + 2)!$ cyclic orderings of $s'$ yielding a simple closed walk. Deleting $u$ without reordering the remaining $m + 2$ labels produces a **residual cycle** $\rho$ (each of the $(m + 1)!$ residual cycles has $m + 2 = n - 1$ insertion slots for $u$). Writing $S(\rho)$ for the number of simple insertion slots for $u$ in $\rho$,
$$p(s') = \frac{2}{n - 1} + \frac{1}{(n - 1)(m + 1)!} \sum_{\rho} \big(S(\rho) - 2\big).$$

Conditioning $\rho$ on the induced cyclic order $\pi$ of the $m$ rises $\{R_1, \dots, R_{m-1}, z\}$ (with $m$ cyclic gaps indexed by $\mathbb{Z}/m\mathbb{Z}$, gap $i$ immediately after $\pi_i$) gives $m(m + 1)$ equally likely placements of $(L, U)$ per $\pi$ ($2m$ together placements $(L, U)$ or $(U, L)$ in the same gap, and $m(m - 1)$ ordered pairs $(i, j)$ of distinct gaps):
$$p(s') = \frac{2}{n - 1} + \frac{1}{(n - 1) m (m + 1)} \, \mathbb{E}_\pi\!\left[\sum_{\text{placements}} (S - 2)\right].$$
Further conditioning $\pi$ on the induced cyclic order $\tau$ of the $m - 1$ tall rises $\{R_1, \dots, R_{m-1}\}$ shows that each $\tau$ is induced by exactly $m - 1$ equally likely rising cycles $\pi$ (inserting $z$ into one of the $m - 1$ gaps of $\tau$), and $(m - 2)! \cdot (m - 1) m (m + 1) = (m + 1)!$.

On a fixed rising cycle $\pi$ ($m \ge 7$), let $i_0 \in \mathbb{Z}/m\mathbb{Z}$ be the unique index with $\pi_{i_0} = z$, and set $g_- := i_0 - 1$ (gap before $z$) and $g_+ := i_0$ (gap after $z$). Partition the $m(m + 1)$ placements on $\pi$ into four disjoint classes:
1. **Close placements $\mathcal{C}(\pi)$**: $2m$ together placements and $2m$ neighboring placements ($d_{\mathbb{Z}/m\mathbb{Z}}(i, j) = 1$), grouped into $m$ blocks of four indexed by $i \in \mathbb{Z}/m\mathbb{Z}$. Multiplicity: $4m$.
2. **Short-rise-near placements $\mathcal{N}(\pi)$**: the $4$ nonneighboring placements $(i, j) \in \{(g_-, g_+ + 1), (g_+, g_- - 1), (g_+ + 1, g_-), (g_- - 1, g_+)\}$. Multiplicity: $4$.
3. **Short-rise-adjacent separated placements $\mathcal{A}(\pi)$**: nonneighboring placements $(i, j)$ with one secondary in $\{g_-, g_+\}$ and the other outside $\{g_- - 1, g_-, g_+, g_+ + 1\}$ (separated by $\ge 2$ tall rises in both cyclic directions). Multiplicity: $4(m - 4)$.
4. **Good (separated tall-flanked) placements $\mathcal{G}(\pi)$**: nonneighboring placements $(i, j)$ with $i, j \notin \{g_-, g_+\}$. Multiplicity: $(m - 3)(m - 4)$.

To prove $p(s') \le 2/(n - 1)$, it suffices to prove $\mathbb{E}_\pi[\sum_{\text{placements}} (S - 2)] \le 0$.

---

## 4. Height-Band Tests, Universal Slot Bounds, and Pointwise $S \le 3$ on $\mathcal{A}(\pi)$

We record the baseline height-band facts (proved in `058-one-short-rise.md` Lemma 2 and Theorem 2; summarized concisely here for self-containment).

### Lemma 3 (Central-Arc Dichotomy, Three-Rises Test, and Universal Slot Bounds)
*Assume $m \ge 7$, $u = (0, -H)$, $m - 1$ tall rises $> \delta_{\max}$, and one short rise $z \in (0, \delta_{\max}]$. Translate any simple residual open path to start at $(0, 0)$ and end at $(0, H)$.*
1. **Central-arc dichotomy:** *The last visit to $y = 0$ strictly precedes the first visit to $y = H$ (since total drop is $D < H$). The open subpath between them (the **central arc**) avoids $u = \{0\} \times [0, H]$ and hence lies entirely in $\{x > 0\}$ (**left-odd**) or entirely in $\{x < 0\}$ (**right-odd**) by 1D IVT.*
2. **Three-rises test:** *Every vertex $v$ with at least $3$ rises strictly before it and at least $3$ rises strictly after it contains at least $2$ tall rises on each side (height $> 2\delta_{\max} - D \ge 0$), hence lies strictly on the central arc ($x(v) > 0$ for left-odd, $x(v) < 0$ for right-odd).*
3. **Universal slot bounds:** *At most $2$ nonlocal slots (having $\ge 2$ tall rises before any secondary in both directions) succeed (unique strict global min/max of $x$). Every residual cycle satisfies $S \le 14$ ($S - 2 \le 12$), so $\sum_{\mathcal{N}(\pi)} (S - 2) \le 48$. At any close index $i$ whose $7$-rise neighborhood $\{R_{i-2}, \dots, R_{i+4}\}$ avoids $z$, together placements have $S \le 7$, neighboring placements have $S \le 8$, and the four close placements at $i$ have combined surplus $\le 22$.*

### Lemma 4 (Pointwise $S \le 3$ on $\mathcal{A}(\pi)$)
*Every $(i, j) \in \mathcal{A}(\pi)$ satisfies $S(\rho) \le 3$.*

**Proof (using [058, Theorem 2](../2026-12-03/058-one-short-rise.md)).** By symmetry and edge-order reversal, assume $t \in \{L, U\}$ sits immediately before $z$ in $(R_{-1}, t, z, R_1)$ (internal vertices $A, B = A + t, C = B + z$) and $t'$ sits in $(R_c, t', R_d)$ separated by $\ge 2$ tall rises in both directions. If $z_y > \delta_t$, both flanks of $t$ and $t'$ exceed their drops, giving $S \le 2$. If $z_y \le \delta_t$, partitioning slots into blocks $\{A, B, C\}$, $\{Q_0(t'), Q_1(t')\}$, and remaining singletons gives **block exclusion**: at most one block supplies left-odd cuts and at most one supplies right-odd cuts. If $(R_{-1}, t, z, R_1)$ self-intersects, all cuts lie in $\{A, B, C\}$, so $S \le 3$. If $(R_{-1}, t, z, R_1)$ is embedded, Arc 1 ($R_{-1}$) and Arc 3 ($z \cup R_1$) are disjoint on $[y(B), y(A)]$, so $f(y) := x_3(y) - x_1(y)$ has constant strict sign, forcing $A$ and $B$ to have strictly opposite senses; block exclusion then yields $S \le 3$. $\square$

---

## 5. Coupled Short-Rise Pair Theorem on $\mathcal{A}$

This is the main new combinatorial-geometric coupling that removes the $4(m - 4)$ linear barrier on $\mathcal{A}(\pi)$.

Fix a tall-rise cyclic order $\tau$ (with $m - 1$ gaps). Across the $m - 1$ rising cycles $\pi$ inducing $\tau$, the union $\bigsqcup_{\pi \to \tau} \mathcal{A}(\pi)$ of size $4(m - 1)(m - 4)$ consists precisely of choosing:
- a secondary $t \in \{L, U\}$ (with other secondary $t'$),
- a gap $g$ of $\tau$ ($m - 1$ choices, flanked by tall rises $R_{-1}, R_1$),
- a gap $j$ of $\tau$ at cyclic distance $\ge 2$ from $g$ ($m - 4$ choices),
- and one of the two internal orders $(t, z)$ or $(z, t)$ in gap $g$ ($2$ choices).

### Theorem 2 (Coupled Short-Rise Pair Bound)
*Fix any tall-rise cyclic order $\tau$, any $t \in \{L, U\}$, any gap $j$ of $\tau$ for $t'$, and any gap $g$ of $\tau$ at cyclic distance $\ge 2$ from $j$ flanked by tall rises $R_{-1}, R_1$. Suppose:*
- *if $t_x > 0$, then $E_- \notin \{R_{-1}, R_1\}$;*
- *if $t_x < 0$, then $E_+ \notin \{R_{-1}, R_1\}$.*

*Let Cycle 1 be the residual cycle with $(R_{-1}, t, z, R_1)$ at gap $g$ (count $S_1$), and Cycle 2 be the residual cycle with $(R_{-1}, z, t, R_1)$ at gap $g$ (count $S_2$). Then*
$$S_1 + S_2 \le 4.$$

**Proof.**
If $z_y > \delta_t$, then every rise flanking $t$ in both Cycle 1 and Cycle 2 exceeds $\delta_t$, so $S_1 \le 2$ and $S_2 \le 2$ (as in Lemma 4), giving $S_1 + S_2 \le 4$. Assume now that $0 < z_y \le \delta_t$.

Suppose for contradiction that $S_1 + S_2 \ge 5$. Since $S_1, S_2 \le 3$ by Lemma 4, reversing the cyclic order of steps $(v_1, \dots, v_n) \mapsto (v_n, \dots, v_1)$ if necessary (which is central inversion $(x, y) \mapsto (-x, -y)$ traversed backward, preserving every step vector, all slopes, $E_-, E_+$, and simplicity, while swapping Cycle 1 $\leftrightarrow$ Cycle 2 and $R_{-1} \leftrightarrow R_1$), we may assume without loss of generality that
$$S_1 = 3 \qquad \text{and} \qquad S_2 \ge 2.$$
Write the internal vertices of $P_1 := (R_{-1}, t, z, R_1)$ as $A, B = A + t, C = A + t + z$, and those of $P_2 := (R_{-1}, z, t, R_1)$ as $A, B' = A + z, C = A + z + t$. Note that $A, C$, the entire external path from $C$ around to $A$, and the two segments $R_{-1}$ and $R_1$ are **identical** in Cycle 1 and Cycle 2. Also, the other secondary block $\{Q_0(t'), Q_1(t')\}$ cannot be defective (else all cuts of Cycle 1 lie in $\{Q_0(t'), Q_1(t')\}$, contradicting $S_1 = 3$), so every external block supplies at most $1$ left-odd cut and at most $1$ right-odd cut, and block exclusion holds in both cycles. Put $\tilde{t} := t + z$.

#### Case A: $P_1 = (R_{-1}, t, z, R_1)$ has a self-intersection
If $R_{-1} \cap z \ne \emptyset$, then cutting at $C$ leaves $(R_{-1}, t, z)$ intact, killing $C$ and forcing $S_1 \le 2$; if $t \cap R_1 \ne \emptyset$, then cutting at $A$ leaves $(t, z, R_1)$ intact, killing $A$ and forcing $S_1 \le 2$. Hence the unique self-intersection of $P_1$ is $R_{-1} \cap R_1 \ne \emptyset$, and **all three slots $A, B, C$ succeed in Cycle 1**. Since $R_{-1}$ and $R_1$ are unchanged in Cycle 2, $R_{-1} \cap R_1 \ne \emptyset$ confines all cuts of Cycle 2 to $\{A, B', C\}$.

The common height range of $R_{-1}$ and $R_1$ is $[y(C),y(A)]$ if $z_y\le\delta_t$, since both flanks exceed $\delta_t$. At equality $z_y=\delta_t$, the only candidate contact is $A=C$, which is excluded by distinct slopes of $z$ and $t$. When $z_y<\delta_t$, a contact at $y(A)$ would place $A$ on $R_1$, preventing the successful cut at $A$ because the closing segment would touch a nonincident edge there. A contact at $y(C)$ would likewise prevent the cut at $C$. Thus the intersection is interior to the height band. The two affine graphs cross strictly in that band, so $\sigma(\tilde t)$ lies strictly between the slopes of the flanks. Applying a horizontal reflection $(x, y) \mapsto (-x, y)$ if needed (which preserves $S_1, S_2$ and simplicity), assume without loss of generality that
$$\sigma(R_{-1}) < \sigma(\tilde{t}) < \sigma(R_1).$$
Then $x(R_1(y(A))) > x(A)$ and $x(R_{-1}(y(C))) > x(C)$. Since $\sigma(t) = \frac{\delta_t - z_y}{\delta_t}\sigma(\tilde{t}) + \frac{z_y}{\delta_t}\sigma(z)$ is a strict convex combination of $\sigma(\tilde{t})$ and $\sigma(z)$ with all slopes distinct, there are two subcases:
- **Subcase A1 ($\sigma(z) < \sigma(t) < \sigma(\tilde{t})$):** In $P_1$, on the interval $[y(C), y(A)]$, we have $x(t(y(A))) = x(A) < x(R_1(y(A)))$ and $x(t(y(C))) = x(C) + z_y(\sigma(t) - \sigma(z)) > x(C) = x(R_1(y(C)))$. By 1D IVT, $t$ and $R_1$ intersect on $(y(C), y(A))$, killing slot $A$ in Cycle 1 and contradicting $S_1 = 3$.
- **Subcase A2 ($\sigma(\tilde{t}) < \sigma(t) < \sigma(z)$):** In $P_2 = (R_{-1}, z, t, R_1)$, on $[y(C), y(A)]$ (spanned by $R_{-1}$ since $(R_{-1})_y > \delta_t$), we have
  $$x(t(y(A))) = x(A) + z_y(\sigma(z) - \sigma(t)) > x(A) = x(R_{-1}(y(A))), \qquad x(t(y(C))) = x(C) < x(R_{-1}(y(C))).$$
  By 1D IVT, $R_{-1}$ and $t$ intersect on $(y(C), y(A))$ in $P_2$, killing slot $C$ in Cycle 2. Now compare $\sigma(R_1)$ with $\sigma(t)$ (distinct by genericity):
  - *If $\sigma(R_1) < \sigma(t)$:* On $[y(A), y(B')]$ (spanned by $R_1$ since $y(B') - y(C) = \delta_t < (R_1)_y$), $x(z(y(A))) = x(A) < x(R_1(y(A)))$ while $x(z(y(B'))) = x(B') = x(C) + \delta_t\sigma(t) > x(C) + \delta_t\sigma(R_1) = x(R_1(y(B')))$. By 1D IVT, $z$ and $R_1$ intersect on $(y(A), y(B'))$ in $P_2$, killing slot $A$ in Cycle 2. Thus only $B'$ can succeed in Cycle 2, giving $S_2 \le 1$, contradiction.
  - *If $\sigma(R_1) > \sigma(t)$:* At slot $B$ in Cycle 1 (which succeeds), the first visit to $y = H$ (shifted so $B = (0, 0)$) is on $R_{-1}$ at $x(R_{-1}(y(B))) - x(B) = \delta_t(\sigma(t) - \sigma(R_{-1})) > 0$, forcing $B$ to be **left-odd**. Because $C = B + z$ lies strictly on the central arc of $B$ (every vertex after $B$ has height $> y(B)$ and every vertex before $R_{-1}$ has height $< y(B) + H$), we must have $z_x > 0$. Now examine slot $B'$ in Cycle 2 (shifted so $B' = (0, 0)$): the last visit to $y = 0$ is on $R_1$ at $x(R_1(y(B'))) - x(B') = \delta_t(\sigma(R_1) - \sigma(t)) > 0$, forcing $B'$ to be **left-odd**; yet the vertex $A = (-z_x, H - z_y)$ immediately before the final step $z$ lies strictly on the central arc of $B'$ and has $x(A) = -z_x < 0$, forcing $B'$ to be **right-odd**. Thus $B'$ fails in Cycle 2, leaving only $A$ and giving $S_2 \le 1$, contradiction.

#### Case B: $P_1 = (R_{-1}, t, z, R_1)$ is embedded
On $[y(B), y(A)]$, Arc 1 ($R_{-1}$) and Arc 3 ($z \cup R_1$) are disjoint, so $f(y) := x_3(y) - x_1(y)$ has constant strict sign. By horizontal reflection $(x, y) \mapsto (-x, y)$ if needed (which flips $f \mapsto -f$, $t_x \mapsto -t_x$, and swaps $E_- \leftrightarrow E_+$, preserving the theorem's hypothesis on $E_-, E_+$), assume $f(y) > 0$ on $[y(B), y(A)]$.

Then in Cycle 1:
- At $A$, the last visit to $y = y(A)$ is on Arc 3 at $x_3(y(A)) > x(A)$, forcing $A$ **left-odd**.
- At $B$, the first visit to $y = y(B) + H$ is on $R_{-1}$ at $x_1(y(B)) < x(B)$, forcing $B$ **right-odd**.
- At $C$, since $y(C) \in (y(B), y(A)]$ and every vertex before $R_{-1}$ has height $< y(C) + H$, the first visit to $y = y(C) + H$ is on $R_{-1}$ at $x_1(y(C)) < x(C)$, forcing $C$ **right-odd**.

By block exclusion, Cycle 1 admits at most $1$ left-odd cut total and at most $2$ right-odd cuts total. Since $S_1 = 3$, **both $B$ and $C$ must succeed as right-odd cuts in Cycle 1**:
1. From $B$ right-odd: $C = B + z$ lies strictly on $B$'s central arc, forcing $z_x < 0$.
2. From $C$ right-odd (shifted so $C = (0, H)$): $B = (-z_x, H - z_y)$ has $x(B) = -z_x > 0$ and $y(B) = H - z_y \in (0, H)$. The preceding edge $t$ goes from $A$ (at height $H + \delta_t - z_y \ge H$) to $B$, crossing $y = H$ at $x(t(H)) = -z_x + z_y\sigma(t) = z_y(\sigma(t) - \sigma(z))$. For $t$ not to intersect $u = \{0\} \times [0, H]$ on $[H - z_y, H] \subset (0, H]$, we must have $x(t(H)) > 0$, i.e. $\sigma(z) < \sigma(t)$.
3. If $z_y = \delta_t$, then $f(y(A)) = x(C) - x(A) = \delta_t(\sigma(z) - \sigma(t)) < 0$, contradicting $f > 0$. Thus $z_y < \delta_t$ strictly!
4. Since $\sigma(t)$ is a strict convex combination of $\sigma(z)$ and $\sigma(\tilde{t})$, $\sigma(z) < \sigma(t)$ implies $\sigma(z) < \sigma(t) < \sigma(\tilde{t})$. And $f(y(C)) > 0$, $f(y(A)) > 0$ give $\sigma(R_{-1}) > \sigma(\tilde{t})$ and $\sigma(R_1) > \sigma(\tilde{t})$.

Now examine $P_2 = (R_{-1}, z, t, R_1)$ in Cycle 2:
- On $[y(C), y(A)]$, $x(t(y(A))) = x(A) + z_y(\sigma(z) - \sigma(t)) < x(A) = x(R_{-1}(y(A)))$ and $x(t(y(C))) = x(C) > x(R_{-1}(y(C)))$. By 1D IVT, $R_{-1}$ and $t$ intersect on $(y(C), y(A))$, confining all simple cuts of Cycle 2 to $\{A, B'\}$.
- At $A$ in Cycle 2, the last visit to $y = y(A)$ is on $R_1$ at $x(R_1(y(A))) > x(A)$, forcing $A$ **left-odd**.
- At $B'$ in Cycle 2, the last visit to $y = y(B')$ is on $R_1$ at $x(R_1(y(B'))) - x(B') = \delta_t(\sigma(R_1) - \sigma(t)) > 0$, forcing $B'$ **left-odd**.

Since $S_2 \ge 2$ (even $S_2 \ge 1$ suffices), at least one vertex $v \in \{A, B'\}$ succeeds as a **left-odd** cut in Cycle 2, while $C$ succeeds as a **right-odd** cut in Cycle 1. Every external vertex $w$ (outside $\{A, B, B', C\}$) lies strictly on the central arc of both cuts, so $x(v) < x(w) < x(C)$ for every external vertex $w$.
- If $t_x \le 0$: then $x(C) = x(B') + t_x \le x(B')$ and $x(C) = x(A) + t_x + z_x < x(A)$ (since $z_x < 0$), contradicting $x(v) < x(w) < x(C)$.
- If $t_x > 0$: then $\sigma(t) = -t_x/\delta_t < 0$, and by hypothesis $E_- \notin \{R_{-1}, R_1\}$, so both endpoints $P_{\text{start}}, P_{\text{end}}$ of $E_-$ are external vertices. Thus $x(v) < x(P_{\text{end}}) < x(P_{\text{start}}) < x(C)$, giving
  $$-(E_-)_x = x(P_{\text{start}}) - x(P_{\text{end}}) < x(C) - x(v) \le \max(t_x, t_x + z_x) = t_x,$$
  contradicting $-(E_-)_x = -\sigma(E_-)(E_-)_y > -\sigma(t)\delta_t = t_x$ (since $\sigma(E_-) < \sigma(L) \le \sigma(t) < 0$ and $(E_-)_y > \delta_{\max} \ge \delta_t$).

In all cases we reach a contradiction, proving $S_1 + S_2 \le 4$. $\square$

### Corollary 1 (Bounded Expected Surplus on $\mathcal{A}(\pi)$)
*In both Position A and Position B,*
$$\mathbb{E}_\pi\!\left[\sum_{(i, j) \in \mathcal{A}(\pi)} (S - 2)\right] < 8.$$

**Proof.**
Fix any tall-rise cyclic order $\tau$. For $t = L$ ($L_x > 0$), at most $2$ gaps $g$ of $\tau$ are adjacent to $E_-$; each contributes at most $2(m - 4)$ to $\sum_{\pi \to \tau} \sum_{\mathcal{A}_L(\pi)} (S - 2)$ by Lemma 4, while every other gap contributes $\le 0$ by Theorem 2, giving total $\le 4(m - 4)$. For $t = U$, at most $2$ gaps are adjacent to $E_+$ (in Position A, where $U_x < 0$) or to $E_-$ (in Position B, where $U_x > 0$), again contributing $\le 4(m - 4)$. Dividing by the $m - 1$ equally likely rising cycles $\pi \to \tau$ yields
$$\mathbb{E}_{\pi \mid \tau}\!\left[\sum_{(i, j) \in \mathcal{A}(\pi)} (S - 2)\right] \le \frac{8(m - 4)}{m - 1} < 8.$$
Averaging over $\tau$ completes the proof. $\square$

---

## 6. Good-Placement Saving on $\mathcal{G}(\pi)$

### Lemma 5 (Good-Placement Saving in Both Positions A and B)
*In both Position A and Position B, for all $m \ge 7$,*
$$\mathbb{E}_\pi\!\left[\sum_{(i, j) \in \mathcal{G}(\pi)} (2 - S)\right] \ge \frac{2(m - 5)(m - 3)}{m - 1} = 2m - 14 + \frac{16}{m - 1} > 2m - 14.$$

**Proof.**
By `058` Lemma 3(1) and 3(3): every $(i, j) \in \mathcal{G}(\pi)$ satisfies $S(i, j) \le 2$; if $i$ is a tall-tall gap strictly bracketing $\sigma(L)$ with both flanking tall rises on the same side of $0$, then $S(i, j) \le 1$ (saving $\ge 1$); symmetrically for $j$ bracketing $\sigma(U)$; and if both $i$ and $j$ are defective brackets simultaneously, $S(i, j) = 0$ (saving $2 = 1 + 1$, so the two savings add without overcounting). Each such tall-tall gap $i$ automatically avoids $\{g_-, g_+\}$ and leaves at least $m - 5$ good gaps $j \notin \{i - 1, i, i + 1, g_-, g_+\}$.

- **In Position A ($\sigma(L) < 0 < \sigma(U)$):** Let $m_-$ and $m_+$ count bulk tall rises with $\sigma(R) \in (\sigma(L), 0)$ and $\sigma(R) \in (0, \sigma(U))$, so $m_- + m_+ = m - 3$. The $2m_-$ ordered pairs $(E_-, R), (R, E_-)$ (with $\sigma(R) < 0$) bracket $\sigma(L)$ on the negative side of $0$, and the $2m_+$ ordered pairs $(E_+, R), (R, E_+)$ (with $\sigma(R) > 0$) bracket $\sigma(U)$ on the positive side of $0$.
- **In Position B ($\sigma(L) < \sigma(U) < 0$):** All $m - 3$ bulk tall rises have $\sigma(R) \in (\sigma(L), 0)$, so the $2(m - 3)$ ordered pairs $(E_-, R), (R, E_-)$ all bracket $\sigma(L)$ on the negative side of $0$.

In both positions there are at least $2(m - 3)$ qualifying ordered pairs of distinct tall rises, each appearing adjacently in a uniform rising cycle $\pi$ with probability $\frac{1}{m - 1}$ and contributing at least $m - 5$ to $\sum_{\mathcal{G}(\pi)} (2 - S)$. $\square$

---

## 7. Close-Placement Surplus and Proof of Theorem 1

On a rising cycle $\pi$, write $v_r := (\pi_r)_x$ (so $\sum_{r=0}^{m-1} v_r = -w$), $X_k - X_{k-1} = v_k$ ($X_{k+m} = X_k - w$), and centered gap coordinates $F_0 = 0$, $F_r - F_{r-1} = v_r + w/m$ ($F_m = 0$). Set $K_- := \#\{k : F_k \le \min F + w\}$ and $K_+ := \#\{k : F_k \ge \max F - w\}$.

As established in `058` Section 6.3 (combining `056` Lemmas 6–7 with the three-rises test of Lemma 3(2), here with $b = l + h = 2$, $\gamma = 1/8$, $M_{\text{ch}} = 17$):
1. **Near-extremal close surplus:** On every $\pi$ (both Position A and Position B),
   $$\sum_{\mathcal{C}(\pi)} (S - 2) \le 336 + 22\big[7(2) + 34 + 7(K_- + K_+)\big] = 1392 + 154(K_- + K_+).$$
2. **Boolean-chain small-ball bound:** If $g$ is the maximum size of a disjoint matching of rising pairs with $|v_{b_t} - v_{a_t}| \ge w/8$, then for $m \ge 6$,
   $$154\,\mathbb{E}_\pi[K_- + K_+] < 616\sqrt{17}\,(g + 1)^{-1/4} m.$$
3. **Middle-sector close crossings & wrong-sense rarity:** At any index $i$ whose $7$-rise neighborhood $\{R_{i-2}, \dots, R_{i+4}\}$ avoids $z, E_-, E_+$ and satisfies $|v_r| < w/4$:
   - $|UL(i)| \le 3$ (cuts in $\{\text{slot }{-1}, 0, 1\}$), $|LU(i)| \le 3$ (cuts in $\{\text{slot }1, 2, 3\}$); in Position A, slot $1$ of $(U, L)$ is left-odd and slot $0$ left-odd forces $(R_i)_x < 0$, while slot $1$ of $(L, U)$ is right-odd and slot $2$ right-odd forces $(R_{i+1})_x < 0$.
   - Neighboring placements $(U, R_{i+1}, L)$ and $(L, R_{i+1}, U)$ satisfy $S \le 2$ unless slot $3$ is left-odd or slot $0$ is right-odd.
   - By the three-rises test (Lemma 3(2)), on any $\pi$, each of the $4$ together wrong-sense types (right-odd at slot $-1, 0$ of $(U, L)$; left-odd at slot $2, 3$ of $(L, U)$) cannot occur at two indices of cyclic distance $\ge 5$ ($\le 9$ per type, $\le 36$ total), and each of the $4$ neighboring wrong-sense types cannot occur at distance $> 8$ ($\le 17$ per type, $\le 68$ total), giving at most $104$ rare wrong-sense indices in total.

### Lemma 6 (Coupled Together-Order Exclusion in Positions A and B with One Short Rise)
*Assume $g < G$ and every unmarked rise (outside the $\le 2G$ matching endpoints and $\{z, E_-, E_+\}$) satisfies $|v_r| < w/4$.*
1. **Position A ($\sigma(L) < 0 < \sigma(U)$):** *Call an index $i$ on $\pi$ **ordinary** if $\{R_{i-2}, \dots, R_{i+4}\}$ avoids all marked rises, $E_- \notin \{R_{i-3}, \dots, R_{i+5}\}$, and $i$ is not among the $\le 104$ rare wrong-sense indices. Then at every ordinary index $i$, both neighboring placements have $S \le 2$ and*
   $$|UL(i)| + |LU(i)| - 4 \le \mathbf{1}_{(R_i)_x (R_{i+1})_x < 0}.$$
2. **Position B ($\sigma(L) < \sigma(U) < 0$):** *Call a rising cycle $\pi$ **typical** if $E_-$ is adjacent on at least one side to a bulk tall rise $R^*$; let $P^* = (R_{k_1}, R_{k_2})$ ($k_2 = k_1 + 1$) be one such $2$-edge subpath containing $E_-$ and $R^*$. On a typical $\pi$, call $i$ **ordinary** if $\{R_{i-2}, \dots, R_{i+4}\}$ avoids all marked rises, $\{R_{k_1}, R_{k_2}\} \cap \{R_{i-3}, \dots, R_{i+5}\} = \emptyset$, and $i$ is not among the $\le 104$ rare wrong-sense indices. Then at every ordinary index $i$, both neighboring placements have $S \le 2$ and*
   $$|UL(i)| + |LU(i)| - 4 \le 0.$$

**Proof.**
In both positions, neighboring $S \le 2$ holds at every ordinary $i$ by (3) above.
1. **Position A:** By (3), every cut of $(U, L)$ lies in $\{-1, 0, 1\}$ and is left-odd with $|UL(i)| \le 2 + \mathbf{1}_{(R_i)_x < 0}$, and every cut of $(L, U)$ lies in $\{1, 2, 3\}$ and is right-odd with $|LU(i)| \le 2 + \mathbf{1}_{(R_{i+1})_x < 0}$. If $(R_i)_x > 0$ or $(R_{i+1})_x > 0$, the claimed inequality holds immediately. Suppose $(R_i)_x < 0$, $(R_{i+1})_x < 0$, and $|UL(i)| + |LU(i)| \ge 5$, so $|UL(i)| \ge 2$ and $|LU(i)| \ge 2$.
   - Since slot $1$ is a single slot, $(U, L)$ has a left-odd cut at slot $-1$ ($X_{i-1} = X_i - (R_i)_x > X_i$) or slot $0$ ($X_i$), hence at coordinate $\ge X_i$.
   - Similarly, $(L, U)$ has a right-odd cut at slot $2$ ($X_i + w$) or slot $3$ ($X_i + w + (R_{i+1})_x < X_i + w$), hence at coordinate $\le X_i + w$.
   - Writing $E_- = R_k$ in the forward lift $i < k < i + m$, avoiding $\{R_{i-3}, \dots, R_{i+5}\}$ gives $i + 6 \le k \le i + m - 4$.
     - The end of $E_-$ (coordinate $X_k + w$) has at least $6 \ge 3$ rises after slot $-1$/$0$ and at least $3$ rises before slot $-1$/$0$, so Lemma 3(2) gives $X_k + w > X_i$.
     - The start of $E_-$ (coordinate $X_{k-1} + w$) has at least $4 \ge 3$ rises after slot $2$/$3$ and at least $5 \ge 3$ rises before slot $2$/$3$, so Lemma 3(2) gives $X_{k-1} + w < X_i + w$, i.e. $X_{k-1} < X_i$.
   - Combining gives $-(E_-)_x = X_{k-1} - X_k < w$, contradicting $-(E_-)_x > L_x > w$.

2. **Position B:** Every bulk tall rise has $(R_r)_x < 0$, so at every ordinary $i$ we automatically have $(R_i)_x < 0$ and $(R_{i+1})_x < 0$. If $|UL(i)| + |LU(i)| \ge 5$, then as above $(U, L)$ has a left-odd cut at coordinate $\ge X_i$ and $(L, U)$ has a right-odd cut at coordinate $\le X_i + w$. In the forward lift $i < k_1 < k_2 = k_1 + 1 < i + m$, avoiding $\{R_{i-3}, \dots, R_{i+5}\}$ gives $i + 6 \le k_1 < k_2 \le i + m - 4$.
   - The end of $R_{k_2}$ (coordinate $X_{k_2} + w$) has $\ge 7 \ge 3$ rises after slot $-1$/$0$ and $\ge 3$ rises before slot $-1$/$0$, giving $X_{k_2} + w > X_i$.
   - The start of $R_{k_1}$ (coordinate $X_{k_1 - 1} + w$) has $\ge 4 \ge 3$ rises after slot $2$/$3$ and $\ge 5 \ge 3$ rises before slot $2$/$3$, giving $X_{k_1 - 1} < X_i$.
   - Combining gives $-(E_-)_x - (R^*)_x = X_{k_1 - 1} - X_{k_2} < w$, contradicting $-(E_-)_x - (R^*)_x > L_x + U_x = w$. $\square$

### Completion of the Proof of Theorem 1
Set $G := 5 \times 10^{13}$, so $616^4 \cdot 17^2 = 41{,}612{,}201{,}365{,}504 < G + 1$ and $616\sqrt{17}(G + 1)^{-1/4} < 1$. By Lemma 3(3), Corollary 1, and Lemma 5, across all $m \ge 7$ in both Position A and Position B:
$$\mathbb{E}_\pi\!\left[\sum_{\mathcal{N} \cup \mathcal{A} \cup \mathcal{G}} (S - 2)\right] < 48 + 8 - (2m - 14) = 70 - 2m.$$
Let $g$ be the maximum size of a disjoint matching of rising pairs with $|v_{b_t} - v_{a_t}| \ge w/8$.

- **Case 1 ($g \ge G$):** $\mathbb{E}_\pi[\sum_{\mathcal{C}} (S - 2)] < 1392 + m$. Total expected surplus is $< 1462 - m \le 0$ for all $m \ge 1462$.
- **Case 2 ($g < G$, some unmarked rise has $|v_j| \ge w/4$):** Mark the $\le 2G$ matching endpoints plus $\{z, E_-, E_+\}$ ($k \le 2G + 3$ marked rises). All unmarked rises lie in an interval of length $< w/8$, hence share a common sign with $|v_j| > w/8$ and (for $m \ge 16$) $|v_j + w/m| > w/16$. Partitioning the $m$ gaps into $k$ monotone blocks between marked rises puts $\le 17$ gaps of each block in $K_-$ and $\le 17$ in $K_+$, so $K_- + K_+ \le 34(2G + 3)$ deterministically. Thus $\sum_{\mathcal{C}} (S - 2) \le 1392 + 5236(2G + 3)$, and total expected surplus is
  $$< 5236(2G + 3) + 1462 - 2m \le 0 \qquad \text{for all } m \ge M_* := 2618(2G + 3) + 731.$$
- **Case 3 ($g < G$, every unmarked rise has $|v_j| < w/4$):**
  - *Position A:* On every $\pi$, at most $7$ indices contain $z$ in their $7$-rise neighborhood (surplus $\le 48$ each, total $\le 336$), and at most $7(2G + 2) + 2 + 104$ other indices are non-ordinary (surplus $\le 22$ each, total $\le 154(2G + 2) + 2332$). By Lemma 6(1), ordinary indices contribute at most the number of sign changes of $(R_i)_x$ around $\pi$, which is $\le m$. Total expected surplus is $< 154(2G + 2) + 2738 - m \le 0$ for all $m \ge 154(2G + 2) + 2738 < M_*$.
  - *Position B:* A rising cycle $\pi$ is atypical iff $E_-$ is sandwiched between $E_+$ and $z$ (probability $\frac{2}{(m - 1)(m - 2)}$). On any atypical cycle, $\sum_{\mathcal{C}} (S - 2) \le 7 \cdot 48 + (m - 7) \cdot 22 = 22m + 182$, contributing at most $\frac{2(22m + 182)}{(m - 1)(m - 2)} \le 1$ (for $m \ge 54$) to the expectation. On every typical cycle, Lemma 6(2) gives $\le 0$ at every ordinary index, while non-ordinary indices contribute at most $336 + 22[7(2G + 2) + 3 + 104] = 154(2G + 2) + 2690$. Total expected surplus is $< 154(2G + 2) + 2761 - 2m \le 0$ for all $m \ge 77(2G + 2) + 1381 < M_*$.

In every case $\mathbb{E}_\pi[\sum_{\text{placements}} (S - 2)] \le 0$ for all $m \ge M_*$, proving $p(s) \le p(s') \le 2/(n - 1)$. $\blacksquare$

---

## 8. Accounting for the Two Known Obstructions (`013` and `023`)

1. **Four same-sense cuts (`013-four-same-sense-cuts.md`):** Occurs outside the small-projection regime $|v_r| < w/4$ (hence outside Lemma 6), where the coarse $22$-per-index bound and the Boolean-chain small-ball / monotone-block bounds govern $\mathcal{C}(\pi)$.
2. **Two rare rises spanning the transverse range (`023-opposite-tail-drift-obstruction.md`):** The two rare rises can keep the near-extremal band count of linear size, defeating the band estimate alone. It is resolved jointly by Theorem 2 (which cancels $\mathcal{A}$ down to $< 8$) and Lemma 6 (which couples $(U, L)$ and $(L, U)$ via $E_-$ in Position A, and via $(E_-, R^*)$ in Position B).

---

## 9. Candidate extension to two short rises

The [subsequent two-short-rise proof](004-two-short-rise-one-one.md) supersedes the draft below and also handles parallel secondaries.

The handoff proposes extending the coupled short-rise argument to two short rises under a nonparallelism hypothesis (needed because when $\sigma(t_1) = \sigma(t_2) = s_0$, two short rises $z_1, z_2$ can join $E_+$ to give $3$ labels with $\ell(v) > 0$, so Lemma 1 no longer forces `HasClosedDepthTwo`).

**UNVERIFIED-DRAFT. Two-short-rise opposite-tail $(1,1)$ extension.**
*There exists a uniform constant $M_2$ such that every admissible closed step list $s$ of length $n = m + 3$ with $m \ge M_2$ satisfies $p(s) \le 2/(n - 1)$ whenever:*
1. *there are three strictly descending labels $u, L, U$ with $\sigma(L) < \sigma(U)$ strictly;*
2. *exactly two rising labels $z_1, z_2$ satisfy $0 < (z_1)_y, (z_2)_y \le \delta_{\max}$, and all remaining $m - 2$ rising labels are tall ($> \delta_{\max}$);*
3. *the strict tall-rise tail counts satisfy $l = 1$ and $h = 1$.*

**Proposed argument.**
1. **Perturbation:** Lemma 2 applies verbatim (pushing bulk tall rises tied with $\sigma(L)$ or $\sigma(U)$ strictly inside $(\sigma(L), \sigma(U))$ and compensating on $E_-$ or $E_+$, then taking a generic non-centered $x$-perturbation), preserving all heights and $(l', h') = (1, 1)$.
2. **Four-rises test & universal slot bound:** Any $4$ rises contain at least $2$ tall rises ($> 2\delta_{\max} \ge D$), replacing the three-rises test. Every residual cycle has $S \le 2 + 2(4 + 4) = 18$ (surplus $\le 16$).
3. **Short-rise-affected non-close placements:**
   - Rising cycles $\pi$ in which $z_1, z_2$ lie within cyclic distance $\le 4$ occur with probability $\le \frac{8}{m - 1}$; on any such cycle, at most $8m + O(1)$ non-close placements have a secondary adjacent to $\{z_1, z_2\}$ or separated by $\le 1$ tall rise, contributing at most $\frac{8}{m - 1}(128m + O(1)) = O(1)$ to the expectation.
   - When $d_{\mathbb{Z}/m\mathbb{Z}}(z_1, z_2) \ge 5$: placements where both $L$ and $U$ are adjacent to $\{z_1, z_2\}$ (or short-rise-near) number $\le 16$ per $\pi$ (surplus $\le 256$). Placements where exactly one secondary $t$ is adjacent to one short rise $z_r$ and the other secondary $t'$ is tall-flanked and separated by $\ge 2$ tall rises from $\{z_1, z_2\}$ are paired by the exact involution $(t, z_r) \leftrightarrow (z_r, t)$ of **Theorem 2** (conditioning on the cyclic order of the $m - 1$ rises other than $z_r$), contributing $< 16$ in expectation.
4. **Good placements $\mathcal{G}_2(\pi)$:** Neither secondary adjacent to $\{z_1, z_2\}$, separated by $\ge 2$ tall rises. Every qualifying adjacent pair $(E_-, R)$ or $(E_+, R)$ leaves at least $m - 7$ good gaps for the other secondary, giving expected saving $\ge \frac{2(m - 7)(m - 4)}{m - 1} > 2m - 20$.
5. **Close placements $\mathcal{C}(\pi)$:** Mark $z_1, z_2$ alongside $E_-, E_+$ and the $\le 2G$ matching endpoints ($\le 2G + 4$ marked rises). With the four-rises test, rare wrong-sense indices number $\le 4(11) + 4(19) = 120$. Lemma 6 holds verbatim using the $11$-rise neighborhood $\{R_{i-4}, \dots, R_{i+6}\}$ for $E_-$ in Position A (giving close surplus $\le m + O(1)$) and the $12$-rise neighborhood for $(E_-, R^*)$ in Position B (giving close surplus $\le O(1)$, with atypical cycles having probability $\frac{6}{(m - 1)(m - 2)}$). Comparing against the $> 2m - 20$ good-placement saving yields $\mathbb{E}_\pi[\sum(S - 2)] \le 0$ for sufficiently large $m$, provided the adapted estimates are proved.

---

The isolated pair check on one fixture does not establish the extension. In particular, the pairing argument needs a uniform locality proof in the presence of the second short rise, including that the exceptional placements omitted by the pairing are bounded after averaging. The close-placement bound also needs its large-matching and monotone-block cases checked with both short rises.

## 10. Dependency Audit Table

| Component | Source | Status |
| :--- | :--- | :--- |
| $\mathrm{GL}_2(\mathbb{R})$ invariance (`treatProb_mapLinear`) | `Rwd/Symmetries.lean` | Machine-verified in Lean trunk |
| Cyclic ordering ratio (`treatProb_eq_cyclicOrdering_ratio`) | `Rwd/Symmetries.lean` | Machine-verified in Lean trunk |
| Collinear bound (`treatProb_eq_zero_of_collinear`) | `Rwd/HalfPlane.lean` | Machine-verified in Lean trunk |
| Openness/LSC (`exists_pos_treatProb_le_of_close`) | `Rwd/DepthTwo.lean` | Machine-verified in Lean trunk |
| Depth $\le 2$ bound (`treatProb_le_of_closedDepthTwo`) | `Rwd/DepthTwo.lean` | Machine-verified in Lean trunk |
| Parallel secondaries $\implies$ `HasClosedDepthTwo` | **New (Lemma 1)** | Proved above |
| Two-stage exact $(1, 1)$ perturbation | **New (Lemma 2)** | Proved above |
| Three-rises test, universal bounds, pointwise $S \le 3$ on $\mathcal{A}$ | `058-one-short-rise.md` (Lemma 2, Thm 2) | Summarized in Lemmas 3–4 |
| Coupled Short-Rise Pair Theorem ($S(t,z)+S(z,t) \le 4$) | **New (Theorem 2, Corollary 1)** | Proved above; stress-tested in the reproduction script |
| Good-placement saving $> 2m - 14$ (Positions A & B) | `055` / `058` + Pos B check (Lemma 5) | Proved above |
| Near-extremal $K_\pm$, Boolean-chain small-ball, middle-sector crossings | `056` (Lemmas 6–7), `058` (§6.3) | Used in §7 |
| Coupled together-order exclusion (Pos A via $E_-$, Pos B via $(E_-, R^*)$) | `055` Lemma 8 + **New Pos B (Lemma 6)** | Proved above; stress-tested in the reproduction script |
| Two-short-rise extension ($\sigma(L) < \sigma(U)$) | **New (Theorem 3)** | Unverified draft in §9; one isolated fixture checked |

## Reproduction

Run `python3 notes/scripts/one-short-rise-one-one/verify.py`. It checks the one-short-rise threshold arithmetic, enumerates the separated placements on five nine-step lists, and tests the close-placement exclusion on two fifteen-step lists. The two-short-rise check tests only isolated pairs on one list. The audit also supplied the endpoint-contact argument in Theorem 2 and made the perturbation and other positive-rank reductions explicit.
