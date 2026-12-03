Status: PROVED-INFORMAL (Gemini 4 Neon, independently checked in this repository).

# Exact $2/(n-1)$ Bound under the Depth-Three Individual-Drop Hypothesis

- **Repository**: `https://github.com/yescallop/rwd.git`
- **Base commit**: `7ab1da1bda31591a77083fa42b66b1d6a43fa9ff`
- **Track**: Track C (unifies and closes the depth-three individual-drop frontier)

---

## 1. Main Theorem

**Theorem (Uniform Individual-Drop Theorem).**
*There exists an explicit absolute constant*
$$M := 261{,}800{,}000{,}005{,}768 \;<\; 3 \times 10^{17}$$
*such that every admissible closed planar step list $s$ of length $n = m + 3$ with $m \ge M$ satisfies*
$$p(s) \le \frac{2}{n - 1}$$
*whenever there is a linear height coordinate $y$ in which exactly three labels $u, t_1, t_2$ are strictly descending ($u_y, t_{1y}, t_{2y} < 0$) and every remaining label $R_1, \dots, R_m$ satisfies the individual-drop threshold*
$$(R_j)_y > \max(-t_{1y}, -t_{2y}) \qquad (j = 1, \dots, m).$$
*The threshold $M$ is completely uniform in all heights, lengths, and slopes, and no genericity or non-tie assumption is required.*

**Conventions & Notation.**
By $\mathrm{GL}_2(\mathbb{R})$ invariance of $p(s)$ (`Rwd.StepList.treatProb_mapLinear` in `Rwd/Symmetries.lean`), we fix a Cartesian coordinate system $(x, y)$ in which $y$ is the given height coordinate. Write $\delta_i := -(t_i)_y > 0$ for $i \in \{1, 2\}$, $D := \delta_1 + \delta_2$, and $H := -u_y > 0$. Since every label has $v_y \ne 0$ (all $m$ rises have $(R_j)_y > \max(\delta_1, \delta_2) > 0$), the inverse slope
$$\sigma(v) := \frac{v_x}{v_y} \in \mathbb{R}$$
is well-defined for all $n = m + 3$ labels. Closedness $\sum_{v \in s} v = 0$ implies
$$H = \sum_{j=1}^m (R_j)_y - D > m\max(\delta_1, \delta_2) - D \ge (m - 2)\max(\delta_1, \delta_2).$$
In particular, for every $m \ge 6$ we have $H > 4\max(\delta_1, \delta_2) \ge 2D > D$.

We say $s$ has *closed Tukey depth at most $2$* (`Rwd.StepList.HasClosedDepthTwo` in `Rwd/DepthTwo.lean`) if there exist two indices $a, b$ and a linear functional $\ell : \mathbb{R}^2 \to \mathbb{R}$ with $\ell(s_a) > 0$ and $\ell(s_j) \le 0$ for all $j \notin \{a, b\}$. Whenever $s$ is collinear (`Rwd.StepList.treatProb_eq_zero_of_collinear` in `Rwd/HalfPlane.lean`) or satisfies `HasClosedDepthTwo` (`Rwd.StepList.treatProb_le_of_closedDepthTwo` in `Rwd/DepthTwo.lean`), the verified Lean trunk gives $p(s) \le 2/(n-1)$ for all $n \ge 3$.

---

## 2. Explicit Complete Case Split & Perturbation Roadmap

Given any admissible closed list $s$ satisfying the theorem's height hypothesis with $m \ge M$:

1. **Case 1 (Three parallel descents)**: $\sigma(t_1) = \sigma(t_2) = \sigma(u)$.
   - Shear $(x, y) \mapsto (x - \sigma(u)y, y)$ and reflect $(x, y) \mapsto (x, -y)$ so the three descents become $(0, h_1), (0, h_2), (0, H)$ and the $m$ rises become $(x_j, -b_j)$ with $b_j > \max(h_1, h_2)$.
   - Perturb **only** the $m$ widths $x_1, \dots, x_m$ inside the zero-sum hyperplane $\sum_{j=1}^m \Delta x_j = 0$ within the openness radius $\delta > 0$ of `exists_pos_treatProb_le_of_close` so that no proper nonempty subset of $\{x_1, \dots, x_m\}$ sums to $0$. This preserves closedness, nonzero steps, all heights $b_j > \max(h_1, h_2)$, parallelism of the three vertical steps, and $p(s) \le p(s')$.
   - Check collinearity / `HasClosedDepthTwo` on $s'$ (if true, done by verified trunk). Otherwise `¬ s'.HasClosedDepthTwo` forces at least $3$ positive and $3$ negative widths, and **Section 4** (auditing `043`) proves $p(s') \le 2/(n-1)$ for all $m \ge 6$.

2. **Case 2 (Centered non-parallel secondaries)**: $\det(u, t_1 + t_2) = 0$ and $\sigma(t_1) \ne \sigma(t_2)$.
   - Label $L, U \in \{t_1, t_2\}$ so $\sigma(L) < \sigma(U)$. Since $\sigma(L + U) = \frac{\delta_L \sigma(L) + \delta_U \sigma(U)}{\delta_L + \delta_U}$ is a strict convex combination, $\sigma(L) < \sigma(u) < \sigma(U)$ strictly.
   - Shear $(x, y) \mapsto (x - \sigma(u)y, y)$ so $u = (0, -H)$, $\sigma(u) = 0$, $\sigma(L) < 0 < \sigma(U)$, and $L_x + U_x = 0$.
   - Perturb **only** the $m$ rising widths $(R_j)_x$ inside $\sum_{j=1}^m \Delta x_j = 0$ (leaving $u, L, U$ and all $y$-coordinates untouched) within $\delta$ so that all rising slopes are distinct and avoid $\{\sigma(L), 0, \sigma(U)\}$. This preserves closedness, nonzero steps, height margins, centering $L_x + U_x = 0$, and $p(s) \le p(s')$.
   - Check collinearity / `HasClosedDepthTwo` on $s'$. Otherwise split by the secondary tail ranks $L_i, R_i$ (rises strictly below/above each secondary slope):
     - **Subcase 2a (Large rank)**: $\min(L_i, R_i) \ge 27$ for either secondary $\implies$ **Lemma 4** ($m \ge 54$).
     - **Subcase 2b (Same-tail bounded ranks)**: both tails on the same end, union size $r \le 26$ ($r \ge 2$ by Lemma 1) $\implies$ **Lemma 5** ($m \ge 212$).
     - **Subcase 2c (Opposite-tail bounded ranks)**: $l \le 26$ rises below $\sigma(L)$ and $h \le 26$ rises above $\sigma(U)$ ($l, h \ge 1$ by Lemma 1) $\implies$ **Section 5** ($m \ge 4433$).

3. **Case 3 (Non-centered secondaries)**: $\det(u, t_1 + t_2) \ne 0$.
   - Perturb the $x$-coordinates of **all $n = m + 3$ steps** inside $\sum_{i=1}^n \Delta x_i = 0$ within $\delta$ (shrunk so $\det(u', t'_1 + t'_2) \ne 0$ persists, since $\det \ne 0$ is open) so that **all $n$ inverse slopes $\sigma'(v)$ are pairwise distinct**. Every slope tie — including $\sigma(t_1) = \sigma(t_2) \ne \sigma(u)$, $\sigma(u) = \sigma(t_i)$, and $\sigma(R_j) \in \{\sigma(u), \sigma(t_1), \sigma(t_2)\}$ — is removed simultaneously while preserving closedness, nonzero steps, all height margins, $\det(u', t'_1 + t'_2) \ne 0$, and $p(s) \le p(s')$.
   - Check collinearity / `HasClosedDepthTwo` on $s'$. Otherwise label $L, U \in \{t'_1, t'_2\}$ with $\sigma'(L) < \sigma'(U)$ and split by secondary tail ranks:
     - **Subcase 3a (Large rank)**: $\min(L_i, R_i) \ge 27$ for either secondary $\implies$ **Lemma 4** ($m \ge 54$).
     - **Subcase 3b (Same-tail bounded ranks)**: both tails on the same end, $2 \le r \le 26$ $\implies$ **Lemma 5** ($m \ge 212$).
     - **Subcase 3c (Opposite-tail bounded ranks, $\max(l, h) \ge 2$)**: $1 \le l, h \le 26$ with $\max(l, h) \ge 2$ (arbitrary position of $\sigma'(u')$) $\implies$ **Section 6.1** ($m \ge 130{,}900{,}000{,}072{,}288$).
     - **Subcase 3d (Opposite-tail ranks $(1, 1)$)**: $l = h = 1$. By **Lemma 1(3)**, `¬ s'.HasClosedDepthTwo` forces $\sigma'(L) < \sigma'(u') < \sigma'(U)$ strictly $\implies$ **Section 6.2** ($m \ge M = 261{,}800{,}000{,}005{,}768$).

**Why checking `HasClosedDepthTwo` after perturbation is valid.** Because `exists_pos_treatProb_le_of_close` (`Rwd/DepthTwo.lean`) guarantees $p(s) \le p(s')$, proving $p(s') \le 2/(n-1)$ suffices. If $s'$ is collinear or satisfies `HasClosedDepthTwo`, the verified trunk gives $p(s) \le p(s') \le 2/(n-1)$ immediately; otherwise `¬ s'.HasClosedDepthTwo` holds directly on $s'$, with no need to transport depth from $s$ to $s'$.

**Why the hyperplane perturbations always exist.** In Case 1 ($m \ge 2$), each proper nonempty subset $I \subsetneq \{1, \dots, m\}$ defines a proper affine hyperplane $\sum_{j \in I} (x_j + \Delta x_j) = 0$ inside $V_m := \{\Delta x \in \mathbb{R}^m : \sum_{j=1}^m \Delta x_j = 0\}$. In Case 2 ($m \ge 2$), each slope equality $(R_j)_x + \Delta x_j = c(R_j)_y$ or $(R_j)_y((R_k)_x + \Delta x_k) = (R_k)_y((R_j)_x + \Delta x_j)$ ($j \ne k$) defines a proper affine hyperplane in $V_m$ (for $j \ne k$, the functional $(R_j)_y \Delta x_k - (R_k)_y \Delta x_j$ is not proportional to $\sum \Delta x_r$ because $(R_j)_y, (R_k)_y > 0$ have opposite signs in the linear form). In Case 3 ($n \ge 3$), each slope equality $y_k(x_j + \Delta x_j) = y_j(x_k + \Delta x_k)$ ($j \ne k$) has zero coefficient on any third coordinate $r \notin \{j, k\}$, so it defines a proper affine hyperplane in $V_n := \{\Delta x \in \mathbb{R}^n : \sum_{i=1}^n \Delta x_i = 0\}$. In every case, a finite union of proper affine hyperplanes has empty interior, so every open ball around $0$ contains a valid perturbation. Because every step has $y_i \ne 0$ and $y_i$ is unchanged, every perturbed step remains nonzero, so $s'$ is a valid admissible closed `StepList n`.

---

## 3. Shared Raw-Deletion Toolkit (Lemmas 1–6)

Throughout Cases 2 and 3, we use **raw deletion of $u$**. Fix a cyclic ordering $\pi$ of the $m$ rising labels $R_1, \dots, R_m$. There are $m(m+1)$ placements of the two labeled secondaries $L, U$ into the $m$ gaps of $\pi$ (counting relative order when both occupy the same gap):
- **$2m$ together placements**: $(U, L)$ or $(L, U)$ in the same gap $i$ (immediately after $R_i$);
- **$2m$ neighboring placements**: $(U, R_{i+1}, L)$ or $(L, R_{i+1}, U)$ in consecutive gaps $i$ and $i+1$;
- **$m(m-3)$ nonneighboring placements**: $L$ and $U$ in distinct gaps separated by at least two rises in both cyclic directions (valid for $m \ge 4$).

Call the $4m$ together and neighboring placements **close placements**, grouped into $m$ blocks of four indexed by $i \in \mathbb{Z}/m\mathbb{Z}$. For each residual cycle (cyclic ordering of $\{R_1, \dots, R_m, L, U\}$), let $S$ be the number of slots where inserting $u$ yields a simple closed $n$-walk. By `Rwd.StepList.treatProb_eq_cyclicOrdering_ratio` (`Rwd/Symmetries.lean`), since there are $(m-1)!$ rising cyclic orders and $m(m+1)$ residual cycles per rising cycle,
$$p(s') = \frac{\mathbb{E}_\pi\!\left[\sum_{\text{placements}} S\right]}{(n - 1) m (m + 1)} = \frac{2}{n - 1} + \frac{1}{(n - 1) m (m + 1)} \, \mathbb{E}_\pi\!\left[\sum_{\text{placements}} (S - 2)\right].$$
It therefore suffices in every branch of Cases 2 and 3 to prove $\mathbb{E}_\pi[\sum_{\text{placements}} (S - 2)] \le 0$.

---

### Lemma 1 (Slope-Cut Consequences of `¬ HasClosedDepthTwo`)

*Let $s'$ be a non-collinear admissible closed list with `¬ s'.HasClosedDepthTwo`, three descents $u, t_1, t_2$, and $m$ rises (all $v_y \ne 0$).*
1. *For every nonzero linear functional $\ell : \mathbb{R}^2 \to \mathbb{R}$, at least $3$ labels satisfy $\ell(v) > 0$. In particular, for every $c \in \mathbb{R}$,*
   $$\#\{R : \sigma(R) > c\} + \#\{d \in \{u, t_1, t_2\} : \sigma(d) < c\} \ge 3,$$
   $$\#\{R : \sigma(R) < c\} + \#\{d \in \{u, t_1, t_2\} : \sigma(d) > c\} \ge 3.$$
2. *Suppose $\sigma(L) < \sigma(U)$ and no rising slope equals $\sigma(L)$ or $\sigma(U)$. Let $l := \#\{R : \sigma(R) < \sigma(L)\}$ and $h := \#\{R : \sigma(R) > \sigma(U)\}$. Then $l \ge 1$ and $h \ge 1$. Moreover, if $r := \#\{R : \sigma(R) < \sigma(U)\}$ is the total count below $\sigma(U)$, then $r \ge 2$ (and symmetrically $\#\{R : \sigma(R) > \sigma(L)\} \ge 2$).*
3. *Under the hypotheses of (2), if $l = h = 1$ and $\sigma(u) \notin \{\sigma(L), \sigma(U)\}$, then necessarily*
   $$\sigma(L) < \sigma(u) < \sigma(U).$$

**Proof.**
1. Since $s'$ is non-collinear and $\sum v = 0$, every nonzero $\ell$ is strictly positive on at least one label; `¬ s'.HasClosedDepthTwo` then forces $|\{v : \ell(v) > 0\}| \ge 3$. Taking $\ell(x, y) = x - cy$ gives $\ell(R) > 0 \iff \sigma(R) > c$ for rises ($R_y > 0$) and $\ell(d) > 0 \iff \sigma(d) < c$ for descents ($d_y < 0$). Taking $\ell(x, y) = cy - x$ gives the second inequality.
2. If $l = 0$, pick $c$ strictly between $\sigma(L)$ and $\min(\{\sigma(U)\} \cup \{\sigma(R)\})$. Then no rise has $\sigma(R) < c$, and at most two descents ($u, U$) have $\sigma(d) > c$, contradicting the second inequality in (1). Symmetrically $h \ge 1$. For $r = \#\{R : \sigma(R) < \sigma(U)\}$, pick $c$ strictly between $\sigma(U)$ and $\min\{\sigma(R) : \sigma(R) > \sigma(U)\}$ (if $h = 0$, pick any $c > \sigma(U)$). Then $\{R : \sigma(R) < c\}$ has size $r$, and among $\{u, L, U\}$ only $u$ can satisfy $\sigma(d) > c$, giving $r + 1 \ge 3$, i.e. $r \ge 2$.
3. Suppose $l = h = 1$ with unique upper rise $E_+$ ($\sigma(E_+) > \sigma(U)$) and suppose for contradiction $\sigma(u) > \sigma(U)$. Choose $c$ strictly between $\max(\{\sigma(L)\} \cup \{\sigma(R) : R \ne E_+\})$ and $\sigma(U)$. Then $\{R : \sigma(R) > c\} = \{E_+\}$ (size $1$) and $\{d \in \{u, L, U\} : \sigma(d) < c\} = \{L\}$ (size $1$), summing to $2 < 3$, contradicting (1). Symmetrically, $\sigma(u) < \sigma(L)$ is impossible when $l = 1$. $\square$

---

### Lemma 2 (Central-Arc Sign, Two-Rises Test, and Universal Slot Bounds)

*Assume $m \ge 6$, $u = (0, -H)$ ($H > 0$), and $(R_j)_y > \max(\delta_L, \delta_U)$ for all $j$. Consider any residual cycle and any slot where inserting $u$ yields a simple closed walk. Translate the residual open path to start at $(0, 0)$ (bottom of $u$) and end at $(0, H)$ (top of $u$).*
1. **Central-arc dichotomy**: *The last visit to $y = 0$ strictly precedes the first visit to $y = H$. The open subpath between them (the **central arc**) lies entirely in $\{x > 0\}$ (**left-odd**) or entirely in $\{x < 0\}$ (**right-odd**).*
2. **Two-rises test**: *Every vertex $v$ of the residual open path with at least two rises strictly before it and at least two rises strictly after it lies strictly on the central arc ($x(v) > 0$ for left-odd, $x(v) < 0$ for right-odd).*
3. **Universal slot bounds**: *Call a slot **nonlocal** if the two edges immediately before it and the two edges immediately after it are all rises. At most one nonlocal slot can be left-odd (unique strict global minimum of $x$) and at most one can be right-odd (unique strict global maximum of $x$). Consequently:*
   - *every together placement has $S \le 2 + 5 = 7$ (at most $5$ local slots);*
   - *every neighboring placement has $S \le 2 + 6 = 8$ (at most $6$ local slots);*
   - *every residual cycle has $S \le 2 + 8 = 10$;*
   - *the four close placements at any index $i$ have combined surplus over $8$ at most $2(7 - 2) + 2(8 - 2) = 22$.*

**Proof.**
1. Moving from a visit to $y = H$ to a later visit to $y = 0$ requires total drop $\ge H$, impossible since the residual path has total drop $D < H$. Every point of the open central arc has $0 < y < H$ and avoids $u = \{0\} \times [0, H]$ by simplicity, so by connectedness (1D IVT on $x$) it lies entirely in $\{x > 0\}$ or entirely in $\{x < 0\}$.
2. Any point at or after a vertex $v$ preceded by two rises has height $\ge 2\max(\delta_L, \delta_U) - D > 0$, so $v$ strictly follows the last visit to $y = 0$. Symmetrically, if two rises follow $v$, every point at or before $v$ has height $< H$, so $v$ strictly precedes the first visit to $y = H$.
3. At a nonlocal slot, every proper nonempty prefix either consists of one rise (height $> 0$) or contains the first two rises (total rise $> D$, hence height $> 0$); symmetrically every proper nonempty suffix has height $> 0$. Thus every vertex other than the cut vertex lies on the central arc, forcing a left-odd (resp. right-odd) nonlocal cut to be the unique strict global minimum (resp. maximum) of $x$ on the residual cycle. Counting slots within edge-distance $2$ of $\{L, U\}$ gives $5$ local slots for together placements ($R_{i-1}, R_i, U, L, R_{i+1}, R_{i+2}$), $6$ for neighboring placements ($R_{i-1}, R_i, U, R_{i+1}, L, R_{i+2}$), and at most $8$ in general. $\square$

---

### Lemma 3 (Nonneighboring $S \le 2$, Moving-Singleton Defect, and Distinguished-Slope Deficit)

*Assume $m \ge 6$, $u = (0, -H)$, and no rising slope equals $\sigma(L), 0,$ or $\sigma(U)$.*
1. **Nonneighboring $S \le 2$ (`031`)**: *Every nonneighboring placement of $L, U$ on any rising cycle $\pi$ satisfies $S \le 2$.*
2. **Moving-singleton defect (`018`)**: *Fix a rising cycle $\pi$ and the gap of one secondary $t_2$. Consider any $k \ge 1$ gaps of $\pi$, all distinct and nonneighboring to $t_2$'s gap, that all strictly bracket $\sigma(t_1)$ in the **same direction** (all increasing $\sigma(b) < \sigma(t_1) < \sigma(c)$, or all decreasing $\sigma(b) > \sigma(t_1) > \sigma(c)$). Then these $k$ placements of $t_1$ admit at most $\max(k, 2)$ simple insertions of $u$ in total (in particular, $\le k + 1$ for all $k \ge 0$, and $\le k$ for $k \ge 2$).*
3. **Distinguished-slope deficit (`006`)**: *Let $J$ count ordered pairs of distinct rising labels $(b, c)$ (summed separately for $t_1 = L$ and $t_2 = U$) that strictly bracket that secondary's slope while having both $\sigma(b), \sigma(c)$ strictly on the same side of $\sigma(u) = 0$. Then*
   $$\mathbb{E}_\pi\!\left[\sum_{\text{nonneigh}} (2 - S)\right] \ge \frac{(m - 3) J}{m - 1}.$$

**Proof.**
1. In a nonneighboring placement, every proper nonempty prefix or suffix containing at least one rise has strictly positive height (if it has one descent, one rise exceeds $\max(\delta_L, \delta_U)$; if it has both descents, it contains at least two rises, exceeding $D$). Hence at any cut between two rises, all other vertices lie on the central arc; at either endpoint $Q_0, Q_1$ of a singleton descent $t \in \{L, U\}$, all vertices outside $\{Q_0, Q_1\}$ lie on the central arc. Thus at most one run (empty or singleton) can supply left-odd cuts (two distinct runs would each lie on the other's central arc, giving $x(v) < x(v') < x(v)$), and similarly for right-odd cuts.

   For a singleton run $(b, t, c)$ with endpoints $Q_0$ (before $t$) and $Q_1 = Q_0 + t$ (after $t$), over the height band $(y(Q_1), y(Q_0))$ of length $\delta_t < \min(b_y, c_y)$:
   - at $y = y(Q_0)$, $b$ is at $x(Q_0)$ and $c$ is at $x(Q_0) + (\sigma(c) - \sigma(t))\delta_t$;
   - at $y = y(Q_1)$, $c$ is at $x(Q_1)$ and $b$ is at $x(Q_1) + (\sigma(t) - \sigma(b))\delta_t$.
   Thus $b$ and $c$ intersect inside $(y(Q_1), y(Q_0))$ if and only if $\sigma(t)$ lies strictly between $\sigma(b)$ and $\sigma(c)$ (a **defective** singleton).
   - If $(b, t, c)$ is **embedded** (say $\sigma(b), \sigma(c) > \sigma(t)$), the crossing of $c$ at $y(Q_0)$ is strictly right of $Q_0$ (forcing $Q_0$ to be left-odd), and the crossing of $b$ at $y(Q_1)$ is strictly left of $Q_1$ (forcing $Q_1$ to be right-odd); signs reverse if $\sigma(b), \sigma(c) < \sigma(t)$. Hence an embedded singleton supplies at most one cut per sense.
   - If $(b, t, c)$ is **defective**, $b$ and $c$ cross, so every simple cut must lie in $\{Q_0, Q_1\}$ (forcing $S \le 2$; if both singletons are defective, $S = 0$). Moreover, an increasing bracket $\sigma(b) < \sigma(t) < \sigma(c)$ forces both $Q_0$ and $Q_1$ to be left-odd, while a decreasing bracket $\sigma(b) > \sigma(t) > \sigma(c)$ forces both to be right-odd.
   In every case $S \le 2$.

2. Assume without loss of generality all $k$ brackets are increasing (all cuts are left-odd; negate $x$ for decreasing brackets). Delete $t_1$ from the cycle (keeping $\pi$ and $t_2$ fixed), and set $w_1 := (t_1)_x$. The $t_1$-deleted cycle has $x$-period $-w_1$. Take any two of the $k$ candidate gaps appearing in forward order in one lift with $x$-coordinates $F$ and $G$. Inserting $t_1$ at the first gives endpoints $F, F + w_1$ and external central-arc vertex $G + w_1$; inserting at the second gives endpoints $G, G + w_1$ and external central-arc vertex $F$. If the first gap has $2$ cuts (so $F + \max(0, w_1) < G + w_1$) and the second has $\ge 1$ cut (so $G + \min(0, w_1) < F$), adding gives $F + G + w_1 < F + G + w_1$, a contradiction. Symmetrically, the second cannot have $2$ cuts while the first has $\ge 1$. Thus either at most one gap succeeds ($\le 2$ cuts total), or every gap has $\le 1$ cut ($\le k$ cuts total), giving at most $\max(k, 2)$ cuts.

3. In a defective increasing bracket $\sigma(b) < \sigma(t) < \sigma(c)$, both cuts are left-odd: at $Q_0$, the last rise $b$ approaches $(0, H)$ from $\{x > 0\}$, requiring $b_x < 0$ ($\sigma(b) < 0$); at $Q_1$, the first rise $c$ leaves $(0, 0)$ into $\{x > 0\}$, requiring $c_x > 0$ ($\sigma(c) > 0$). Symmetrically, a decreasing bracket requires $\sigma(b) > 0$ at $Q_0$ and $\sigma(c) < 0$ at $Q_1$. Hence if $\sigma(b)$ and $\sigma(c)$ have the same sign, at most one of $Q_0, Q_1$ succeeds ($S \le 1$, saving $\ge 1$). If both singletons in a nonneighboring placement qualify, both are defective so $S = 0$ (saving $2 = 1 + 1$), so the two savings add without overcounting. Each counted ordered pair $(b, c)$ is adjacent in a uniform rising cycle $\pi$ with probability $1/(m-1)$ and leaves $m - 3$ nonneighboring gaps for the other secondary, giving $\mathbb{E}_\pi[\sum_{\text{nonneigh}}(2 - S)] \ge (m-3)J/(m-1)$. $\square$

---

### Lemma 4 (Single-Secondary Rank Cutoff, auditing `022`)

*Assume $m \ge 6$ and no rising slope equals $\sigma(t_1)$ or $\sigma(t_2)$. For $i \in \{1, 2\}$, let $L_i, R_i$ count rising slopes strictly below and above $\sigma(t_i)$. Then $p(s') \le 2/(n-1)$ whenever either secondary satisfies*
$$\frac{2 L_i R_i}{m - 1} \ge 27.$$
*In particular, for every $m \ge 54$ (with $L_i + R_i = m$), $p(s') \le 2/(n-1)$ whenever $\min(L_i, R_i) \ge 27$ for either secondary.*

**Proof.** Suppose $2L_1 R_1/(m-1) \ge 27$. Fix a rising cycle $\pi$ having $a$ gaps strictly bracketing $\sigma(t_1)$. For each of the $m$ choices of $t_2$'s gap, excluding $t_2$'s gap and its two neighbors leaves $K = K_+ + K_- \ge a - 3$ eligible bracketing gaps for $t_1$ (split by direction). By Lemma 3(2), these $K$ placements admit at most $(K_+ + 1) + (K_- + 1) = K + 2$ cuts out of budget $2K$, saving at least $K - 2 \ge a - 5$. All other nonneighboring placements have $S \le 2$ (Lemma 3(1)). Summing over all $m$ choices of $t_2$'s gap gives nonneighboring saving $\ge m(a - 5)$, whereas all $4m$ close placements have total surplus $\le 22m$ (Lemma 2(3)). Averaging over $\pi$ gives $\mathbb{E}[a] = 2L_1 R_1/(m-1) \ge 27$, so
$$\mathbb{E}_\pi\!\left[\sum_{\text{placements}} (S - 2)\right] \le 22m - m(\mathbb{E}[a] - 5) = m\left(27 - \frac{2L_1 R_1}{m-1}\right) \le 0.$$
When $L_i + R_i = m$, $m \ge 54$, and $r_i := \min(L_i, R_i) \ge 27$, we have $m - r_i \ge m/2 > (m-1)/2$, hence $2r_i(m-r_i)/(m-1) > r_i \ge 27$. $\square$

---

### Lemma 5 (Last-Level Slope Test & Same-Tail Exact Regime, auditing `016` and `028`)

*Assume $m \ge 6$ and $u = (0, -H)$.*
1. **Last-level slope test (`016`)**: *Put $s_- := \min(\sigma(u), \sigma(L), \sigma(U))$ and $s_+ := \max(\sigma(u), \sigma(L), \sigma(U))$. At any slot for $u$ in a residual cycle, left-odd simplicity is impossible if the last two rises before the slot both have slope $> s_+$ or if the first two rises after it both have slope $< s_-$. Right-odd simplicity is impossible if the first two rises after it both have slope $> s_+$ or the last two rises before it both have slope $< s_-$.*
2. **Outer-sector support (`028`)**: *If the two nearest rises on each side of a proposed slot for $u$ all have slopes $> \max(\sigma(L), \sigma(U))$ (or all $< \min(\sigma(L), \sigma(U))$), then every simple insertion at that slot is supporting (unique strict global minimum or maximum of $x$ on the residual cycle).*
3. **Same-tail exact bound (`028`)**: *Suppose $\sigma(L) < \sigma(U)$, no rising slope equals $\sigma(L), 0,$ or $\sigma(U)$, `¬ s'.HasClosedDepthTwo`, and both secondary tails lie on the same end with union size $r \le 26$ (i.e., either $\#\{R : \sigma(R) < \sigma(U)\} = r \le 26$ or $\#\{R : \sigma(R) > \sigma(L)\} = r \le 26$). Then $p(s') \le 2/(n-1)$ for all $m \ge 212$.*

**Proof.**
1. For a left-odd simple cut (start $(0,0)$, end $(0,H)$, central arc in $\{x > 0\}$), if the first visit $P$ to $y = H$ precedes the endpoint, then $x(P) > 0$, so the height-neutral suffix from $P$ to $(0, H)$ has total $x$-displacement $-x(P) < 0$. It can intersect at most the last two rises (two complete rises exceed $D$, forcing strictly positive net height change). If both of those rises have slope $> s_+ \ge \max(\sigma(L), \sigma(U))$, the weighted mean slope of the rising pieces exceeds that of the descending pieces, forcing $\Delta x > 0$, a contradiction. If the first visit to $y = H$ is $(0, H)$ itself, the last step is a rise approaching $(0, H)$ from $\{x > 0\}$, forcing its slope $< \sigma(u) = 0 \le s_+$, again a contradiction. The bottom test and right-odd reflections are symmetric.
2. Put $s := \max(\sigma(L), \sigma(U))$ (the lower-sector case follows by horizontal reflection). If $\sigma(u) \le s$, then $s_+ = s$ and part (1) rules out both senses. Otherwise $\sigma(u) > s$; choose $c$ strictly between $s$ and $\min(\sigma(u), \text{the 4 nearest rising slopes})$ and set $\Lambda(x, y) := x - cy$. Then $\Lambda > 0$ on $L, U$ and on all four nearest rises. Translate the residual path to start at $(0, 0)$ and end at $-u = (\sigma(u)H, H)$ (working in un-sheared coordinates where $\sigma(u)$ is arbitrary). Any noninitial point $P$ with $y(P) \le 0$ occurs before completion of the second rise (since two full rises exceed $D$), so its prefix uses only $\{L, U\}$ and the first two rises, giving $\Lambda(P) > 0$, whereas on the line of $u$ with $y \le 0$ we have $\Lambda = (\sigma(u) - c)y \le 0$. Symmetrically, any nonfinal point $Q$ with $y(Q) \ge H$ satisfies $\Lambda((-u) - Q) > 0$, avoiding the line of $u$. Points in $0 < y < H$ avoid $u$ by simplicity. Thus the entire open residual path lies strictly on one side of the line of $u$, forcing strict global extremality.
3. By reflection assume $r := \#\{R : \sigma(R) < \sigma(U)\} \le 26$. By Lemma 1(2), $r \ge 2$. On any rising cycle $\pi$, at any close-placement index $i$ whose $7$-rise neighborhood $\{R_{i-2}, \dots, R_{i+4}\}$ avoids all $r$ low rises, every local slot of the four close placements at $i$ has its two nearest rises on each side inside $\{R_{i-2}, \dots, R_{i+4}\}$, hence all $> \sigma(U)$. By part (2) and Lemma 2(3), every slot (local or nonlocal) requires strict global extremality of $x$, so $S \le 2$ (zero surplus). At most $7r$ indices $i$ are affected, contributing close surplus $\le 22 \cdot 7r = 154r$. For the nonneighboring saving, use $U$ as the moving secondary: if $\pi$ has $a$ strict brackets of $\sigma(U)$, each bracket is distinct and nonneighboring to $L$'s gap for exactly $m - 3$ choices of $L$'s gap, so Lemma 3(2) summed over all $m$ choices of $L$'s gap saves at least $(m - 3)a - 2m$. Averaging over $\pi$ ($\mathbb{E}[a] = 2r(m-r)/(m-1)$) yields expected total surplus at most
   $$154r - \left((m - 3)\frac{2r(m - r)}{m - 1} - 2m\right).$$
   For $m \ge 212$ and $2 \le r \le 26$, $\frac{(m-3)(m-r)}{m-1} > m - r - 3$, so $(m-3)\frac{2r(m-r)}{m-1} - 2m > 2r(m - r - 3) - 2m = 2(r - 1)m - 2r(r + 3) \ge r(m - 2r - 6) \ge r(212 - 52 - 6) = 154r$. Hence $\mathbb{E}_\pi[\sum (S - 2)] \le 0$. $\square$

---

### Lemma 6 (Near-Extremal Close Surplus & Boolean-Chain Small-Ball Bound, auditing `019`, `029`, `055`)

*Assume $m \ge 6$, $u = (0, -H)$, $\sigma(L) < \sigma(U)$, no rising slope equals $\sigma(L), 0,$ or $\sigma(U)$, and $w := L_x + U_x \ge 0$. Let $v_r := (R_{\pi(r)})_x$ on a rising cycle $\pi$, and define the periodic centered gap coordinates $F_0, \dots, F_{m-1}$ by $F_0 = 0$ and $F_r - F_{r-1} = v_r + w/m$ (so $F_m = 0$). Set*
$$K_- := \#\{k \in \mathbb{Z}/m\mathbb{Z} : F_k \le \min F + w\}, \qquad K_+ := \#\{k \in \mathbb{Z}/m\mathbb{Z} : F_k \ge \max F - w\}.$$
*Let $b$ be the number of rises outside $(\sigma(L), \sigma(U))$.*
1. **Near-extremal close surplus (`019`, `029`)**: *If either $\sigma(L) < 0 < \sigma(U)$ (Position A) or $\sigma(L) < \sigma(U) < 0$ (Position B), then on every rising cycle $\pi$,*
   $$\sum_{\text{close}} (S - 2) \le 22\big[7b + 34 + 7(K_- + K_+)\big] = 154b + 748 + 154(K_- + K_+).$$
   *(In Position B, the $7b$ term is not even needed; when $w = 0$ in Position A, $K_- + K_+$ drops out and the bound is $22(7b + 34)$.)*
2. **Boolean-chain small-ball bound (`019`, `029`, `055`)**: *If $w > 0$ and there exist $g$ disjoint pairs $\{a_t, b_t\}$ of rising labels with $|(R_{b_t})_x - (R_{a_t})_x| \ge \gamma w$ ($\gamma > 0$), then for $m \ge 6$,*
   $$\frac{\mathbb{E}_\pi[K_\pm]}{m} \le \sqrt{\frac{7\pi}{6}} \, \sqrt{1 + \lfloor 2/\gamma \rfloor} \, (g + 1)^{-1/4} < 2 \sqrt{1 + \lfloor 2/\gamma \rfloor} \, (g + 1)^{-1/4}.$$

**Proof.**
1. Fix a global minimizer $j_{\min}$ and maximizer $j_{\max}$ of $F$ on $\mathbb{Z}/m\mathbb{Z}$ (breaking ties arbitrarily). At most $34$ indices $i$ lie within cyclic distance $\le 8$ of $j_{\min}$ or $j_{\max}$.
   - **Position A ($\sigma(L) < 0 < \sigma(U)$)**: At most $7b$ indices $i$ contain an outer rise in $\{R_{i-2}, \dots, R_{i+4}\}$. At any remaining index $i$, all seven rises $R_{i-2}, \dots, R_{i+4}$ satisfy $\sigma(L) < \sigma(R) < \sigma(U)$, and every **interior slot** (splitting the short secondary cluster) forces strict global extremality of $x$ on the residual cycle (valid for all $w \ge 0$):
     - *Slot 1 of $(U, L)$*: zero-crossing on $R_{i+1}$ is at $(\sigma(R_{i+1}) - \sigma(L))\delta_L > 0$, $H$-crossing on $R_i$ is at $(\sigma(U) - \sigma(R_i))\delta_U > 0$, forcing a strict global minimum (left-odd).
     - *Slot 1 of $(L, U)$*: symmetrically forces a strict global maximum (right-odd).
     - *Slot 1 of $(U, R_{i+1}, L)$*: no bottom overhang ($(R_{i+1})_y > \delta_L$), $H$-crossing on $R_i$ at $(\sigma(U) - \sigma(R_i))\delta_U > 0$, forcing a strict global minimum.
     - *Slot 2 of $(U, R_{i+1}, L)$*: zero-crossing on $R_{i+2}$ at $(\sigma(R_{i+2}) - \sigma(L))\delta_L > 0$, no top overhang ($(R_{i+1})_y > \delta_U$), forcing a strict global minimum.
     - *Slots 1, 2 of $(L, R_{i+1}, U)$*: by edge-order reversal, both force strict global maxima.
     Together with nonlocal slots (Lemma 2(3)), all nonlocal and interior slots yield at most $2$ cuts per placement. Any surplus at $i$ therefore requires a **local exterior slot** at some underlying rising gap $k$ within cyclic distance $\le 3$ of $i$ (in fact $k \in \{i-1, i, i+1, i+2\}$). If $i$ is at distance $> 8$ from $j_{\min}$, then $j_{\min}$ is at least two rises forward and backward from the cut, hence lies on the central arc (Lemma 2(2)). In the forward lift from $k$ to $j_{\min}$ traversing $d \in \{1, \dots, m-1\}$ rises,
     $$x_{\text{res}}(j_{\min}) - x_{\text{res}}(\text{cut}) = F_{j_{\min}} - F_k - \frac{wd}{m} + \epsilon w \qquad (\epsilon \in \{0, 1\}).$$
     If $w = 0$, this equals $F_{j_{\min}} - F_k \le 0$, ruling out left-odd outright! If $w > 0$, $|-wd/m + \epsilon w| < w$, so left-odd ($x_{\text{res}}(j_{\min}) > x_{\text{res}}(\text{cut})$) forces $F_k < F_{j_{\min}} + w$ ($k$ in the $K_-$ band). Symmetrically, right-odd with $j_{\max}$ at distance $> 8$ is impossible for $w = 0$ and forces $k$ into the $K_+$ band for $w > 0$. Each $k \in K_- \cup K_+$ affects at most $7$ indices $i$. Charging $\le 22$ per affected index (Lemma 2(3)) yields the bound.
   - **Position B ($\sigma(L) < \sigma(U) < 0$, so $L_x > 0, U_x > 0, L_x + U_x = w > 0$)**: For **every** local slot (exterior or interior!) at underlying rising gap $k$ within distance $\le 3$ of $i$, the forward lift from the cut to a distant central-arc vertex $j$ traverses $d \in \{1, \dots, m-1\}$ rises and some subset $S_2 \subseteq \{L, U\}$ of secondaries, giving
     $$x_{\text{res}}(j) - x_{\text{res}}(\text{cut}) = F_j - F_k - \frac{wd}{m} + z, \qquad z = \sum_{t \in S_2} t_x \in [0, w].$$
     Since $|-wd/m + z| < w$, every local left-odd cut with $j_{\min}$ at distance $> 8$ forces $k$ into the $K_-$ band, and every local right-odd cut with $j_{\max}$ at distance $> 8$ forces $k$ into the $K_+$ band. Charging $\le 22$ per affected index gives $\le 22[34 + 7(K_- + K_+)]$.

2. Choose $I, J \in \mathbb{Z}/m\mathbb{Z}$ independently and uniformly. When both fall in the $K_-$ band (conditional probability $(K_-/m)^2$), the forward arc $A$ from $I$ to $J$ satisfies $|\sum_{r \in A}(v_r + w/m)| = |F_J - F_I| \le w$. Unconditionally, $|A| \sim \mathrm{Unif}\{0, \dots, m-1\}$ and $A$ is uniform given $|A|$. Replacing $|A|$ by $L' \sim \mathrm{Unif}\{0, \dots, m\}$ (generated by $p \sim \mathrm{Unif}[0, 1]$ and independent $\mathrm{Bernoulli}(p)$ inclusion, since $\int_0^1 \binom{m}{\ell} p^\ell(1-p)^{m-\ell}\,dp = \frac{1}{m+1}$) gives
   $$\mathbb{E}_\pi\!\left[\left(\frac{K_-}{m}\right)^2\right] \le \frac{m+1}{m} \Pr\!\left(\left|\sum_{r \in A'} (v_r + w/m)\right| \le w\right).$$
   Given $p$, let $Z \sim \mathrm{Binomial}(g, q)$ ($q = 2p(1-p)$) count the disjoint pairs hit once by $A'$. Conditioning on $p$, on all choices outside those $Z$ pairs, and on which $Z$ pairs are hit once leaves $Z$ independent fair coins $\xi \in \{0, 1\}^Z$ where flipping $\xi_t: 0 \to 1$ shifts the sum by $|v_{b_t} - v_{a_t}| \ge \gamma w$. Any maximal chain in $\{0, 1\}^Z$ puts at most $M_{\text{ch}} := 1 + \lfloor 2/\gamma \rfloor$ points in $[-w, w]$; averaging over a uniform maximal chain gives
   $$\Pr(\text{event} \mid Z) \le M_{\text{ch}} \, 2^{-Z}\binom{Z}{\lfloor Z/2 \rfloor} \le M_{\text{ch}} \sqrt{\frac{2}{Z + 1}}$$
   (using $a_k := 4^{-k}\binom{2k}{k} \le (k+1)^{-1/2}$ by induction via $(2k+1)^2(k+2) \le 4(k+1)^3$). By Cauchy–Schwarz and $\mathbb{E}[(Z+1)^{-1} \mid p] = \frac{1-(1-q)^{g+1}}{(g+1)q} \le \frac{1}{(g+1)q}$, we obtain $\mathbb{E}[\sqrt{2/(Z+1)} \mid p] \le [(g+1)p(1-p)]^{-1/2}$. Integrating $\int_0^1 [p(1-p)]^{-1/2}\,dp = \pi$ and applying Jensen ($\mathbb{E}[K_-/m] \le \sqrt{\mathbb{E}[(K_-/m)^2]}$) yields, for $m \ge 6$,
   $$\frac{\mathbb{E}_\pi[K_-]}{m} \le \sqrt{\frac{7\pi}{6}} \sqrt{M_{\text{ch}}} (g + 1)^{-1/4} < 2 \sqrt{M_{\text{ch}}} (g + 1)^{-1/4}.$$
   The same proof applies to $K_+$. $\square$

---

## 4. Case 1: Three Parallel Descents ($m \ge 6$, auditing `043` and `010`)

Suppose $\sigma(t_1) = \sigma(t_2) = \sigma(u)$. After shearing and reflecting vertically as in Section 2, the three descents become $(0, h_1), (0, h_2), (0, H)$ ($h_1, h_2, H > 0$) and the $m$ rises become $(x_j, -b_j)$ with $b_j > \max(h_1, h_2)$. Perturb only the widths $x_1, \dots, x_m$ inside $\sum x_j = 0$ so that $p(s) \le p(s')$ and every proper nonempty subsum of $\{x_1, \dots, x_m\}$ is nonzero. If $s'$ is collinear or satisfies `HasClosedDepthTwo`, we are done. Otherwise, applying Lemma 1(1) to $\ell(x, y) = \pm x$ (which vanishes on the three vertical steps) gives $a := \#\{j : x_j > 0\} \ge 3$ and $m - a = \#\{j : x_j < 0\} \ge 3$ (so $m \ge 6$).

Fix a cyclic order of the $m$ downward steps $(x_j, -b_j)$. Since no proper nonempty subsum vanishes, all $m$ gap abscissas are distinct. There are $m(m+1)(m+2) = m(m+1)(n-1)$ equiprobable insertions of the three labeled vertical steps $H, h_1, h_2$ into the $m$ gaps (including order within each gap). Consider **left-odd** simple polygons. Here the odd side is defined by
finite ray parity. Across an edge interior the parity changes by one,
and the odd sectors of consecutive edges agree on the traversal side
inside a small neighborhood of their shared vertex. Simplicity lets
one choose such neighborhoods disjoint from all nonincident edges.
Thus the odd side is consistent around the cycle. On a regular
horizontal slice the unbounded end intervals have even parity and the
crossings alternate. For the extreme-gap test see also
[the two-extreme-gap count](010-extreme-gap-budget.md).
1. **Extremal-gap test (`010`)**: At the unique maximum-abscissa gap, if no vertical step is inserted, the incoming step ($x_v > 0$) and outgoing step ($x_w < 0$) meet at the unique rightmost vertex $P$, so a regular horizontal line just above $P$ has its rightmost crossing on the downward edge $v$, violating left-odd ray parity. Thus the maximum gap must be **nonempty**. Symmetrically, if the unique minimum-abscissa gap contained a vertical run, a regular horizontal line through its interior would have its leftmost crossing on an upward vertical edge, violating left-odd ray parity. Thus the minimum gap must be **empty**. Both extremal gaps are sign switches of $x_j$.
2. **Singleton switch crossing (`043`)**: At *any* sign-switch gap flanked by $v = (\pm \alpha, -b_v)$ and $w = (\mp \beta, -b_w)$ ($\alpha, \beta > 0$, $b_v, b_w > \max(h_1, h_2)$), inserting a single secondary $(0, h_i)$ produces an interior intersection of $v$ and $w$. Indeed, setting
   $$\lambda := \frac{\beta h_i}{\beta b_v + \alpha b_w}, \qquad \mu := \frac{\alpha h_i}{\beta b_v + \alpha b_w},$$
   since $b_v, b_w > h_i$ we have $\beta b_v + \alpha b_w > (\beta + \alpha)h_i > \max(\beta, \alpha)h_i$, so $\lambda, \mu \in (0, 1)$, and $\lambda v + \mu w = (0, -h_i)$. Translating the end of $v$ to $(0, 0)$, the point $-\lambda v = (0, h_i) + \mu w$ lies strictly in the interiors of both $v$ and $w$.
3. **Exact counting**:
   - *Budgeted placements* ($H$ in max gap, min gap empty): $1 \cdot m \cdot (m+1) = m(m+1)$ (place $H$ in max gap, then insert $h_1, h_2$ sequentially into slots outside the min gap, counting both sides of $H$).
   - *Additional placements* ($H$ absent from max gap, min gap empty, max gap nonempty): by the singleton switch test, both $h_1$ and $h_2$ must occupy the max gap ($2$ orders), and $H$ goes into one of the $m - 2$ remaining non-extremal gaps, giving at most $2(m - 2)$ placements.
   - *Savings when there are $\ge 4$ switches*: designate two non-extremal switch gaps $g_1, g_2$ from the downward cycle alone. For $k \in \{1, 2\}$, let $E_k$ be the budgeted placements where $g_k$ contains a singleton secondary ($h_1$ or $h_2$ alone): choosing which secondary goes to $g_k$ ($2$ choices) and placing the other in any of the $(m - 3) + 2 = m - 1$ remaining non-min slots outside $g_k$ gives $|E_k| = 2(m - 1)$. Moreover $|E_1 \cap E_2| = 2$, so $|E_1 \cup E_2| = 4m - 6$ budgeted placements fail.
   - *Averaging over the downward cycle*: a cyclic binary word of $a$ positives and $m - a$ negatives has exactly $2$ switches if and only if the $a$ positives form a single contiguous run, which occurs with probability $m/\binom{m}{a}$. Since $3 \le a \le m - 3$ and $m \ge 6$, $\binom{m}{a} \ge \binom{m}{3} = \frac{m(m-1)(m-2)}{6}$, so $\Pr(\text{2 switches}) \le \frac{6}{(m-1)(m-2)} \le \frac{3}{10} < \frac{1}{2}$. Thus $\Pr(\ge 4 \text{ switches}) > \frac{1}{2}$, and the expected saving exceeds $\frac{1}{2}(4m - 6) = 2m - 3 > 2(m - 2)$.

Hence the expected number of left-odd simple insertions per downward cycle is at most $m(m+1)$. Horizontal reflection gives the same bound for right-odd insertions, yielding $p(s) \le p(s') \le \frac{2m(m+1)}{m(m+1)(n-1)} = \frac{2}{n-1}$ for all $m \ge 6$. $\blacksquare$

---

## 5. Case 2: Centered Non-Parallel Secondaries ($m \ge 4433$, auditing `003`)

Suppose $\det(u, t_1 + t_2) = 0$ and $\sigma(t_1) \ne \sigma(t_2)$. After shearing $u = (0, -H)$ ($L_x + U_x = 0$, $\sigma(L) < 0 < \sigma(U)$) and perturbing only the rising widths $(R_j)_x$ as in Section 2 (preserving heights, centering $w = 0$, and $p(s) \le p(s')$), assume $s'$ is non-collinear and `¬ s'.HasClosedDepthTwo`, with all rising slopes distinct and outside $\{\sigma(L), 0, \sigma(U)\}$.
- **Subcase 2a**: If either secondary has $\min(L_i, R_i) \ge 27$, Lemma 4 gives $p(s') \le 2/(n-1)$ for all $m \ge 54$.
- **Subcase 2b**: If both secondary tails lie on the same end, their union has size $r \le 26$ ($r \ge 2$ by Lemma 1(2)), and Lemma 5(3) gives $p(s') \le 2/(n-1)$ for all $m \ge 212$.
- **Subcase 2c**: Otherwise $s'$ has opposite tails of sizes $l := \#\{R : \sigma(R) < \sigma(L)\} \le 26$ and $h := \#\{R : \sigma(R) > \sigma(U)\} \le 26$, with $l, h \ge 1$ by Lemma 1(2), so $b := l + h \le 52$.
  - By Lemma 6(1) with $w = 0$, every rising cycle has close surplus at most $22(7b + 34) \le 22(364 + 34) = 8756$.
  - Let $m_-$ (resp. $m_+$) count middle rises ($\sigma(L) < \sigma(R) < \sigma(U)$) with $\sigma(R) < 0$ (resp. $\sigma(R) > 0$), so $m_- + m_+ = m - b \ge m - 52$. Each middle rise with $\sigma(R) < 0$ pairs with each of the $l$ rises below $\sigma(L)$ in both orders (strictly bracketing $\sigma(L)$ on the negative side of $0$); each middle rise with $\sigma(R) > 0$ pairs with each of the $h$ rises above $\sigma(U)$ in both orders. Thus $J \ge 2l m_- + 2h m_+ \ge 2\min(l, h)(m - b) \ge 2(m - 52)$, and Lemma 3(3) gives expected nonneighboring saving at least
    $$\frac{2(m - 3)(m - 52)}{m - 1}.$$
  - For all $m \ge 4433$, $\frac{2(m-3)(m-52)}{m-1} \ge 8756$, so $\mathbb{E}_\pi[\sum (S - 2)] \le 0$ and $p(s) \le p(s') \le 2/(n-1)$. $\blacksquare$

---

## 6. Case 3: Non-Centered Secondaries ($m \ge M$)

Suppose $\det(u, t_1 + t_2) \ne 0$. Apply the generic $x$-perturbation of Section 2 to obtain $s'$ with $p(s) \le p(s')$, unchanged heights, $\det(u', t'_1 + t'_2) \ne 0$, and all $n = m + 3$ slopes pairwise distinct. Check collinearity and `HasClosedDepthTwo` on $s'$; otherwise label $L, U \in \{t'_1, t'_2\}$ with $\sigma'(L) < \sigma'(U)$.
- **Subcase 3a ($\min(L_i, R_i) \ge 27$)**: handled by Lemma 4 for all $m \ge 54$.
- **Subcase 3b (Same-tail bounded ranks, $2 \le r \le 26$)**: handled by Lemma 5(3) for all $m \ge 212$.

We are left with **opposite tails** of sizes $1 \le l, h \le 26$ ($b := l + h \le 52$). Shear $(x, y) \mapsto (x - \sigma'(u')y, y)$ so $u' = (0, -H)$ ($\sigma'(u') = 0$), and reflect horizontally if needed so that $w := L_x + U_x > 0$ (reflection swaps $L \leftrightarrow U$ and $l \leftrightarrow h$, preserving $1 \le l, h \le 26$ and $\max(l, h)$). Since $0 < \sigma(L) < \sigma(U)$ would give $L_x, U_x < 0$ and $w < 0$, only two positions of $\sigma(u) = 0$ are possible:
- **Position A**: $\sigma(L) < 0 < \sigma(U)$ (so $L_x > w > 0 > U_x$);
- **Position B**: $\sigma(L) < \sigma(U) < 0$ (so $L_x > 0, U_x > 0, L_x + U_x = w$).

We need two local lemmas covering both positions in the small-projection regime.

### Lemma 7 (Middle-Sector Close Crossings & Wrong-Sense Rarity, auditing `017`, `024`, `055`)

*Fix a rising cycle $\pi$ and an index $i$ whose $7$-rise neighborhood $R_{i-2}, \dots, R_{i+4}$ lies entirely in $(\sigma(L), \sigma(U))$ and satisfies $|(R_r)_x| < w/4$.*
1. **Together placements (Positions A & B)**: *In $(U, L)$ at gap $i$, every simple cut lies in $\{\text{slot }{-1}, \text{slot }0, \text{slot }1\}$ (so $|UL(i)| \le 3$). In $(L, U)$ at gap $i$, every simple cut lies in $\{\text{slot }1, \text{slot }2, \text{slot }3\}$ (so $|LU(i)| \le 3$). Moreover, in Position A: slot $1$ of $(U, L)$ is left-odd, and if slot $0$ is left-odd then $(R_i)_x < 0$; slot $1$ of $(L, U)$ is right-odd, and if slot $2$ is right-odd then $(R_{i+1})_x < 0$.*
2. **Neighboring placements (Positions A & B)**: *In both $(U, R_{i+1}, L)$ and $(L, R_{i+1}, U)$ (slot $0$ before the first secondary, slot $3$ after the second), we have $S \le 2$ unless slot $3$ is left-odd or slot $0$ is right-odd.*
3. **Wrong-sense rarity (Positions A & B)**: *On any fixed rising cycle $\pi$:*
   - *each of the $4$ types — right-odd at slot $-1$ or $0$ of $(U, L)$, left-odd at slot $2$ or $3$ of $(L, U)$ — occurs at at most $7$ indices $i$ ($\le 28$ indices total);*
   - *each of the $4$ types — left-odd at slot $3$ or right-odd at slot $0$ of $(U, R_{i+1}, L)$ or $(L, R_{i+1}, U)$ — occurs at at most $17$ indices $i$ ($\le 68$ indices total).*

**Proof.**
1. Look backward from $P_0$ (start of $U$) along $(R_{i-1}, R_i)$ in $(U, L)$. Since $(R_{i-1})_y + (R_i)_y > D$, the incoming two-rise path is a graph $x_{\text{inc}}(y)$ on $[y(P_0) - D, y(P_0)]$. Since $\sigma(R_{i-1}), \sigma(R_i) < \sigma(U)$, moving downward along $U$ keeps $x_{\text{desc}}(y) < x_{\text{inc}}(y)$ throughout $[y(P_0) - \delta_U, y(P_0))$. At $y = y(P_0) - D$, $x_{\text{desc}} = x(P_0) + w$, whereas $|x_{\text{inc}} - x(P_0)| \le |(R_i)_x| + |(R_{i-1})_x| < w/2 < w$. By 1D IVT, $L$ crosses $R_{i-1} \cup R_i$ strictly inside $L$, confining every simple cut to $\{\text{slot }{-1}, \text{slot }0, \text{slot }1\}$. Reversing edge order (central inversion $(x, y) \mapsto (-x, -y)$ of the polygon vertices, which preserves simplicity and swaps left-odd $\leftrightarrow$ right-odd) gives $|LU(i)| \le 3$ confined to $\{\text{slot }1, \text{slot }2, \text{slot }3\}$. In Position A, slot $1$ is interior (Lemma 6(1)), and if slot $0$ of $(U, L)$ is left-odd, the residual path begins with $U, L$ and rises monotonically to $(0, H)$ ending with $R_i$, so the start of $R_i$ lies on $\{x > 0\}$, forcing $(R_i)_x < 0$; edge-order reversal gives the $(L, U)$ statement.

2. Write $A = R_i, B = R_{i+1}, C = R_{i+2}$ in $(U, B, L)$. Every slot outside $\{0,1,2,3\}$ is between rises. Every nonempty proper
prefix or suffix from such a slot containing one secondary also contains a
rise, and one containing both secondaries contains at least two rises
(including $B$ and a rise outside the cluster). Hence all those prefixes
and suffixes have positive height. Every vertex other than the cut is on
the central arc, so the slot must have strict global extremality of $x$.
   - *Interior slots $1, 2$*: In Position A, both force strict global minima of $x$ (Lemma 6(1)). In Position B, every local rise has $R_x < 0$ and $0 < U_x = -\sigma(U)\delta_U < -\sigma(R)R_y = |R_x| < w/4$ (hence $L_x = w - U_x > 3w/4$). At slot $1$ (after $U$), $B$ starts on the central arc with $B_x < 0$ (ruling out left-odd), while the unique first visit to $y = H$ is on $A$ at $x = (\sigma(U) - \sigma(A))\delta_U > 0$ (ruling out right-odd), so slot $1$ is impossible in both senses. At slot $2$ (before $L$), the unique last visit to $y = 0$ is on $C$ at $x = (\sigma(C) - \sigma(L))\delta_L > 0$ (ruling out right-odd), and since $L_x > 0$ and there is no top overhang, the entire open residual path lies in $\{x > 0\}$, so left-odd at slot $2$ is a strict global minimum of $x$.
   - *Slot $3$ right-odd*: Every vertex outside $\{0, 1, 2\}$ (including the start of $A$, as $A_y + B_y > D$) lies on the central arc. Measuring from slot $0$ at $x = 0$, we have $x(\text{slot }3) = w + B_x > 3w/4$, whereas $x(\text{slot }0) = 0$, $x(\text{start of }A) = -A_x < w/4$, $x(\text{slot }1) = U_x < w/4$ (in both Position A where $U_x < 0$ and Position B where $U_x < w/4$), and $x(\text{slot }2) = w + B_x - L_x < x(\text{slot }3)$ (as $L_x > 0$). Thus slot $3$ right-odd is a strict global maximum of $x$.
   - *Slot $0$ left-odd*: Start at $(0, 0)$. Step $B$ crosses $y = 0$ at $x = (\sigma(B) - \sigma(U))\delta_U < 0$, and $L$ ends at $(w + B_x, B_y - D)$ with $w + B_x > 3w/4$. If $B_y > D$, that crossing on $B$ is the last zero (contradicting left-odd); if $B_y = D$, the arch from $B$'s zero ($x < 0$) to the end of $L$ ($x > 0$) stays in $0 < y < H$ and crosses $u$; if $B_y < D$, $L$ crosses $y = 0$ at $q$ with $x(q) < 0$, while $A$ spans $[B_y - D, 0]$ with $x_A(0) = 0 > x(q)$ and $|x_A(B_y - D)| < |A_x| < w/4 < w + B_x = x_L(B_y - D)$, so $L$ crosses $A$ inside $(B_y - D, 0)$ by 1D IVT. Breaking this crossing confines all cuts to $\{0, 1, 2\}$; since slots $1, 2$ together contribute at most $1$ cut (both are strict global minima in Position A; slot $1$ is impossible in Position B), we get $S \le 2$.
   Combining these facts gives $S \le 2$ for $(U, B, L)$ unless slot $3$ is left-odd or slot $0$ is right-odd. Edge-order reversal proves the same for $(L, B, U)$.

3. Let $X_0, X_1, \dots$ be the unadjusted rising-only prefix sums ($X_k - X_{k-1} = (R_k)_x$, $X_{k+m} = X_k - w$). If two indices $0 \le i < j < m$ at cyclic distance $\ge 4$ both admit a right-odd cut at slot $0$ of $(U, L)$, then comparing slot $0$ to the distant central-arc gap (Lemma 2(2)) gives $X_j + w < X_i$ (at $i$) and $X_{i+m} + w = X_i < X_j$ (at $j$), contradicting $w > 0$; thus at most $7$ indices occur. The other three together types are symmetric. For neighboring placements, two indices at cyclic distance $> 8$ compare distant central base gaps ($X_{i+1} < X_{j+1}$ and $X_{j+1} + w < X_{i+1}$ for left-odd at slot $3$; $X_j + w < X_i$ and $X_i < X_j$ for right-odd at slot $0$), again contradicting $w > 0$ and giving at most $17$ indices per type. $\square$

---

### 6.1. Subcase 3c: Opposite Tails with $\max(l, h) \ge 2$ ($1 \le l, h \le 26$)

Set $\gamma := 1/8$ (so $1 + \lfloor 2/\gamma \rfloor = 17$) and $G := 5 \times 10^{13}$. Let $g$ be the maximum size of a disjoint matching of rising pairs $\{a_t, b_t\}$ with $|(R_{b_t})_x - (R_{a_t})_x| \ge w/8$.

**Nonneighboring saving (`021`, `018`).** Pick a secondary $t_1 \in \{L, U\}$ whose tail rank $r \in \{l, h\}$ satisfies $2 \le r \le 26$. On a rising cycle $\pi$, let $a$ be the number of gaps strictly bracketing $\sigma(t_1)$. Because transitions across $\sigma(t_1)$ alternate around the cycle, $a$ is even, $2 \le a \le 2r$, and there are $a/2$ brackets of each direction. Whenever $a \ge 4$, at least $m - 3a$ choices of $t_2$'s gap are not within cyclic distance $\le 1$ of any bracket of $t_1$; for each such choice, all $a$ brackets are eligible with $a/2 \ge 2$ in each direction, so Lemma 3(2) allows at most $a/2 + a/2 = a$ cuts, saving $\ge a$. Thus for $a \ge 4$ the nonneighboring saving is at least $(m - 3a)a \ge ma - 12r^2$. For $a = 2$ the saving is $\ge 0 \ge ma - 12r^2 - 2m$. Averaging over $\pi$ ($\mathbb{E}[a] = 2r(m-r)/(m-1)$ and $\Pr(a = 2) = m/\binom{m}{r} \le 2/(m-1)$ for $2 \le r \le 26$ and $m \ge 54$), and using $r(m-r) \ge 2(m-2)$ for $2 \le r \le 26 \le m/2$,
$$\mathbb{E}_\pi\!\left[\sum_{\text{nonneigh}} (2 - S)\right] \ge m\frac{2r(m-r)}{m-1} - 12r^2 - \frac{4m}{m-1} \ge 4m - \frac{8m}{m-1} - 12(26)^2 \ge 4m - 8121.$$

**Close-placement surplus (three regimes, auditing `039`).**
1. **$g \ge G$**: By Lemma 6(1)–(2) (with $b \le 52$),
   $$\mathbb{E}_\pi\!\left[\sum_{\text{close}} (S - 2)\right] \le 8756 + 154 \cdot 4\sqrt{17}\,(G + 1)^{-1/4} m = 8756 + 616\sqrt{17}\,(G + 1)^{-1/4} m.$$
   Since $616^4 \cdot 17^2 = 41{,}612{,}201{,}365{,}504 < 5 \times 10^{13} + 1 = G + 1$, the coefficient of $m$ is $< 1$, giving total expected surplus $\le 8756 + m - (4m - 8121) = 16877 - 3m \le 0$ for all $m \ge 5626$.
2. **$g < G$, and some unmarked rise has $|v_j| \ge w/4$**: Mark the $\le 2G$ endpoints of a maximal matching at threshold $w/8$ together with the $b \le 52$ outer rises ($k \le 2G + 52$ marked rises, $k \ge 2$). All unmarked rises lie in an interval of length $< w/8$, so they all have the same sign and $|v_j| > w/8$. For $m \ge 16$, $|v_j + w/m| > w/16$ of common sign. Partition all $m$ gaps into $k$ disjoint blocks, each starting at the gap immediately after a marked rise and continuing up to the next marked rise; within each block, $F$ is strictly monotone with step $> w/16$, so each block puts at most $16 < 17$ gaps in $K_-$ and at most $16 < 17$ in $K_+$. Thus $K_- + K_+ \le 34(2G + 52)$ deterministically on every rising cycle. By Lemma 6(1), total expected surplus is at most
   $$8756 + 154 \cdot 34(2G + 52) - (4m - 8121) = 5236(2G + 52) + 16877 - 4m \le 0$$
   for all $m \ge 1309(2G + 52) + 4220 = 130{,}900{,}000{,}072{,}288$.
3. **$g < G$, and every unmarked rise has $|v_j| < w/4$**: On any rising cycle $\pi$, at most $7(2G + 52)$ indices have a marked rise in $\{R_{i-2}, \dots, R_{i+4}\}$, and at most $68$ indices are rare wrong-sense neighboring indices (Lemma 7(3)). Charging $\le 22$ to each such index and $\le 2$ to every remaining index (Lemma 7(1)–(2): $|UL(i)| \le 3, |LU(i)| \le 3$, neighboring $S \le 2$) gives
   $$\sum_{\text{close}} (S - 2) \le 2m + 22\big[7(2G + 52) + 68\big] = 2m + 154(2G + 52) + 1496.$$
   Subtracting $4m - 8121$ yields $\le 154(2G + 52) + 9617 - 2m \le 0$ for all $m \ge 77(2G + 52) + 4809$.

Thus $\mathbb{E}_\pi[\sum (S - 2)] \le 0$ in all three regimes of Subcase 3c. $\square$

---

### 6.2. Subcase 3d: Opposite Tails $(1, 1)$ ($l = h = 1$, auditing `055`)

Here $l = h = 1$ (unique outer rises $E_-, E_+$ with $\sigma(E_-) < \sigma(L) < \sigma(U) < \sigma(E_+)$). By **Lemma 1(3)**, `¬ s'.HasClosedDepthTwo` forces **Position A**: $\sigma(L) < 0 = \sigma(u) < \sigma(U)$, so $L_x > w > 0 > U_x$. Moreover, since $\sigma(E_-) < \sigma(L) < 0$ and $(E_-)_y > \delta_L$,
$$-(E_-)_x = -\sigma(E_-)(E_-)_y > -\sigma(L)\delta_L = L_x = w - U_x > w. \tag{$\star$}$$

**Nonneighboring saving.** With $m_-, m_+$ counting bulk rises having $R_x < 0$ and $R_x > 0$ ($m_- + m_+ = m - 2$), Lemma 3(3) gives $J = 2m_- + 2m_+ = 2(m - 2)$ and expected nonneighboring saving
$$\mathbb{E}_\pi\!\left[\sum_{\text{nonneigh}} (2 - S)\right] \ge \frac{2(m - 2)(m - 3)}{m - 1} = 2m - 8 + \frac{4}{m - 1} > 2m - 8.$$

**Lemma 8 (Coupled Together-Order Exclusion via $E_-$, from `055`).**
*Call an index $i$ on $\pi$ **ordinary** if none of $R_{i-2}, \dots, R_{i+4}$ is $E_-, E_+$, or a rise with $|R_x| \ge w/4$, and $i$ is not among the $\le 96$ rare wrong-sense indices of Lemma 7(3). Then at every ordinary index $i$, both neighboring placements satisfy $S \le 2$ and*
$$|UL(i)| + |LU(i)| - 4 \le \mathbf{1}_{(R_i)_x (R_{i+1})_x < 0}.$$

**Proof of Lemma 8.** By Lemma 7, both neighboring placements have $S \le 2$; every cut of $(U, L)$ lies in $\{\text{slot }{-1}, 0, 1\}$ and is left-odd with $|UL(i)| \le 2 + \mathbf{1}_{(R_i)_x < 0}$; and every cut of $(L, U)$ lies in $\{\text{slot }1, 2, 3\}$ and is right-odd with $|LU(i)| \le 2 + \mathbf{1}_{(R_{i+1})_x < 0}$. If $(R_i)_x > 0$ and $(R_{i+1})_x > 0$, then $|UL(i)| + |LU(i)| \le 4$; if $(R_i)_x(R_{i+1})_x < 0$, then $|UL(i)| + |LU(i)| \le 5$.

In the critical case $(R_i)_x < 0$ and $(R_{i+1})_x < 0$, suppose for contradiction $|UL(i)| + |LU(i)| \ge 5$, so $|UL(i)| \ge 2$ and $|LU(i)| \ge 2$. Since slot $1$ is a single slot, $(U, L)$ has a left-odd cut at slot $-1$ (coordinate $X_{i-1} = X_i - (R_i)_x > X_i$) or slot $0$ (coordinate $X_i$), hence at coordinate $\ge X_i$. Similarly, $(L, U)$ has a right-odd cut at slot $2$ (coordinate $X_i + w$) or slot $3$ (coordinate $X_i + w + (R_{i+1})_x < X_i + w$), hence at coordinate $\le X_i + w$. Write $E_- = R_k$ in the forward lift $i < k < i + m$; because $E_- \notin \{R_{i-2}, \dots, R_{i+4}\}$, we have $i + 5 \le k \le i + m - 3$.
- The end of $E_-$ (coordinate $X_k + w$) has $\ge 5$ rises after slot $-1$/$0$ and $\ge 2$ rises before it, hence lies on the central arc of $(U, L)$, giving $X_k + w > X_i$.
- The start of $E_-$ (coordinate $X_{k-1} + w$) has $\ge 3$ rises after slot $2$/$3$ and $\ge 4$ rises before it, hence lies on the central arc of $(L, U)$, giving $X_{k-1} + w < X_i + w$, i.e. $X_{k-1} < X_i$.

Combining gives $(E_-)_x = X_k - X_{k-1} > -w$, contradicting $(\star)$. $\square$

**Close-placement surplus in Subcase 3d** (with the same $\gamma = 1/8$, $G = 5 \times 10^{13}$, and $b = 2$):
1. **$g \ge G$**: By Lemma 6, $\mathbb{E}_\pi[\sum_{\text{close}}(S - 2)] \le 1056 + 616\sqrt{17}(G+1)^{-1/4}m \le 1056 + m$. Subtracting $> 2m - 8$ gives $< 1064 - m \le 0$ for all $m \ge 1064$.
2. **$g < G$, some unmarked rise has $|v_j| \ge w/4$**: At most $2G + 2$ marked rises (matching endpoints plus $E_-, E_+$), giving $K_- + K_+ \le 34(2G + 2)$ deterministically as in Subcase 3c. By Lemma 6(1), total expected surplus is at most
   $$1056 + 5236(2G + 2) - (2m - 8) = 5236(2G + 2) + 1064 - 2m \le 0$$
   for all $m \ge 2618(2G + 2) + 532 = 261{,}800{,}000{,}005{,}768 = M$.
3. **$g < G$, every unmarked rise has $|v_j| < w/4$**: At most $7(2G + 2) + 96$ non-ordinary indices contribute $\le 22[7(2G+2) + 96] = 154(2G+2) + 2112$. At every ordinary index, Lemma 8 gives close surplus $\le \mathbf{1}_{(R_i)_x(R_{i+1})_x < 0}$. Because any cyclic ordering of $m$ nonzero numbers has at most $2\min(p_+, m - p_+) \le m$ sign changes, every rising cycle satisfies $\sum_{\text{close}}(S - 2) \le m + 154(2G+2) + 2112$. Subtracting $> 2m - 8$ gives $< 154(2G+2) + 2120 - m \le 0$ for all $m \ge M$.

Every branch yields $p(s) \le 2/(n - 1)$ for all $m \ge M = 261{,}800{,}000{,}005{,}768 < 3 \times 10^{17}$. $\blacksquare$

---

## 7. Dependency Audit Table

| Component | Repository Source (`7ab1da1`) | Audit Outcome & Notes |
| :--- | :--- | :--- |
| $\mathrm{GL}_2(\mathbb{R})$ invariance (`treatProb_mapLinear`) | `Rwd/Symmetries.lean` | Machine-verified in Lean trunk |
| Cyclic ordering ratio (`treatProb_eq_cyclicOrdering_ratio`) | `Rwd/Symmetries.lean` | Machine-verified in Lean trunk |
| Collinear bound (`treatProb_eq_zero_of_collinear`) | `Rwd/HalfPlane.lean` | Machine-verified in Lean trunk |
| Openness/LSC (`exists_pos_treatProb_le_of_close`) | `Rwd/DepthTwo.lean` | Machine-verified in Lean trunk |
| Depth $\le 2$ bound (`treatProb_le_of_closedDepthTwo`) | `Rwd/DepthTwo.lean` | Machine-verified in Lean trunk; checked *after* perturbation |
| Three parallel descents ($m \ge 6$) | `043-three-parallel-secondary-switches.md`, `010-extreme-gap-budget.md` | Audited & re-proved in Section 4; both switch types verified |
| Centered non-parallel secondaries | `003-centered-secondary-clusters.md` | Audited & sharpened in Section 5 ($m \ge 4433$ vs. $10^5$) |
| Universal close slot bounds ($7, 8, 10$; surplus $\le 22$) | `031-separated-secondary-gaps.md`, `055` | Audited & tightened in Lemma 2 (raw deletion only, no run-reversal) |
| Nonneighboring $S \le 2$ & moving-singleton defect | `031`, `018-moving-singleton-defect.md` | Audited & re-proved in Lemma 3(1)–(2) |
| Distinguished-slope deficit | `006-distinguished-slope-deficits.md` | Audited & re-proved in Lemma 3(3) |
| Single-secondary rank cutoff | `022-one-secondary-rank-cutoff.md` | Audited & tightened in Lemma 4 ($27$ vs. $37$; $\min(L_i,R_i)\ge 27$ for $m\ge 54$) |
| Last-level test & same-tail support | `016-last-level-slope-test.md`, `028-same-tail-support.md` | Audited & tightened in Lemma 5 (explicit uniform $m \ge 212$) |
| Near-extremal $K_\pm$ & Boolean-chain small-ball | `019-near-extremal-secondary-drift.md`, `029-secondary-drift-scales.md`, `055` | Audited & re-proved in Lemma 6 (covers both Position A & Position B; marked-block partition fixes empty-run boundaries) |
| Middle-sector & outside-slope close crossings | `017-middle-sector-close-crossings.md`, `024-outside-slope-close-crossings.md` | Audited & re-proved in Lemma 7 (both Position A & Position B) |
| Opposite-tail $\max(l,h) \ge 2$ reduction & cubic error | `021-one-one-angular-remainder.md`, `039-three-descents-cubic-error.md` | Audited & made explicit in Section 6.1 ($4m - 8121$ saving) |
| Noncentered opposite-tail $(1,1)$ coupled exclusion | `055-opposite-tail-one-one-proof.md` | Audited & integrated in Section 6.2; Lemma 1(3) supplies $\sigma(L) < \sigma(u) < \sigma(U)$ |

---

## 8. Reproducible Computational Verification

Run `python3 notes/scripts/individual-drop-theorem/verify.py` from the repository root. The exact-arithmetic checks cover:
1. All algebraic constants and threshold inequalities across every branch (rank cutoff for $27 \le r \le m/2$, same-tail bound for all $2 \le r \le 26$ at $m = 212$, centered opposite-tail bound at $m = 4433$, opposite-tail $\max(l, h) \ge 2$ saving for all $2 \le r \le 26$ at $m = 54$, $616^4 \cdot 17^2 < G + 1$, and exact integer threshold $M = 261{,}800{,}000{,}005{,}768 < 3 \times 10^{17}$).
2. Exact-arithmetic walk simplicity and raw-deletion slot counts on all $8$ instances in [the test fixture](../scripts/individual-drop-theorem/test_cases.json) illustrating the slope patterns in Cases 1, 2, 3a, 3b, 3c (Positions A and B), and 3d (including slope-tie instances and the `023` obstruction family at $m = 6$, exhaustively over all $5! = 120$ rising cycles). These small examples test the counting method and do not reach the theorem's asymptotic threshold.
