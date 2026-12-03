# Structural Decomposition, Exact Giant-Step Bounds, and Complementary Case Splits for Triple-Sparse Lists

Status: PROVED-INFORMAL (Gemini 4 Neon handoff, independently checked and corrected in this repository).
**Base commit**: `74b213e7cdd7cd99630180762cc77b73ee8014c2` (`yescallop/rwd`).

---

## 0. Model and Conventions

Let $s = (s_1, \dots, s_n)$ be an admissible closed planar step list ($s_i \in \mathbb{R}^2 \setminus \{0\}$, $\sum_{i=1}^n s_i = 0$, $n \ge 3$). Write $p(s)$ for the probability that a uniform labeled cyclic order of $[n]$ forms a simple closed polygon, and let $B = B(s)$ be the number of unordered triples $\{i, j, k\} \in \binom{[n]}{3}$ that strictly enclose the origin ($0 \in \operatorname{int}\operatorname{conv}(s_i, s_j, s_k)$). The **closed Tukey depth** $d = d(s)$ is the minimum integer $k \ge 1$ such that `HasClosedDepth k s` holds (there exist $U \subseteq [n]$ with $|U| \le k$ and a nonzero linear functional $\ell \colon \mathbb{R}^2 \to \mathbb{R}$ such that $\ell(s_i) \le 0$ for all $i \notin U$ and $\ell(s_a)>0$ for some $a\in U$).

By the verified trunk (`Rwd.Eight`, `Rwd.HighDepth`), `MainConjecture` ($p(s) \le 2/(n-1)$) reduces to $n \ge 9$ and the open intermediate-depth band $3 \le d \le \lfloor 4\sqrt{n\ln n}\rfloor$. By the verified disjoint-triple bound (`Rwd.StepList.sum_two_thirds_pow_badBlockCount_le`, using $B$ as a lower bound for the number of bad triples), with $t = \lfloor n/3\rfloor$, any potential counterexample at large $n$ satisfies $B = O(n^2 \log n)$.

---

## 1. Slope-Ordered Triple Incidence and Independent Audit of Range-Retaining Contraction

### Proposition 1 (Exact Slope-Ordered Triple Identity and Quadrant Decomposition)
Let $s \in \mathcal{A}_n$ be in general position (no two steps collinear or opposite, and no zero proper subset sum). Choose linear coordinates $(x, y)$ with $x(s_i) \neq 0$ for all $i \in [n]$, partitioning $[n]$ into $P = \{i : x(s_i) > 0\}$ ($|P| = d$) and $N = \{i : x(s_i) < 0\}$ ($|N| = m = n - d$). For $u \in P$, let $r(u) = |\{v \in N : y(v)/x(v) < y(u)/x(u)\}|$; for $v \in N$, let $r_P(v) = |\{u \in P : y(u)/x(u) < y(v)/x(v)\}|$. Then:
$$B \;=\; \sum_{u \in P} r(u)(m - r(u)) \;+\; \sum_{v \in N} r_P(v)(d - r_P(v)). \tag{1}$$
In particular:
1. $\sum_{u \in P} \min(r(u), m - r(u)) \le 2B/m$.
2. For any trim parameter $1 \le t < m/2$, partition $N$ by increasing slope into the bottom $t$ labels $N_{\mathrm{bot}}$, the middle $m - 2t$ labels $N_{\mathrm{mid}}$ (the **bulk**), and the top $t$ labels $N_{\mathrm{top}}$. Let $I \subset \{x > 0\}$ be the closed angular interval spanned by $-N_{\mathrm{mid}}$, with lower and upper boundary rays $b_0, b_1$ ($\det(b_0, b_1) > 0$), and let $J_t = \{u \in P : \operatorname{ray}(u) \in I\}$. Then
   $$|J_t| \;\le\; \frac{B}{t(m - t)}. \tag{2}$$
3. In the boundary-ray coordinates $y_0(\cdot) = \det(b_0, \cdot)$ and $y_1(\cdot) = \det(b_1, \cdot)$, the steps partition into four sign-separated quadrants:
   - **Bulk** $N_{\mathrm{mid}}$ (size $m - 2t$): $y_0 \le 0,\ y_1 \ge 0$;
   - **Opposing exceptional set** $J_t$ (size $\le B/[t(m-t)]$): $y_0 \ge 0,\ y_1 \le 0$;
   - **Upper flank** $C^+ = P_{\mathrm{top}} \cup N_{\mathrm{bot}}$ (size $\le d + t$): $y_0 > 0,\ y_1 > 0$;
   - **Lower flank** $C^- = P_{\mathrm{bot}} \cup N_{\mathrm{top}}$ (size $\le d + t$): $y_0 < 0,\ y_1 < 0$.

**Proof.** Every strictly origin-enclosing triple must meet both $P$ and $N$, so it consists either of one step $u \in P$ and two steps $v_a, v_b \in N$, or of two steps $u_a, u_b \in P$ and one step $v \in N$. For $v \in N$, the reversed ray $-v = (-x(v), -y(v))$ lies in $\{x > 0\}$ and has the same slope $(-y(v))/(-x(v)) = y(v)/x(v)$. Thus $0 \in \operatorname{int}\operatorname{conv}(u, v_a, v_b)$ holds iff $u \in \operatorname{cone}^\circ(-v_a, -v_b)$, which (since $u, -v_a, -v_b \in \{x > 0\}$) holds iff the slope of $u$ lies strictly between the slopes of $v_a$ and $v_b$. By general position there are no slope ties, so each $u \in P$ belongs to exactly $r(u)(m - r(u))$ enclosing $(P, N, N)$-triples. Symmetrically, each $v \in N$ belongs to exactly $r_P(v)(d - r_P(v))$ enclosing $(P, P, N)$-triples. Summing gives (1).

For (1), $\max(r(u), m - r(u)) \ge m/2$ gives $r(u)(m - r(u)) \ge \frac{m}{2}\min(r(u), m - r(u))$. For (2), every $u \in J_t$ has $t \le r(u) \le m - t$, so $r(u)(m - r(u)) \ge t(m - t)$, yielding $|J_t| \le B/[t(m-t)]$. For (3), $b_0, b_1$ are the extreme rays of $-N_{\mathrm{mid}}$ in $\{x > 0\}$ with $\det(b_0, b_1) > 0$. Any vector $v \in I$ satisfies $\det(b_0, v) \ge 0$ and $\det(b_1, v) \le 0$; negating gives $y_0(w) \le 0 \le y_1(w)$ for $w \in N_{\mathrm{mid}}$. The open sector counterclockwise from $b_1$ to $-b_0$ has $y_0 > 0, y_1 > 0$ and contains $P_{\mathrm{top}} \cup N_{\mathrm{bot}}$; the opposite open sector counterclockwise from $-b_1$ to $b_0$ has $y_0 < 0, y_1 < 0$ and contains $P_{\mathrm{bot}} \cup N_{\mathrm{top}}$. $\square$

### Proposition 2 (Independent Audit of Range-Retaining Triple Contraction, `025`)
Let $s \in \mathcal{A}_n$ have closed Tukey depth at most $d$ ($d \ge 3$), let $B$ count strictly origin-enclosing triples, and let $F(d) = d(3 + \ln(d(d-1)))$. For every integer $t \ge 0$ with $10t < n$ and $N = n - 2t$,
$$p(s) \;\le\; \frac{1}{1 - 10t/n} \min\!\left(1,\, \frac{2F(d)}{N - 1}\right) \exp\!\left(-\frac{65 t B}{54 n(n-1)(n-2)}\right). \tag{3}$$
In particular, for $n \ge 24$, if $B / ((n-1)(n-2)) \ge 20 \ln(12 F(d))$, then $p(s) \le 2/(n-1)$.

**Independent verification of the proof in `notes/2026-12-03/025-range-retaining-triples.md`.**
1. *Perturbation*: By verified trunk openness (`exists_pos_treatProb_le_of_close`, `exists_perturb_openDepth_generalPosition`), perturb $s$ within the closed zero-sum subspace to a general-position list $s'$ preserving all original simple orders, keeping at most $d$ steps in $\{x > 0\}$, preserving all $B$ strictly origin-enclosing triples, and ensuring no nonempty proper subset has zero horizontal or vertical sum, and sums of any two nonempty disjoint subsets with proper union are linearly independent. Every contraction of disjoint triples of $s'$ inherits these general-position properties (its subset sums are subset sums of $s'$).
2. *Witness retention*: For each simple cycle of $s'$, deterministically select one hull-carrying supporting chord with positive-marked ends (`Rwd.StepList.exists_supporting_chord_marked_ends_hull`) and the leftmost and rightmost vertices of the polygon (which lie on the complementary arc). Generate a uniform cycle by choosing a uniform unordered partition into $t$ triples and $n - 3t$ singletons, a uniform cyclic order of the $N = n - 2t$ units, and independent uniform internal orders in $S_3^t$. Conditional on the expanded cycle, the decoration is rotation-invariant: each of the 2 designated chord-end steps lies in a triple with probability $3t/n$, and each of the 2 designated extremum vertices is erased (internal to a triple) with probability $2t/n$. By the union bound, all four witnesses survive with probability at least $1 - 10t/n$.
3. *Contracted chord + range count*: When all four witnesses survive, contracting each triple to its sum yields an $N$-step list $s_\pi$ with $d' \le d$ positive-$x$ units (each positive unit contains at least one original positive step, and $d' \ge 1$ since the chord ends are positive). The chord survives as a strict supporting chord of the contracted cycle with positive unit ends, and its complementary arc still contains both original horizontal extrema, hence has absolute horizontal mass at least $T'/d' \ge T'/d$ (where $T' = \sum_{x(u)>0} x(u)$). If $d' = 1$, the chord has length $1$, costing at most $2/(N-1) \le 2F(d)/(N-1)$. For $d' \ge 2$, the counting proof of `treatProb_le_fixedDepth` (`paper/rwd.tex`, §6) uses *only* (i) strict chord support (unique cyclic root normal to the chord sum), (ii) the marked-maximum gap-swap lemma on the chord arc (`card_markedEnds_negRoot_le`), and (iii) the complementary-arc mass lower bound $T'/d'$—never requiring simplicity of the contracted cycle. Thus conditional on the partition, the contracted cyclic order passes these three tests with probability at most $\min(1, 2F(d)/(N-1))$.
4. *Internal triple suppression and parameter choice*: Independently of the unit cycle, the $Y$ strictly origin-enclosing triples among the $t$ contracted triples each forbid at least $2$ of their $6$ internal orders, contributing $(2/3)^Y$. Averaging over the partition via the verified trunk bound `sum_two_thirds_pow_badBlockCount_le` gives $\mathbb{E}[(2/3)^Y] \le \exp(-\frac{65 t B}{54 n(n-1)(n-2)})$. Dividing by $1 - 10t/n$ proves (3). For $n \ge 24$, taking $t = \lfloor n/12\rfloor$ satisfies $t \ge (n-11)/12 \ge n/24$, $1 - 10t/n \ge 1/6$, and $N - 1 = n - 2t - 1 \ge \frac{5}{6}n - 1 \ge (n-1)/2$. Since $\frac{65}{54 \cdot 24} = \frac{65}{1296} > \frac{1}{20}$, we obtain $p(s) \le \frac{24 F(d)}{n-1}\exp(-\frac{B}{20(n-1)(n-2)})$, which is $\le \frac{2}{n-1}$ when $B/((n-1)(n-2)) \ge 20\ln(12 F(d))$. $\square$

**Remark (Effective regime of Proposition 2).** By (1), any depth-$d$ list satisfies $B \le d m^2/4 + m d^2/4\le dn^2/4$ after a depth-preserving generic perturbation. For small fixed $d$, the criterion gives no gain as $n\to\infty$. The numerical limiting comparison first constrains balanced three-cone configurations ($B \approx \frac{d}{4} n^2$) at **$d = 975$** (where $20\ln(12 F(975)) \approx 243.73 < 243.75 = 975/4$). For $d \ge 975$, potential counterexamples satisfy $B=O(n^2\log d)$ by Proposition 2.

---

## 2. Exact Bound for Cone-Dominated Giant-Step Lists (Theorem A)

We now pair directional separation with longitudinal and transverse span dominance to prove the exact conjectured bound $(n-1)p(s) \le 2$ for a broad triple-sparse family with unbounded $n$ and arbitrary depth $d \ge 3$, where a single exceptional step $u$ carries nearly half the horizontal span. This extends the transverse-sign case of Section 2 of `notes/2026-12-01/003-small-steps-and-empty-gaps.md` (which required all $r$ secondary negative steps to be parallel to $u$, i.e. $T_y = 0$) to arbitrary non-parallel secondary steps with nonzero transverse displacement, without any general-position assumption or existential margin $\eta$.

### Theorem A (Exact Bound for Cone-Dominated Giant-Step Lists)
Let $s \in \mathcal{A}_n$ ($n \ge 3$) be any closed planar list of nonzero vectors (parallel/repeated vectors and subset-sum ties are allowed). Suppose there exist a distinguished label $u \in [n]$ and invertible linear coordinates $(x, y)$ with $s_u = (-L, 0)$ ($L > 0$) such that $[n] \setminus \{u\} = R^+ \sqcup R^-$ with $|R^+| = k$, $|R^-| = r \ge 1$ ($k + r = n - 1$), $x(w) > 0$ for all $w \in R^+$, $x(z) < 0$ for all $z \in R^-$, and setting
$$T_x := \sum_{z \in R^-} (-x(z)), \qquad T_y := \sum_{z \in R^-} |y(z)|,$$
the following three conditions hold:
1. **(Longitudinal dominance)** $x(w) > T_x$ for all $w \in R^+$;
2. **(Transverse dominance)** $|y(w)| > T_y$ for all $w \in R^+$;
3. **(Angular separation)** Every $z \in R^-$ satisfies
   $$\max_{\substack{w \in R^+ \\ y(w) < 0}} \frac{y(w)}{x(w)} \;<\; \frac{y(z)}{x(z)} \;<\; \min_{\substack{w \in R^+ \\ y(w) > 0}} \frac{y(w)}{x(w)}. \tag{4}$$

Then $R^+$ contains both positive-$y$ and negative-$y$ steps (so $k \ge 2$). Moreover, conditionally on **every** cyclic order $\sigma$ of $R^+$—letting $2R(\sigma) \ge 2$ denote the number of cyclic sign changes of $y$ along $\sigma$ and $N := k + r - 1 = n - 2$—the conditional simplicity probability satisfies
$$p(\text{simple} \mid \sigma) \;\le\; \frac{2}{n - 1} \cdot \frac{\binom{N - 2R(\sigma)}{r} + R(\sigma)\!\left[\binom{N - 2R(\sigma) + 2}{r} - \binom{N - 2R(\sigma)}{r}\right]}{\binom{N}{r}} \;\le\; \frac{2}{n - 1}. \tag{5}$$
In particular,
$$(n - 1) p(s) \;\le\; 2.$$
If $r \ge 2$ (which holds whenever $d(s) \ge 3$) and $R^+$ has at least two steps of each $y$-sign, then $(n-1)p(s) < 2$ strictly (as every fiber with $R(\sigma) \ge 2$ has strict inequality in (5)).

**Proof.**

*Step 1: Both $y$-signs occur in $R^+$.* Since $y(s_u) = 0$ and $\sum_{i=1}^n y(s_i) = 0$, we have $|\sum_{w \in R^+} y(w)| = |\sum_{z \in R^-} y(z)| \le T_y$. Also $k \ge 1$ because $\sum_{R^+} x(w) = L + T_x > 0$. If all $w \in R^+$ had the same sign of $y$, then $|\sum_{R^+} y(w)| > k T_y \ge T_y$, a contradiction. Thus $R^+$ contains at least one step with $y > T_y$ and at least one with $y < -T_y$, so $k \ge 2$ and every cyclic order $\sigma$ of $R^+$ has $2R(\sigma) \ge 2$ cyclic sign-change gaps.

*Step 2: Nonempty sign-change gaps without $u$ force crossings.* Suppose two consecutive $R^+$-steps $w_i, w_{i+1}$ in the cyclic order have $y(w_i) y(w_{i+1}) < 0$, and the gap between them does not contain $u$ and contains a nonempty word $W$ of $R^-$-steps. Write $-W = (X, Y)$; then $0 < X \le T_x$ and $|Y| \le T_y$. Because $W$ is nonempty and every $z \in R^-$ has $-z$ in the open convex cone $\operatorname{cone}^\circ(w_i, w_{i+1})$ by (4), the sum $-W = \sum_{z \in W}(-z)$ also lies in $\operatorname{cone}^\circ(w_i, w_{i+1})$. Writing $-W = a w_i + b w_{i+1}$ with $a, b > 0$ and denoting the positive-$y$ and negative-$y$ steps among $\{w_i, w_{i+1}\}$ by $(x_1, y_1)$ and $(x_2, y_2)$ ($y_1 > T_y$, $y_2 < -T_y$), Cramer's rule gives
$$\{a, b\} = \left\{ \frac{X |y_2| + Y x_2}{x_1 |y_2| + y_1 x_2},\; \frac{y_1 X - x_1 Y}{x_1 |y_2| + y_1 x_2} \right\}.$$
Using $X \le T_x < \min(x_1, x_2)$ and $|Y| \le T_y < \min(y_1, |y_2|)$, both numerators are strictly smaller than the positive denominator $x_1 |y_2| + y_1 x_2$, so $0 < a, b < 1$. Placing the origin at the end of $w_i$, the point $-a w_i = W + b w_{i+1}$ lies in the relative interiors of both edges $w_i$ and $w_{i+1}$. These edges are nonadjacent in the full cycle (separated by the nonempty word $W$ on one side and by $u$ on the other), so the walk is not simple.

*Step 3: $u$ cannot be placed in a same-sign gap.* Suppose $u$ lies in the cyclic gap between $w_i$ and $w_{i+1}$ with $y(w_i), y(w_{i+1}) > T_y$ (the case both $< -T_y$ is symmetric by negating $y$). Then $k \ge 3$ (as some $w_j \in R^+$ has $y(w_j) < -T_y$). Root the polygon at the end of $u$ at $(0, 0)$, so $u$ runs from $(L, 0)$ to $(0, 0)$. Let $W''$ be the (possibly empty) $R^-$-word between $u$ and $w_{i+1}$, and $W'$ the $R^-$-word between $w_i$ and $u$. Consider $P_1 = W'' + w_{i+1}$ (end of $w_{i+1}$) and $P_2 = (L, 0) - W' - w_i$ (start of $w_i$). Every vertex along the polygonal subchain from $P_1$ to $P_2$ has at least one complete $R^+$-step before it ($w_{i+1}$) and at least one complete $R^+$-step after it ($w_i$), so by Longitudinal Dominance every vertex—and by convexity every point—of this subchain lies in the open strip $0 < x < L$. By Transverse Dominance,
$$y(P_1) = y(W'') + y(w_{i+1}) > -T_y + T_y = 0, \qquad y(P_2) = -y(W') - y(w_i) < T_y - T_y = 0.$$
By continuity, the subchain from $P_1$ to $P_2$ hits the line $y = 0$ at some point in the open segment $((0,0), (L,0))$, i.e. the relative interior of $u$, contradicting simplicity.

*Step 4: Empty $u$-gap uniqueness.* Fix a cyclic order $\sigma$ of $R^+$ and an assignment of $R^-$ to the $k$ cyclic gaps of $\sigma$ such that all $2R(\sigma)$ sign-change gaps are empty; this fixes a cyclic order of $R = R^+ \cup R^-$ whose $y$-increments sum to $\sum_{R} y = -y(u) = 0$. Hence the cyclic $y$-heights of the vertices of $R$ are well-defined up to an additive constant. If $u$ is inserted at an empty sign-change gap (i.e. at a vertex $v_*$ of $R$), then $W' = W'' = \varnothing$, so every other vertex $v \neq v_*$ of $R$ lies on the subchain from $v_*+w_{i+1}$ to $v_*+(L,0)-w_i$ in the lift starting just after the inserted step and therefore has $0 < x(v) - x(v_*) < L$. Simplicity forbids this subchain from hitting the line $y = y(v_*)$, so either $y(v) > y(v_*)$ for all $v \neq v_*$ or $y(v) < y(v_*)$ for all $v \neq v_*$. Thus $v_*$ must be the unique global minimum or unique global maximum of $y$ on the cyclic $R$-walk, leaving **at most $2$** simple placements of $u$ among all $2R(\sigma)$ empty sign-change gaps.

*Step 5: Fiberwise counting and binomial convexity.* Fix a cyclic order $\sigma$ of $R^+$ with $2R = 2R(\sigma) \ge 2$ sign-change gaps. Every cyclic order of $[n]$ inducing $\sigma$ is uniquely specified by choosing (i) which of the $k$ cyclic gaps of $\sigma$ receives $u$ (splitting that gap into two end gaps $W', W''$), (ii) a weak composition of $r$ into the resulting $k + 1$ gaps, and (iii) a linear permutation of $R^-$; there are $k \cdot r! \binom{k + r}{r}$ equally likely placements in this fiber. By Steps 2 and 3, every simple placement puts $u$ in one of the $2R$ sign-change gaps and leaves the other $2R - 1$ sign-change gaps empty. Partition the simple placements in this fiber into:
- **Set A (Empty $u$-gap, $W' = W'' = \varnothing$):** All $r$ labels of $R^-$ go into the $k - 2R$ same-sign gaps ($r!\binom{k - 2R + r - 1}{r}$ choices, interpreted as $0$ when $k = 2R$ since $r \ge 1$). For each such choice, Step 4 allows at most $2$ sign-change gaps for $u$, giving
  $$|\text{Set A}| \;\le\; 2 r! \binom{N - 2R}{r}.$$
- **Set B (Nonempty $u$-gap, $|W'| + |W''| \ge 1$):** There are $2R$ sign-change gaps for $u$, and for each, the weak compositions of $r$ into the $k - 2R$ same-sign gaps plus the $2$ end gaps with $|W'| + |W''| \ge 1$ number $\binom{N - 2R + 2}{r} - \binom{N - 2R}{r}$. Hence
  $$|\text{Set B}| \;\le\; 2R \cdot r! \left[\binom{N - 2R + 2}{r} - \binom{N - 2R}{r}\right].$$

Since $k \ge 2R$ and $r \ge 1$, we have $m_0 := N - 2R = k - 2R + r - 1 \ge 0$. For $r \ge 1$, the step-$2$ difference $\Delta_2(m) := \binom{m + 2}{r} - \binom{m}{r} = \binom{m + 1}{r - 1} + \binom{m}{r - 1}$ is nondecreasing in $m \ge 0$ (and strictly increasing for $r \ge 2$ once $m + 1 \ge r - 1$). Telescoping in $R$ steps of size $2$ from $m_0$ to $N = m_0 + 2R$ yields
$$\binom{N}{r} - \binom{N - 2R}{r} \;=\; \sum_{j=0}^{R-1} \Delta_2(m_0 + 2j) \;\ge\; R \cdot \Delta_2(m_0) \;=\; R\!\left[\binom{N - 2R + 2}{r} - \binom{N - 2R}{r}\right],$$
with strict inequality whenever $R \ge 2$ and $r \ge 2$ (since $N - 1 = k + r - 2 \ge r - 1$). Therefore
$$|\text{Set A}| + |\text{Set B}| \;\le\; 2 r! \binom{N}{r} \;=\; 2 r! \binom{k + r - 1}{r}.$$
Dividing by $k \cdot r! \binom{k + r}{r}$ and using $\frac{\binom{k+r-1}{r}}{k\binom{k+r}{r}} = \frac{1}{k + r} = \frac{1}{n - 1}$ proves (5). Averaging over all $(k-1)!$ cyclic orders $\sigma$ gives $(n-1)p(s) \le 2$. $\square$

**Application to the multiscale giant-step example.** In the [paper’s multiscale example](../../paper/rwd.tex#L1472) ($1$ giant $(-M,-M)$, $d-1$ tiny $(-1,-1)$, $d$ giant $((M+d-1)/d, -M/d)$, $n-2d$ medium $(0, (2M+d-1)/(n-2d))$ with $M > 3dn$), changing coordinates to $x = (2X+Y)/3, y = Y - X$ puts $u = (-M, 0)$, $R^-$ on $(-1, 0)$ ($T_x = d - 1$, $T_y = 0$), and $R^+$ with $x(w) > T_x$ and $|y(w)| \ge (2M+d-1)/(n-2d)$. Theorem A covers not only the paper’s multiscale example itself for all $3 \le d \le n/3$ (where $B = d^2(n-2d) \asymp n^2$ at $d \asymp \sqrt{n}$, triple-sparse), but also an entire **open neighborhood** of non-parallel perturbations of the $d-1$ tiny steps (allowing nonzero $T_y < \min_{R^+} |y(w)|$ and distinct slopes inside (4)).

---

## 3. Rigorous Obstructions: Triple-Sparsity Alone Does Not Force Span Concentration

We now test whether triple-sparsity ($B = O(n^2)$ or $B = O(n^2 \log d)$) in the open depth band forces a small exceptional set to carry a substantial fraction of the projected span, testing both the multiscale balanced regime and strip-collapse examples.

### Obstruction 1 (Balanced 3-Ray Family: Triple-Sparse with No Small Span-Carrying Set)
For any $d \ge 3$ and $m \ge 3d$, set $n = m + 2d$ and define the closed list $s \in \mathcal{A}_n$ consisting of:
- $m$ copies of $A = (-1, 0)$,
- $d$ copies of $B_0 = (\frac{m}{2d}, \frac{m}{2d})$,
- $d$ copies of $C_0 = (\frac{m}{2d}, -\frac{m}{2d})$.

Then:
1. $s$ has exact closed Tukey depth $d$ and exact enclosing-triple count $B(s) = d^2 m$. Taking $d = \lfloor\sqrt{n}\rfloor$ places $s$ in the open depth band with $B(s) < n^2$ (strictly triple-sparse).
2. **Uniform anti-concentration of projected span:** For **every** nonzero linear functional $\phi \colon \mathbb{R}^2 \to \mathbb{R}$ and **every** subset $E \subseteq [n]$ of cardinality $|E| = j$,
   $$\frac{\sum_{i \in E} |\phi(s_i)|}{\sum_{i=1}^n |\phi(s_i)|} \;\le\; \frac{j}{2d}. \tag{6}$$
   In particular, at $d = \lfloor\sqrt{n}\rfloor$, no subset of size $o(\sqrt{n})$ carries a constant fraction of the projected $\ell^1$ span in **any** direction.

**Proof.** Closure is immediate: $m(-1, 0) + d(\frac{m}{2d}, \frac{m}{2d}) + d(\frac{m}{2d}, -\frac{m}{2d}) = (0, 0)$. The three rays positively span $\mathbb{R}^2$, so every triple taking one vector from each ray strictly encloses $0$ and no other triple does, giving $B(s) = d^2 m$ and exact depth $\min(m, d, d) = d$. For $\phi(x, y) = \alpha x + \beta y$, the total $\ell^1$ mass is
$$M(\phi) = m|\alpha| + \frac{m}{2}|\alpha + \beta| + \frac{m}{2}|\alpha - \beta| = m\bigl(|\alpha| + \max(|\alpha|, |\beta|)\bigr),$$
while the maximum single-step mass is
$$\max\left(|\alpha|,\, \frac{m}{2d}\max(|\alpha + \beta|, |\alpha - \beta|)\right) = \max\left(|\alpha|,\, \frac{m}{2d}(|\alpha| + |\beta|)\right).$$
Since $|\alpha| + |\beta| \le |\alpha| + \max(|\alpha|, |\beta|)$ and $m \ge 3d > 2d$, every single step satisfies $|\phi(s_i)| \le \frac{1}{2d} M(\phi)$. Summing over $i \in E$ gives (6). $\square$

### Obstruction 2 (Audit of Strip-Collapse Examples Under Triple-Sparsity)
1. **Enclosing triples in the comparable-length critical-depth strip-collapse family.** That list has $n = 3d + 2d^2$, exact depth $d$, $P = \{(-2, 3a_b)\}_{b=0}^{d-1}$ in $\{y > 0\}$ ($a_b = 8^{-b}$, with $+\delta$ on the last step), and $N$ containing $d^2$ steps $(-1, -h_i)$ (cotangent $-x/y = -1/h_i \ll 0$) and $d^2$ steps $(1, -h_i)$ (cotangent $-x/y = +1/h_i \gg 0$). Every $u \in P$ has cotangent $2/(3a_b) \in (0, 1/h_0)$, strictly between all $d^2$ negative-cotangent steps and all $d^2$ large-positive-cotangent steps of $N$. Each choice of one tail step on each side of the positive slope gives a strictly enclosing triple, so
   $$B(s) \;\ge\; d \cdot d^2 \cdot d^2 \;=\; d^5 \;=\; \Omega(n^{5/2}) \;\gg\; n^2 \log n.$$
   Hence the verified disjoint-triple bound (`Rwd.HighDepth`) already yields $p(s) \le \exp(-\Omega(\sqrt{n})) \le 2/(n-1)$ for all large $n$.
2. **Fixed-depth triple-sparse strip-collapse obstructs fixed-angle bulk-cone reductions.** Fixing $d = 3$ in the same construction (keeping the $3$ triples $(1, -a_b), (1, -2a_b), (-2, 3a_b)$ for $b = 0, 1, 2$ and taking $m_0 = (n - 9)/2$ pairs $(1, -h_i), (-1, -h_i)$ and using the same closing correction $\delta=2\sum_i h_i$) gives $B(s) = 3m_0^2 + O(m_0) = \frac{3}{4}n^2 + O(n) = O(n^2)$ (triple-sparse), all lengths in $[1, 5]$, and the bulk cannot lie in any cone of fixed opening strictly less than $\pi$ as $n$ grows. The tail steps split equally between two clusters whose directions approach $(1, 0)$ and $(-1, 0)$. Here the $3$ steps of level $b = 0$ carry $> 85\%$ of the *vertical* span, yet no $o(n)$ set carries a constant fraction of the *horizontal* span. The return-gap estimate from the strip-collapse example stalls at $O(1)$ with the nine-step core.

---

## 4. Complementary Case Split for 3-Cone Triple-Sparse Lists (Theorem B)

Obstruction 1 shows that triple-sparsity alone cannot force a small span-carrying exceptional set. However, whenever a 3-cone triple-sparse list *fails* to concentrate mass on a small exceptional set, the gap-capture mechanism of `notes/2026-12-02/019-lacunary-crossings.md` §1 supplies exponential decay that beats $2/(n-1)$. Theorem B either gives the conjectured bound on the stated balanced-ray family or identifies a small mass-bearing set on one flank. Theorem A applies when one step and its remaining flank satisfy the stronger dominance conditions in (4).

### Setup (3-Cone Lists)
Let $K_A, K_B, K_C \subset \mathbb{R}^2 \setminus \{0\}$ be three closed pointed cones such that $-K_A \subset \operatorname{cone}^\circ(b, c)$ for all $b \in K_B, c \in K_C$. By compactness of unit slices, there is a finite cone constant $\kappa = \kappa(K_A, K_B, K_C) \ge 1$ such that whenever $w \in K_A, b \in K_B, c \in K_C$ and $-w = \lambda b + \mu c$ ($\lambda, \mu > 0$),
$$\lambda \;\le\; \kappa \frac{\|w\|}{\|b\|}, \qquad \mu \;\le\; \kappa \frac{\|w\|}{\|c\|}. \tag{7}$$
For three rays, an invertible linear map sends closing generators $e_A+e_B+e_C=0$ to unit vectors at angles $120^\circ$ to one another. In these coordinates $\kappa=1$ and norms equal the coefficients of the unit ray generators. Let $s \in \mathcal{A}_n$ partition into $A \subset K_A$ ($|A| = m$), $B \subset K_B$ ($|B| = d_1$), and $C \subset K_C$ ($|C| = d_2$), with $k := d_1+d_2 \ge 3$, $n = m + k$, and $S_A := \sum_{a \in A} \|a\|$.

### Theorem B (Gap-Capture Decay and Complementary Mass-Concentration Split)
For any $\theta \in (0, 1)$, let
$$h_B(\theta) := \left|\left\{b \in B : \|b\| \ge \frac{\kappa S_A}{\theta k}\right\}\right|, \qquad h_C(\theta) := \left|\left\{c \in C : \|c\| \ge \frac{\kappa S_A}{\theta k}\right\}\right|.$$
1. **(General 3-cone bound, $m \ge 15k$)** Taking $\theta = 1/4$:
   $$p(s) \;\le\; 2^{-k} \;+\; \exp\!\left(-\frac{h_B(1/4)\, h_C(1/4)}{16 k}\right). \tag{8}$$
   In particular, if $k \ge \log_2 n + 1$ and $h_B(1/4)\, h_C(1/4) \ge 16 k \ln n$, then $p(s) \le \frac{3}{2n} \le \frac{2}{n - 1}$.
2. **(Sharper balanced-flank split, $m \ge 100k$)** Taking $\theta = 2/3$:
   $$p(s) \;\le\; 6^{-k/6} \;+\; \exp\!\left(-\frac{h_B(2/3)\, h_C(2/3)}{24 k}\right). \tag{9}$$
   Consequently, for any balanced 3-ray list ($e_A + e_B + e_C = 0$, $\kappa = 1$, $S_A = S_B = S_C = S$, $d_1 = d_2 = d = k/2$) with $m \ge 100 k$ and $k \ge 4\ln n + 6$, **at least one of the following holds**:
   - **Branch 1 (Diffuse flanks $\implies$ exact conjecture):** $h_B(2/3)\, h_C(2/3) \ge 24 k \ln n$, in which case
     $$p(s) \;\le\; \frac{1}{2n} + \frac{1}{n} \;=\; \frac{3}{2n} \;\le\; \frac{2}{n - 1}.$$
   - **Branch 2 (Forced small-set span concentration):** $h_B(2/3)\, h_C(2/3) < 24 k \ln n$, in which case at least one flank (say $B$) contains a subset $E = \{b \in B : \|b\| \ge \frac{3S}{4d}\}$ of size
     $$|E| \;<\; 4\sqrt{3 d \ln n} \qquad \text{(hence }o(d)\text{ if }d/\ln n\to\infty\text{)}$$
     that carries **at least $1/4$ of the entire flank mass $S$**: $\sum_{b \in E} \|b\| \ge S/4$.

**Proof.** View $B \cup C$ ($k$ labels) as the core and $A$ ($m$ labels) as insertions into the $k$ cyclic core gaps, forming gap words $W_1, \dots, W_k$ with $\sum_{i=1}^k \|W_i\| \le \sum_{a \in A} \|a\| = S_A$. By (7), any nonempty gap word $W_i$ with $\|W_i\| \le S_A/(\theta k)$ is captured ($-W_i \in [0, b] + [0, c]$) by every pair $(b, c)$ with $\|b\|, \|c\| \ge \kappa S_A/(\theta k)$, giving hit fraction
$$q_i \;\ge\; \frac{h_B(\theta)\, h_C(\theta)}{\binom{k}{2}} \;\ge\; \frac{2 h_B(\theta)\, h_C(\theta)}{k^2}.$$
By deterministic Markov on $\sum_{i=1}^k \|W_i\| \le S_A$, at most $\theta k$ gaps satisfy $\|W_i\| > S_A/(\theta k)$.

In a uniform weak composition of $m$ into $k$ gaps, the probability that $j$ specified gaps are empty is $(k-1)_{\underline{j}}/(k+m-1)_{\underline{j}} \le (k/(k+m))^j$.
- For (1): If $m \ge 15k$, then $k/(k+m) \le 1/16$. The event that fewer than $k/2$ gaps are occupied (at least $\lceil k/2\rceil$ empty) has probability at most $\sum_{j=\lceil k/2\rceil}^k \binom{k}{j} 16^{-j} \le 2^k \cdot 16^{-k/2} = 2^{-k}$. Off this event, at least $\frac{k}{2} - \frac{k}{4} = \frac{k}{4}$ occupied gaps have $\|W_i\| \le 4 S_A/k$, giving $D = \sum q_i \ge \frac{h_B(1/4)h_C(1/4)}{2k}$. Applying the conditional size-bias gap-capture bound $\Pr(\text{simple} \mid \text{words}) \le e^{-D/8}$ (`019` §1, Eq. (1)) proves (8).
- For (2): If $m \ge 100k$, the event that fewer than $\frac{5}{6}k$ gaps are occupied (at least $j = \lceil k/6\rceil$ empty) has probability at most $\binom{k}{j} \left(\frac{k}{k+m}\right)^j \le \left(\frac{6ek}{k+m}\right)^{k/6} \le \left(\frac{6e}{101}\right)^{k/6} < 6^{-k/6}$. Off this event, at least $\frac{5}{6}k - \frac{2}{3}k = \frac{1}{6}k$ occupied gaps have $\|W_i\| \le \frac{3S_A}{2k}$, giving $D \ge \frac{h_B(2/3)h_C(2/3)}{3k}$ and proving (9). For the balanced 3-ray list ($k = 2d$, $6^{-k/6} \le \frac{1}{2n}$ for $k \ge 4\ln n + 6$ since $\frac{4}{6}\ln 6 > 1.19 > 1$ and $6^{-1} < 1/2$), if $h_B(2/3)h_C(2/3) \ge 24 k \ln n$ we get Branch 1. Otherwise $\min(h_B(2/3), h_C(2/3)) < \sqrt{24 k \ln n} = 4\sqrt{3 d \ln n}$; if $h_B(2/3)$ achieves the minimum, all $b \in B \setminus E$ satisfy $\|b\| < \frac{3S}{4d}$, so their combined mass is $< d \cdot \frac{3S}{4d} = \frac{3}{4}S$, forcing $\sum_{b \in E} \|b\| \ge \frac{1}{4}S$. $\square$

**Resolution of Obstruction 1.** For the balanced 3-ray list of Obstruction 1 ($m = n - 2d$, $d_1 = d_2 = d$), after the specified change of coordinates every step in the two flanks has length $m/d \ge 3m/(4d)$, so $h_B(2/3) = h_C(2/3) = d$, and Branch 1 of Theorem B proves the exact conjecture $p(s) \le \frac{2}{n-1}$ whenever $d \ge 48 \ln n$ and $n \ge 202 d$ (covering the entire critical scale $d \asymp \sqrt{n}$).

---

## 5. Remaining Mathematical Gap and Next Questions

### A three-ray target between the two bounds

The [subsequent three-ray proof](005-three-ray-intermediate-scale.md) establishes a finite short-gap estimate and exact bounds on both sides of the remaining intermediate window at the critical depth scale.

Use closing generators $e_A+e_B+e_C=0$ with $m=n-2d$ copies of $e_A$, $d$ copies of $(m/d)e_C$, one step $(1-\delta)m e_B$, and $d-1$ steps $(\delta m/(d-1))e_B$ for $0<\delta<1$. Theorem A applies when $\delta<1/(m+d)$. To see this, choose longitudinal values $x(e_A)=1$, $x(e_C)=a>0$, and $x(e_B)=-1-a$. The two dominance inequalities are $\delta m(1+a)<1$ and $\delta d(1+a)<a$. There is such an $a$ exactly when $\delta(m+d)<1$. The small steps are parallel to the distinguished step, so choose a transverse coordinate annihilating $e_B$. The other two rays have opposite transverse signs and the remaining hypotheses follow.

For larger $\delta$, a possible route is to count short nonempty words of $A$ captured by the small $B$ steps and diffuse $C$ steps. Obtaining the needed lower-tail bound on those word counts is an open obligation in this handoff. A mean count alone does not give the exponential suppression needed for the exact bound.

Other open targets include extending Theorem A to several exceptional steps without losing their number as a factor, and proving the exact bound for the fixed-depth strip-collapse family.

## Reproduction

Run `python3 notes/scripts/triple-sparse-structure/verify_triple_sparse_structure.py`. It reproduces the slope count, the finite binomial comparisons, and exhaustive exact-arithmetic simplicity counts on four small giant-step lists. Its floating-point constants illustrate the large-depth crossover and the occupancy bound.

The audit made the three-cone gap bound explicitly require at least three core labels, so its flanks are nonadjacent even at endpoint contacts. It also made the ray normalization explicit, restricted the little-$o$ claim to $d/\ln n\to\infty$, and separated the proved narrow dominance range from the short-gap counting proposal.
