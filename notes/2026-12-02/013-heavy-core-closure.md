Status: PROVED-INFORMAL / PARTIAL (Gemini 4 Neon, audited & fixed; establishes exact $u$-side exclusion wedge, block-level path-leverage exponential bound, and sharp obstructions to comparable-scale $u$-side exclusion and hull-carrying range Markov; full $\alpha$-independent critical-depth suppression remains OPEN in the low-leverage multiscale regime).

# Heavy-Core Structure: Exclusion Wedge, Block Path-Leverage, and Range-Markov Obstructions

**Summary.** Continuing from [016-heavy-core-suppression.md](016-heavy-core-suppression.md), we analyze the sole remaining lemma needed to break $1/\sqrt{n}$ unconditionally for `Rwd.MainConjecture`: proving an $\alpha$-independent bound $\Pr(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}) \le C_0 k^{-\beta}$ for a fixed heavy core label $u \in H_{\mathrm{core}}$ ($W_u^{\mathrm{ne}} \ge k^{1-\varepsilon}/2$, $D \le 16\ln n$, $e = O(n^{2\alpha})$) at critical depth $d_{\mathrm{core}}^*(C, T) = n^{1/2-o(1)}$. We establish four elementary results (all free of the Jordan Curve Theorem):

1. **Exact** $u$**-Side Exclusion Wedge (Theorem 1):** For every $W \in \mathcal{B}'$ ($\vert{}\mathcal{B}'\vert{} \ge \frac{1}{8}k^{1-\varepsilon}$), in the $\mathrm{GL}_2(\mathbb{R})$ coordinates where $-W = (1, 0)$ and $u = (0, -1)$, every capturing partner $c_j \in A_W$ ($\vert{}A_W\vert{} \ge \frac{1}{4}k^{1-\varepsilon}$) lies in $\{x > 1,\, 0 < y < x\}$, and at most $256 k^{2\varepsilon}\ln n$ core labels can lie in the $u$-side region $R_1 = \{y < 0,\, x \ge 0,\, x - y \ge 1\}$.

2. **Block-Level Path-Leverage Exponential Bound (Theorem 2):** Lifting the directional-variance bound of [002-directional-variance.md](../2026-12-01/002-directional-variance.md) from single steps to the $k$ randomly paired polygonal blocks $B_0 = u$, $B_i = (c_i, W_{\pi(i)})$ using whitened block path length $L_{\mathrm{path}}(B_i) = \Vert{}Q_\pi^{-1/2} c_i\Vert{} + \sum_{v \in W_{\pi(i)}} \Vert{}Q_\pi^{-1/2} v\Vert{}$ yields

   $$
   \Pr\bigl(\text{the full } n\text{-step polygon is simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}, \pi\bigr) \le 32 \exp\bigl(-c\, K_{\mathrm{path}}(\pi)\bigr),
   $$

    where $K_{\mathrm{path}}(\pi) = 1/\max_i L_{\mathrm{path}}(B_i)^2$. This exponentially suppresses all diffuse and balanced comparable-scale heavy hubs.

3. **Sharpness of** $R_1$**: Comparable-Scale** $u$**-Side Labels (Theorem 3):** Outside $R_1$, $W_u^{\mathrm{ne}} \ge k/5$ and $D = 1/2$ do *not* force $u$-side labels to be tiny: we construct an explicit family with $k/4 - 1$ core labels on $u$'s side of length $0.5 = \Theta(\vert{}W\vert{})$ and total $\vert{}\psi_W\vert{}$-sum $\Theta(k\vert{}W\vert{})$ that produce zero captures of any word $W \in \mathcal{W}'$ with any other core label.

4. **Obstruction to Hull-Carrying Range Markov (Theorem 4):** Combining Theorem 1 of [016-heavy-core-suppression.md](016-heavy-core-suppression.md) with the hull-carrying complementary-arc range condition of [020-marked-maximum-gap-swap.md](020-marked-maximum-gap-swap.md) §4 ($\sum_{\mathrm{Arc\,2}} \vert{}\phi\vert{} \ge \max_i \vert{}\phi(s_i)\vert{}$) does *not* improve Case 1 on the canonical heavy hub, because $u$ already lies inside Arc 2 while Arc 1 retains $\Theta(r)$ tiny marks.

## 1. Exact $u$-Side Exclusion Wedge

Recall from Theorem 3 of [016-heavy-core-suppression.md](016-heavy-core-suppression.md) that for any $u \in H_{\mathrm{core}}$ ($W_u^{\mathrm{ne}} \ge k^{1-\varepsilon}/2$) on a retained word multiset ($D \le 16\ln n$), there is a subset $\mathcal{B}' \subset \mathcal{W}^{\mathrm{ne}}$ of size $\vert{}\mathcal{B}'\vert{} \ge \frac{1}{8}k^{1-\varepsilon}$ such that each $W \in \mathcal{B}'$ satisfies:

* $A_W := \{c_j \in C \setminus \{u\} : (u, c_j) \text{ protected and } -W \in (0, u) + (0, c_j)\}$ has $\vert{}A_W\vert{} \ge \frac{1}{4}k^{1-\varepsilon}$;

* $q(W)\binom{k}{2} \le 64 k^{1+\varepsilon}\ln n$.

**Theorem 1 (Exact** $u$**-Side Exclusion Wedge).** *Fix any* $W \in \mathcal{B}'$*, and apply the unique* $\mathrm{GL}_2(\mathbb{R})$ *transformation mapping* $-W \mapsto (1, 0)$ *and* $u \mapsto (0, -1)$ *(so every vector* $v$ *has coordinates* $(x, y)$ *with* $v = x(-W) + y(-u)$*). Then:*

1. *Every* $c_j = (x_j, y_j) \in A_W$ *satisfies* $x_j > 1$ *and* $0 < y_j < x_j$*.*

2. *Every core label* $c' = (x', y') \in C$ *in the* $u$*-side region*
   

   $$
   R_1 = \bigl\{(x', y') \in \mathbb{R}^2 : y' < 0,\; x' \ge 0,\; x' - y' \ge 1\bigr\}
   $$

   
   *captures* $-W$ *together with **every*** $c_j \in A_W$*. Consequently,*
   

   $$
   \vert{}C \cap R_1\vert{} \le 256 k^{2\varepsilon} \ln n. \tag{1}
   $$

*Proof.*
**Part 1.** Since $(u, c_j)$ is protected, $u$ and $-W$ are linearly independent, so the linear map exists. Writing $(1, 0) = \lambda (0, -1) + \mu (x_j, y_j)$ gives $\mu x_j = 1$ and $-\lambda + \mu y_j = 0$, hence $\mu = 1/x_j$ and $\lambda = y_j/x_j$. Thus $0 < \lambda, \mu < 1$ holds if and only if $x_j > 1$ and $0 < y_j < x_j$.

**Part 2.** Let $c' = (x', -a') \in R_1$, so $a' = -y' > 0$, $x' \ge 0$, and $x' + a' \ge 1$. For any $c_j = (x_j, y_j) \in A_W$, solve $(1, 0) = \lambda'(x', -a') + \mu'(x_j, y_j)$:

$$
\mu' = \frac{a'}{a' x_j + y_j x'}, \qquad \lambda' = \frac{y_j}{a' x_j + y_j x'}.
$$


Because $x_j > 1$, $0 < y_j < x_j$, $a' > 0$, and $x' \ge 0$:

* $a' x_j + y_j x' > a' \cdot 1 + 0 = a' > 0$, so $0 < \mu' < 1$;

* $a' x_j + y_j x' > a' y_j + y_j x' = (a' + x') y_j \ge y_j > 0$, so $0 < \lambda' < 1$.

Thus $(c', c_j)$ captures $-W$ for all $c_j \in A_W$. Since $R_1 \subset \{y < 0\}$ is disjoint from $A_W \subset \{y > 0\}$, every $c' \in C \cap R_1$ contributes at least $\vert{}A_W\vert{} \ge \frac{1}{4}k^{1-\varepsilon}$ distinct unordered capturing pairs to $q(W)\binom{k}{2} \le 64 k^{1+\varepsilon}\ln n$. Dividing gives (1). QED.

## 2. Block-Level Path-Leverage Exponential Bound

Conditional on $(\mathcal{W}, E_u^{\mathrm{empty}})$ and on the uniform pairing $\pi : C \setminus \{u\} \to \mathcal{W} \setminus \{\varnothing\}$, the full $n$-step polygon is the concatenation of $k$ fixed polygonal blocks $B_0 = u$ and $B_i = (c_i, W_{\pi(i)})$ ($1 \le i \le k - 1$) in uniform cyclic order, with net block displacements $b_i = c_i + W_{\pi(i)}$ summing to $0$.

Assume $\{b_0, \dots, b_{k-1}\}$ spans $\mathbb{R}^2$, and set $Q_\pi = \sum_{i=0}^{k-1} b_i b_i^T$. For each block $B_i$, define its whitened path length

$$
L_{\mathrm{path}}(B_i) = \Vert{}Q_\pi^{-1/2} c_i\Vert{} + \sum_{v \in W_{\pi(i)}} \Vert{}Q_\pi^{-1/2} v\Vert{}, \qquad K_{\mathrm{path}}(\pi) = \frac{1}{\max_{0 \le i < k} L_{\mathrm{path}}(B_i)^2}.
$$


(For $B_0 = u$, $W_0 = \varnothing$ so $L_{\mathrm{path}}(B_0) = \Vert{}Q_\pi^{-1/2} u\Vert{}$.) By the triangle inequality, $\Vert{}Q_\pi^{-1/2} b_i\Vert{} \le L_{\mathrm{path}}(B_i)$, so $K_{\mathrm{path}}(\pi)$ is at most the single-step leverage $K(\pi) = 1/\max_i b_i^T Q_\pi^{-1} b_i$, and every vertex and segment of the polygonal path $B_i$ remains within Euclidean distance $L_{\mathrm{path}}(B_i) \le K_{\mathrm{path}}(\pi)^{-1/2}$ of its starting vertex in whitened coordinates.

**Theorem 2 (Block-Level Path-Leverage Bound).** *There exists an absolute constant* $c > 0$ *such that for every* $\mathcal{W}$*,* $u \in C$*, and pairing* $\pi$ *with spanning* $\{b_i\}$*,*

$$
\Pr\bigl(\text{the full } n\text{-step polygon is simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}, \pi\bigr) \le 32 \exp\bigl(-c\, K_{\mathrm{path}}(\pi)\bigr). \tag{2}
$$


*More generally, setting aside a subset* $J$ *of blocks, computing* $Q_{\pi, R} = \sum_{i \notin J} b_i b_i^T$*,* $v_i = Q_{\pi, R}^{-1/2} b_i$*,* $\mu = \sum_{i \notin J} v_i$*, and* $K_{\mathrm{path}, R}(\pi) = 1/\max_{i \notin J} L_{\mathrm{path}, R}(B_i)^2$*, every integer* $B \ge 2$ *with* $C B \le K_{\mathrm{path}, R}(\pi)$*,* $\vert{}J\vert{} \le B/2$*, and* $\Vert{}\mu\Vert{}^2 \le B$ *satisfies*

$$
\Pr\bigl(\text{the full } n\text{-step polygon is simple} \mid \mathcal{W}, E_u^{\mathrm{empty}}, \pi\bigr) \le (1 - \gamma)^{B - \vert{}J\vert{}} + 4 B e^{-B} + 6 B e^{-K_{\mathrm{path}, R}(\pi)/128}, \tag{3}
$$


*with* $A = 100$*,* $C = (400 A)^2$*, and* $\gamma = \frac{1}{4} e^{-2(100 A)^2}$*.*

*Proof.* Follow [002-directional-variance.md](../2026-12-01/002-directional-variance.md) §1 verbatim on the $k$ blocks $B_0, \dots, B_{k-1}$ in whitened coordinates $v_i = Q_{\pi, R}^{-1/2} b_i$, assigning each block an independent uniform clock in $[0, 1]$ (which generates a uniform cyclic order of the $k$ blocks). The concentration of good histories ($4Be^{-B} + 6Be^{-K_{\mathrm{path}, R}/128}$), the tilted phase probabilities, the expected supremum deviation $7/\sqrt{B}$ of the **block-boundary** walk from the three-segment mean path $(D_1, D_2, D_3) = \frac{A}{\sqrt{B}}((4,0),(-2,-2),(0,4))$, and the likelihood bound $\mathbb{E} L^2 \le e^{2(100A)^2}$ depend only on the net displacements $v_i$ and the bound $\Vert{}v_i\Vert{}^2 \le 1/K_{\mathrm{path}, R}(\pi)$, hence carry over without change.

The sole geometric modification is the strip-containment step for the actual polygonal subpaths of phases 1 and 3. On the event (of tilted probability $\ge 1/2$) that all block-boundary vertices of phases 1 and 3 stay within Euclidean distance $A/(4\sqrt{B})$ of the mean path, every interior point of every block $B_i$ ($i \notin J$) lies within distance $L_{\mathrm{path}, R}(B_i) \le K_{\mathrm{path}, R}(\pi)^{-1/2} \le (C B)^{-1/2} = (400 A \sqrt{B})^{-1} < A/(4\sqrt{B})$ of its starting block-boundary vertex. Thus, in units of $A/\sqrt{B}$, the entire polygonal arc of phase 1 stays strictly inside $\vert{}y\vert{} \le 1/2$ and the entire polygonal arc of phase 3 stays strictly inside $\vert{}x - 2\vert{} \le 1/2$, while their endpoints lie strictly outside the opposite strips ($x \in [-1/2, 1/2]$ and $[7/2, 9/2]$ for phase 1; $y \in [-5/2, -3/2]$ and $[3/2, 5/2]$ for phase 3). By the identical finite ray-parity argument as in [002-directional-variance.md](../2026-12-01/002-directional-variance.md) §1 (no JCT), the two polygonal arcs must intersect. Iterating over the $B - \vert{}J\vert{}$ discard-free intervals yields (3), and taking $J = \varnothing$, $B = \lfloor K_{\mathrm{path}}(\pi)/C \rfloor$ yields (2). QED.

## 3. Sharpness of $R_1$ and Obstruction to Hull-Carrying Range Markov

**Theorem 3 (Comparable-Scale** $u$**-Side Labels Outside** $R_1$**).** *For every* $k \ge 16$ *divisible by* $4$*, there exists a general-position closed list with core* $C$ *of size* $k$*, tail* $T$ *in a narrow cone around* $(-1, 0)$*, word multiset* $\mathcal{W}$ *with* $e = 1$*,* $W_u^{\mathrm{ne}} = \frac{k - 1}{4} \ge k/5$*, and* $D = 1/2$*, such that* $C$ *contains* $k/4 - 1$ *core labels on* $u$*'s side of* $\mathbb{R}(-W)$ *of length* $0.5 = \Theta(\vert{}W\vert{})$ *and total* $\vert{}\psi_W\vert{}$*-sum* $\Theta(k\vert{}W\vert{})$ *-- zero of which capture any word* $W \in \mathcal{W}'$ *with any other core label.*

*Proof.* Put $m_0 = k/4$ and take the unperturbed core $C \setminus \{u\}$ and $k - 1$ identical nonempty single-step tail words $\mathcal{W}'$:

* $C^+$: $m_0$ steps $(1.1, 0.9)$;

* $C^- \setminus \{u\}$: $m_0 - 1$ steps $(0, -0.5)$;

* $C_{\mathrm{low}}$: $m_0$ steps $(-0.1, 0.05)$;

* $C_{\mathrm{high}}$: $m_0$ steps $(-0.1, -0.05)$;

* $\mathcal{W}'$: $k - 1 = 4m_0 - 1$ words $(-1, 0)$.

Close with $u = -\sum_{c \in C \setminus \{u\}} c - \sum_{W \in \mathcal{W}'} W = (3.1 m_0 - 1,\, -0.4 m_0 - 0.5)$ and one empty word $\varnothing$ in $\mathcal{W}$. For every word $W = (-1, 0) \in \mathcal{W}'$ (so $-W = (1, 0)$):

* Every pair $(u, c^+)$ ($c^+ = (1.1, 0.9)$) captures $(1, 0)$, since $\det(u, c^+) = 3.23 m_0 - 0.35 > 0$ gives $\lambda = 0.9 / (3.23 m_0 - 0.35) \in (0, 1)$ and $\mu = (0.4 m_0 + 0.5) / (3.23 m_0 - 0.35) \in (0.12, 0.20) \subset (0, 1)$. Thus $W_u^{\mathrm{ne}} = m_0(k - 1)/k = (k - 1)/4$.

* Every pair $(c', c^+)$ with $c' = (0, -0.5) \in C^- \setminus \{u\}$ solves $(1, 0) = \lambda'(0, -0.5) + \mu'(1.1, 0.9)$ with $\mu' = 1/1.1$ and $\lambda' = 0.9 / (0.5 \times 1.1) = 18/11 > 1$, so **zero** such pairs capture $(1, 0)$. Direct checks also rule out all other core pairs: $(c_{\mathrm{high}}, c^+)$ has negative determinant ($-0.035$), $(u, c_{\mathrm{low}})$ gives $\mu = (0.4 m_0 + 0.5)/(0.115 m_0 - 0.1) > 3 > 1$, and all remaining pairs either lie on one side of the $x$-axis or have both $x \le 0$. Hence only the $m_0$ pairs $(u, c^+)$ capture $(-1, 0)$, giving $q(W) = m_0 / \binom{4m_0}{2} = 1/(8m_0 - 2)$ for every $W \in \mathcal{W}'$ and exact $D = (4m_0 - 1)/(8m_0 - 2) = 1/2$.

All strict inequalities persist under a sufficiently small generic closed perturbation. QED.

**Theorem 4 (Hull-Carrying Range Markov Does Not Improve Theorem 1 on the Canonical Heavy Hub).** *In the canonical heavy-hub family of [016-heavy-core-suppression.md](016-heavy-core-suppression.md) Theorem 4(2) (with* $u = (O(k\delta), -1.05 m_0)$*,* $m_0 = k/4$ *steps of* $(1, 1)$*,* $m_0$ *words of* $(-1, 0.05)$*, and* $3m_0 - 1$ *tiny core steps of size* $O(\delta)$*), intersecting the marked supporting-chord event of Theorem 1 (for* $\phi(x, y) = -y$ *or* $\phi(x, y) = x$*) with the hull-carrying complementary-arc range condition*

$$
E_{\mathrm{range}} = \left\{\sum_{v \in \mathrm{Arc\,2}} \vert{}\phi(v)\vert{} \ge \max_{1 \le i \le n} \vert{}\phi(s_i)\vert{}\right\}
$$


*leaves the Case 1 (*$1 \le a \le b \le k - 1$*) union bound of Theorem 1 at* $\Omega(\ln k)$*.*

*Proof.* In Case 1 ($1 \le a \le b \le k - 1$), the fixed slot $0$ holding $u$ lies **deterministically** inside Arc 2 for every $r = b - a + 1 \in \{1, \dots, k - 1\}$ and every $a \in \{1, \dots, k - r\}$. For $\phi(x, y) = -y$, we have $\vert{}\phi(u)\vert{} = 1.05 m_0 = \max_i \vert{}\phi(s_i)\vert{}$, so $\sum_{v \in \mathrm{Arc\,2}} \vert{}\phi(v)\vert{} \ge \vert{}\phi(u)\vert{}$ holds with probability $1$ on Case 1! Meanwhile, the $2m_0 - 1$ tiny core steps in $(C^- \setminus \{u\}) \cup C_{\mathrm{high}}$ still belong to $M = \{c \in C : \phi(c) > 0\}$, so $\mathbb{E}[(m_1 - 1)_+ \mathbf{1}_{E_{\mathrm{range}}}] = \mathbb{E}[(m_1 - 1)_+] \ge r/2 - 1$, leaving the Case 1 sum at $\Omega(\sum_{r=2}^{k-1} 1/r) = \Omega(\ln k)$. (For $\phi(x, y) = x$, $\max_i \vert{}x_i\vert{} = 1$ while Arc 2 contains $k - r$ core labels and $k - r + 1$ words, so $E_{\mathrm{range}}$ holds with probability $1 - o(1)$ for all $r \le k - 2$, again leaving the sum at $\Omega(\ln k)$.) QED.

## 4. Exact Remaining Open Problem

Combining [016-heavy-core-suppression.md](016-heavy-core-suppression.md) with Theorems 1--4 here isolates the **sole remaining regime** preventing an unconditional $p^*(n) \le C n^{-1/2-\delta}$ theorem:

* **Critical-depth, low-leverage, multiscale heavy hub:** $d_{\mathrm{core}}^*(C, T) = n^{1/2-o(1)}$, $W_u^{\mathrm{ne}} \ge k^{1-\varepsilon}/2$, $D \le 16\ln n$, where $K_{\mathrm{path}}(\pi) = O(\ln k)$ (so a small set of giant blocks dominates the covariance $Q_\pi$, as in the canonical heavy hub of Theorem 4(2), and deleting them leaves drift $\Vert{}\mu\Vert{}^2 \ge K_{\mathrm{path}, R}$), while tiny core steps outside $R_1$ inflate $d_{\mathrm{core}}^*(C, T)$ to $\Theta(k)$.

In every concrete realization tested in Python (canonical heavy hub, multiscale heavy hub, and comparable-scale heavy hub), the closed conditional probability $\Pr(\text{simple} \mid \mathcal{W}, E_u^{\mathrm{empty}})$ still decays at least as $O(1/k)$, because global closure forces the giant-block skeleton itself to avoid self-intersection up to the $O(\delta)$ perturbation of the tiny steps. Proving a **scale-truncated supporting-chord or approximate-closure bound** (showing that deleting steps of total norm $\eta \ll \vert{}W\vert{}$ cannot turn a $1 - O(k^{-\beta})$-likely crossing of the coarse blocks into a simple polygon) remains the final step to close `Rwd.MainConjecture` below $1/\sqrt{n}$ unconditionally.