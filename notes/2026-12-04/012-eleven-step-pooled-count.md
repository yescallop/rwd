Status: PROVED-INFORMAL (Gemini 4 Neon, independently audited). The proof uses an exact integer certificate with 542 leaves.

# Eleven-Step Pooled Count and Exact Solution of the Full $(3, 3, b)$ Three-Ray Family

- **Baseline commit**: `7cde7b1df456a5c9143b601a2ee9c1c0b6afda50`
- **Primary target**: Prove that for every zero-sum three-ray step list $s(A, B, C)$ with labeled populations $(|A|, |B|, |C|) = (3, 3, 5)$ and arbitrary positive step lengths (normalized to $\sum A = \sum B = \sum C = 1$, including repeated lengths and tied transverse heights), the pooled simple count over all $1{,}440$ rooted residual $(B, C)$ cycles with three isolated $B$ labels ($k = 3$) and their extremal-plus-interior assignments ($12$ per cycle at generic heights) is at most $5{,}760$ (mean at most $4$).
- **Consequence**: Settles the **entire $(3, 3, b)$ three-ray family for all $b \ge 3$** and arbitrary positive lengths (including ties): both the exact total bound $p(s) \le 2/(n - 1)$ (`MainConjecture`) and the separated three-run bound $q_3(s) \le b_3 = \frac{2(m - 3)}{m(m - 1)}$ (`SEP-3Ray`) hold for every $b \ge 3$.
- **Reproducibility**:
  - Pure-Python, zero-float, zero-dependency verifier of the exact integer certificate (`cert_542.json.gz`, stored compressed):
    ```bash
    python3 notes/scripts/eleven-step-pooled-count/verify_certificate.py
    ```
  - Pure-Python exact checks (symbolic comparison of the compiled inequalities with all 270 walks, raw 2D geometry, $D_5$ symmetry, C4, C5, C7 and selected obstructions, tied-weight checks, $(3,3,6)$ five-word collapse bijection, and $(3,3,b)$ polynomials):
    ```bash
    python3 notes/scripts/eleven-step-pooled-count/verify_eleven_step.py
    ```
  - Optional certificate generator (requires NumPy and SciPy). Run it from a scratch working directory to write an uncompressed certificate there:
    ```bash
    python3 /path/to/rwd/notes/scripts/eleven-step-pooled-count/generate_certificate.py
    ```

---

## 1. Coordinate Model, Pooled Count Target, and Transfer to Ties

By $\mathrm{GL}_2(\mathbb{R})$ invariance (`Rwd.StepList.treatProb_mapLinear`), any zero-sum three-ray step list with populations $(|A|, |B|, |C|) = (3, 3, 5)$ is equivalent to $s(A, B, C)$ with positive lengths $A = (a_0, a_1, a_2)$, $B = (b_0, b_1, b_2)$, $C = (c_0, c_1, c_2, c_3, c_4)$ normalized to $\sum a_i = \sum b_j = \sum c_k = 1$, on the rays:
- $A$-steps: $(-a_i, -a_i)$ in $(x, y)$,
- $B$-steps: $(+b_j, 0)$ in $(x, y)$,
- $C$-steps: $(0, +c_k)$ in $(x, y)$.

In the orientation-reversing coordinates $(u, v) = (x + y, x - y)$ of `010-compensated-three-run-count.md`:
- $B$-steps have $(\Delta u, \Delta v) = (+b_j, +b_j)$ (slope $+1$),
- $C$-steps have $(\Delta u, \Delta v) = (+c_k, -c_k)$ (slope $-1$),
- $A$-steps have $(\Delta u, \Delta v) = (-2a_i, 0)$ (leftward horizontal, constant $v$).

Note that counterclockwise (CCW) orientation in $(u, v)$ corresponds to clockwise (CW) orientation in $(x, y)$, and vice versa.

Let $\Sigma_{3,5}^{(k=3)}$ be the set of oriented residual $(B, C)$ cycles rooted at $B_0$ in which the three $B$ labels are pairwise non-adjacent ($k = 3$ maximal $B$-runs). Between the three $B$'s lie three nonempty $C$-runs whose sizes form a composition of $5$ into $3$ positive parts:
$$
(3, 1, 1),\; (1, 3, 1),\; (1, 1, 3),\; (2, 2, 1),\; (2, 1, 2),\; (1, 2, 2)
\qquad\Bigl(\binom{4}{2} = 6 \text{ compositions}\Bigr).
$$
Accounting for the $2!$ cyclic orders of $(B_1, B_2)$ relative to $B_0$ and $5!$ permutations of the five $C$ labels gives
$$
\bigl|\Sigma_{3,5}^{(k=3)}\bigr| = 2! \cdot 5! \cdot \binom{4}{2} = 1{,}440.
$$
Each $\sigma \in \Sigma_{3,5}^{(k=3)}$ has exactly $m - 2k = 8 - 6 = 2$ interior gaps $\{g_1, g_2\}$, both of type $C \to C$. For generic weights (defined below), $\sigma$ has a unique global maximum gap $g_{\max}(\sigma)$ (of type $B \to C$) and a unique global minimum gap $g_{\min}(\sigma)$ (of type $C \to B$) of $v$. Let $N(\sigma) \in \{0, \dots, 12\}$ be the number of simple 11-step walks formed by inserting one $A$-step into each of $g_1, g_2$ and the third $A$-step into either $g_{\max}(\sigma)$ or $g_{\min}(\sigma)$ ($2 \times 3! = 12$ assignments). By Theorem C of `010-compensated-three-run-count.md`, $N(\sigma) \le 6$ for every generic $\sigma$.

### Generic Domain and Transfer to Arbitrary Positive Lengths (Including Ties)

Call $(A, B, C) \in \Delta_2 \times \Delta_2 \times \Delta_4$ **fully generic** if:
1. All $8$ gap heights $v(g)$ are pairwise distinct on every $\sigma \in \Sigma_{3,5}^{(k=3)}$,
2. All $15$ cyclic $C$-interval sums $\mathcal{I}_{15}(C)$ (defined in §3) are pairwise distinct for every cyclic ordering of $C$, and
3. No $a_i$ or $b_j$ equals any element of $\mathcal{I}_{15}(C)$ for any cyclic ordering of $C$, and the analogous transverse heights on residual $A,C$ cycles with isolated $A$ labels are distinct.

The non-generic locus is a finite union of proper hyperplanes in $\Delta_2 \times \Delta_2 \times \Delta_4$, so fully generic weights are dense.

**Lemma 1.1 (Transfer to ties).** *If $\sum_{\sigma \in \Sigma_{3,5}^{(k=3)}} N(\sigma) \le 5{,}760$ holds for all fully generic $(A, B, C)$, then for **every** $(A, B, C) \in \Delta_2 \times \Delta_2 \times \Delta_4$ (including repeated lengths and tied transverse heights), the total number of simple 11-step walks obtained by inserting one $A$-step in each of $g_1, g_2$ and the third $A$-step in any gap $g_0 \notin \{g_1, g_2\}$ (in particular, under any tie-breaking choice of $g_{\max}, g_{\min}$, or even summing over all tied extrema) is at most $5{,}760$.*

*Proof.* Fix any $(A, B, C) \in \Delta_2 \times \Delta_2 \times \Delta_4$, and let $\mathcal{S}$ be the finite set of all simple 11-step walks formed on $\sigma \in \Sigma_{3,5}^{(k=3)}$ by placing one $A$-step at each of $g_1, g_2$ and the third $A$-step at any gap $g_0 \notin \{g_1, g_2\}$. In any such walk $W \in \mathcal{S}$, every $A$-step and every $B$-step is isolated, and contracting any maximal run of consecutive collinear $C$-steps produces a simple polygon $P_{\mathrm{red}}(W)$ with no consecutive parallel edges. Since non-adjacent edges of $P_{\mathrm{red}}(W)$ have strictly positive Euclidean separation and adjacent edges are non-parallel, there exists $\varepsilon_W > 0$ such that $P_{\mathrm{red}}(W)$ — and hence its collinear expansion $W$ — remains simple for every $(A', B', C')$ within $\varepsilon_W$ of $(A, B, C)$. If $\mathcal S$ is empty the bound holds. Otherwise take $\varepsilon = \min_{W \in \mathcal{S}} \varepsilon_W > 0$ and choose a fully generic $(A', B', C')$ within $\varepsilon$ of $(A, B, C)$. Every $W \in \mathcal{S}$ then remains simple at $(A', B', C')$. By Theorem A of `010-compensated-three-run-count.md` applied at the generic point $(A', B', C')$, the third gap $g_0$ of every $W \in \mathcal{S}$ must equal the unique $g_{\max}'(\sigma)$ or $g_{\min}'(\sigma)$ at $(A', B', C')$. Hence $|\mathcal{S}| \le \sum_{\sigma} N_{(A', B', C')}(\sigma) \le 5{,}760$. $\square$


---

## 2. Exact Symmetry Reduction from $1{,}440$ Cycles ($\le 5{,}760$) to $270$ Words ($\le 30$)

Assume $(A, B, C)$ is fully generic.

1. **Orbit decomposition into 48 orbits of size 30.**
   Every $\sigma \in \Sigma_{3,5}^{(k=3)}$ induces a cyclic ordering $\pi_C$ of the $5$ $C$ labels ($4! = 24$ choices) and a cyclic ordering $\pi_B$ of the $3$ $B$ labels ($2! = 2$ choices). Fixing $(\pi_C, \pi_B)$ leaves exactly $\binom{5}{3} \cdot 3 = 30$ residual cycles $\mathrm{Orb}_{30}(\pi_C, \pi_B)$, obtained by selecting $3$ of the $5$ cyclic gaps of $\pi_C$ to receive $B$'s and choosing one of the $3$ cyclic shifts of $\pi_B$. Thus $\Sigma_{3,5}^{(k=3)}$ is the disjoint union of $24 \times 2 = 48$ orbits of size $30$.

2. **Orientation symmetry ($\text{CW} \leftrightarrow \text{CCW}$).**
   Reversing the cyclic order of an 11-step walk corresponds geometrically to the $180^\circ$ rotation $(x, y) \mapsto (-x, -y)$, which preserves simplicity and all step vectors, reverses orientation (swapping CCW $\leftrightarrow$ CW in $(u, v)$), swaps $g_{\max} \leftrightarrow g_{\min}$, and maps $\mathrm{Orb}_{30}(\pi_C, \pi_B)$ bijectively onto $\mathrm{Orb}_{30}(\pi_C^{\mathrm{rev}}, \pi_B^{\mathrm{rev}})$. Consequently, if every orbit $\mathrm{Orb}_{30}(\pi_C, \pi_B)$ has at most $60$ simple CCW assignments (using $g_{\max}$), then every orbit also has at most $60$ simple CW assignments (using $g_{\min}$), giving at most $120$ per orbit and $48 \times 120 = 5{,}760$ overall.

3. **Splitting CCW by cyclic order of $A$ and embedding into $\mathrm{WORDS}_{270}$.**
   The $30 \times 6 = 180$ CCW assignments on $\mathrm{Orb}_{30}(\pi_C, \pi_B)$ split into two equal halves of $90$ according to the cyclic order $\pi_A \in \{(a_0, a_1, a_2), (a_0, a_2, a_1)\}$ of the three $A$-steps in the resulting 11-step walk. By relabeling $A, B, C$, it suffices to prove that for the canonical cyclic orders $\pi_C = (c_0, c_1, c_2, c_3, c_4)$, $\pi_B = (b_0, b_1, b_2)$, $\pi_A = (a_0, a_1, a_2)$, at most **$30$** of the $90$ CCW assignments are simple.

   Since all three $B$'s are isolated, $g_{\max}(\sigma)$ is always the gap immediately after one of the three $B$-steps. Hence every simple CCW walk among these $90$ assignments belongs to the set $\mathrm{WORDS}_{270}$ of **$270$** cyclic 11-step words obtained by placing into the $5$ cyclic gaps of $(c_0, c_1, c_2, c_3, c_4)$:
   - one adjacent pair $B_j A_i$ (at a gap $g_{ba} \in \mathbb{Z}_5$: $5$ choices),
   - two single $B$-steps (in $B_{\mathrm{only}} \subset \mathbb{Z}_5 \setminus \{g_{ba}\}$, $|B_{\mathrm{only}}| = 2$: $\binom{4}{2} = 6$ choices),
   - two single $A$-steps (in $A_{\mathrm{only}} = \mathbb{Z}_5 \setminus (\{g_{ba}\} \cup B_{\mathrm{only}})$),
   with $B$'s in cyclic order $(b_0, b_1, b_2)$ ($3$ cyclic shifts $r_B$) and $A$'s in cyclic order $(a_0, a_1, a_2)$ ($3$ cyclic shifts $r_A$): $5 \times 6 \times 3 \times 3 = 270$.

---

## 3. The Decoupled `dbl + noAB` Relaxation and Exact $D_5$ Symmetry

For any $W \in \mathrm{WORDS}_{270}$, root the polygon at the vertex $P_0 = (0, 0)$ immediately between the adjacent pair $B_{\mathrm{top}} A_{\mathrm{top}}$ at $g_{ba}$. Then $W$ traverses $A_{\mathrm{top}}$ first (from $P_0$ to $(-a_{\mathrm{top}}, -a_{\mathrm{top}})$), passes through all five $C$-steps and the two remaining $A$-steps ($A_1, A_2$) and two remaining $B$-steps ($B_1, B_2$), and returns to $P_0$ via $B_{\mathrm{top}}$ (from $(-b_{\mathrm{top}}, 0)$ to $(0, 0)$).

### Lemma 3.1 (Double-Extremum Necessary Condition `dbl`)

*If $W \in \mathrm{WORDS}_{270}$ is simple, then:*
1. *(Transverse to $A$)* $P_0$ is the unique global maximum of $v = x - y$ among all vertices except $P_1$ (the endpoint of $A_{\mathrm{top}}$), i.e., $g_{ba}$ is the unique global maximum of $v$ on the residual $(B, C)$ cycle $\sigma_{BC}$.
2. *(Transverse to $B$)* $P_0$ is the unique global maximum of $y$ among all vertices except $P_{10}$ (the start of $B_{\mathrm{top}}$), i.e., $g_{ba}$ is the unique global maximum of $y$ on the residual $(A, C)$ cycle $\sigma_{AC}$.

*Proof.* (1) By Theorem A of `010-compensated-three-run-count.md`, a simple walk with an $A$-step at a $B \to C$ transition $g_{ba}$ must have $g_{ba} = g_{\max}(\sigma_{BC})$ and is CCW in $(u, v)$, hence **CW in $(x, y)$**. (2) In $(x, y)$ coordinates, $B$-steps are horizontal rightward ($\Delta y = 0, \Delta x > 0$), $C$-steps are vertical upward ($\Delta y > 0, \Delta x = 0$), and $A$-steps move downward-left ($\Delta y < 0, \Delta x < 0$). At an unoccupied maximum the consecutive steps would be $C,A$, giving a positive turn at an exposed vertex, incompatible with clockwise orientation. Thus the top horizontal boundary at the global maximum of $y$ must move rightward ($\Delta x > 0$), so it must be a $B$-step at a $C \to A$ local maximum of $y$ on $\sigma_{AC}$. In $W \in \mathrm{WORDS}_{270}$, the unique $C \to B \to A$ transition is $g_{ba}$; therefore $g_{ba}$ is the unique global maximum of $y$ on $\sigma_{AC}$. $\square$

### Lemma 3.2 (Decoupled $2 \times 2$ $AB$-Non-Crossing Condition `noAB`)

*Suppose $W \in \mathrm{WORDS}_{270}$ satisfies `dbl`. Then none of the four pairs $(A_{\mathrm{top}}, B_1)$, $(A_{\mathrm{top}}, B_2)$, $(A_1, B_{\mathrm{top}})$, $(A_2, B_{\mathrm{top}})$ can intersect. For the remaining four pairs $(A_i, B_j)$ ($i, j \in \{1, 2\}$), $A_i$ and $B_j$ intersect if and only if*
$$
v(A_i) \in \bigl[v_{\min}(B_j),\, v_{\max}(B_j)\bigr]
\qquad \text{and} \qquad
y(B_j) \in \bigl[y_{\min}(A_i),\, y_{\max}(A_i)\bigr].
$$
*Here $v$ depends only on $(B, C)$ (since $\Delta v = 0$ on $A$-steps) and $y$ depends only on $(A, C)$ (since $\Delta y = 0$ on $B$-steps).*

*Proof.* Under `dbl`, $v(A_{\mathrm{top}}) = 0 > v(p)$ for every $p \in B_1 \cup B_2$, so $A_{\mathrm{top}}$ is disjoint from $B_1, B_2$; symmetrically $y(B_{\mathrm{top}}) = 0 > y(q)$ for every $q \in A_1 \cup A_2$, so $B_{\mathrm{top}}$ is disjoint from $A_1, A_2$. For $i, j \in \{1, 2\}$, $A_i$ is the line segment $\{x - y = v(A_i),\; y \in [y_{\min}(A_i), y_{\max}(A_i)]\}$ and $B_j$ is the horizontal segment $\{y = y(B_j),\; x - y(B_j) \in [v_{\min}(B_j), v_{\max}(B_j)]\}$. Their unique line intersection $(y(B_j) + v(A_i), y(B_j))$ lies on both segments if and only if both interval inclusions hold. $\square$

Let $\mathrm{dbl{+}noAB}(A, B, C)$ be the number of words $W \in \mathrm{WORDS}_{270}$ satisfying both Lemma 3.1 and Lemma 3.2 (i.e., `dbl` and no intersection among the $4$ pairs $(A_i, B_j)$). By Lemmas 3.1–3.2, every simple walk in $\mathrm{WORDS}_{270}$ is counted by $\mathrm{dbl{+}noAB}(A, B, C)$.

### Lemma 3.3 (15-Sum Bilinear Reduction and Exact $D_5$ Symmetry)

Let $\mathcal{I}_{15}(C)$ be the $15$ nontrivial cyclic interval sums of $C = (c_0, c_1, c_2, c_3, c_4)$ of lengths $1, 2, 3$:
$$
\mathcal{I}_{15}(C) = \{c_k,\; c_k + c_{k+1},\; c_k + c_{k+1} + c_{k+2} : k \in \mathbb{Z}_5\}.
$$
1. *(Two-ray reduction)* Every inequality defining `dbl + noAB` on $\mathrm{WORDS}_{270}$ is either a comparison $b_j \lessgtr s$ ($j \in \{0, 1, 2\}$, $s \in \mathcal{I}_{15}(C)$) on the $v$-side, or a comparison $a_i \lessgtr s$ ($i \in \{0, 1, 2\}$, $s \in \mathcal{I}_{15}(C)$) on the $y$-side. No $A$-vs-$B$ comparisons and no length-$4$ $C$-sums appear.
2. *(Bilinear form)* Index the $30$ gap-patterns $P = (g_{ba}, B_{\mathrm{only}}, A_{\mathrm{only}})$ by $P \in \{1, \dots, 30\}$. For each $P$ and each 4-bit mask $m \in \{0, 1\}^4$, let $u_B(P, m; B, C)$ be the number of $r_B \in \mathbb{Z}_3$ passing `ok1` ($v_{\max}$ at $g_{ba}$) with $v$-inclusion mask $M_v = m$, and let $u_A(P, m'; A, C)$ be the number of $r_A \in \mathbb{Z}_3$ passing `ok2` ($y_{\max}$ at $g_{ba}$) with $y$-inclusion mask $M_y = m'$. Then identically $\sum_{P, m} u_B(P, m) = \sum_{P, m'} u_A(P, m') = 30$, and
   $$
   \mathrm{dbl{+}noAB}(A, B, C) = \sum_{P=1}^{30} \sum_{m \,\&\, m' = 0} u_B(P, m; B, C)\, u_A(P, m'; A, C).
   $$
3. *(Exact $D_5$ symmetry)* For all generic $(A, B, C)$:
   - Cyclic shift: $\mathrm{dbl{+}noAB}(A, B, (c_1, c_2, c_3, c_4, c_0)) = \mathrm{dbl{+}noAB}(A, B, C)$.
   - Reversal: $\mathrm{dbl{+}noAB}\bigl((a_0, a_1, a_2), (b_0, b_1, b_2), (c_0, c_4, c_3, c_2, c_1)\bigr) = \mathrm{dbl{+}noAB}\bigl((b_0, b_2, b_1), (a_0, a_2, a_1), C\bigr)$.

*Proof.* (1) Along $\sigma_{BC}$ starting from $P_0$, any difference between two $v$-coordinates is $(\sum_{j \in S} b_j) - (\sum_{k \in T} c_k)$ where $S \subset \{0, 1, 2\}$ and $T$ is a cyclic interval of $\mathbb{Z}_5$ of length $1, 2, 3$, or $4$. If $|S| = 0$ or $3$, the sign is constant; if $|S| = 2$, complementing via $\sum b = \sum c = 1$ converts it to $|S'| = 1$. Exhaustive symbolic compilation over all $30 \times 3$ shifts (`verify_certificate.py`) confirms that only intervals $T$ of lengths $1, 2, 3$ appear (45 distinct linear forms $b_j - s$, $0$ mixed forms), and symmetrically on the $y$-side. The exact audit independently builds the full-walk vertex coefficients for all 270 words and compares every compiled test with its vertex difference modulo the equal ray totals.
(2) Each of the $30$ residual cycles $\sigma_{BC}$ has a unique $v_{\max}$, contributing $1$ to $\sum_{P, m} u_B(P, m) = 30$; symmetrically $\sum_{P, m'} u_A(P, m') = 30$. By Lemma 3.2, a pair $(r_B, r_A)$ on pattern $P$ avoids all four $AB$-crossings iff $M_v \,\&\, M_y = 0$.
(3) Cyclic shifting $C$ simply relabels gap indices $g \mapsto (g - 1) \bmod 5$ in $\mathrm{WORDS}_{270}$. For reversal, apply the orientation-reversing linear map $T(1, 0) = (-1, -1)$, $T(0, 1) = (0, 1)$ (so $T(-1, -1) = (1, 0)$) combined with reversing the cyclic order of the walk. This preserves orientation, swaps $A \leftrightarrow B$ (reversing their cyclic orders), reverses the cyclic order of $C$, maps the unique $B \to A$ adjacency to the unique $B \to A$ adjacency, swaps the $v_{\max}$ and $y_{\max}$ conditions, and preserves $AB$-non-crossing identically. $\square$

---

## 4. Exact Parameter-Space Partition and Zero-Float Farkas Certificate

### Theorem 4.1 (Exact 270-Word Bound)

*For every fully generic $(A, B, C) \in \Delta_2 \times \Delta_2 \times \Delta_4$, $\mathrm{dbl{+}noAB}(A, B, C) \le 30$.*

*Proof (with exact zero-float machine-checkable certificate).*
By Lemma 3.3(3), after applying a dihedral symmetry in $D_5$ to $C$ (and, if reversed, swapping $(A, B) \mapsto (B^{\mathrm{rev}}, A^{\mathrm{rev}})$), we may assume without loss of generality that $C$ lies in the open $D_5$ fundamental domain
$$
P_0 = \bigl\{c \in \mathbb{R}^5 : c_0, c_1, c_2, c_3, c_4 > 0,\; c_0 > c_1, c_2, c_3, c_4,\; c_1 > c_4\bigr\} \cap \Delta_4.
$$
After removing differences of fixed sign on the positive domain and identifying opposite forms, the pairwise differences among the $15$ linear functionals $\mathcal{I}_{15}(c)$ yield exactly **$45$** nontrivial hyperplanes $h_0(c) = 0, \dots, h_{44}(c) = 0$ in $\mathbb{R}^5$.

1. **Exact coverage of $P_0$ via a 541-split / 542-leaf BSP tree.**
   The certificate `cert_542.json.gz` stores a binary space partition (BSP) tree rooted at $P_0$ (10 homogeneous base inequalities $M_0 c > 0$). Every internal node chooses one hyperplane $h \in \{h_0, \dots, h_{44}\}$ and branches into **both** $h \cdot c > 0$ and $(-h) \cdot c > 0$. By structural induction, every generic $c \in P_0$ avoiding all $45$ hyperplanes falls into a leaf $\mathcal{K} = \{c : M_{\mathcal{K}} c > 0\}$ of this tree (there are $541$ splits and $542$ leaves).

2. **Certification of the strict order of $\mathcal{I}_{15}(c)$ at every leaf.**
   At each leaf $\mathcal{K}$, the certificate gives a permutation $\mathrm{ord}$ of $\{0, \dots, 14\}$ and, for each $k \in \{0, \dots, 13\}$, an exact nonnegative integer Farkas vector certifying that $d_k = s_{\mathrm{ord}[k+1]} - s_{\mathrm{ord}[k]}$ satisfies $\lambda^T M_{\mathcal{K}} - \alpha d_k = 0$ with $\lambda \in \mathbb{Z}_{\ge 0}^{m_{\mathcal{K}}}$, $\alpha \in \mathbb{Z}_{>0}$. Hence $M_{\mathcal{K}} c > 0 \implies d_k \cdot c > 0$, proving
   $$
   0 = s_0(c) < s_1(c) < s_2(c) < \dots < s_{15}(c) < s_{16}(c) = 1
   \qquad \forall c \in \mathcal{K}.
   $$

3. **Certification of infeasible rank triples via Farkas' Lemma and monotonicity.**
   For any generic $b \in \Delta_2$ and $c \in \mathcal{K}$, each $b_j$ lies strictly in some interval $(s_{r_j}(c), s_{r_j+1}(c))$ ($r_j \in \{0, \dots, 15\}$). Because $\sum_{j=0}^2 b_j = 1 = \sum_{k=0}^4 c_k$, the rank triple $(r_0, r_1, r_2)$ must satisfy both homogeneous strict inequalities
   $$
   L(r_0, r_1, r_2) \cdot c := \bigl(\mathbf{1} - S_{r_0} - S_{r_1} - S_{r_2}\bigr) \cdot c > 0,
   \qquad
   U(r_0, r_1, r_2) \cdot c := \bigl(S_{r_0+1} + S_{r_1+1} + S_{r_2+1} - \mathbf{1}\bigr) \cdot c > 0.
   $$
   At each leaf $\mathcal{K}$, `cert_542.json.gz` excludes infeasible unordered triples $(r_0 \le r_1 \le r_2)$ by exact nonnegative integer Farkas identities:
   - *Minimal $L \le 0$ triples*: $\lambda^T M_{\mathcal{K}} + \alpha L = 0$ ($\lambda \ge 0, \alpha > 0$), which excludes $(r_0, r_1, r_2)$ and, by monotonicity $s_0 < \dots < s_{16}$, every $(r_0', r_1', r_2') \ge (r_0, r_1, r_2)$.
   - *Maximal $U \le 0$ triples*: $\lambda^T M_{\mathcal{K}} + \alpha U = 0$ ($\lambda \ge 0, \alpha > 0$), which excludes $(r_0, r_1, r_2)$ and every $(r_0', r_1', r_2') \le (r_0, r_1, r_2)$.
   - *Jointly infeasible $(L, U)$ triples*: $\lambda^T M_{\mathcal{K}} + \alpha L + \beta U = 0$ ($\lambda, \alpha, \beta \ge 0$, not all zero).

4. **Exact integer bilinear maximum at every leaf.**
   For each leaf $\mathcal{K}$, let $\mathcal{R}(\mathcal{K}) \subset \{0, \dots, 15\}^3$ be the set of all ordered permutations of all uncertified (possibly feasible) unordered triples. For every $c \in \mathcal{K}$ and generic $A, B \in \Delta_2$, both $r(B)$ and $r(A)$ belong to $\mathcal{R}(\mathcal{K})$, and $u_B(B, c)$, $u_A(A, c)$ depend only on `ord`, $r(B)$, and $r(A)$. Exact integer evaluation in `verify_certificate.py` verifies across all $542$ leaves ($22{,}024$ Farkas certificates total, zero floating-point operations) that
   $$
   \max_{r_B, r_A \in \mathcal{R}(\mathcal{K})} \sum_{P=1}^{30} \sum_{m \,\&\, m' = 0} u_B(P, m; r_B, \mathrm{ord})\, u_A(P, m'; r_A, \mathrm{ord}) \le 30.
   $$
   Notably, no cross-coupling check between $r_B$ and $r_A$ via a shared $c \in \mathcal{K}$ is even needed (`need_joint = 0`). $\square$

### Corollary 4.2 (Eleven-Step Pooled Count Theorem)

*For every zero-sum three-ray step list $s(A, B, C)$ with $(|A|, |B|, |C|) = (3, 3, 5)$ and arbitrary positive lengths (including repeated lengths and transverse ties), the pooled count of simple 11-step walks over the $1{,}440$ rooted $k = 3$ residual cycles is at most $5{,}760$ (mean at most $4$ per residual cycle).*

*Proof.* Combine Theorem 4.1 with the reductions in §2 ($48 \times 2 \times 2 \times 30 = 5{,}760$) and Lemma 1.1. $\square$

---

## 5. Candidate Exchanges, C4–C7, and Tightness Obstructions

The following checks identify obstructions to several stronger bounds. The exact verifier reproduces the named fixtures in the table.

| Candidate Orbit / Relaxation | Size | Target | Exact Max Found | Witness / Status |
| :--- | ---: | ---: | ---: | :--- |
| Fixed $C$-split $(4,1)$ at $k=2$ (C4) | — | $\le 4.0$ | $4.4$ | `010`: $A=[331,330,330], B=[500,499,1], C=[8,1,5,7,900]$; pooled $(3,3,5)$ $k=3$ count is $2{,}880$ ($2.0$). |
| Unanchored 3-arc rotation (C5) | 3 | $\le 12$ | $14$ | `010`: $A=[9056,3012,327], B=[2,5955,404], C=[821,448,34,15,30]$; pooled $k=3$ count is $2{,}976$ ($2.067$). |
| 5-orbit $C$-rotation around fixed $B$ & gaps (C7) | 5 | $\le 20$ | $22$ | `010`: $A=[456,32,1365], B=[8581,10,45], C=[8,3,192,49,54]$; pooled $k=3$ count is $5{,}760$ ($4.000$). |
| Fixed $G_A$ (or $G_B$) inside $\mathrm{WORDS}_{270}$ | 27 | $\le 3$ | $9$ | $A=[24,8,6247], B=[1698,344,873], C=[31,9,6,21504,119]$ (`verify_eleven_step.py`). |
| `dbl` alone (without `noAB`) on $\mathrm{WORDS}_{270}$ | 270 | $\le 30$ | $90$ | Near-equal $A=[331,333,336], B=[332,334,334], C=[201,203,199,197,200]$ (`dbl=90, noAB=0`). |
| `dbl + noAB` with independent $C_1 \ne C_2$ | 270 | $\le 30$ | $37$ | Shared $C$ coupling is essential (`verify_eleven_step.py`). |
| **$\mathrm{WORDS}_{270}$ with `dbl + noAB` (shared $C$)** | **270** | **$\le 30$** | **$30$** | **PROVED** across all $542$ chambers of $\Delta_4 / D_5$ (`verify_certificate.py`). |

The handoff also reports exact searches on smaller sub-orbits. Their
search drivers and witness coordinates were not bundled.

---

## 6. Settlement of the Full $(3, 3, b)$ Family ($b \ge 3$)

### Theorem 6.1 (Full $(3, 3, b)$ Three-Ray Family)

*For every zero-sum three-ray step list $s = s(A, B, C)$ with $|A| = 3$, $|B| = 3$, $|C| = b \ge 3$ ($n = b + 6$, $m = b + 3$), and arbitrary positive step lengths (including repeated lengths and tied transverse heights):*
1. *The exact total bound holds:* $p(s) \le \dfrac{2}{n - 1}$.
2. *The separated three-run bound (`SEP-3Ray` at $r = 3$) holds:* $q_3(s) \le b_3 = \dfrac{2(m - 3)}{m(m - 1)}$.

*Proof.*
By the openness transfer (`010-compensated-three-run-count.md` §1), it suffices to prove both inequalities for generic weights $(A, B, C)$. For $b \in \{3, 4\}$, both bounds are already proved by Theorem E of `010-compensated-three-run-count.md` (and also follow directly from the stratum sum below). Assume $b \ge 5$.

**Step 1: Five-word collapse in the $k = 3$ stratum.**
Condition on a uniform rooted residual cycle $\sigma \in \mathrm{Cyc}(B \cup C)$ (rooted at $B_0$) having $k(\sigma) = 3$ (the three $B$ labels are isolated). Then $\sigma$ has $m - 2k = b - 3 \ge 2$ interior gaps, **all** of type $C \to C$. Choose an unordered pair $\{g_1, g_2\}$ of distinct interior $C \to C$ gaps uniformly at random ($\binom{b - 3}{2}$ choices).

The five cuts formed by the three isolated $B$ labels and the two marked $C \to C$ gaps $\{g_1, g_2\}$ are pairwise distinct and partition the cyclic sequence of $b$ $C$-steps into **five nonempty labeled words** $W_1, W_2, W_3, W_4, W_5$. Let $\mathcal{W} = \{W_1, \dots, W_5\}$ be their unordered collection.
- *Conditional uniformity:* Given any valid unordered partition $\mathcal{W}$ of the $b$ $C$-labels into $5$ nonempty ordered words, the pairs $(\sigma, \{g_1, g_2\})$ realizing $\mathcal{W}$ are in exact bijection with rooted reduced $8$-element $(B, \mathcal{W})$-cycles having $k = 3$: place $B_0$ at the root, order the $5$ words in $5!$ ways, select $2$ of the $4$ interior inter-word slots for $B_1, B_2$ in $\binom{4}{2} \cdot 2!$ ways, and mark the remaining $2$ inter-word slots as $\{g_1, g_2\}$. Hence, conditional on $\mathcal{W}$, the reduced cycle $\sigma_{\mathrm{red}}$ is uniform over the $1{,}440$ rooted $k = 3$ cycles of the 11-step instance $(A, B, C_{\mathrm{red}})$ with $C_{\mathrm{red}} = (\mathrm{len}(W_1), \dots, \mathrm{len}(W_5))$.
- *Expansion preserves simplicity and assignment count:* Every step within a word $W_r$ is a $C$-step ($\Delta v = -c_e < 0$), so $v$ is strictly decreasing along $W_r$. Hence no internal gap of $W_r$ can be a local extremum of $v$; thus $g_{\max}(\sigma)$ and $g_{\min}(\sigma)$ are transition gaps between words and coincide identically with $g_{\max}(\sigma_{\mathrm{red}})$ and $g_{\min}(\sigma_{\mathrm{red}})$. Since $\{g_1, g_2\}$ are also inter-word gaps, no $A$-step is ever inserted inside any $W_r$. Expanding each contracted edge of length $\mathrm{len}(W_r)$ back into the collinear positive-length $C$-steps of $W_r$ traces the identical polygonal curve in $\mathbb{R}^2$, preserving simplicity and the $12$-assignment count 1-to-1.

By Corollary 4.2, conditional on every $\mathcal{W}$, the mean simple count on the $12$ assignments is at most $4$. Averaging over $\mathcal{W}$ yields
$$
\mathbb{E}_{\sigma \mid k(\sigma) = 3}\bigl[S_3^{\mathrm{Type\,I}}(\sigma)\bigr] \le 4\binom{b - 3}{2},
$$
which improves Theorem C's $k = 3$ bound by $2\binom{b - 3}{2} = (b - 3)(b - 4)$ while keeping Theorem C's Type II bound $6\binom{4}{2} = 36$.

**Step 2: Remaining run strata ($k = 1, 2$) fit within the compensation and `SEP-3Ray` budgets.**
For $a = 3$, $m = b + 3$, a uniform cyclic placement of $3$ $B$'s among $m$ positions has exact stratum probabilities:
$$
\Pr(k = 1) = \frac{6}{(m - 1)(m - 2)},
\qquad
\Pr(k = 2) = \frac{6(m - 4)}{(m - 1)(m - 2)},
\qquad
\Pr(k = 3) = \frac{(m - 4)(m - 5)}{(m - 1)(m - 2)}.
$$
Using **only** Theorems B and C on $k \in \{1, 2\}$ (no improvement on $k = 1$ or $k = 2$ is even needed!) together with the Step 1 saving $(b - 3)(b - 4)$ on $k = 3$, let $f_{\mathrm{comp}}(k) := 6\bigl[\binom{m - 2k}{2} + \binom{2k - 2}{2}\bigr] + 12(m - 2k) - 2(m - 2)(m + 3)$ and $f_{\mathrm{sep}}(k) := 6\bigl[\binom{m - 2k}{2} + \binom{2k - 2}{2}\bigr] - 2(m - 2)(m - 3)$. Writing $u = b - 5 \ge 0$, exact polynomial expansion (`verify_eleven_step.py`) gives:
$$
(m - 1)(m - 2)\,\mathbb{E}\bigl[m(m - 1)\Delta(\sigma)\bigr]
\le 6 f_{\mathrm{comp}}(1) + 6(m - 4) f_{\mathrm{comp}}(2) + (m - 4)(m - 5)\bigl(f_{\mathrm{comp}}(3) - (b - 3)(b - 4)\bigr)
$$
$$
= -10 u^3 - 156 u^2 - 878 u - 1{,}644 < 0,
$$
and for `SEP-3Ray`:
$$
(m - 1)(m - 2)\,\mathbb{E}\bigl[S_3(\sigma) - 2(m - 2)(m - 3)\bigr]
\le 6 f_{\mathrm{sep}}(1) + 6(m - 4) f_{\mathrm{sep}}(2) + (m - 4)(m - 5)\bigl(f_{\mathrm{sep}}(3) - (b - 3)(b - 4)\bigr)
$$
$$
= -10 u^3 - 108 u^2 - 398 u - 492 < 0.
$$
Thus both $\mathbb{E}[\Delta(\sigma)] < 0$ (hence $p(s) < 2/(n - 1)$) and $q_3(s) < b_3$ hold for all generic $(3, 3, b)$ with $b \ge 5$, and transfer to all arbitrary positive step lengths by openness. $\square$
