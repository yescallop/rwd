Status: REVIEW (Gemini 4 Neon, independently audited). The reductions and the dominant-B case are PROVED-INFORMAL. The unrestricted orbit inequality is open.

# Reduced Pooled Count Beyond Three Runs on the Depth-Three Three-Ray Slice

- **Baseline commit**: `7cde7b1df456a5c9143b601a2ee9c1c0b6afda50`
- **Context**: Continues [010-compensated-three-run-count.md](010-compensated-three-run-count.md) (Theorems C, D, E, F and counterexamples C4–C7). By Theorem E, $p(s) \le 2/(n-1)$ holds for all three-ray lists with populations $(3, a, b)$ ($3 \le a \le b \le 7a - 2$), and by Theorem F, proving that the pooled mean simple three-run count over interior $(CC, CC)$ pairs (weighted by $\binom{b-k}{2}$ per residual cycle) is at most $4$ out of $12$ closes the entire remaining range $b > 7a - 2$ (and `SEP-3Ray` for $b \ge 7a - 5$).
- **Reproduction**: Run `python3 notes/scripts/pooled-count-beyond-three-runs/verify_pooled_beyond_three_runs.py` (requires Python 3 and GCC; builds the shared library in temporary storage).

---

## 1. The Reduced $(3, k, k+2)$ Model and Fixed-Cyclic-Order Orbits

Fix $k \ge 1$ and positive generic weights $A = (a_1, a_2, a_3)$, $B = (b_0, \dots, b_{k-1})$, $C = (c_0, \dots, c_{k+1})$ normalized to $\sum A = \sum B = \sum C = 1$, placed on the three rays $A: (-a_i, -a_i)$, $B: (+b_j, 0)$, $C: (0, +c_r)$ in $(x, y)$, or equivalently $(\Delta u, \Delta v) = (-2a_i, 0)$, $(+b_j, +b_j)$, $(+c_r, -c_r)$ in $(u, v) = (x+y, x-y)$.


The proofs use distinct residual transverse heights and exclude equality
of any $A$ length with a nonempty proper $C$-subset sum. These conditions
are dense and pass to the collapsed words. Upper bounds transfer to ties
by preserving the original simple placements under a common small
perturbation within the rays, as in the
[eleven-step tie argument](012-eleven-step-pooled-count.md).

Let $\mathcal{R}_k(B, C) \subset \mathrm{Cyc}(B \cup C)$ be the set of oriented residual cycles $\sigma$ on the $m = 2k + 2$ labels $B \cup C$ in which **all $k$ $B$-labels are isolated** (no two $B$-labels cyclically adjacent). Every $\sigma \in \mathcal{R}_k(B, C)$ has:
- $k$ maximal $B$-runs (each of length $1$) and $k$ maximal $C$-runs of total length $k+2$,
- $0$ interior $B \to B$ gaps and **exactly two** interior $C \to C$ gaps $\{g_1, g_2\}$,
- unique global extremum gaps $g_{\max}$ (a $B \to C$ transition) and $g_{\min}$ (a $C \to B$ transition) for generic transverse heights $v$.

Fixing $b_0$ to break cyclic symmetry, there are $(k-1)!$ cyclic orders of $B$, $\binom{k+1}{2} = k + \binom{k}{2}$ compositions of $k+2$ into $k$ positive parts (namely $k$ of type $(3, 1, \dots, 1)$ and $\binom{k}{2}$ of type $(2, 2, 1, \dots, 1)$), and $(k+2)!$ assignments of the labeled $C$-steps, giving
$$
|\mathcal{R}_k(B, C)| = (k-1)!\binom{k+1}{2}(k+2)! = \frac{(k+1)!(k+2)!}{2}.
$$
Specifically: $|\mathcal{R}_1| = 6$, $|\mathcal{R}_2| = 72$, $|\mathcal{R}_3| = 1{,}440$, $|\mathcal{R}_4| = 43{,}200$, $|\mathcal{R}_5| = 1{,}814{,}400$.

For each $\sigma \in \mathcal{R}_k(B, C)$, let $c(\sigma) = c_{\mathrm{CCW}}(\sigma) + c_{\mathrm{CW}}(\sigma) \in \{0, \dots, 6\}$ be the number of simple three-run placements out of $12$ obtained by inserting the three $A$-labels at $\{g_{\max}, g_1, g_2\}$ (CCW, $6$ permutations) or $\{g_{\min}, g_1, g_2\}$ (CW, $6$ permutations). Define the **reduced pooled mean**
$$
M_k(A, B, C) := \frac{1}{|\mathcal{R}_k(B, C)|} \sum_{\sigma \in \mathcal{R}_k(B, C)} c(\sigma).
$$

### Fixed-Cyclic-Order Orbit Decomposition
Partition $\mathcal{R}_k(B, C)$ by fixing both the cyclic order of $B = (b_0, \dots, b_{k-1})$ and the cyclic order of $C = (c_0, \dots, c_{k+1})$. An element of the resulting **fixed-cyclic-order orbit** $\mathcal{O}(B, C)$ is specified uniquely by:
1. choosing which $2$ of the $k+2$ cyclic gaps of $C$ remain empty (the two $C \to C$ gaps $\{e_1, e_2\} \subset \mathbb{Z}_{k+2}$, $\binom{k+2}{2}$ choices), and
2. choosing which cyclic rotation $\mathrm{rot} \in \mathbb{Z}_k$ aligns $(b_0, \dots, b_{k-1})$ with the remaining $k$ gaps ($k$ choices).

Hence $\mathcal{R}_k(B, C)$ is the disjoint union of $(k-1)!(k+1)!$ orbits $\mathcal{O}(B, C)$, each of size
$$
|\mathcal{O}(B, C)| = k\binom{k+2}{2} = 3\binom{k+2}{3}.
$$
($|\mathcal{O}| = 3, 12, 30, 60, 105, 168$ for $k = 1, 2, 3, 4, 5, 6$.)

---

## 2. Proved Reduction from Arbitrary Populations (Theorem 1)

### Theorem 1 (Exact Collapse/Expansion Bijection and Cross-$k$ Pooling)
*Fix arbitrary populations $(3, n_B, n_C)$ with generic positive weights $(A, B, C)$ and any residual run count $k$ with $1 \le k \le \min(n_B, n_C - 2)$. Let $\mathcal{M}_k(B, C)$ be the set of marked residual cycles $(\sigma, \{g_1, g_2\})$ where $\sigma \in \mathrm{Cyc}(B \cup C)$ has $k(\sigma) = k$ maximal $B$-runs and $\{g_1, g_2\}$ is an unordered pair of distinct interior $C \to C$ gaps of $\sigma$.*

1. *(Word-class collapse)* Cutting $\sigma$ at the $2k$ run boundaries and at the two marks $\{g_1, g_2\}$ decomposes $B$ into an unordered set $\mathcal{W}_B = \{w_1, \dots, w_k\}$ of $k$ nonempty disjoint ordered $B$-words and $C$ into an unordered set $\mathcal{W}_C = \{u_1, \dots, u_{k+2}\}$ of $k+2$ nonempty disjoint ordered $C$-words. Collapsing each word to a super-label of length equal to its weight sum produces a reduced cycle $\widetilde{\sigma} \in \mathcal{R}_k(\mathcal{W}_B, \mathcal{W}_C)$.
2. *(Conditional bijection)* Conditional on $(\mathcal{W}_B, \mathcal{W}_C)$, the expansion map $\Phi : \mathcal{R}_k(\mathcal{W}_B, \mathcal{W}_C) \to \mathcal{M}_k(\mathcal{W}_B, \mathcal{W}_C)$ (replacing each super-label by its ordered word and marking the images of the two unique interior $\widetilde{C} \to \widetilde{C}$ gaps) is a bijection onto the fiber $\mathcal{M}_k(\mathcal{W}_B, \mathcal{W}_C) \subseteq \mathcal{M}_k(B, C)$ of all marked cycles collapsing to $(\mathcal{W}_B, \mathcal{W}_C)$.
3. *(Preservation of genericity and simple-placement counts)* For every $\widetilde{\sigma} \in \mathcal{R}_k(\mathcal{W}_B, \mathcal{W}_C)$ with $(\sigma, \{g_1, g_2\}) = \Phi(\widetilde{\sigma})$, the collapsed weights $(\widetilde{B}, \widetilde{C})$ have distinct gap heights on $\widetilde{\sigma}$, the global extrema $(g_{\max}, g_{\min})$ of $\sigma$ coincide identically with $(\widetilde{g}_{\max}, \widetilde{g}_{\min})$ of $\widetilde{\sigma}$, and $c(\sigma, \{g_1, g_2\}) = c(\widetilde{\sigma})$.
4. *(Pooling across $k$)* Every $\sigma \in \mathrm{Cyc}(B \cup C)$ with $k(\sigma) = k$ has exactly $\binom{n_C - k}{2}$ eligible $(CC, CC)$ pairs. Writing $\mu_k := \sup_{\text{generic }(A, \widetilde{B}, \widetilde{C})} M_k(A, \widetilde{B}, \widetilde{C})$, the pooled $(CC, CC)$ mean weighted proportionally to $\binom{n_C - k(\sigma)}{2}$ (as in Theorem F) satisfies
$$
\overline{c}_{(CC, CC)} = \frac{\sum_{k=1}^{\min(n_B, n_C - 2)} \Pr(k(\sigma) = k)\binom{n_C - k}{2}\,\bar{c}_k}{\sum_{k=1}^{\min(n_B, n_C - 2)} \Pr(k(\sigma) = k)\binom{n_C - k}{2}} \le \frac{\sum_{k=1}^{\min(n_B, n_C - 2)} \mu_k\,\Pr(k(\sigma) = k)\binom{n_C - k}{2}}{\sum_{k=1}^{\min(n_B, n_C - 2)} \Pr(k(\sigma) = k)\binom{n_C - k}{2}}.
$$
In particular, if $\mu_k \le 4$ for all $k \ge 1$, then $\overline{c}_{(CC, CC)} \le 4$ for all $(3, n_B, n_C)$, closing both `SEP-3Ray` and `MainConjecture` on the entire depth-three three-ray slice via Theorems E and F.

**Proof.**
(1)–(2) Because the labels in $B$ (resp. $C$) are distinct, the words in $\mathcal{W}_B$ (resp. $\mathcal{W}_C$) are pairwise distinct. Cutting the $k$ maximal $C$-runs at two distinct interior $C \to C$ gaps increases the number of nonempty $C$-words from $k$ to $k+2$ (splitting one run into $3$ words if both marks share a run, or two runs into $2$ words each otherwise). Since maximal $B$-runs alternate with maximal $C$-runs, no two super-labels from $\mathcal{W}_B$ are adjacent in the collapsed cycle $\widetilde{\sigma}$, so $\widetilde{\sigma} \in \mathcal{R}_k(\mathcal{W}_B, \mathcal{W}_C)$ and its unique two interior $\widetilde{C} \to \widetilde{C}$ gaps are the images of $\{g_1, g_2\}$. Conversely, given $\widetilde{\sigma} \in \mathcal{R}_k(\mathcal{W}_B, \mathcal{W}_C)$, expanding each super-label into its ordered word produces a cycle $\sigma \in \mathrm{Cyc}(B \cup C)$ whose maximal $B$-runs are precisely $\mathcal{W}_B$ (since every $\widetilde{b}_i$ is isolated in $\widetilde{\sigma}$, so every $w_i$ is flanked by $C$-letters). Cutting the maximal $C$-runs of $\sigma$ at the two expanded $\widetilde{C} \to \widetilde{C}$ gaps recovers precisely $\mathcal{W}_C$. Thus collapse and expansion are two-sided inverses between $\mathcal{M}_k(\mathcal{W}_B, \mathcal{W}_C)$ and $\mathcal{R}_k(\mathcal{W}_B, \mathcal{W}_C)$.

(3) Every gap of $\widetilde{\sigma}$ is a gap of $\sigma$ with the identical transverse height $v$, because $\Delta v$ of a collapsed word equals the sum of $\Delta v$ of its constituent steps. Hence generic heights on $\sigma$ imply distinct heights on $\widetilde{\sigma}$. Since $v$ is strictly increasing along each $B$-run and strictly decreasing along each $C$-run, the global extrema $g_{\max}, g_{\min}$ of $\sigma$ occur only at transition gaps, all of which survive in $\widetilde{\sigma}$ with unchanged heights; thus $(g_{\max}, g_{\min}) = (\widetilde{g}_{\max}, \widetilde{g}_{\min})$. For each of the $12$ placements of $A$ at $\{g_{\mathrm{ext}}, g_1, g_2\}$, no $A$-step is inserted inside any word $w_i \in \mathcal{W}_B$ or $u_j \in \mathcal{W}_C$, so each word is traversed as an unbroken collinear segment of positive-length steps along its ray. Subdividing or contracting collinear positive-length edges preserves the closed polygonal curve and its simplicity bijectively, giving $c(\sigma, \{g_1, g_2\}) = c(\widetilde{\sigma})$.

(4) Averaging $c(\sigma, \{g_1, g_2\}) = c(\widetilde{\sigma})$ over each fiber $\mathcal{M}_k(\mathcal{W}_B, \mathcal{W}_C)$ gives $M_k(A, \widetilde{B}(\mathcal{W}_B), \widetilde{C}(\mathcal{W}_C)) \le \mu_k$. Since $\mathcal{M}_k(B, C)$ is the disjoint union of these fibers, the mean over $\mathcal{M}_k(B, C)$ is $\bar{c}_k \le \mu_k$. Every cycle $\sigma$ with $k(\sigma) = k$ has exactly $n_C - k$ interior $C \to C$ gaps, hence $\binom{n_C - k}{2}$ eligible pairs. Summing over $k$ yields the stated pooled ratio. $\square$

*Limit of this estimate.* For fixed $a=n_B$ and $b=n_C\to\infty$,
$\Pr(k=a)\to1$ and $\binom{b-a}{2}\sim b^2/2$. The compensated
numerator of Theorem E is $b^4+O_a(b^3)$. Using only the worst-case
reduced bound $\mu_a$ in the dominant stratum subtracts a leading
$(6-\mu_a)b^4/2$. Thus $\mu_a>4$ would prevent that uniform estimate
alone from closing the large-$b$ regime.

---

## 3. Proved Structural Reductions for All $k \ge 1$

### Theorem 2 (Orientation Symmetry and Universal 1D Forward-Return Upper Bound)
*Let $(A, B, C)$ be generic with $\sum A = \sum B = \sum C = 1$ and $k \ge 1$.*

1. *(CW/CCW Reversal Symmetry)* For every fixed cyclic order of $B$ and $C$,
$$
\sum_{\sigma \in \mathcal{O}(B, C)} c_{\mathrm{CW}}(\sigma) = \sum_{\sigma \in \mathcal{O}(B^{\mathrm{rev}}, C^{\mathrm{rev}})} c_{\mathrm{CCW}}(\sigma).
$$
Consequently, proving $\sum_{\sigma \in \mathcal{O}(B, C)} c_{\mathrm{CCW}}(\sigma) \le 2|\mathcal{O}(B, C)| = 6\binom{k+2}{3}$ for all cyclic orders $(B, C)$ immediately implies $M_k(A, B, C) \le 4$.

2. *(Universal 1D Forward-Return Upper Bound)* For any $\sigma \in \mathcal{R}_k(B, C)$, order $(g_{\max}, g_1, g_2)$ cyclically forward around $\sigma$, cutting $\sigma$ into three arcs $\gamma_1 = (g_{\max}, g_1)$, $\gamma_2 = (g_1, g_2)$, and $\gamma_3 = (g_2, g_{\max})$. Define:
   - $C_1(\sigma) := C(\gamma_1)$ (the sum of $C$-step lengths on $\gamma_1$),
   - $C_2^{\mathrm{fwd}}(\sigma) :=$ the sum of $C$-step lengths along $\gamma_2$ up to the first point where $v$ returns to $\ge v(g_1)$ (or $+\infty$ if $v < v(g_1)$ throughout $\gamma_2$),
   - $C_3^{\mathrm{fwd}}(\sigma) :=$ the sum of $C$-step lengths along $\gamma_3$ up to the first point where $v$ returns to $\ge v(g_2)$ (always finite and $\le C(\gamma_3)$, since $\gamma_3$ ends at $g_{\max}$ with $v(g_{\max}) > v(g_2)$).

   Then every simple CCW placement $P = (g_{\max} \leftarrow x,\; g_1 \leftarrow y,\; g_2 \leftarrow z)$ satisfies
   $$
   x > C_1(\sigma), \qquad y < C_2^{\mathrm{fwd}}(\sigma), \qquad z < C_3^{\mathrm{fwd}}(\sigma).
   $$
   Hence $c_{\mathrm{CCW}}(\sigma) \le N_{\mathrm{fwd}}(\sigma) := \#\{(x, y, z) \in \mathrm{Perm}(A) : x > C_1(\sigma),\; y < C_2^{\mathrm{fwd}}(\sigma),\; z < C_3^{\mathrm{fwd}}(\sigma)\}$.

**Proof.**
(1) Reversing the cyclic step sequence $(s_0, \dots, s_{n-1}) \mapsto (s_{n-1}, \dots, s_0)$ of a closed walk $P$ with $\sum s_i = 0$ replaces the $j$-th vertex $\sum_{i<j} s_i$ by $-\sum_{i < n-j} s_i$, which is the $180^\circ$ rotation $(x, y) \mapsto (-x, -y) \in \mathrm{SO}(2)$ applied to the reversed curve. This preserves simplicity, preserves the step multiset $(A, B, C)$, reverses the cyclic orders of $B$ and $C$, sends $v \mapsto -v$ (swapping $g_{\max} \leftrightarrow g_{\min}$), and reverses orientation ($\mathrm{CCW} \leftrightarrow \mathrm{CW}$).

(2) Work in $(x, y)$ coordinates where $B$ moves $(+b_j, 0)$, $C$ moves $(0, +c_r)$, $A$ moves $(-a_i, -a_i)$, and $v = x - y$. Place the start of $A_0$ (at $g_{\max}$) at $(0, 0)$, so $v \le 0$ everywhere on $P$, $A_0$ goes from $(0, 0)$ to $(-x, -x)$, $\gamma_1$ goes monotonically up-right from $(-x, -x)$ to $p_1 = (B_1 - x, C_1 - x)$, $A_1$ goes from $p_1$ to $q_1 = p_1 - (y, y)$, $\gamma_2$ goes up-right from $q_1$ to $p_2 = (z - B_3, z - C_3)$, $A_2$ goes from $p_2$ to $q_2 = (-B_3, -C_3)$, and $\gamma_3$ goes up-right from $q_2$ to $(0, 0)$.

- *Proof of $z < C_3^{\mathrm{fwd}}(\sigma)$*: $A_2$ is the segment of slope $+1$ along $v = v(g_2)$ spanning $y_{\mathrm{coord}} \in [-C_3, z - C_3]$. Since $g_2$ is a $C \to C$ gap, $\gamma_3$ leaves $q_2 = (-B_3, -C_3)$ via a vertical $C$-step, so $v < v(g_2)$ immediately after $q_2$. At the first point $s^* \in \gamma_3$ where $v(s^*) = v(g_2)$ (which exists on a $B$-step because $v(g_{\max}) = 0 > v(g_2)$), the $y$-coordinate is $y_{\mathrm{coord}}(s^*) = -C_3 + C_3^{\mathrm{fwd}}(\sigma)$ (since $B$-steps have $\Delta y = 0$). If $z \ge C_3^{\mathrm{fwd}}(\sigma)$, then $y_{\mathrm{coord}}(s^*) \in (-C_3, z - C_3]$ and $v(s^*) = v(g_2)$, so $s^* \in A_2$, contradicting simplicity.
- *Proof of $y < C_2^{\mathrm{fwd}}(\sigma)$*: Identical. $A_1$ lies on $v = v(g_1)$ spanning $y_{\mathrm{coord}} \in [y(q_1), y(q_1) + y]$, and $\gamma_2$ leaves $q_1$ via a $C$-step ($v < v(g_1)$ immediately). If $\gamma_2$ returns to $v(g_1)$ at a first point $s^*$, then $y_{\mathrm{coord}}(s^*) = y(q_1) + C_2^{\mathrm{fwd}}(\sigma)$; if $y \ge C_2^{\mathrm{fwd}}(\sigma)$, then $s^* \in A_1$, contradiction.
- *Proof of $x > C_1(\sigma)$*: Suppose for contradiction that $x \le C_1(\sigma)$ (strictly $x < C_1(\sigma)$ by genericity). Since $\gamma_1$ starts at $(-x, -x)$ with $y_{\mathrm{coord}} = -x < 0$ and ends at $p_1$ with $y_{\mathrm{coord}}(p_1) = C_1 - x > 0$, let $w_1 = (x_1, 0)$ be the first point of $\gamma_1$ on $\{y_{\mathrm{coord}} = 0\}$. Because $v < 0$ on $\gamma_1$, we have $x_1 < 0$. The last $B$-step enters $(0,0)$ horizontally along $y_{\mathrm{coord}}=0$.
If it reaches $w_1$, the walk is already nonsimple. Otherwise its starting
vertex is in the interior of the horizontal interval from $w_1$ to $(0,0)$.
The preceding edge is a $C$-step because the $B$ labels are isolated.

Here the separation can be checked with one scalar function. In coordinates
$(u,v)$ define $f(u)$ by the graph of $\gamma_1$ from the end of $A_0$ to
$w_1$, followed by the horizontal interval from $w_1$ to $(0,0)$ in
$(x,y)$ coordinates. The graph exists since $u$ strictly increases on both
pieces. In the second piece $f(u)=u$ for $x_1\le u\le0$. Extend $f$ by
zero outside its domain, continuously since the two end heights are zero.
At $p_1$, $u>x_1$ and $v<0$. If $u\le0$, then
$v-f(u)=v-u=-2y_{\mathrm{coord}}(p_1)<0$; if $u>0$, the value is $v<0$.
On the last $C$-edge sufficiently close to the start of the last $B$-edge,
$x_1<u<0$ and $y_{\mathrm{coord}}<0$, so $v-f(u)>0$. Along the path joining
these points the height $v$ stays strictly negative. IVT gives a contact
with the graph between the points. The graph portion on $\gamma_1$
is forbidden by simplicity. The other portion lies on $y_{\mathrm{coord}}=0$.
Since $y_{\mathrm{coord}}(p_2)=z-C_3<0$, the chain $\gamma_2$, $A_2$,
and the part of $\gamma_3$ before the chosen point all have negative
$y_{\mathrm{coord}}$. Thus the contact is on $A_1$, at
$(x_{A_1},0)$ with $x_1<x_{A_1}<0$ and $x_{A_1}=v(g_1)$.
Now consider $D(s) := v(\gamma_1(s)) - v(g_1)$ along the sub-arc of $\gamma_1$ from $w_1$ to $p_1$: at $w_1$, $D = x_1 - x_{A_1} < 0$, while immediately before $p_1$ (on the final $C$-step of $\gamma_1$ entering $g_1$), $D > 0$. By 1D IVT, there is a point $s^* \in (w_1, p_1)$ with $v(s^*) = v(g_1)$ and $y_{\mathrm{coord}}(s^*) \in (0, C_1 - x) \subset [y_{\mathrm{coord}}(q_1), y_{\mathrm{coord}}(p_1)]$, whence $s^* \in A_1$, contradiction. $\square$

---

### Theorem 3 (Exact Dominating-$B$ Theorem for All $k \ge 1$)
*Let $(A, B, C)$ be generic with $B = (b_0, \dots, b_{k-1})$ and $C = (c_0, \dots, c_{k+1})$. If $b_j<c_i$ for every $1\le j<k$ and every $i$, then on every fixed-cyclic-order orbit $\mathcal{O}(B, C)$,*
$$
\sum_{\sigma \in \mathcal{O}(B, C)} c_{\mathrm{CCW}}(\sigma) = \sum_{\sigma \in \mathcal{O}(B, C)} c_{\mathrm{CW}}(\sigma) = 2|\mathcal{O}(B, C)| = 6\binom{k+2}{3},
$$
*and consequently $M_k(A, B, C) = 4$ identically.*

**Proof.**
Since every $C$-run has length $\ge 1$ and every $b_j$ ($j \ge 1$) is strictly smaller than every $C$-step, each pair $(c_i, b_j)$ produces a net height change $b_j - c_i < 0$. Starting from the gap right after $b_0$ and walking forward to the gap right before $b_0$, the local maxima after $b_1, \dots, b_{k-1}$ are strictly decreasing and all lie below the height after $b_0$, while the local minima before $b_1, \dots, b_{k-1}$ are strictly decreasing and all lie above the height before $b_0$. Thus $g_{\max}$ is always right after $b_0$, $g_{\min}$ is always right before $b_0$, and no small $b_j$ ($j \ge 1$) ever triggers a return to $v(g_1)$ or $v(g_2)$, so $C_2^{\mathrm{fwd}} = +\infty$ and $C_3^{\mathrm{fwd}} = C_3$. Moreover, every unordered triple $\{d_0, d_1, d_2\} \subset \mathbb{Z}_{k+2}$ of $C$-gaps appears **exactly once** in each of its $3$ cyclic rotations as $(d_{\max}, e_1, e_2)$ (choosing $\{e_1, e_2\}$ fixes the unique rotation $\mathrm{rot} \in \mathbb{Z}_k$ placing $b_0$ at $d_0$).

On each unordered triple $\{d_0, d_1, d_2\}$, the three cyclic $C$-blocks have sums $(x_0, x_1, x_2)$ with $x_0 + x_1 + x_2 = 1 = a_0 + a_1 + a_2$. Fix any of the $6$ alignments of $A$ with $(x_0, x_1, x_2)$, writing $d_r := a_r - x_r \ne 0$ ($r \in \mathbb{Z}_3$). Since $d_0 + d_1 + d_2 = 0$, the cyclic sign triple $(\mathrm{sgn}(d_0), \mathrm{sgn}(d_1), \mathrm{sgn}(d_2))$ contains both $+$ and $-$, so it has **identically one** $(-, +)$ transition $t \in \mathbb{Z}_3$ satisfying $d_{t-1} < 0 < d_t$, i.e., $a_{t-1} < x_{t-1}$ and $a_t > x_t$. Summing over all $6$ alignments gives $\sum_{\text{3 rot}} N_{\mathrm{fwd}} \equiv 6$ per unordered triple, hence $\sum_{\mathcal{O}(B, C)} c_{\mathrm{CCW}} \le \sum_{\mathcal{O}(B, C)} N_{\mathrm{fwd}} = 6\binom{k+2}{3}$. To see sufficiency, each marked $C\to C$ gap lies strictly below the
entire preceding part of the residual falling chain and strictly above
its following part, excluding the endpoints at the gap. Indeed, each
small upward step is shorter than even the immediately preceding
and succeeding $C$-steps. The three residual arcs therefore occupy
successive disjoint open height bands between the insertion heights.
Each arc is strictly increasing in $u$. Translating them by the
insertions preserves the bands and they meet the horizontal insertions
only at the prescribed endpoints. In $(x,y)$ coordinates the two
pre-insertion vertices have ordinates $C_1-x<0$ and $z-C_3<0$.
Consequently every point of this chain before the start of the closing
$B_0$ edge, apart from the initial endpoint of $A_0$, has negative
ordinate. The closing edge lies on $y=0$, so the whole walk is simple.
Hence equality holds throughout and by Theorem 2(1) the CW sum is also $6\binom{k+2}{3}$, giving $M_k(A, B, C) = 4$. $\square$

---

## 4. Adversarial Numerical Evidence ($k = 2, 3, 4, 5, 6, 7, 8$)

The following are the search sizes reported by the handoff. The bundled script reruns a subset, including 2,000 exact instances at $k=2$, the exact boundary and 50 further instances at $k=4$, and 50,000 samples each at $k=6,7,8$. The exact counts use `int64` arithmetic in `pooled_eval.c` (cross-validated identically against `rwd_core.c` on $2{,}000$ random walks), filtering strictly to generic weights (`ties == 0`):

| $k$ | Model / Scope | Search / Sample Size | Regimes Tested | Max Observed | Target | Violations |
| :--- | :--- | :--- | :--- | :--- | :--- | ---: |
| $2$ | Exact $\mathcal{R}_2$ ($72$ cycles) | $56{,}000$ instances | Log-uniform, near-ties, boundary, equal-$B$, Dirichlet | $288/72 = 4.000000$ | $\le 4$ | $0$ |
| $2$ | Fixed-cyclic orbit $\mathcal{O}$ ($12$ cycles) | $40{,}000+$ instances + HC/SA | All regimes + adversarial HC/SA on CCW, CW, $N_{\mathrm{fwd}}$ | $48/12$ (tot), $24/12$ (CCW/$N_{\mathrm{fwd}}$) | $\le 4$, $\le 2$ | $0$ |
| $3$ | Fixed-cyclic orbit $\mathcal{O}$ ($30$ cycles) | $40{,}000+$ instances + HC/SA | All regimes + adversarial HC/SA on CCW, CW, $N_{\mathrm{fwd}}$ | $120/30$ (tot), $60/30$ (CCW/$N_{\mathrm{fwd}}$) | $\le 4$, $\le 2$ | $0$ |
| $4$ | Exact $\mathcal{R}_4$ ($43{,}200$ cycles) | $1{,}800+$ exact instances (incl. $480$ HC steps) | Log-uniform, C4/C5/C7-like, near-ties, dominating-$B$ boundary, multi-giant $B/C$ | $172{,}800/43{,}200 = 4.000000$ (next highest $56/15 = 3.733333$) | $\le 4$ | $0$ |
| $4$ | Fixed-cyclic orbit $\mathcal{O}$ ($60$ cycles) | $65{,}000+$ instances + HC/SA | All regimes + adversarial HC/SA on CCW, CW, $N_{\mathrm{fwd}}$ | $240/60$ (tot), $120/60$ (CCW/$N_{\mathrm{fwd}}$) | $\le 4$, $\le 2$ | $0$ |
| $5$ | Exact $\mathcal{R}_5$ ($1{,}814{,}400$ cycles) | $4$ targeted exact instances | Dominating-$B$, boundary, near-ties, multiscale | $7{,}257{,}600/1{,}814{,}400 = 4.000000$ (boundary $80/21 = 3.809524$) | $\le 4$ | $0$ |
| $5$ | Fixed-cyclic orbit $\mathcal{O}$ ($105$ cycles) | $17{,}000+$ instances + HC/SA | All regimes + adversarial HC/SA on CCW, CW, $N_{\mathrm{fwd}}$ | $420/105$ (tot), $210/105$ (CCW/$N_{\mathrm{fwd}}$) | $\le 4$, $\le 2$ | $0$ |
| $6$ | Fixed-cyclic orbit $\mathcal{O}$ ($168$ cycles) | $1{,}500$ instances ($N_{\mathrm{fwd}}$) | Log-uniform, dominating-$B$ boundary | $336/168 = 2.000000$ ($N_{\mathrm{fwd}}$) | $\le 2$ | $0$ |
| $6, 7, 8$ | Reduced $\mathcal{R}_k$ (Monte Carlo) | $10$ regimes $\times 100{,}000$ samples each per $k$ | Dominating-$B$, near-boundary, near-ties, log-uniform | $4.000000$ (achieved at dominating-$B$) | $\le 4$ | $0$ |

The exact boundary fixture at $k=4$ drops from $4$ to $56/15$.
The analogous $k=5$ value $80/21$ is reported in the handoff. These
comparisons are for particular weights.

---

## 5. Graveyard of Falsified Intermediate Tightenings (F1–F8)

The bundled verifier reproduces the exact witnesses F1–F5. The handoff also reports observations F6–F8, with their search drivers unavailable.

| ID | Falsified Intermediate Claim | Fails At | Exact Witness / Violation | Lesson |
| :--- | :--- | :--- | :--- | :--- |
| **F1** | Fixed empty-pair sub-orbit (size $k$) mean $\le 4$ | $k \ge 2$ | $k=2$: $A=[151335,422209,426456]$, $B=[999255,745]$, $C=[951,745553,204534,48962]$ gives $12/2 = 6.0 > 4$ | Must average over the choice of empty gaps $\{e_1, e_2\}$, not just the $B$-rotation. |
| **F2** | Fixed $B$-rotation sub-orbit (size $\binom{k+2}{2}$) mean $\le 4$ | $k \ge 2$ | Same $k=2$ witness gives $28/6 = 14/3 > 4$ (full orbit $= 48/12 = 4$) | Must average over both $\{e_1, e_2\}$ and $\mathrm{rot} \in \mathbb{Z}_k$. |
| **F3** | Raw $C$-arc bound $U_{\mathrm{CCW}} = \sum \mathbf{1}_{x > C_1,\; z < C_3} \le 2|\mathcal{O}|$ | $k \ge 2$ | $k=2$: $A=[48647,390837,560516]$, $B=[845127,154873]$, $C=[16314,381606,191689,410391]$ gives $25/12 > 2$ ($N_{\mathrm{fwd}} \le 24$, CCW $= 17$) | Without first-return cutoffs, non-dominant $B$-steps unbalance the triple distribution $\{d_{\max}, e_1, e_2\}$. |
| **F4** | Partial forward-return bound $\sum \mathbf{1}_{x > C_1,\; z < C_3^{\mathrm{fwd}}} \le 2|\mathcal{O}|$ (omitting $y < C_2^{\mathrm{fwd}}$) | $k \ge 2$ | $k=3$: $A=[34512554,34934500,9930552946]$, $B=[9936223337,62979342,797321]$, $C=[3268124903,48528366,21939399,54018580,6607388752]$ gives $62/30 > 2$ ($N_{\mathrm{fwd}} = 54$, CCW $= 48$) | The stated witness rules out dropping the middle cutoff. |
| **F5** | Cyclic-$A$ (3 even permutations) bound $N_{\mathrm{fwd}}^{\mathrm{even}} \le |\mathcal{O}|$ | $k \ge 3$ | $k=3$: $A=[5110442,30884410,9964005148]$, $B=[9952894623,37161228,9944149]$, $C=[2555811687,7061208254,33912231,15226596,333841232]$ gives $31/30 > 1$ (full $N_{\mathrm{fwd}} = 59/30$, CCW $= 56/30$); $k=4$ witness gives $62/60 > 1$ (full $N_{\mathrm{fwd}} = 119/60$) | The bound restricted to the three even permutations fails on the stated fixtures. |
| **F6** | Cycle-by-cycle sorted dominance $\mathrm{sorted}(N_{\mathrm{fwd}}(\sigma)) \le \mathrm{sorted}(U(d_0,d_1,d_2))$ | $k \ge 2$ | Fails in ~10% of random trials at $k = 2, 3, 4$ | The bound is a genuine orbit-sum inequality, not a cycle-by-cycle injection into unimodal triples. |
| **F7** | Marginal stochastic dominance $C_3^{\mathrm{fwd}} \le_{\mathrm{st}} C_1$ on $\mathcal{O}(B, C)$ | $k \ge 3$ | Held on $500/500$ reported trials at $k = 2$, failed on $38/500$ at $k = 3$ and $26/500$ at $k = 4$ | Even marginally $C_3^{\mathrm{fwd}}$ can beat $C_1$ at $k \ge 3$; $C_2^{\mathrm{fwd}}$ compensates. |
| **F8** | Single-threshold bracket $\Delta(s) := \sum_{\mathcal{O}}(\mathbf{1}_{C_3^{\mathrm{fwd}}>s} - \mathbf{1}_{C_1>s} - \mathbf{1}_{C_1<1-s,\; C_2^{\mathrm{fwd}}<s}) \le 0$ | $k \ge 4$ | Held on $500/500$ reported trials at $k = 2, 3$, failed by $+1$ on $2/1500$ trials at $k = 4$ (while $\Delta(s) + \Delta(1-s) \le 0$ holds with $0$ failures) | The paired-threshold bound remains an empirical lead. |

---

## 6. Surviving Open Target and Remaining Steps

By Theorems 1 and 2 (together with Theorems E and F of `010-compensated-three-run-count.md`), the **entire** depth-three three-ray slice of `Rwd.MainConjecture` ($p(s) \le 2/(n-1)$ and `SEP-3Ray` for all $n_B, n_C \ge 3$ and all positive step lengths) now reduces to **one purely 1-dimensional combinatorial inequality** on fixed cyclic orders $(B, C)$:

> **Target 1D Orbit Inequality (All $k \ge 1$):**
> For all generic positive weights $A = (a_1, a_2, a_3)$, $B = (b_0, \dots, b_{k-1})$, $C = (c_0, \dots, c_{k+1})$ with $\sum A = \sum B = \sum C = 1$,
> $$
> \sum_{\sigma \in \mathcal{O}(B, C)} \#\bigl\{(x, y, z) \in \mathrm{Perm}(A) : x > C_1(\sigma),\; y < C_2^{\mathrm{fwd}}(\sigma),\; z < C_3^{\mathrm{fwd}}(\sigma)\bigr\} \;\le\; 6\binom{k+2}{3}.
> $$

**Recommended next steps**:
1. **Prove the Target 1D Orbit Inequality at $k = 2$** first (only $12$ cycles; the handoff found no violations of F5, F7, or F8 at $k = 2$, so a clean proof at $k = 2$ via the $6$ filled-gap pairs $\{f_1, f_2\}$ or $b_1$-homotopy is within reach).
2. **Seek a scaling proof for all $k \ge 1$** using the global-max linear-word decomposition $\mathcal{O}(B, C) = \bigsqcup_{r, p} \mathcal{L}_{r, p}^-$ (Raney's lemma) or a direct charging/involution argument that uses all $6$ permutations of $A$ (respecting F1–F8).
3. **Use the resolved $k=3$ pooled case.** The [eleven-step certificate](012-eleven-step-pooled-count.md) proves $M_3\le4$, including all lengths. The stronger forward-return orbit inequality remains open in general.
4. **Formalization path**: Once the 1D orbit inequality is proved, the reductions above use finite combinatorics and one-dimensional IVT. The existing parity filter from the compensated proof still needs its own formalization.
