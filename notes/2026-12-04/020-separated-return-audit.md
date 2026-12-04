# Audit of the Separated First-Return Estimate and Its Averaging Obstruction

**Status (Gemini 4 Neon, independently audited):** `PROVED-INFORMAL` (Part 1 audit, strengthened supporting-edge form, and separated-regime estimate) / `OBSTRUCTION` (Part 2 universal averaging step and five-term power barrier).
**Base commit:** `691cb9c268da730f2bbefd32c237ab0805d8de28`
**Reproducible checker:** `python3 notes/scripts/separated-return-audit/run_audit_checks.py`

## Summary of Verdict

1. **The separated first-return product estimate in [030-separated-return-cuts.md](../2026-12-03/030-separated-return-cuts.md) is valid.** Every step—linear-segment insertion uniqueness (including varying exterior strings, empty segments, endpoint slots, and integer-vertex contacts), insertion multiplicities $(n-1)_{\underline r}$, validity of full-walk witnesses after deleting all $r$ marked labels, and the fiber-wise double-count—holds under the distinguished-label condition `HasDistinctCutAbscissas` for each $u_i$ (implied by `IsGeneralPosition`) for all $r \ge 1$, $n \ge 2r$, $n - r \ge 2$. Moreover, the proof does not require $-z \in \operatorname{cone}^\circ(u, v)$ on supporting successes, so the bound holds for the strictly larger event allowing arbitrary supporting edges alongside nonsupporting exposure-free cuts.
2. **Proved separated-regime bound.** Summing the audited $r = 2$ bound over deterministic candidate sets $F_1, F_2 \subseteq [n]$ yields
   $$\Pr\!\big(\exists\, u_1 \in F_1,\, u_2 \in F_2,\, u_1 \ne u_2 : \mathcal{E}(u_1, u_2) \text{ and } g_1 g_2 \ge G\big) \le \frac{4 |F_1| |F_2|}{G} \cdot \frac{(n-2)(n-3)}{(n-1)(n-2)} \le \frac{4 |F_1| |F_2|}{G}.$$
   In particular, walks admitting two $\eta n$-separated flagged cuts cost at most $O(h^2/(\eta^2 n^2))$, and walks admitting one flagged cut and one $\eta n$-separated core cut cost at most $O(hk/(\eta^2 n^2))$.
3. **The estimate leaves the unconditional power unchanged**, for two reasons:
   - **Averaging obstruction:** On a restricted subevent of the generically perturbed [015-joint-flank-obstruction.md](../2026-12-03/015-joint-flank-obstruction.md) family (Tukey depth $d = \Theta(\sqrt{n})$, enclosing triples $B = O(n^2)$, simple walk probability $\Pr(\mathcal{W}) = \Theta(1/n)$ on walks with a protected corner and two nonempty outer gaps), the cone-test cut set consists of the two adjacent flanks. Their first-return witnesses have length $\Theta(n)$ and overlap. The sum of separated gap products for cone-test cuts vanishes on this subevent, which still has probability $\Theta(1/n)$.
   - **Five-term assembly lock:** Even if Term 4 ($h/n$) were improved to $(h/n)^2$ or $hk/n^2$, the remaining balance of Term 2 ($L^2/k$) and Term 3 ($(k/n)^2 L^5$) satisfies $(L^2/k)^2 \cdot (k/n)^2 L^5 = L^9/n^2$, locking $\max(\text{Term 2}, \text{Term 3}) \ge n^{-2/3} L^3$ for every $k$. Applying the $r=2$ bound to the separated part of Term 3 with $F_1 = F_2 = C$ and $G \asymp n^2$ gives $O((k/n)^2)$—the same power as Term 3, shaving only logarithmic factors.

---

## 1. From-Scratch Audit of the Two-Witness (and $r$-Witness) Separator Argument

### 1.1 Exact Setup and Hypotheses

Let $s = (s_1, \dots, s_n)$ be a closed planar step list ($\sum_{i=1}^n s_i = 0$) and fix $r \ge 1$ distinct labels $U = \{u_1, \dots, u_r\} \subseteq [n]$ with $n \ge 2r$ and $n - r \ge 2$. We assume the relative general-position condition `HasDistinctCutAbscissas` for each $u \in U$:
$$\forall A \subseteq [n] \setminus \{u\},\quad A \ne \emptyset \text{ and } A \cup \{u\} \ne [n] \implies \det(s_u, \textstyle\sum_{i \in A} s_i) \ne 0.$$
This is strictly weaker than `IsGeneralPosition` (`Rwd/LowDepth.lean`), which requires linear independence of every pair of disjoint nonempty subset sums whose union is proper.

For a simple cyclic walk $\pi$ of $[n]$ and $u \in U$, let $z$ and $v$ be the predecessor and successor of $u$ in $\pi$. Choose a signed affine coordinate frame (preserving simplicity) with $u = (0, -1)$ traversing from $E = (0, 1)$ to $O = (0, 0)$, and transverse coordinate $x(p) = \sigma \det(s_u, p)$ for $\sigma \in \{+1, -1\}$.
- **Exposure-free cut test (with sign $\sigma$):** $\sigma \det(s_u, s_v) > 0$ and $-s_z \in \operatorname{cone}^\circ(s_u, s_v)$, i.e., $-s_z = a s_u + b s_v$ with $a, b > 0$. Equivalently, both $v$ and $-z$ enter $\{x > 0\}$ and the forward slope strictly exceeds the backward slope: $m_F = y_v/x_v > y_{-z}/x_{-z} = m_B$.
- **Supporting vs. nonsupporting witness arc $W_u(\pi)$:**
  - *Supporting success:* all vertices of $\pi$ satisfy $x \ge 0$ (by `HasDistinctCutAbscissas`, only $O$ and $E$ have $x = 0$, and all other $n-2$ vertices have $x > 0$). Set $W_u(\pi) := \{u\}$ (1 step).
  - *Nonsupporting success:* some vertex of $\pi$ has $x < 0$. Going forward from $O$, let $f_+$ be the first step whose endpoint has $x < 0$ (it crosses $\{x = 0\}$ strictly in its interior at $(0, P)$). Going backward from $E$, let $f_-$ be the first backward step whose start vertex (in forward walk order) has $x < 0$ (it crosses $\{x = 0\}$ strictly in its interior at $(0, H)$). Set $W_u(\pi)$ to be the contiguous cyclic arc of whole steps from $f_-$ through $z, u, v$ to $f_+$.

**Minimum witness-length remark.** Since $x(O + v) = x(v) > 0$ and $x(E - z) = x(-z) > 0$, neither $v$ nor $z$ crosses $\{x = 0\}$, and $f_+ \ne f_-$ since $f_+$ crosses from $x > 0$ to $x < 0$ while $f_-$ crosses from $x < 0$ to $x > 0$. Therefore **every nonsupporting witness arc contains at least $5$ steps** ($f_-, z, u, v, f_+$), so two disjoint nonsupporting witnesses with $g_1, g_2 \ge 1$ require $n \ge 5 + 5 + 1 + 1 = 12$.

### 1.2 Positive-Abscissa Contact

In a nonsupporting cut write $\gamma_F$ for the arc from $(0,0)$
to $(0,P)$ and $\gamma_B$ for the backward arc from $(0,1)$
to $(0,H)$. Both arcs have strictly positive abscissa in their
interiors. Their endpoints off the edge $u$ satisfy
$P,H\notin [0,1]$ and $P\ne H$: an intersection of these original
arcs or a return on $u$ would violate simplicity. Strict first
returns in the interiors of edges follow from distinct cut
abscissas. The first edges have $m_F>m_B$, hence
$\det(-z,v)>0$ in the signed frame.

The finite-segment contact lemma already proved in Lean applies
directly. It gives a common point of $\gamma_F$ and
$\gamma_B-(0,1)$ with strictly positive abscissa. To match its
statement, use the polygons ending at the axis intersections,
subdividing the last edge at the return. The disjointness and
strict-height hypotheses are exactly the ones above.
[Three-case shifted contact](../../Rwd/UniqueCut.lean#L1522)

### 1.3 Linear-Segment Insertion Uniqueness (Including Endpoints, Empty Segments, and Strengthening)

**Lemma 2 (Linear-segment insertion uniqueness).** *Fix $u \in U$, a sign $\sigma \in \{+1, -1\}$, and a linear string $L = (a_1, \dots, a_m)$ of $m \ge 0$ distinct steps from $[n] \setminus \{u\}$ that omits at least one step of $[n] \setminus \{u\}$. Across all simple completions $\pi$ of $[n]$ in which $u$ is inserted into one of the $m + 1$ slots $j \in \{0, 1, \dots, m\}$ of $L$ (with the exterior string outside $L \cup \{u\}$ allowed to vary arbitrarily between candidates), there is at most one slot $j$ admitting a completion in which $u$ is either:*
- *(i) a supporting edge with sign $\sigma$ (all vertices in $\{x \ge 0\}$, even without $-z \in \operatorname{cone}^\circ(u,v)$), with $W_u(\pi) = \{u\}$, or*
- *(ii) a nonsupporting exposure-free cut with sign $\sigma$, with $W_u(\pi) \subseteq L \cup \{u\}$.*

*Proof.*
- **Empty-segment case ($m = 0$):** There is only $1$ slot ($j = 0$), so uniqueness is vacuous. (Only case (i) can occur when $m = 0$, since a nonsupporting witness requires at least $4$ residual steps.)
- **Nonempty segment ($m \ge 1$):** Let $p_0 = (0,0)$ and $p_i = \sum_{\ell=1}^i s_{a_\ell}$ ($0 \le i \le m$) be the vertices of $L$ in $u$-coordinates ($u = (0, -1)$, $x(p) = \sigma \det(s_u, p)$). For $0 \le i < k \le m$, $p_k - p_i = \sum_{\ell=i+1}^k s_{a_\ell}$ is a nonempty subset sum disjoint from $\{u\}$ whose union with $\{u\}$ omits at least one label outside $L$, so `HasDistinctCutAbscissas` gives $x(p_i) \ne x(p_k)$. Thus $x(p_0), \dots, x(p_m)$ are pairwise distinct.
- Inserting $u$ at slot $j$ translates $\{p_0, \dots, p_j\}$ by $(0, 1) - p_j$ and $\{p_j, \dots, p_m\}$ by $-p_j$; in both halves, the relative transverse coordinate of $p_i$ is $x(p_i) - x(p_j)$ (unchanged by $u$ since $x(u) = 0$).
- **Supporting slot (including endpoints $j = 0$ and $j = m$):** Even at $j = 0$ or $j = m$, all $m+1$ points $p_0, \dots, p_m$ are vertices of $\pi$ ($p_0$ is the vertex before $u$ when $j = 0$; $p_m$ is the vertex after $u$ when $j = m$). Thus a supporting completion at slot $j$ requires $x(p_j) = \min_{0 \le i \le m} x(p_i)$, uniquely determined by $L$.
- **Nonsupporting slot:** Since $W_u(\pi) \subseteq L \cup \{u\}$ contains $f_-, z, u, v, f_+$, we have $2 \le j \le m - 2$ (never an endpoint slot), and the entire witness subwalk lies inside $L$. Deleting $u$ from $L \cup \{u\}$ shifts $\gamma_F$ up by $-u = (0, 1)$ while leaving $\gamma_B$ fixed; by the contact lemma, there exist continuous parameter times $t_1 < j < t_2$ along the piecewise-linear curve $L$ (with $t_1$ on $\gamma_B$ and $t_2$ on $\gamma_F + (0, 1)$) such that $L(t_1) = L(t_2)$ and $x(L(t)) > x(p_j)$ for all $t \in [t_1, t_2] \setminus \{j\}$.
  Now suppose slot $j' \ne j$ in $L$ admits *any* simple completion $\pi'$ (with arbitrary exterior string):
  - If $j' < t_1$ or $j' > t_2$, then the entire subcurve $L|_{[t_1, t_2]}$ is uninterrupted in $\pi'$, producing a self-intersection $L(t_1) = L(t_2)$ of length $t_2 - t_1 \in (0, m) \subset (0, n)$.
  - **Integer-vertex contact check:** If $j' = t_1 \in \mathbb{Z}$, then $L|_{[j', t_2]}$ starts right after $u$ at $p_{j'} + u$ and returns uninterrupted to $L(t_2) + u = p_{j'} + u$, forming a closed loop of length $t_2 - j' \in (0, m)$ inside $\pi'$; symmetrically, if $j' = t_2 \in \mathbb{Z}$, $L|_{[t_1, j']}$ forms a closed loop ending at $p_{j'}$. Both violate simplicity of $\pi'$.
  - Therefore $t_1 < j' < t_2$, which forces **$x(p_{j'}) > x(p_j)$**!
- **Contradiction:** A supporting slot $j'$ cannot satisfy $x(p_{j'}) > x(p_j) \ge \min_i x(p_i)$, and two nonsupporting slots $j \ne j'$ give $x(p_{j'}) > x(p_j) > x(p_{j'})$. $\square$

### 1.4 Validity After Deleting All $r$ Marked Labels & Exact Fiber-Wise Count

**Theorem 1 (Audited product estimate).** *Under `HasDistinctCutAbscissas` for each $u_i \in U = \{u_1, \dots, u_r\}$, with $n \ge 2r$ and $n - r \ge 2$, let $\mathcal{E}(U)$ be the event that the uniform cyclic walk $\pi$ is simple, every $u_i \in U$ satisfies (i) or (ii) of Lemma 2, and their witness arcs $W_{u_1}(\pi), \dots, W_{u_r}(\pi)$ are pairwise disjoint. Let $g_1, \dots, g_r \ge 0$ be the numbers of unused steps in the $r$ cyclic gaps between successive witness arcs. Conditional on EVERY residual cyclic order $\rho$ of $R = [n] \setminus U$,*
$$\mathbb{E}\!\left[\mathbf{1}_{\mathcal{E}(U)} \prod_{i=1}^r g_i \,\Big|\, \rho\right] \le 2^r \frac{(n-r)_{\underline r}}{(n-1)_{\underline r}} \le 2^r,$$
*and for any prescribed sign tuple $\tau \in \{+1, -1\}^r$, the factor $2^r$ drops to $1$.*

*Proof (exact multiplicities and deletion validity).*
1. **Fiber size:** Deleting $U$ maps the $(n-1)!$ cyclic orders of $[n]$ onto the $(n-r-1)!$ cyclic orders $\rho$ of $R$ with uniform fiber size $(n-1)!/(n-r-1)! = (n-1)_{\underline r}$ (by successive insertion into $n-r, n-r+1, \dots, n-1$ slots, including multiple insertions into the same original slot).
2. **Double-counting pairs $(\pi, S)$:** Fix $\rho$ and let $\mathcal{S} = \binom{R}{r}$ be the set of unordered $r$-element separator subsets of $R$ ($|\mathcal{S}| = \binom{n-r}{r}$). Call $(\pi, S)$ *valid* if $\pi$ restricts to $\rho$, $\pi \in \mathcal{E}(U)$, and $S$ has exactly one label in each of the $r$ cyclic gaps $G_1, \dots, G_r$ between $W_{u_1}(\pi), \dots, W_{u_r}(\pi)$.
   - *Summing over $\pi$ first:* Every $\pi \in \mathcal{E}(U)$ has exactly $\prod_{i=1}^r g_i(\pi)$ valid subsets $S$ (automatically $0$ if any gap is empty, $g_i = 0$). Thus the total count of valid pairs is $N(\rho) = \sum_{\pi \mid \rho} \mathbf{1}_{\mathcal{E}(U)}(\pi) \prod_{i=1}^r g_i(\pi)$.
   - *Summing over $S$ first:* Fix $S \in \mathcal{S}$. The $r$ separators divide $\rho$ into $r$ disjoint (possibly empty) linear strings $L_1, \dots, L_r$ of $R \setminus S$. For any valid $(\pi, S)$, each $L_k$ contains **exactly one** label $u_{\sigma(k)} \in U$ and its entire witness arc $W_{u_{\sigma(k)}}(\pi) \subseteq L_k \cup \{u_{\sigma(k)}\}$. Crucially, **no other $u_j$ ($j \ne \sigma(k)$) lies in $L_k$**, so the residual string $L_k$ after deleting all $r$ labels $U$ is step-for-step identical to the string between the two bounding separators after deleting only $u_{\sigma(k)}$—hence the full-walk witness $W_{u_{\sigma(k)}}(\pi)$ remains completely valid in $L_k$! (By contrast, if $W_{u_1} \cap W_{u_2} \ne \emptyset$, no separator can separate them, which is why disjointness is essential.)
   - Fix the bijection $\sigma : [r] \to [r]$ ($r!$ choices) and the sign tuple $\tau \in \{+1, -1\}^r$ ($2^r$ choices). Since each $L_k$ omits at least $S$ (hence at least one label outside $U$), Lemma 2 applies independently to each $k \in [r]$ (even though the other strings $L_{k'}$ vary with the other insertions!) and pins down at most $1$ slot $j_k$ in $L_k$. Because each $L_k$ receives a single insert, $(\rho, S, \sigma, j_1, \dots, j_r)$ uniquely determines $\pi$ with no multi-insert slot ambiguity.
   - Hence $N(\rho) \le \binom{n-r}{r} \cdot r! \cdot 2^r = 2^r (n-r)_{\underline r}$. Dividing by $(n-1)_{\underline r}$ completes the proof. $\square$

---

## 2. Proved Estimate for the Separated Regime and Cost of Pair Selection

For any deterministic candidate sets $F_1, F_2 \subseteq [n]$ and any gap-product threshold $G > 0$, let $\mathcal{S}(F_1, F_2; G)$ be the event that $\pi$ is simple and admits at least one ordered pair $(u_1, u_2) \in F_1 \times F_2$ ($u_1 \ne u_2$) with disjoint witnesses and $g_1(\pi; u_1, u_2) g_2(\pi; u_1, u_2) \ge G$.

**Proposition 1 (Separated-regime bound).** *Under `HasDistinctCutAbscissas` on $F_1 \cup F_2$ ($n \ge 4$),*
$$\Pr(\mathcal{S}(F_1, F_2; G)) \le \frac{4 |F_1| |F_2|}{G} \cdot \frac{(n-2)(n-3)}{(n-1)(n-2)} \le \frac{4 |F_1| |F_2|}{G}.$$
*If $F_1 = F_2 = F$ and every walk in an event $\mathcal{A}$ admits at least $M \ge 1$ unordered pairs $\{u_1, u_2\} \subset F$ with disjoint witnesses and $g_1 g_2 \ge G$, then $\Pr(\mathcal{A}) \le \frac{2 |F|(|F|-1)}{M G}$.*

*Proof.* By Markov's inequality and Theorem 1 ($r = 2$),
$$G \cdot \Pr(\mathcal{S}(F_1, F_2; G)) \le \mathbb{E}\!\left[\sum_{\substack{u_1 \in F_1, u_2 \in F_2 \\ u_1 \ne u_2}} \mathbf{1}_{\mathcal{E}(u_1, u_2)} g_1 g_2\right] \le 4 |F_1| |F_2| \frac{(n-2)(n-3)}{(n-1)(n-2)}.$$
The unordered-pair form divides by $2$ since each unordered pair is counted twice. $\square$

**Cost of walk-dependent pair selection.** If a proof selects $(u_1(\pi), u_2(\pi)) \in F_1 \times F_2$ as a function of the walk $\pi$, summing over all deterministic pairs in $F_1 \times F_2$ justifies the selection rigorously at exact multiplicative cost $|F_1||F_2|$ (or $\binom{|F|}{2}$). One cannot bypass this factor by conditioning on the walk-selected pair before applying Theorem 1, because conditioning on a walk-dependent event (such as adjacency or protected-corner exposure) destroys the uniform $(n-1)_{\underline 2}$ fiber law.

**Meaningful regimes where Proposition 1 gives a genuine gain over $h/n$:**
- *Two $\eta n$-separated flagged cuts:* Counting unordered pairs in $F_1 = F_2 = F_{\text{flag}}$ ($|F_{\text{flag}}| \le 4h$) and $g_1, g_2 \ge \eta n$ ($G = \eta^2 n^2$) gives $\Pr \le \frac{32 h^2}{\eta^2 n^2}$, improving on Term 4 ($h/n$) by a factor of $h/(\eta^2 n)$.
- *One flagged cut + one $\eta n$-separated core cut:* Taking $F_1 = F_{\text{flag}}$ ($4h$), $F_2 = C$ ($k$), and $G = \eta^2 n^2$ gives $\Pr \le \frac{16 h k}{\eta^2 n^2}$, improving on $h/n$ whenever $k \ll \eta^2 n$.

---

## 3. An Obstruction to Universal Averaging of Cone-Test Cuts

Use the [joint-flank family](../2026-12-03/015-joint-flank-obstruction.md)
with eight macro steps, $M$ bulk steps near $-\epsilon g$,
$g=(10,11)$, and $r=\lfloor\sqrt M/20\rfloor$ tiny steps of each
of its two types. Keep the oriented adjacency $s_1,s_2$ and the
prescribed cyclic order of the macro steps. Restrict the seven
remaining gaps between macros to each contain at least $M/14$
nonmacro labels. Require tiny labels to be separated from one
another and from the macro steps by at least two bulk labels.
Also require the two bulk neighbors just outside $(s_1,s_2)$
to lie in the untrimmed tail.

These restrictions retain probability $\Theta(1/n)$. Conditional
on adjacency and the macro order, the seven gap sizes form a
uniform weak composition of $M+2r$, so the gap lower bounds
have probability bounded below by a positive constant (subtract
$\lceil M/14\rceil$ from each part and compare composition counts).
Conditional on the gap sizes, the tiny positions are a uniform
subset of the nonmacro slots. The union bound for a pair of tiny
labels within two slots is at most
$2(2r)(2r-1)/(M+2r-1)$, and tiny labels in the first or last
two slots of a gap cost $O(r/M)$. The bulk permutation remains
uniform, so excluding the $o(M)$ trimmed labels from the two
outer neighbors costs $o(1)$. Adjacency has probability $1/(n-1)$
and the prescribed macro order conditional on adjacency has
probability $1/6!$.

The simplicity and exposure arguments of the joint-flank family
continue to apply. For fixed $M$, sufficiently small $\epsilon$
places each inserted bulk word near its original macro joint.
Only contacts between the two incident macro edges can arise
there, and the strict cone tests exclude them at the seven
occupied macro gaps. The bulk word meets those edges only at
its joins. Next take the tiny steps sufficiently small: inserting
a transverse singleton into a bulk run separates the two
parallel bulk edges at that joint, and previously disjoint
nonincident segments stay disjoint. This works simultaneously
for the finitely many selected orders. Finally a sufficiently
small closed perturbation preserves simplicity, the exposed
corner, and the strict signs used below. The depth and enclosing
triple estimates in the joint-flank family depend on its step
directions and remain $\Theta(\sqrt n)$ and $O(n^2)$, respectively.

On these orders the **cone-test** cut set is precisely
$\{s_1,s_2\}$. For each other nonbulk step, both neighbors
point near $-g$, so the signs against the successor and minus
the predecessor are opposite. A bulk step followed by another
bulk step has a cone in a narrow sector about $-g$, and minus
its predecessor lies outside that sector, whether the predecessor
is bulk or nonbulk. A bulk step followed by a nonbulk step has
a bulk predecessor by the spacing condition. In that case
$\det(b,v)$ and $\det(-z,v)$ have opposite signs for the bulk step
$b$, successor $v$ and predecessor $z$. All nonbulk directions
are separated from the two directions of the line through $g$.
The two remaining tests at $s_1,s_2$ hold by the strict cone
condition at the exposed corner.

For $s_1$ the only negative macro vertex in the relevant
transverse coordinate $y$ is $P_6=(-12,-2)$. For $s_2$ it is
$P_4=(2,10)$ in coordinate $-x$. The other vertices off the
respective axis have positive transverse coordinates, and bulk
steps in gaps abutting the zero endpoints approach or leave
those endpoints on the positive side. The closing perturbation
preserves these signs. Thus the first-return witness for $s_1$
omits just the bulk-and-tiny gap after $s_6$, while that for
$s_2$ omits just the gap after $s_4$. They overlap on all eight
macros and the other five gaps. The lower bounds on the gaps
ensure linear witness and overlap lengths; uniform compositions
do not force those proportions to concentrate at $6/7$ or $5/7$.

Consequently no pair of cone-test cuts on this subevent has a
positive separated gap product. This statement concerns that
cut rule. The finite checks also find additional supporting bulk
edges under the strengthened rule. Their presence does not
establish that the trimmed core contains no supporting pair.
The example leaves open a rank-dependent bound for the
contribution of clustered flanks.

## 4. Impact on the Five-Term Assembly and Resulting Exponent

The verified five-term assembly (`Rwd/TwoThirds.lean`, [008-two-thirds-formalization.md](008-two-thirds-formalization.md)) with $L = 1 + \ln n$ is
$$p(s) \le C \left[\frac{1}{n} + \underbrace{\frac{L^2}{k}}_{\text{Term 2}} + \underbrace{\left(\frac{k}{n}\right)^2 L^5}_{\text{Term 3}} + \underbrace{\frac{h}{n}}_{\text{Term 4}} + \underbrace{\frac{k}{n}\cdot \frac{L^5}{h}}_{\text{Term 5}}\right].$$

| Scenario | Term 4 | Term 3 | Optimal $(k, h)$ scaling | Resulting Bound |
| :--- | :--- | :--- | :--- | :--- |
| Verified (`TwoThirds.lean`) | $h/n$ | $(k/n)^2 L^5$ | $k \asymp n^{2/3}/L$, $h \asymp n^{1/3} L^2$ | $O(n^{-2/3} L^3)$ |
| Hypothetical Term 4' = $(h/n)^2$, Term 3 unchanged | $(h/n)^2$ | $(k/n)^2 L^5$ | $k \asymp n^{2/3}/L$, $h \asymp n^{5/9} L^{4/3}$ | $O(n^{-2/3} L^3)$ (locked) |
| Hypothetical Term 4' = $hk/n^2$, Term 3 unchanged | $hk/n^2$ | $(k/n)^2 L^5$ | $k \asymp n^{2/3}/L$, $h \asymp n^{1/2} L^{5/2}$ | $O(n^{-2/3} L^3)$ (locked) |
| Hypothetical Term 4' + Term 3' = $(k/n)^2$ on the whole empty-gap event | $(h/n)^2$ | $(k/n)^2$ | $k \asymp n^{2/3} L^{2/3}$ | $O(n^{-2/3} L^{4/3})$ (same power) |
| Hypothetical Term 4' = $(h/n)^2$, **Term 3 dropped** | $(h/n)^2$ | — | $k \asymp n^{4/5} L^{-4/5}$, $h \asymp n^{3/5} L^{7/5}$ | $O(n^{-4/5} L^{14/5})$ |
| Hypothetical Term 4' = $hk/n^2$, **Term 3 dropped** | $hk/n^2$ | — | $k \asymp n^{3/4} L^{-1/4}$, $h \asymp n^{1/2} L^{5/2}$ | $O(n^{-3/4} L^{9/4})$ |

**Conclusion on exponent:** Carrying any separated-return gain into the five-term assembly leaves the unconditional exponent **unchanged at $-2/3$**. Beating $-2/3$ requires **both**:
1. a non-`030` mechanism to bound adjacent/overlapping/long-return flagged corners (overcoming Theorem 2 on `015`-like lists), and
2. a polynomial gain over $(k/n)^2$ for Term 3 (adjacent empty gaps) or a sharper bound for Term 2 (marked supporting chords).

---

## 5. Reproducible Verification Summary

Running `python3 notes/scripts/separated-return-audit/run_audit_checks.py` runs three suites of exact integer/rational checks and one numerical exponent grid:
- **Test 1 (Exact fiber-wise $r = 2$ bound):** Exhaustive enumeration of all $(n-1)!$ cyclic orders on 31 random `IsGeneralPosition` lists ($n = 4, 5, 6, 7$) confirms both the original `030` rule and the strengthened supporting-edge rule on every residual fiber $\rho$, plus an explicit $n = 12$ minimal `NN` positive-gap fiber ($110$ completions, $g_1 = g_2 = 1$).
- **Test 2 (Linear-segment uniqueness):** 150 fixed linear segments ($m \in \{0, 1, 2, 3, 4\}$) tested across all exterior permutations confirm $\le 1$ valid slot per sign, including 2,906 empty-segment hits and 1,347 endpoint-slot hits.
- **Test 3 (Perturbed `015` obstruction):** Exact integer perturbed `015` lists at $n = 31, 47, 70$ across 20 random bulk permutations each confirm simplicity, exact exposure-free cut set $\{s_1, s_2\}$, overlapping long-return arcs ($|W_{s_1}|, |W_{s_2}| \approx \frac{6}{7}n$, $|W_{s_1} \cap W_{s_2}| \approx \frac{5}{7}n$), zero separated exposure-free pairs, and supporting edges only among bulk steps in the overlap for those samples.
- **Test 4 (Five-term optimization):** Grid optimization over $(k, h) = (n^a, n^b)$ confirms the exact exponents in the table above ($-2/3$ whenever Term 3 $= (k/n)^2$ is retained; $-4/5$ and $-3/4$ only when Term 3 is dropped).
