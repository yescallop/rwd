# A uniform upper bound for the probability of a simple permuted walk

This is an archived research argument. Complete kernel proof obligations and the current manuscript scope are tracked in [the formalization queue](../FORMALIZATION.md).


Let $s_1,\ldots,s_n$ be labeled nonzero planar vectors of sum zero, with $n\ge3$. In a uniform permutation let $p(s)$ be the probability that the resulting continuous polygon is injective up to its final return to its starting point. Write $p^*(n)=\max_s p(s)$. The **depth** $d$ is the least *positive* number of vectors in an open half-plane bounded by a line through the origin, minimizing over oriented lines. Let $H_j=\sum_{i=1}^j1/i$. All logarithms are natural.

**Theorem.** For actual depth $d$, the following absolute constants suffice:
$$
p(s)\le\frac{2d+3.2\times10^8\,d(1+\log d)H_{n-2}}{n-1},
\qquad
p^*(n)\le 2\times10^{10}\,\frac{(1+\log n)^{5/2}}{\sqrt n}.
$$
In particular $p^*(n)\to0$. The constants are chosen for transparency. This rate does not settle the proposed upper bound $2/(n-1)$.

### 1. A supporting chord with marked ends

Choose the horizontal coordinate to be a functional attaining the depth, augmenting it to invertible linear coordinates. Mark the $d$ positive steps. For now suppose every other step is strictly leftward, the $n$ cyclic vertices of each walk have distinct abscissas, and no three of those vertices are collinear.

On the upper and lower chains of the convex hull of a simple polygon, at least one chain has no vertex whose incoming and outgoing polygon steps are both leftward. Here is a direct proof. An interior upper-chain vertex strictly maximizes some $y+cx$. If both incident steps are leftward, in coordinates $(x,y+cx)$ their signs are $(-,+)$ followed by $(-,-)$, a strictly positive turn. At a lower-chain minimum the signs reverse vertically and the turn is strictly negative. Both vertices are strictly convex vertices of the polygon: its bounded interior is contained in its convex hull, so at a strictly exposed vertex the interior occupies the smaller angle. In a Jordan polygon all strictly convex turns have the same sign, according to which side of the oriented boundary contains its interior. The two configurations cannot coexist. The leftmost and rightmost vertices have opposite horizontal signs on their two incident steps. This proves the assertion (also Lemma 6.4(3) of the [base paper](../../paper/rwd.tex)).

Traverse a chain with that property from left to right in *hull* order. The leftmost vertex has a marked outgoing polygon step; the rightmost has an unmarked one. Let $Q$ be the first vertex whose outgoing step is unmarked and $P$ its hull predecessor. The incoming step at $Q$ and the outgoing step at $P$ are marked. Every other vertex lies strictly on one side of $PQ$. Thus the *forward polygon arc* from $P$ to $Q$ starts and ends with a marked step. Its length $k$ may be one, in which case these are the same step.

Fix a start slot and $1\le k<n$ before drawing the permutation. Conditional on the first arc's label set $S$ and on both oriented cyclic orders, the two roots are independent uniforms on $k$ and $n-k$ slots. Indeed, ordered permutations on the two fixed disjoint label sets are independent uniforms, and each labeled cycle has as many linearizations as labels. The chord displacement $w=\sum_{i\in S}s_i$ is fixed. Project each step $v$ to $\det(w,v)$. Both arcs have projected sum zero. A supporting chord on a specified side requires all intermediate heights on *each* arc to be strictly on that side of its endpoints. A qualifying root must be the unique extremum of its cyclic vertex heights. Count the initial height once, omitting the duplicate final height. For length one the single root always satisfies the empty set of inequalities. Tied extrema on a longer arc allow no root on that side. Hence the two required roots cost at most $1/[k(n-k)]$ **after** imposing any cyclic condition on the first arc. A maximum and a minimum give the two choices of side.

### 2. The maximum of a permuted list

For a uniform linear ordering of fixed labeled real increments let $M$ be the maximum among all prefix sums, including times zero and the full length. For a uniform permutation of the same labels in **disjoint-cycle notation**, let $T_C$ be the sum in cycle $C$. Then $M$ and $\sum_C (T_C)_+$ have the same law (the finite Bohnenblust–Spitzer identity).

To prove it, first require distinct means for distinct nonempty subsets. For each cycle subtract its mean, then rotate to the unique maximum of its detrended cyclic heights. An equality of two heights would give a proper nonempty subarc with the cycle mean. In original coordinates the rotated graph lies strictly below its endpoint chord in the interior. Concatenate the rotated cycles in decreasing order of mean. Their chords form the least concave majorant: the broken line is concave, and any concave majorant lies above it by interpolation between the join vertices. Its faces recover the cycles, and conversely splitting any linear word at its majorant faces gives the inverse. The maximum is reached at the join after the positive-slope faces, with time zero allowed. To remove genericity, avoid the finitely many proper mean-equality hyperplanes by an arbitrarily small perturbation in the space of lists. Both statistics are continuous on each of finitely many permutations. Equality of expectations of every bounded continuous test function passes to the limit, including for atoms or ties. The empty list has both statistics zero.

### 3. A barrier bound with constants

Fix $A>0$. For every list with $h$ designated same-sign entries of magnitude at least $A$, let $G$ be the event that *all* cycle sums of a uniform permutation belong to $[-3A,3A]$. We show
$$
\Pr(G)\le 2\times10^7/(1+h)
$$
uniformly in the length, other entries, and total. The intermediate recursion is uniform in these quantities, which matters when applied to the random remaining list.

For $h\ge2$, fix one designated pivot in a list of size $m$. Each particular set of $l$ companions occurs in its cycle with probability $l!(m-1-l)!/m!$, by counting cycles and complement permutations. Conditional on the set, the remaining permutation is uniform. Equivalently draw $t$ uniformly on $(0,1)$ and include each other label independently with probability $t$; the beta integral gives that same set probability. In this equivalent experiment draw the remaining permutation independently given the set.

Put $L=h-1$, $x=L(1-t)$. Conditional on $t$, the number $H$ of designated labels left outside has binomial mean $x$, and $\Pr(H<x/2)\le e^{-x/8}$ since $\mathbb E[2^{-H}]=(1-(1-t)/2)^L\le e^{-x/2}$ and Markov's inequality gives $e^{-(1-\log2)x/2}\le e^{-x/8}$. Independently order the $L$ nonpivot designated labels and include their first $B$, where $B\sim\mathrm{Bin}(L,t)$. Conditional also on that order and the other inclusions, the cycle sum moves monotonically by at least $A$ per increase in $B$. At most seven possible values fit in the closed interval of length $6A$. Each binomial atom is bounded by $1/\sqrt{Lt(1-t)}$: Fourier inversion bounds it by the average on $[-\pi,\pi]$ of $|1-t+t e^{i\theta}|^L$. Using $1-y\le e^{-y}$ on the squared modulus and $\sin(|\theta|/2)\ge |\theta|/\pi$, the Gaussian integral gives $\sqrt{\pi/8}/\sqrt{Lt(1-t)}$. The conditional probability that the pivot sum qualifies is therefore at most $\min(1,7/\sqrt{tx})$.

Suppose $K(1+h)^{-a}$ is an available uniform bound for $G$; start with $(a,K)=(0,1)$. On $H\ge x/2$ the conditional remaining probability is at most $2^a K(1+x)^{-a}$. Allow the complementary bad-count event in full. Integrating the two bounds gives
$$
\Pr(G)\le \frac8L+
 14\,4^a K L^{-a-1/2}
 +\frac{14\,2^a K}{L}\int_0^L(1+x)^{-a-1/2}\,dx. \tag{1}
$$
Indeed $\int e^{-x/8}dt\le8/L$. For $t\le1/2$ use $x\ge L/2$ and integrate $t^{-1/2}$. For $t\ge1/2$ the pivot-sum bound is at most $14/\sqrt{1+x}$, then substitute $dt=-dx/L$. The two events involving $H$ and the pivot sum need not be independent. The argument conditions on the entire exposed set before bounding the remaining probability.

Here are explicit applications of (1), using $h+1\le3L$ for $h\ge2$.

| Input $(a,K)$ | Upper bound from (1) | Valid next $(a,K)$ |
|---|---|---|
| $(0,1)$ | $50/\sqrt L$ | $(1/2,100)$ |
| $(1/2,100)$ | $(2808+2000\log(1+L))/L$ | $(3/4,40000)$ |
| $(3/4,40000)$ | $5.5\times10^6/L$ | $(1,2\times10^7)$ |

The middle conversion uses $\log(1+L)\le5L^{1/4}$ for $L\ge1$. In the final row the integral is at most four. Each new constant covers $h=0,1$ by the probability bound one, so each iteration applies to lists of *all* sizes.

Now suppose the total $T$ satisfies $|T|\le2A$, and $r$ entries have magnitude at least $A$. In the cycle representation the event $M\le A$ corresponds in probability to total positive parts at most $A$. The total absolute negative parts then equal the total positive parts minus $T$, at most $3A$. Thus every cycle sum is in $[-3A,3A]$. At least $\lceil r/2\rceil$ large entries share a sign. We obtain the barrier estimate
$$
\Pr(M\le A)\le \frac{4\times10^7}{1+r}. \tag{2}
$$
It also covers $r=0$ and the empty remaining list.

### 4. Endpoint pairs and the depth split

Fix the first arc's label set, of size $k\ge2$, with $u$ marks. Rank its marks by decreasing absolute projected increment, breaking ties by label. In its uniform cycle a specified ordered pair $(i,j)$ of marks is adjacent in that order with probability $1/(k-1)$. Conditional on adjacency, rotate to put $i,j$ first. The remaining $k-2$ labels form an **unconditioned uniform linear order**. For the seam between $i$ and $j$ to be a strict maximum, their signs must be positive then negative. The remaining prefixes must be strictly below $-z_j$, where $z$ denotes projected increment. Put $A=\max(|z_i|,|z_j|)$. If either endpoint increment is zero the strict event is impossible. Otherwise $M\le A$ is necessary and the remaining total has magnitude at most $2A$. At least $b-1$ remaining entries have magnitude at least $A$, where $b$ is the better rank. This is still true at tied magnitudes. Negating all increments treats a minimum.

For every $b$ there are $2(u-b)$ ordered pairs with better rank $b$. By (2) and a union bound, the chance that the cycle has a qualifying marked seam for the specified side is at most
$$
\frac{8\times10^7}{k-1}\sum_{b=1}^{u-1}\frac{u-b}{b}
\le \frac{8\times10^7}{k-1}u(1+\log d).
$$
The sum is empty for $u<2$, and $k=2$ has an empty remaining order. This condition concerns the *unrooted* cycle. Only now impose the independent root factors of Section 1.

At length one the sole step must be marked, of probability $d/n$. Summing over $n$ start slots and two sides gives $2d/(n-1)$. For each $2\le k<n$, the random subset has mean mark count $kd/n$. Multiplying by $2n/[k(n-k)]$ gives a contribution at most $1.6\times10^8 d(1+\log d)/[(k-1)(n-k)]$. The sum of the reciprocal factors is $2H_{n-2}/(n-1)$. This proves the depth bound under the generic assumptions.

For an arbitrary admissible list, simple labeled orders persist under a sufficiently small zero-sum perturbation. Nonadjacent compact edges have positive separation, and adjacent nonzero edges continue to avoid backtracking unless they become collinear and opposite, a closed condition locally. Intersect these neighborhoods over the finitely many successful orders. In the chosen coordinates first move each zero horizontal component a small amount to the left and balance their total change in one positive component. Now all signs are strict. Within this open neighborhood in the zero-sum space avoid the finitely many hyperplanes of zero proper-subset abscissa and the determinant zeros of sums of two nonempty disjoint subsets with nonempty complement. Each latter polynomial is nonzero: assign the first two block sums to independent vectors and balance in the third. This gives distinct abscissas and forbids three collinear cyclic vertices, by taking the arcs between them. The perturbed list retains all original successes and the same $d$ marked labels; its *minimum* depth need not be $d$. The counting proof used only those labels. A collinear closed walk in any case backtracks and has success probability zero.

Finally use the [base paper, Theorem 6.3(3)](../../paper/rwd.tex): for $n\ge6$ any list of depth at least $30\sqrt{n\log n}$ satisfies $p(s)\le2/(n-1)$. Apply this criterion to the **actual minimum depth of the original list**. Otherwise use the depth bound with $d\le30\sqrt{n\log n}$, $d\le n$ and $H_{n-2}\le1+\log n$. Since $n/(n-1)\le3/2$, the stated uniform constant suffices. The cases $3\le n<6$ obey it directly from $p(s)\le1$. This completes the proof.
