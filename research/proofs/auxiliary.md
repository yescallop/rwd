# Intermediate estimates and finite diagnostics

This is an archived research argument. Complete kernel proof obligations and the current manuscript scope are tracked in [the formalization queue](../FORMALIZATION.md).


This note verifies the earlier bounds in the [chronological log](../PROGRESS.md). Use the hypotheses, notation, supporting chord and independent roots from [the uniform-bound proof](uniform-bound.md). These estimates are valid separately; only the stronger cycle argument is needed for the final rate.

### Spacing of cyclic maxima

For $m\ge2$ real increments fix $0<k<m$. A start is successful if time $k$ is the unique maximum among the $m+1$ prefix heights, **including both endpoints**. Extend the uncentered heights to all integer indices by $F(j+m)=F(j)+T$, where $T$ is the total. Each successful peak $q$ strictly dominates the other heights in $[q-k,q+m-k]$. If the forward gap to the next peak were at most $l=\min(k,m-k)$, both peaks would lie in each other's windows, giving contradictory strict inequalities. Take cyclic gaps using the periodic extension, which adds the same $T$ to all heights in a window. Every gap is at least $l+1$, giving at most $\lfloor m/(l+1)\rfloor$ successful starts, also when there are zero or one. No zero-sum or distinct-increments assumption is needed.

The [geometry and spacing check](../explore.py) verifies all 63,972 pairs of ternary words and interior indices for lengths two through eight. Its maxima and chosen first witnesses are fixture data, not an assertion that the bound is always attained.

### The unweighted chord count

Conditional on a uniformly chosen $k$-subset, its cyclic order, and the cyclic order of the complement, a qualifying chord on a given side costs at most $1/[k(n-k)]$ in root choices. For $k\ge2$ the first cycle must contain an ordered adjacent marked pair. Averaging **before** choosing the required roots, its expected number of such pairs is $k d(d-1)/[n(n-1)]$: each of its $k$ directed edges contains a uniform ordered pair of distinct labels. This counts both directed edges at $k=2$. Sum the product over $n$ start slots, two sides and $2\le k<n$; then add the length-one contribution. The result is
$$
 p(s)\le[2d+2d(d-1)H_{n-2}]/(n-1).
$$
It gives uniform vanishing when $d=o(\sqrt{n/\log n})$.

### An independent, weaker barrier argument

For a uniform cyclic subarc of a permuted $m$-list, take its length uniformly in $0,\ldots,m-1$, independently of its start. If $r\ge1$ entries have magnitude at least $A>0$, the probability of hitting any prescribed interval of length $10A$ is at most $22\pi\sqrt{2/r}$. Indeed, first use a length uniform in $0,\ldots,m$. The resulting uniform-subset mixture is independent Bernoulli sampling conditional on a uniform $t\in(0,1)$, as follows by the beta integral. Take $h\ge r/2$ of the same sign; condition on the other inclusions and independently order these $h$ labels. At most eleven values of the binomial count fit in the interval. Use the atom bound from Section 3 of the uniform proof and integrate $[t(1-t)]^{-1/2}$ to get $\pi$. Excluding the full length costs at most a factor of two.

If the total satisfies $|T|\le2A$, call a root good when its prefix maximum is at most $A$. Conditional on a cyclic word with good fraction $f$, two independent uniform roots are both good with probability $f^2$. For distinct good roots, the forward sum $S$ and opposite sum $T-S$ are both at most $A$, so $|S|\le3A$; for coincident roots $S=0$. Their cyclic difference has uniform length as above. Thus $(\mathbb E f)^2\le \mathbb E f^2=O(r^{-1/2})$. The trivial probability bound covers $r=0$ and the empty list, giving $O((1+r)^{-1/4})$ in all cases.

In a $k$-cycle with $u$ marks, condition on adjacency of a specified pair and delete it. The rank argument of Section 4 of the uniform proof gives a per-pair barrier factor $O(i^{-1/4})$ at better rank $i$. Summing $2(u-i)$ choices per rank gives a marked-seam bound $C[u(u-1)]^{7/8}/(k-1)$, interpreted as zero for $u<2$. In detail the sum is $O(u^{7/4})$ and $u(u-1)\ge u^2/2$ for $u\ge2$. For the uniform $k$-subset let $U$ be its mark count. By concavity,
$$
\mathbb E[ (U(U-1))^{7/8}]\le
 \left(k(k-1)d(d-1)/[n(n-1)]\right)^{7/8}.
$$
After the two roots and the $2n$ choices of side and start, the term at $k\ge2$ is at most
$$
 Cn[d(d-1)/(n(n-1))]^{7/8}\,[k(k-1)]^{-1/8}/(n-k).
$$
The sum of the last two length factors is $O(n^{-1/4}(1+\log n))$. Up to $n/2$ use $1/(n-k)\le2/n$ and sum $O(k^{-1/4})$. Above $n/2$ use $[k(k-1)]^{-1/8}=O(n^{-1/4})$ and sum the harmonic terms. Adding the length-one term gives $2d/(n-1)+O(d^{7/4}(1+\log n)/n)$. At *actual* depth below $30\sqrt{n\log n}$ this yields $O(n^{-1/8}(1+\log n)^{15/8})$, while the base high-depth theorem handles the other inputs for $n\ge6$.

### Limits of two counting arguments

In the cyclic marked-seam problem let $2\le u\le k$, mark one increment $-(u-1)$ and $u-1$ increments $+1$, and take all other increments zero. The height reaches its maximum after the final $+1$ preceding the negative increment. It is a unique maximum with both incident steps marked exactly when that predecessor slot is marked. Its probability is $(u-1)/(k-1)$. Hence a bound for this isolated one-dimensional event cannot eliminate all mark dependence.

For the specific [integer fixture](../fixtures/fiber_results.json) every one of the 720 orders rooted at label zero is examined by closed-segment tests. There are 184 simple orders. The numbers with respectively four, five, six and seven simplicity-preserving adjacent contractions are 10, 48, 38 and 88. This disproves arbitrary-vertex contraction as a preservation rule. It does not assert a general lower bound on the number of valid contractions. The [check](../check_chords.py) also tests strict support and both marked endpoints directly on each order. Over the **entire** sample the numbers of candidate chords at lengths one through six are 720, 144, 108, 76, 80 and 94.
