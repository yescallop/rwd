# Literature bridges for joint persistence and three-ray counting

Status: REVIEW (Gemini 4 Neon, independently audited). The same-direction
product bound below is PROVED-INFORMAL. The fixtures are exact finite
checks. The proposed extensions of the asymptotic and three-ray bounds
remain open.

The handoff was based on commit 9667756f509378d6c5c994a8f4e32ec4319b70c7.
Run the [exact checker](../scripts/literature-bridges/test_leads.py) with
`python3 notes/scripts/literature-bridges/test_leads.py`.

## Exchangeable bridges and hull events

Kabluchko, Vysotsky and Zaporozhets (KVZ), Theorem 2.1 and Remarks
2.2–2.4, cover a collection of zero-sum planar bridges with lengths
$m_1,\ldots,m_r\ge2$. The joint law must be invariant under independent
permutations of the increments **within** every bridge. The bridges
themselves can be dependent. If $H$ is the convex hull of all their proper
noninitial partial sums, then
\[
 \Pr(0\notin H)\le \frac{2\sum_j H_{m_j-1}}{\prod_j m_j},
 \qquad H_\ell=\sum_{i=1}^\ell 1/i.
\]
There is equality under their general-position condition that any two
partial sums in the combined list are linearly independent almost
surely. This is the coefficient of $t$ in
$\prod_j\prod_{i=1}^{m_j-1}(t+i)$ after division by half the product
of the $m_j!$. The bound refers to one strict separating direction for
the joint hull. [KVZ, Thm. 2.1 and Remarks 2.2–2.4](https://arxiv.org/html/1612.00249#S2.SS2)

Two translations clarify the limits of this result.

- For a chord between two fixed indices, condition on the label sets
  of the two arcs. Their sum vectors determine the chord, and projection
  onto the common normal line gives two scalar zero-sum bridges. The
  internal permutations still act independently. The one-dimensional
  coefficient is the constant term, giving the strict supporting-chord
  bound $2/(m_1m_2)$ already used in the project. [KVZ, proof of Thm. 1.11](https://arxiv.org/html/1612.00249#S4)
- For a protected corner the pinned block cannot be permuted with the
  residual blocks. Even if centering gives a zero-sum exchangeable
  residual bridge, the required exposure has a positive buffer. A
  bridge whose sum of increment norms is below the buffer satisfies
  that buffered event for every order, by the triangle inequality.
  The zero-buffer formula alone therefore gives no buffered bound
  uniform over scale. Stopping at a first return also generally destroys
  permutation symmetry inside the stopped arc. [Protected-corner assembly](008-two-thirds-formalization.md) · [Separated first-return draft](../2026-12-03/030-separated-return-cuts.md)

For a single planar bridge in general position, KVZ gives marginal
probabilities $2H_{n-1}/n$ for a designated hull vertex and
$2/(m(n-m))$ for the chord from time $0$ to time $m$ to be a hull edge.
This general position condition, $(\mathrm{GP}')$, requires the two
proper partial sums at any two times to be linearly independent almost
surely. The expected number of hull vertices is $2H_{n-1}$. The
checker enumerates all $6!$ labeled orders for three different lists
satisfying $(\mathrm{GP}')$. At $m=3$ each has marginal vertex
probability $137/180$ and edge probability $2/9$, while their
probabilities that **both** designated times are hull vertices are
$26/45$, $49/90$, and $103/180$. In particular a pair-vertex identity
depending only on the time separation cannot hold in this class.
[KVZ, Thm. 1.11 and Remarks 1.12–1.13](https://arxiv.org/html/1612.00249#S1.SS4)

### Conditional effect on the five-term estimate

Write $L=1+\ln n$. The verified estimate has terms
\[
 n^{-1},\quad L^2/k,\quad (k/n)^2 L^5,\quad h/n,\quad (k/n)L^5/h.
\]
In a limiting model with zero tail displacements, the core bridge's
hull is independent of the tail composition. Under the uniform weak
composition of $n-k$ labels into $k$ slots, two designated slots are
empty with probability $(k-1)(k-2)/((n-1)(n-2))$ for $k\ge3$.
The expected number of core hull vertices with two empty neighbors is
therefore $2H_{k-1}$ times this probability in that model. This
calculation concerns the hull statistic, whose realization as an event
in the full estimate would require a separate argument.

The following substitutions are hypothetical. With the empty-gap term
replaced by $(k/n)^2 L$, minimizing over $h$ leaves
$\sqrt{k}L^{5/2}/n$ from the last two terms. Balancing this against
$L^2/k$ gives $k\asymp n^{2/3}L^{-1/3}$ and an overall bound of order
$n^{-2/3}L^{7/3}$. If the last term also improves to $(k/n)L/h$,
its balance with $h/n$ leaves $\sqrt{kL}/n$. Now balancing the chord and
empty-gap terms gives $k\asymp n^{2/3}L^{1/3}$ and an overall bound of
order $n^{-2/3}L^{5/3}$. In either case the square of the chord term
times the model empty-gap term is $L^5/n^2$. A power gain through
this balance needs a stronger estimate on those events or a count
that treats them jointly. [Verified assembly](008-two-thirds-formalization.md#what-the-five-term-estimate-leaves-open)

## Same-direction product bound for fixed arcs

Let $(X_1,\ldots,X_n)$ be a uniformly permuted fixed list of real numbers,
for example projections of the planar steps onto one fixed direction.
For pairwise disjoint fixed intervals $I_j=[a_j,b_j]$ and real buffers
$\beta_j$, let $E_j$ be the event that every prefix of $I_j$ has sum at
least $-\beta_j$. Then $\Pr(\bigcap_j E_j)\le\prod_j\Pr(E_j)$.

The indicator of each $E_j$ is coordinatewise increasing on the
positions of its own interval. Negative association for a uniformly
permuted list gives the result by induction, since a product of
nonnegative increasing indicators on disjoint sets is increasing.
Closure and general position are unnecessary. Joag-Dev and Proschan
give negative association of permutation distributions in Theorem
2.11. The citation was available through the abstract and corroborating
citations. The following argument verifies the needed statement
directly. [Joag-Dev and Proschan](https://doi.org/10.1214/aos/1176346079)

Sort the list by value, giving ties distinct ranks, and let $S$ be the
unordered set of ranks assigned to positions in the first test. Given
$S$, the ranks on those positions and on their complement are independently
uniformly ordered. The conditional mean of the first increasing test
increases coordinatewise with the sorted $S$. For an increasing test
on disjoint positions the conditional mean decreases, since the
sorted complement decreases coordinatewise as the sorted $S$
increases. This follows by counting ranks below each threshold. In
both comparisons one can use the same permutation of the sorted ranks
within the relevant block.

The sorted uniform size-$q$ subset of $[N]$ is positively associated.
Induct on $q$ and condition on its maximum $m$. The remaining subset is
uniform of size $q-1$ in $[m-1]$, so the conditional covariance of two
increasing tests is nonnegative. Their conditional means increase
with $m$. To couple uniform size-$j$ subsets on successive ground sets,
keep the old sample with probability $1-j/(N+1)$ and otherwise replace
a uniformly chosen sampled element by $N+1$. The enlarged sample is
uniform, as follows by separating samples which contain the new
element from those which omit it, and its order statistics can only
increase. The covariance of two increasing functions of the single
maximum is nonnegative, by comparing two independent copies of the
maximum. This proves the induction, starting with the empty sample.
Applying positive association to the first conditional mean and the
negative of the second proves the required negative association.

The same proof allows fixed directions $u_j$ which induce a common
weak ordering of the labels: choose one rank ordering along which every
projection $\langle u_j,s_i\rangle$ is nondecreasing. Each prefix test
is then increasing in these common ranks. This gives a product bound
within a fixed region of directions that share an ordering. Applying
it to adaptive directions would require controlling the choice of
region, and adding a return constraint can still break monotonicity.

Exact examples delimit this application. In each row the joint
probability is strictly larger than the product of the marginals.
The third fixture spans the plane and satisfies $(\mathrm{GP}')$.

| Change to the events | Joint | Product |
| --- | ---: | ---: |
| Opposite signs in one projection | $53/180$ | $9/50$ |
| Nonnegative prefixes and an upper cap on the terminal sum | $1/90$ | $1/100$ |
| Positive prefixes in two distinct planar directions | $1/6$ | $3/40$ |

## Switching and cyclic rooting in the three-ray model

Fulmek's cylindrical path formulas build on Lindström–Gessel–Viennot
switching of tails at graph vertices with fixed source and sink sets.
In the three-ray setting the $B,C$ portions become monotone paths in
the longitudinal coordinate, but this representation does not make
switching preserve the isolated-$B$ stratum or the pairing specified by
the $A$ connectors. Two exact checks make the obstruction concrete.
[Fulmek, Thms. 3 and 6](https://arxiv.org/pdf/math/0311331)

- On a gain cycle of the [three-run witness](014-forward-return-orbit-transitions.md#4-exact-falsification-of-the-unrestricted-forward-return-bound),
  the interiors of $b_0$ and $A_1$ meet at fraction
  $28989551/31151899$ of $b_0$. The checker verifies both coordinates.
  Cutting at such a point would split a labeled increment.
- Even at a common vertex, consider the closed $(3,3,5)$ walk with ray
  totals $10$. Its three $B,C$ paths in cyclic order are
  $C_3 B_2 C_2$, $C_1 B_1 C_1$, and $C_3 B_7$, with subscripts
  denoting lengths. They are preceded by $A$-steps of lengths $6,3,1$,
  respectively. In the usual $(x,y)$ coordinates the first two paths
  meet at $(-6,-3)$ after one and two steps, respectively. Switching
  there gives the second path $C_1 B_1 B_2 C_2$, which leaves the
  isolated-$B$ stratum.

The same three-run witness also tests cyclic rooting at the highest
transverse gap. Of the 30 possible records consisting of a root and
two empty gaps, 24 occur once, three twice and three never. Forgetting
which among the three gaps is the root gives multiplicities $2,3,4$
on three, four, and three records, respectively. Thus unique rooting
does not imply uniform allocation to gap records. On the four-run
slice, the coupled masks in [the 720-word relaxation](015-four-run-pooled-count.md)
are another way to retain information lost by counting marginal
extrema. The [homotopy audit](017-four-run-homotopy-and-branching.md)
isolates the remaining positive jump types of the total relaxation.
The literature check supplies no general bound on their cumulative
gains.

## Other sources from the search

The handoff also examined single-bridge and random-walk absorption,
expected counts of non-absorbing tuples, and face probabilities for
positive hulls. These provide related statistics, while the transfer
to jointly buffered or stopped arcs remains open.
[KVZ on Weyl chambers](https://arxiv.org/abs/1510.04073) ·
[Vysotsky–Zaporozhets, Thms. 3–4](https://arxiv.org/abs/1506.07827) ·
[KVZ, multidimensional arcsine law, Thm. 1.8](https://arxiv.org/abs/1610.02861) ·
[Godland–Kabluchko, Thms. 2.1–2.2](https://arxiv.org/abs/2104.05542)

The handoff used abstracts or standard statements for supporting leads
on the cyclic-shift transform, stationary ballot laws and cylindric
partitions. No transfer in this note depends on those results.
[Bertoin–Chaumont–Pitman](https://doi.org/10.1214/ECP.v8-1096) ·
[Kallenberg](https://doi.org/10.1214/aop/1022874825) ·
[Gessel–Krattenthaler](https://www.mat.univie.ac.at/~kratt/artikel/cylindri.html)
