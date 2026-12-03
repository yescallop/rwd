# Keeping the horizontal extrema in triple contraction

Status: PROVED-INFORMAL. See the [independent verification](../2026-12-04/002-triple-sparse-structure.md#proposition-2-independent-audit-of-range-retaining-triple-contraction-025).

 Let $s$ be any closed planar list of length $n$ and
closed half-plane depth at most $d$, with $d\ge3$. Write $B$ for its
number of unordered triples strictly enclosing the origin in their
two-dimensional interior, $q=B/\binom n3$, and $F(d)=d(3+\ln(d(d-1)))$.
For any integer $t\ge0$ with $10t<n$, write $N=n-2t$. Then for $n\ge3$
\[
 p(s)\le {1\over 1-10t/n}\,
       \min\left(1,{2F(d)\over N-1}\right)e^{-65tq/324}.              \tag{1}
\]
In particular, for $n\ge24$ the conjectured upper bound holds if
\[
              {B\over(n-1)(n-2)}\ \ge\ 20\ln(12F(d)).                \tag{2}
\]
This is a sufficient all-length regime determined by the directions.
For a fixed eligible depth it requires $O_d(n^2)$ triples even when
$n$ grows arbitrarily large.

## Proof

In general position use an open half-plane marking with at most $d$
positive horizontal steps and with no zero horizontal proper subset
sums. Fix a simple cycle and a supporting chord with positive first
and last steps whose complementary arc contains every convex hull
vertex. In particular the complementary arc visits the leftmost and
rightmost vertices. These are the trunk's hull-carrying chord and its
horizontal extrema. [Hull and range count](../2026-12-02/020-marked-maximum-gap-swap.md)

Generate a uniform cycle by taking a uniform unordered partition into
$t$ triples and $n-3t$ singletons, a uniform cyclic order of the units,
and independent uniform internal orders. Given the expanded cycle the
decoration is rotation-invariant. Each specified step has probability
$3t/n$ of lying in a triple. Each specified **vertex** has probability
$2t/n$ of being internal to a triple, because exactly $2t$ vertex
positions are erased. The union bound retains both designated steps as
singletons and both extrema as vertices with probability at least
$1-10t/n$. The choice of all four witnesses precedes the decoration.
[Triple contraction](../2026-12-02/007-disjoint-triples-and-supporting-chords.md)

After replacing triples by their sums, the strict chord survives and its
ends are positive unit steps. The retained complementary arc has the
full horizontal span of the contracted list, since it still includes
both original extrema. Mark *all* positive units. There are at most $d$,
as each contains a distinct original positive label. If $T'$ is the sum
of their horizontal increments, some unit has horizontal width at least
$T'/d$. Thus the complement of the chord has absolute horizontal mass
at least $T'/d$. This step uses the contracted mass, which depends only
on the unordered partition.

Conditional on the partition, the probability of a strict marked-end
chord with this complement mass condition in the uniform unit cycle is
at most $2F(d)/(N-1)$. Specifically, the counting proof of the fixed-depth
estimate in Section 4 of the hull and range note above uses precisely
these three tests. Conditional on one mark in the first arc, the mass of
the complementary $j$-subset has mean at most $2T'j/(N-1)$. Markov gives
the multiplier $\min(1,2dj/(N-1))$ in that proof. Its singleton and
longer-arc sums then give the displayed constant for any order meeting
the tests. This application to the unit cycle requires no assumption
that contracting a simple polygon preserves simplicity.

The internal orders of the triples are independent of the unit cycle.
With $Y$ enclosing triples in the partition, their probability of all
avoiding a local crossing is at most $(2/3)^Y$. The trunk's disjoint-triple
size-bias bound gives $\mathbb E(2/3)^Y\le e^{-65tq/324}$. Combining
the two tests and dividing by the retention probability proves (1).
Closed general-position perturbation preserves every original simple
order, can keep the positive count at most $d$, and preserves all $B$
strict enclosing triples. Collinear lists have zero simple probability.

Take $t=\lfloor n/12\rfloor\ge n/24$. Retention is at least $1/6$ and
$N-1\ge(n-1)/2$. The exponent $65tq/324$ is at least
$(65/1296) B/((n-1)(n-2))$, with $65/1296>1/20$.
Hence $p(s)\le24F(d)e^{-B/(20(n-1)(n-2))}/(n-1)$, giving (2).

For a concrete open-band family, fix $d=2000$ and any $n\ge10d$.
Put $d$ directions near the upward vertical and the other $m=n-d$ in
two narrow downward cones centered at $(1,-1),(-1,-1)$ with populations
$\lfloor m/2\rfloor,\lceil m/2\rceil$. Take the cones sufficiently narrow
that every triple with one direction from each encloses the origin.
Then $B\ge d\lfloor m/2\rfloor\lceil m/2\rceil$, giving
$B/((n-1)(n-2))>400$, whereas $20\ln(12F(d))<270$. Disjoint triples
and the vertical functional give exact depth $d$. Positive lengths
giving closure exist, for example by starting with the three indicated
rays and balancing their total vectors, then perturbing in the space of
closed lists. Every closed list in these cones obeys the bound, for any
individual lengths. For arbitrarily large $n$ this depth lies below the
trunk's high-depth threshold.
