# Multiplying the hull bound by crossings across random gaps

**PROVED-INFORMAL.** Fix any closed list of depth at most \(d\) and any
deterministic set of \(k\ge24\) core labels among its \(n\) labels. Interleave
the other labels in the \(k\) gaps of a uniform core cycle. The gap lengths
form a uniform weak composition of \(n-k\), independently filled by a uniform
linear permutation. For a nonempty gap word \(w\) of displacement \(W\), let
\(q(w)\) be the fraction of unordered distinct core pairs \(u,v\) with
\[
    \det(u,v)\ne0,\qquad -W=au+bv,\qquad 0<a,b<1 .
\]
Set \(q(\varnothing)=0\) and \(D=\sum_w q(w)\), counting all \(k\) slots.
Then
\[
 p(s)\le { (12+24H_{n-2})d\over n}\,
                      \mathbb E\exp(-D/96).                         \tag{1}
\]
Thus even a small polynomial suppression from gap crossings multiplies the
low-depth hull bound. The estimate uses arbitrary step lengths, gap sizes,
and core directions.

**Contraction.** Work first in general position. Choose uniformly a matching
of \(t=\lfloor k/12\rfloor\) edges of the core cycle, independently of its labels
and gap words given the slots. Contract each matched pair *together with its
whole intervening word* to its vector sum. Record the two original labels and
the word for each such unit, including their internal order.

Conditional on these units as an unordered collection, the contracted list is
in uniform cyclic order. To see this, start with a uniform labeled core cycle
decorated by the matching. Shrinking the pairs gives a bijection with an
unordered partition of the core into pairs and singletons, a cyclic order of
these units, and an order inside each pair. Each decorated cycle has equal
probability since every labeled cycle has the same number of matchings.
Independently, the original gap composition and label permutation give equal
probability to every assignment of words to the original gaps. After fixing
the internal words of the pairs, the remaining words therefore fill the
remaining unit gaps uniformly. This is exactly a uniform interleaving of the
remaining individual labels in the uniform unit cycle. The resulting length
is \(N=n-t-\sum_{\rm matched}|w|\).

On each simple cycle fix a supporting chord with both ends marked by a
minimizing positive half-plane, using the trunk hull lemma. The designated
steps are the outgoing step at the start and the incoming step at the end.
Conditional on the entire original cycle, each core step belongs to a pair
with probability \(2t/k\), and each other step lies in a matched gap with
probability \(t/k\), by rotation symmetry of the matching. Also
\(\mathbb E(n-N)=nt/k\) under this same conditioning. A union bound and
Markov's inequality show that both designated steps remain singletons and
\(N\ge n/2\) with probability at least \(1-6t/k\ge1/2\). The endpoints of
the chord survive and all retained vertices are original vertices.

A hit at a matched nonempty word forces a proper crossing, since
\(-au=W+bv\) in coordinates based at the end of \(u\). Thus simplicity
requires zero matched hits. Conditional on the recorded units, this last
event and \(N\) are already determined. Mark just the surviving singleton
labels from the original marking. For \(N\ge n/2\) the probability of a
strict supporting chord with both ends marked is bounded by
\[
      { (2+4H_{N-2})d\over N-1}\le{(6+12H_{n-2})d\over n}.
\]
General position passes to the unit list by taking disjoint unions of labels.
Averaging and paying the factor two for retention leaves the right side of
(1) with the probability of zero matched hits in place of its expectation.
This applies the chord count to the remaining unit order after the potential
crossings have already been exposed. [Marked-chord count](2026-12-02-marked-maximum-gap-swap.md)

**Zero-hit estimate.** Condition instead on the unordered multiset of gap
words, giving each occurrence a distinct tag, and on the slot matching.
The words occupy the slots by a uniform permutation. Independently the core
labels fill their slots by a uniform permutation (use a uniform random root
of the core cycle). Each of the \(t\) matched gaps has hit probability
\(D/k\). Let \(X\) count hits and put \(\mu=tD/k\). If \(\mu>0\), choose a
matched gap uniformly and draw a uniform hitting triple consisting of a
tagged word and an ordered core pair from the product population, conditional
on a hit. Force the tag into the chosen gap by one swap, and the two labels
into its endpoints by two successive swaps. After each forced placement the
unforced entries are uniform by equal preimage counts. Thus the resulting
\(X'\) satisfies \(\mathbb E[X f(X)]=\mu\mathbb E[f(X')]\). At most the
target and three other matched gaps can gain hits, since the matched pairs
are disjoint. Hence \(X'\le X+4\). For \(L(z)=\mathbb E e^{-zX}\) this gives
\(-L'(z)/L(z)\ge\mu e^{-4z}\). Integration from zero to infinity yields
\(\Pr(X=0)\le e^{-\mu/4}\), also valid for \(\mu=0\). Now \(t\ge k/24\).
Averaging over the words proves (1).

For a spanning degenerate list the trunk's closed perturbation can preserve
all originally simple orders and keep depth at most \(d\). All hits in the
definition use strict interior coefficients and nonzero determinant. Their
finitely many inequalities persist under the same sufficiently small
perturbation, so \(D\) can only increase for each tagged word assignment.
A collinear closed list has zero simple fraction. This proves (1) for all
lists. [Earlier random-gap estimate](2026-12-02-lacunary-crossings.md)
