# Disjoint triples, supporting chords, and the square-root window obstruction

**Proved informally.** All orders are uniform oriented cycles of distinct
labels. The estimates below have finite counting proofs and await Lean formalization.

Let \(s\) be a closed list of \(n\ge3\) nonzero planar steps, with simple fraction
\(p(s)\). For a spanning list let \(d\) be its exact closed Tukey depth, the
minimum number of strictly positive steps over nonzero linear functionals.
We obtain the unconditional estimate
\[
             p^*(n)\le 5\cdot10^9(1+\ln n)^2/\sqrt n.                    \tag{1}
\]
The gain over the trunk bound is a factor of order \(\sqrt{\ln n}\). For
\(n\ge4\) we also obtain
\[
 p(s)\le \exp\!\left(-\frac{65\,d(d+1)}{972(n-1)}\right).
                                                                            \tag{2}
\]
In particular \(d\ge4\sqrt{n\ln n}\) suffices for \(p(s)\le2/(n-1)\).

There is an obstruction at the remaining power of \(n\). For every fixed
\(B>0\), there are general-position lists of depth \(d\sim\sqrt n\) on which
a fraction at least \((e^{-4-4B}/2-o(1))/\sqrt n\) of all orders simultaneously
have a strictly supporting marked **edge**, turning number \(+1\), a simple
complementary open chain after one fixed edge is removed, and simple cyclic
windows of every length up to \(\lfloor B d\rfloor\). Every order counted in
this lower bound has exactly two proper crossings. Section 3 gives a tradeoff
for longer windows as well.

## 1. A finite avoidance estimate for disjoint triples

Let \(q\) be the fraction of unordered label triples that are bad in the sense
of `Rwd.HighDepth` (they positively span the plane or contain an opposite pair).
Two facts from the trunk's bad-triple lemma give
\[
 q\ge \frac{d(d+1)}{(n-1)(n-2)},\qquad
 \Pr(\text{bad ordering}\mid\text{bad triple})\ge1/3.
\]
Indeed each step has at least \(d\) steps strictly to its left. For \(n\ge4\)
a bad ordering of three consecutive steps prevents simplicity, including at a
determinant tie.

Draw \(t\le\lfloor n/3\rfloor\) disjoint triples uniformly, and let \(Y\)
count the bad triples among them. Conditional on these unordered triples,
uniformly order each one independently. The chance of avoiding a bad ordering
in every triple is at most \(\mathbb E[(2/3)^Y]\), where the expectation includes
the draw of the triples. We claim
\[
             \mathbb E[(2/3)^Y]\le \exp(-65tq/324).                       \tag{3}
\]
To see this, draw the triples from fixed disjoint sets of three slots of a
uniform permutation. For \(tq>0\), choose one of the \(t\) triples of slots
uniformly. Independently draw an unordered bad triple uniformly and permute
its labels uniformly over all six orders.
Force those labels into the chosen slots by three successive swaps. Conditional
on the forced labels the other slots are uniform. At each swap, deleting the
filled slot leaves a uniform permutation of the remaining labels, since every
result has the same number of preimages. The new count \(Y'\) therefore has
the mixture of the conditional laws of \(Y\) given a hit at the chosen triple.
In particular \(\mathbb E[Y f(Y)]=tq\,\mathbb E f(Y')\). Only the target
triple and at most three other triples can change, so \(Y'\le Y+4\). With
\(L(v)=\mathbb E e^{-vY}\) this gives
\[
              -L'(v)\ge tq\,e^{-4v}L(v)\qquad(v\ge0).
\]
Integrate from zero to \(\ln(3/2)\), using
\((1-(2/3)^4)/4=65/324\). This also proves (3) when \(tq=0\) by direct
substitution. The swap argument adapts the gap-hit coupling in the
[lacunary crossings note](2026-12-02-lacunary-crossings.md).

Taking consecutive triples in a uniform order and using
\(t=\lfloor n/3\rfloor\ge(n-2)/3\) proves (2). More precisely the exact
conjectured upper bound follows whenever
\(d(d+1)\ge(972/65)(n-1)\ln((n-1)/2)\).

## 2. Multiplying the chord and triple bounds

For \(N\ge3\) and \(d\ge1\) write
\[
 A(N,d)=\frac{2d+3.2\cdot10^8\,d(1+\ln d)H_{N-2}}{N-1}.
\]
For \(0\le 6t<n\), \(N=n-2t\), and \(n\ge4\), we have
\[
       p(s)\le \frac{\min(1,A(N,d))}{1-6t/n}\,e^{-65tq/324}             \tag{4}
\]
in general position. The same bound with \(q\) replaced by its depth lower
bound holds for every spanning list.

In general position no two steps are parallel. A minimizing normal can be
rotated slightly to move any single boundary step to the negative side.
Choose the first coordinate within this open set of witnesses and the
second independently, avoiding zeros on the finitely many proper nonempty
subset sums for both coordinates. Mark the positive steps.
Form a uniform partition into \(t\) unordered triples and
\(n-3t\) singletons. Independently choose a uniform cyclic order of the \(N\)
units and a uniform internal order of each triple. Expansion produces a
uniform labeled cycle by relabeling symmetry. Conditional on the expanded
cycle, any specified step has probability \(3t/n\) of being in a triple.
For instance, rotate the expanded cycle to a uniform root. Conditional on
the pattern of unit lengths the linear label order is uniform by relabeling,
and the pattern covers exactly \(3t\) of the \(n\) slots by triples.

For each simple cycle select a supporting chord as in
`exists_supporting_chord_marked_ends`. Its first outgoing and last incoming
steps are marked and all other vertices lie strictly on one side. With
conditional probability at least \(1-6t/n\) both designated steps are
singletons, by the union bound. This includes the case of a single marked
edge. Replace every triple by its sum. On the event just described, both
endpoints survive and every retained vertex is an original vertex. Thus the
contracted cycle has a strict supporting chord with marked ends. Moreover
all internal triple orders have avoided the local obstruction.

Here the numerical bound \(A\) applies to the **chord event itself**. To
recall precisely what is used from the trunk, fix any set of at most \(d\)
marks on a general-position closed list of \(N\) units. The counting part of
the supporting-chord low-depth proof sums over a rooted chord, side, and
first-arc label set. A singleton arc costs at most \(2d/(N-1)\). For a longer
arc the complementary projected bridge has at most one root for the chosen
side, and the marked-end prefix barrier on the first arc contributes at most
\(3.2\cdot10^8 d(1+\ln d)H_{N-2}/(N-1)\) after summation. These counts use
only the strict supporting inequalities and marked ends, allowing arbitrary
intersections in the rest of the cycle. See the proof of the Supporting-Chord
Low-Tukey-Depth Upper Bounds in the [companion paper](../paper/rwd.tex).

Conditional on the partition, its sums are in general position because
disjoint proper unions of units are disjoint proper unions of original labels
(in the determinant condition their combined union is proper). Mark just the
singleton units carrying original marks. Existence of a marked supporting
chord in the contracted list depends only on the unit order. Avoidance
inside the triples depends only on their internal orders. Consequently their
joint conditional probability is at most
\(\min(1,A(N,d))(2/3)^Y\). Average, apply (3), and divide by the witness
retention probability to obtain (4). This argument does not require
simplicity to survive contraction.

For ties or collinearities in a spanning list use the trunk's closed
general-position perturbation with the same witness, preserving every simple
order. The lower depth \(d\) persists because the \(d\)-th largest projected
step on a unit normal is continuous and strictly positive, hence has a
positive minimum on the unit circle. This justifies the depth version of
(4) without any assumption on which individual bad triples persist. A
collinear closed list has simple fraction zero.

For \(n\ge24\) take \(t=\lfloor n/12\rfloor\ge n/24\). Then \(N\ge5n/6\),
\(1-6t/n\ge1/2\), and \(65tq/324\ge d^2/(120n)\). Using
\(A(N,d)\le5\cdot10^8 d(1+\ln n)^2/n\) gives
\[
       p(s)\le10^9\frac{(1+\ln n)^2}{n}\, d\,e^{-d^2/(120n)} .
\]
The maximum of \(d e^{-d^2/(120n)}\) over positive reals is
\(\sqrt{60n/e}<5\sqrt n\). This proves (1), also for \(3\le n<24\) by
\(p(s)\le1\).

## 3. Two distant crossings that pass the joint tests

Choose integers \(m\ge d\ge2\), fix \(a=1/4\), and put
\(\epsilon=a/(8d),\ u=a/4,\ L=m-d\epsilon\). Take the following labeled
steps, with \(K=2d+2\) exceptional labels and \(n=m+K\) in total.

| Step | Multiplicity | Vector |
| --- | ---: | --- |
| \(D\) | \(m\) | \((1,1)\) |
| \(T\) | \(d\) | \((-a,0)\) |
| \(V\) | \(d\) | \((0,-\epsilon)\) |
| \(F\) | \(1\) | \((-L+u,-L)\) |
| \(G\) | \(1\) | \((da-d\epsilon-u,0)\) |

Both coordinate sums vanish. The directions of \(D,T,V\) positively span
the plane and each has multiplicity at least \(d\). The functional
\(-x+(1-u/(2L))y\) is positive precisely on the \(T\)'s. This gives exact
depth \(d\) and fixes the marks.

Let \(b\ge1\) be an integer and \(S=K-1+2(b-1)\le m\). In the cyclic order
of exceptional labels require the neighbors of \(F\) to be two \(T\)'s, in
the order \(T_0,F,T_1\). Require zero \(D\)'s between \(T_0\) and \(F\).
Put at least one \(D\) in each other gap, and at least \(b\) in the two gaps
just before \(T_0\) and just after \(F\).

**Geometry of every such order.** Remove \(F\) and read the open chain from
its end to its start. Between any two points on this arc separated by a full
\(D\), height increases by at least \(1-d\epsilon>0\). Two nonadjacent edges
with no full intervening \(D\) must be parallel \(D\)'s flanking one exceptional
step. They lie on distinct lines since each of \(T,V,G\) changes \(x-y\).
Adjacent edges have only their common endpoint, including successive
co-directed \(D\)'s. Thus the entire open chain is simple.

Set height zero at the start of \(F\), so its end has height \(-L\). Every
vertex from the end of the first \(D\) after \(F\) through the start of the
last \(D\) before \(T_0\) has height strictly between \(-L\) and zero, since
the prefix and the suffix of the open chain each contain a full \(D\).
Only the endpoints of \(T_0\) are at height zero. Consequently \(T_0\) is a
strictly supporting marked edge, with the other vertices on its left.

Use the transverse coordinate \(h=x-(1-u/L)y\), subtracting its constant value
on \(F\). A \(D\) increases it by \(u/L\), a \(V\) by \((1-u/L)\epsilon\),
and a \(T\) decreases it by \(a\). The *total* increase from all \(D,V\) is
\(u+d\epsilon<a\). Starting at the end of \(F\), the first \(D\)'s give
strictly positive values. The step \(T_1\) crosses to a negative value and
the height in coordinate \(h\) stays negative up to \(G\), by the total
increase bound. Every vertex after traversing \(G\) up to the start of
\(T_0\) has positive \(h\) because its remaining suffix contains the final decrement
\(-a\), with less than \(a\) of total increase available. Thus \(G\) crosses
back. Both crossings are in the relative interiors of the segments since
\(T_1,G\) are horizontal at heights strictly inside \((-L,0)\). These are the
only two self-intersections.

Each direction change through an isolated exceptional step flanked by
\(D\)'s cancels with the change back. The three determinants for the
direction cycle \(D,T_0,F,D\) are \(a,aL,u>0\), so its three short positive
turns sum to \(2\pi\). The full turning number is \(+1\). The buffers of
\(b\) steps on both sides of the adjacent pair \(T_0,F\) put \(T_1\) and
\(G\) outside every window of length at most \(b\) containing \(F\).
All cyclic windows through this length are therefore simple.

**Probability.** Root the exceptional cycle at \(F\). Independently of its
order, the \(K\) gap lengths are a uniform weak composition of \(m\), by
interleaving a uniform linear order of the \(D\) labels. The probability of
the stated event is exactly
\[
 \begin{aligned}
 P&=\frac{d(d-1)}{(K-1)(K-2)}
       \frac{\binom{m-S+K-2}{K-2}}{\binom{m+K-1}{K-1}}\\
  &=\frac{d-1}{2(n-1)}
       \prod_{j=0}^{S-1}\frac{m-j}{m+K-2-j}
   \ \ge\ \frac{d-1}{2(n-1)}
       \exp\!\left(-\frac{S(K-2)}{m-S+1}\right).
 \end{aligned}                                                            \tag{5}
\]
The count fixes one empty gap, reserves \(S\) compulsory steps, and
distributes the remaining steps over \(K-1\) gaps. The inequality uses
\(\ln(1+x)\le x\).

All conclusions hold on a sufficiently small closed general-position
perturbation. For each counted order the two crossings are transverse, all
other nonadjacent edge pairs are disjoint compact sets, and adjacent edges
are never opposite. Strict support persists by the strict orientation
determinants against all other vertices. Turning is locally constant by
continuity of the short turns and integrality. Take a common neighborhood
over the finitely many counted orders and preserve the strict depth witness
and the lower depth as in Section 2. Thus (5) counts robustly nonsimple orders.

For \(m=d^2\), \(b=\lfloor B d\rfloor\), (5) gives the stated critical-depth
lower bound. The order is sharp for the test with a marked *edge*. In
general position any prescribed edge is strictly supporting
with probability \(2/(n-1)\). Indeed, root at that label and project the
other steps on its normal. In each cyclic order of the other labels there
is one root for each strict side, at its unique maximum and minimum. A union
bound over the \(d\) marks gives \(2d/(n-1)\).

More generally, for an integer window \(1\le b=b(n)=o(n)\), set
\(d=\lfloor\min(\sqrt n,n/b)\rfloor\) and \(m=n-2d-2\). Then \(d\to\infty\),
\(S=o(m)\), and \(S(K-2)/m=O(1)\), since \(d^2\le n\) and \(db\le n\).
Equation (5) gives an absolute-constant lower bound of order
\(\min(n^{-1/2},1/b)\) for the joint test. In particular, for
\(0<\delta<1/2\), windows \(b=o(n^{1/2+\delta})\) cannot certify a uniform
\(O(n^{-1/2-\delta})\) bound through these necessary conditions. The true
simple fraction on the constructed event is zero. The unconditional power
improvement and the all-list depth-three bound remain open.
