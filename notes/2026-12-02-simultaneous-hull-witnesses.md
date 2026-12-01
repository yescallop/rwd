# Simultaneous hull witnesses from angular cuts

**Proved informally.** Consider a general-position closed list of \(n\) labeled
steps. Choose a horizontal coordinate having \(d\) positive steps (marks)
and \(m=n-d\) negative steps. Write \(B\) for the number of unordered
origin-enclosing triples. All slopes \(y/x\) are distinct. Order the \(m\)
negative steps by slope and put \(L_i=\#\{j\text{ negative}:y_j/x_j<y_i/x_i\}\)
for each mark \(i\). Then
\[
                    B\ge\sum_{i\text{ marked}} L_i(m-L_i).
\]
Indeed a mark and two negative steps enclose zero precisely when the marked
slope lies strictly between their slopes, by taking a positive weighted
average of the latter slopes.

For \(1\le t\le m/2\), choose slope cuts \(r_1\le r_2\) just above the
\(t\)-th and just below the \((m-t+1)\)-st negative slope, avoiding every
step slope. Use the same cut when \(2t=m\). For the two functionals
\(y-r_1x\) and \(r_2x-y\), let \(M_1,M_2\) be their respective positive
sets and \(z=|M_1\cap M_2|\). Then
\[
 |M_i|\le d+t,\qquad |M_1|+|M_2|=2t+d+z,\qquad z\le B/[t(m-t)].
                                                                    \tag{1}
\]
The negative steps in the two sets are respectively the lowest and highest
\(t\) by slope. Each original mark is included at least once, and a common
mark has at least \(t\) negative steps on either side of its slope. Its
contribution \(L_i(m-L_i)\) is at least \(t(m-t)\).

**Global alternative.** Fix the sense of traversal of a simple polygon by
its odd side, using the elementary ray-parity test. For each \(M_i\) the
[hull-carrying arc lemma](2026-12-02-marked-maximum-gap-swap.md) selects a
directed hull edge with marked first outgoing and last incoming labels and
the polygon on its odd side. These directions and sides are understood in
the original plane (choose orientation-preserving coordinates with the
functional as horizontal coordinate). Either the same chord works with
both ends in \(M_1\cap M_2\), or there are two **edge-disjoint time arcs**,
one with both ends in each marking, each strictly supported by its chord.
Indeed the common odd side fixes the direction of every geometric hull
edge uniquely. Each selected forward arc has no other hull vertex in its
interior, so runs between consecutive hull vertices in time. Distinct such
arcs have disjoint sets of step positions, even when they share an endpoint.

The probability of the common-chord alternative is at most
\((2z+4zH_{n-2})/(n-1)\) by the arbitrary-marking chord bound in the
linked note. In particular a small triple count forces two disjoint
witnesses except for a term controlled by the intersection of the markings.

## A single exposed tangent when the cuts share at most one label

For two independent functionals with positive sets \(M_1,M_2\), put
\(U=M_1\cup M_2\). If their open positive sectors intersect and
\(|M_1\cap M_2|\le1\), then in general position
\[
 p(s)\le\frac{2(|U|-1)+2\mathbf1_{M_1\cap M_2\ne\varnothing}}{n-1}. \tag{2}
\]
In particular (1) gives a bound linear in \((d+2t)/n\) when its two cuts
leave at most one central mark and \(r_1<r_2\).

Choose a tangent direction \(b\) positive in both coordinates. With no
common label choose it generic. With one common label choose its actual
step vector for \(b\). For a simple cycle expose the supporting line parallel
to \(b\) on the side for which the polygon is on its odd side when that
line is oriented by \(b\). If the line touches a unique vertex, its incoming
and outgoing steps positively span \(b\) between them. In coordinates with
\(b\) pointing right, at a lower minimum the incoming step points down
and the outgoing step up. Their strictly positive combination canceling
vertical displacement points right because their determinant is positive
(odd on the left). At an upper maximum the signs and determinant reverse.
The exposed-turn sign follows from the ray-parity argument in the linked note.
Neither incident label can be a common label, since an edge parallel to
the supporting line would give a second point of contact. A positive
combination positive in both functionals now requires distinct incident
labels from \(M_1,M_2\), so both belong to \(U\). For either extreme of this
fixed scalar projection the sharp gap-swap bound costs at most
\((|U|-1)/(n-1)\).

For generic \(b\) all vertex projections are distinct. In the one-common-label
case the only possible tie is between the endpoints of that label. Indeed one
of the two arcs between any tied vertices omits the common label, and its
sum is parallel to that label. General position excludes this unless the
arc uses the entire complement. Thus a tied extreme requires the common
edge itself to be supporting. Rooting the complementary projected bridge
costs at most \(2/(n-1)\) for its two sides. This proves (2).

## An exact conditional factorization at depth three

In a general-position list mark the \(d\) rightward steps. Fix their cyclic
order and the unordered sets of leftward labels in the \(d\) intervening
runs. Run endpoints and all marked segments are now fixed up to translation.
The internal permutations of the runs are independent and uniform by direct
counting. An empty run has one ordering and no edges. The following formula
decides simplicity using only tests on one run at a time. At depth three
it uses three polynomials of at most eight monomials each, for every \(n\).

First reject if two fixed marked segments meet except at a legitimate
common endpoint of consecutive edges. On the interior of each mark \(e\)
choose a sample abscissa \(x_e\) avoiding all possible waypoint abscissas
(only finitely many). Let \(h_e\) count other marked segments crossing
strictly below \(e\) at \(x_e\). For run \(i\) take the polynomial
\[
 P_i(Z)=\mathbb E_{\rho_i}\left[
    \mathbf1_{\mathrm{clear}}\prod_e Z_e^{b_{ie}(\rho_i)}\right].
\]
Here clear means that all edges of this run avoid all marked segments
except for legitimate endpoint joins. The bit \(b_{ie}\) is one if this
run crosses the sample vertical line strictly below \(e\), zero otherwise.
There is at most one crossing by strict horizontal monotonicity of the
run. Put \(P=\prod_i P_i\) and use multi-index coefficient notation. Then
the exact conditional simple fraction is
\[
                         [Z^h]P+[Z^{h+\mathbf1}]P.                     \tag{3}
\]

To prove this, on a vertical slice avoiding waypoint abscissas, give
rightward crossings sign \(+1\) and leftward crossings sign \(-1\). There
are equally many of both signs because the polygon closes (entries into
the right half-plane equal exits). At an interior point of a clear marked
edge count the signed crossings strictly below it. This number is constant
along the edge, on all regular slices. Other crossings cannot pass through
the edge. At a waypoint below it, a monotone crossing continues with the
same sign or two opposite signs appear or disappear. Crossings between
leftward runs leave the count unchanged. At the chosen sample on \(e\) the
number is \(h_e-\sum_i b_{ie}\).

On a simple polygon odd parity stays on a consistent side. Consequently
the signs on every regular vertical slice alternate in height, starting
with \(+1\) when odd is left and \(-1\) when odd is right. Every marked
edge therefore has the same signed count below, respectively zero or
minus one. Conversely assume either common count on all marked edges.
On any regular slice with marks, at most one leftward crossing lies below
the lowest mark. Exactly one lies between each consecutive pair of marks
by subtracting their counts. At most one lies above the highest mark by
equality of the sign totals. A slice with no marks has no crossings.
Two distinct leftward runs can never meet: at an alleged intersection
away from the marks their points on a nearby regular slice would lie in
the same interval between marks (including the two unbounded intervals).
At an interior point of a run the graph extends to both nearby sides even
at an internal waypoint. A run endpoint is on a mark and the clear tests
already exclude an illegitimate contact there. General position excludes
coincident distinct waypoints. Within each run simplicity follows from
strict horizontal monotonicity. This proves sufficiency. Independence now
gives (3), including empty runs and adjacent marks.

## Routing the three runs

There is a sharp geometric feasibility criterion underlying (3). It
applies to fixed marked segments with prescribed cyclic order. Temporarily
allow the leftward runs joining consecutive marks to be arbitrary strictly
leftward polygonal graphs with their specified endpoints. On every open
vertical slab between consecutive endpoint abscissas record the bottom-up
word of crossing strand labels. The following finite rules are necessary
and sufficient for such a word sequence to be realizable by a simple
completion.

* Use precisely the strands whose horizontal intervals cover the slab.
  The marked subsequence is in its known geometric order. The signs
  alternate, in the same sense on every nonempty slab.
* At each endpoint keep the mutual order of continuing strands. Insert or
  delete the two incident strands as an adjacent pair at a horizontal
  extremum. At an ordinary through-vertex replace the incoming strand
  by its continuation in the same slot. The location of this change in
  the word must respect the height of the fixed vertex relative to all
  continuing marked strands.

Reject illegitimate contacts of fixed marks first. Ignore empty runs,
treating consecutive marks joined at their shared endpoint as a through-vertex.
Endpoint abscissas of distinct vertices are distinct in general position.
Necessity follows by a vertical sweep of the simple curve. For sufficiency
assign heights to continuing free strands at each endpoint abscissa. The
prescribed heights of the marks and the vertex are in the required order,
so all intervening free heights can be chosen strictly ordered in their
respective intervals, including the outer rays. Assign the two joining
strands the height of the vertex. Interpolate linearly across each slab.
This reproduces each straight mark exactly. Strand heights retain their
order by linear interpolation. To prevent two strands tied at *both*
ends of a slab from coinciding inside, insert a midpoint slice in every
slab and give its strands strictly ordered heights with the marks fixed.
The resulting graphs are strictly monotone in abscissa, with exactly
the required endpoint contacts. Their prescribed cyclic connections make
one simple closed polygon. Thus every accepted route is realizable when
the shapes of the negative runs are free. Formula (3) enforces their
actual prescribed step multisets.

In particular, suppose all three marked intervals contain a common regular
abscissa. All three leftward runs also meet it. For each run, record the
probabilities of being clear and lying in each of the four intervals cut
out by the three mark heights there. Put these probabilities into a
\(3\times4\) matrix, one row per run and columns in height order. The
exact conditional fraction is the sum of the permanents of the first
three and the last three columns: by (3) one run must occupy each allowed
interval. A permanent sums the products over the six assignments.

At most **four assignments in total** can contribute across both
orientations. The following finite check and interpolation proof concern
only three marks, regardless of the number of original steps. Label the
marks \(0,1,2\) in cycle order, with run \(i\) following mark \(i\).
By cyclic relabeling and reflection of heights we may take the bottom-up
mark order to be \(0,1,2\). Moving right from the sample line, the only
events are deletions of pairs (mark \(i\), run \(i\)) in the order of the
right endpoints. Moving left they are deletions of pairs (mark \(i\), run
\(i-1\bmod3\)) in order of increasing distance to the left endpoints.
At deletion the pair must be adjacent. This is also sufficient by the
sweep criterion: the deleted vertex is on the deleted mark, whose height
order relative to continuing marks is already fixed.

Here is the complete reproducible count. The two endpoint orders range
independently over the six permutations. Of the 36 ordered pairs, the
numbers admitting respectively \(0,1,2,3,4\) assignments are
\(10,2,21,2,1\). A finite verification in Python is

```python
from itertools import permutations

orders = list(permutations(range(3)))

def clears(word, order, offset):
    word = list(word)
    for i in order:
        j = 3 + (i + offset) % 3
        if abs(word.index(i) - word.index(j)) != 1:
            return False
        word.remove(i)
        word.remove(j)
    return True

words = []
for runs in orders:
    for first in (True, False):
        pairs = [(i, 3 + runs[i]) for i in range(3)]
        words.append([v for p in pairs for v in (p if first else p[::-1])])
counts = [sum(clears(w, right, 0) and clears(w, left, -1) for w in words)
          for right in orders for left in orders]
assert max(counts) == 4
assert [counts.count(i) for i in range(5)] == [10, 2, 21, 2, 1]
```

Any pair of endpoint orders is realizable by three disjoint horizontal
marks at distinct heights, with distinct left endpoints left of the
sample and distinct right endpoints to its right. The sufficiency
construction then realizes each surviving assignment by polygonal runs.
This proves sharpness of four for routing with free run shapes.
