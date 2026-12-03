# An exact upper bound by matching strands in horizontal strips

**PROVED-INFORMAL.** Suppose a closed labeled planar list admits linear coordinates
in which its steps comprise two nonempty groups

\[
 (0,h_i)\quad(1\le i\le d),\qquad (a_j,-1)\quad(1\le j\le m),
 \qquad h_i\in\mathbb Z_{>0}.
\]

Thus \(\sum h_i=m\), \(\sum a_j=0\), and \(n=m+d\). For \(n\ge3\),
the fraction of simple cyclic orders is at most \(2/(n-1)\). The horizontal
increments can have arbitrary magnitudes and signs. Each orientation costs
at most \(1/(n-1)\), even conditional on any cyclic order of the downward
steps with distinct gap abscissas.

## Geometry of a unit strip

Fix a cyclic order of the downward steps. The abscissas \(x_1,\ldots,x_m\)
of its insertion gaps are determined up to an additive constant, since
inserting a vertical step preserves abscissa. Initially assume these values
are distinct and \(m\ge2\). Take a simple realization, oriented with the
odd side on the left. At a regular horizontal line, crossings in increasing
abscissa alternate downward, upward, downward, upward. Indeed the line
starts outside, each crossing flips ray parity, and at a downward crossing
the odd side is to the east. Consistency of the odd side at all edges is
the elementary parity argument in the trunk supporting-chord proof.

Translate a vertex to the origin. In each open unit strip between successive
integer heights, every participating edge spans the entire strip. At its
midline match each downward edge to the upward strand immediately to its
right. The match uses each upward strand at most once in that strip.
The horizontal order persists throughout the open strip by simplicity.
Since the upward strand is vertical, its abscissa is at least the larger of
the two endpoint abscissas of its matched downward edge. Equality at a
strip boundary is allowed. Each downward edge is matched once. Each upward
edge supplies at most \(h_i\) matches, one per strip it visits.

Sort the \(m\) gaps by decreasing abscissa. For \(1\le j<m\), let \(T_j\)
denote the first \(j\) gaps. Every downward edge incident with \(T_j\)
is matched to a strand based in \(T_j\). The \(m\) downward edges join
successive gaps around the downward cycle, counting the two parallel
incidences separately when \(m=2\). The number touching a proper nonempty
\(T_j\) is \(j+r_j\), where \(r_j\ge1\) counts its cyclic runs. Consequently

\[
  \sum_{i:\,\text{upward label }i\text{ inserted in }T_j} h_i
               \ \ge\ j+r_j\ \ge\ j+1. \tag{1}
\]

For odd side on the right the same statement holds with the gaps sorted by
increasing abscissa.

## Counting the strict ballot event

Conditional on the downward cycle, the gap counts are a uniform weak
composition of \(d\) into \(m\) parts, with an independent uniform order
of the upward labels. This follows by rooting at a fixed downward label
and reading the insertions. Reordering the gaps by abscissa preserves this
law, with the order of the labels within each gap retained. In this sorted
order write the inserted positive heights, followed by a separator of
value \(-1\) for each gap. The resulting linear word is uniform on words
of the \(d\) labeled positive entries and \(m\) indistinguishable separators
whose last entry is a separator. By (1) its proper partial sums are strictly
positive. The positive entries within a gap can only increase a partial sum.

Here is the exact count of this necessary event. First sample the word
without the last-entry condition. If upward label \(i\) is first, reverse
the remaining \(n-1\) entries and negate them. Their sum is \(h_i\), their
entries are integers at most one, and strict positivity of all their
partial sums is equivalent to strict positivity of all proper sums of the
original word. For a cyclic word of integers at most one and sum \(h>0\),
exactly \(h\) of its roots have strictly positive partial sums. To see this,
extend the partial heights \(S_t\) to all integer times with
\(S_{t+N}=S_t+h\). Each integer level is visited, since upward jumps are at
most one and the heights tend to opposite infinities at the two ends.
After the last visit to a level the path stays strictly above it, since any
later lower height would force a return on the way to positive infinity.
Conversely every good root is the last visit to its level, since strict
positivity over one period implies positivity at all future times by positive
drift. Last visits for levels differing by \(h\)
are translates by \(N\), giving exactly \(h\) roots per period. Counting
positions works with repeated separators as well.

Thus the unconditioned strict-excursion probability is
\(\sum_i (1/n)h_i/(n-1)=m/[n(n-1)]\). Every such excursion ends with a
separator. Dividing by the probability \(m/n\) of that last-entry condition
gives exactly \(1/(n-1)\). Counting both traversal senses proves the bound.

## Sharp conditional count for two monotone chains

Suppose the gap abscissas are distinct and the positive \(a_j\) form one
run in the downward cycle, as do the negative \(a_j\). Then the conditional
simple probability equals \(2/(n-1)\), independently of the sizes of the
horizontal increments and the positive integer heights. This includes
downward cycles of lists at depth three and higher.

Indeed, the two chains between the extreme abscissas are monotone in
opposite horizontal directions, allowing vertical inserted strings.
Write \(x_{(1)}>\cdots>x_{(m)}\) for the sorted gaps and \(H_j\) for
the upward height in the first \(j\). At any interior abscissa \(X\)
different from a gap there are two intersections. The height on the
left-moving chain minus the height on the right-moving chain is the net
rise on the subarc strictly to the right of the cut, endpoints included.
If \(x_{(j)}>X>x_{(j+1)}\) this difference equals \(H_j-D(X)\), where
\(D(X)\) is the total vertical drop of the downward edge portions to the
right of \(X\). The top \(j\) gaps form one cyclic run. There are
\(j-1\) whole internal downward edges and two partially included
boundary edges, hence \(D(X)<j+1\). If \(X=x_{(j+1)}\) is an interior
gap abscissa, at most one of those two boundary edges has its low-abscissa
endpoint there. The other still contributes strictly less than one.
Thus \(D(x_{(j+1)})<j+1\) as well.

Now assume the strict ballot condition \(H_j\ge j+1\) for all
\(1\le j<m\). The height difference is positive on every open interval.
At an interior gap the one-sided differences are \(H_j-D(X)\) and
\(H_{j+1}-D(X)\), both positive. Every vertical insertion there lies on
only one of the chains and stays clear of the other. Each chain is itself
simple by horizontal monotonicity and the common upward direction of
the vertical strings. At the minimum gap \(H_{m-1}=m\) leaves no
insertions. At the maximum a positive upward string joins the two chains.
These are their only joins, proving simplicity with odd side on the left.
Reflection gives the opposite orientation. Hence the strict ballot tests
are sufficient on these cycles and the preceding count is attained.

## Ties and scope

For \(m\ge2\) perturb just the \(a_j\) within \(\sum a_j=0\) so that no
proper nonempty subset sum is zero. Each forbidden equality is a proper
hyperplane in this space. All gap abscissas in every downward cycle are
then distinct. All finitely many simple orders survive a sufficiently small
perturbation by openness of simplicity for spanning lists. Collinear closed
lists have simple probability zero. With \(m=1\), closure and integrality
would give \(n=2\). This accounts also for zero horizontal increments and
repeated labels with identical vectors.

For example, take \(d\ge3\) vertical steps of height \(r\ge2\) and \(rd\)
downward steps with at least \(d\) abscissa increments of each strict sign
and total horizontal increment zero. The closed half-plane depth is exactly
\(d\). The vertical functional has just the \(d\) upward positives, and
there are \(d\) disjoint triples, each comprising one upward step and
downward steps of opposite horizontal signs. Each triple strictly encloses
zero, so every nonzero functional is positive on at least one of its
members. In particular fixed depth three and depths of order \(\sqrt n\)
both occur. Only the upper bound is claimed for these lists.

## A full-dimensional version with explicit margins

Suppose the reference list above has
\[
 g=\min_{\varnothing\ne S\subsetneq[m]}\left|\sum_{j\in S}a_j\right|>0,
 \qquad A=\max_j |a_j|.
\]
Let another closed list on the same labels have total absolute coordinate
errors \(E_x=\sum_i|\Delta x_i|\), \(E_y=\sum_i|\Delta y_i|\) from the
reference list. The same bound holds throughout the open region
\[
                 E_y<1/2,\qquad 2E_x+2A E_y<g. \tag{2}
\]
In particular the upward flanks may have different slopes and the downward
drops may have different lengths.

Choose \(E_y<\eta<1/2\) with \(2E_x+A(\eta+E_y)<g\).
Fix an order and start its actual and reference polygons at the same
origin. At corresponding points of a segment (same affine parameter), the
coordinates differ by at most \(E_x,E_y\), by summing the errors of the
preceding steps and the appropriate fraction of the current one.
In the closed band \([l+\eta,l+1-\eta]\) the actual strands are exactly
the edges spanning reference strip \((l,l+1)\), and all span the band.
This follows because each reference endpoint has integer height and every
actual endpoint differs from its reference height by less than \(\eta\).
Thus simplicity of the actual polygon provides the same matching at the
midline, with the actual upward strand on the right throughout the band
in the left-odd orientation.

At each of the two band boundaries the actual downward edge is within
horizontal distance \(E_x+A(\eta+E_y)\) of its corresponding reference
endpoint. Indeed the reference height at the same affine parameter is
within \(\eta+E_y\) of that endpoint's height, and the reference drop is
one. The actual upward strand is within \(E_x\) of its constant reference
abscissa. Hence its reference gap abscissa is greater than the abscissa
of either incident reference gap minus \(g\). Distinct reference gaps
are separated by at least \(g\), so its gap rank is at least as far right
as both endpoint ranks. This proves (1) using the reference order and
reference integer capacities for every simple actual order. Reflection
gives the other orientation, and the counting proof applies verbatim.

For every \(n\ge9\) and every \(3\le d\le\lfloor n/3\rfloor\), choose
\(m=n-d\), choose positive integer heights of sum \(m\), and choose the
\(a_j\) with both strict sign counts at least \(d\), sum zero, and \(g>0\).
These last requirements hold on a nonempty relatively open set by the
finite-hyperplane argument. The \(d\) disjoint enclosing triples and all
vertical signs have strict margins, hence persist in a sufficiently small
open neighborhood satisfying (2). This gives a full-dimensional open set
of exact depth \(d\) satisfying the conjectured upper bound for each such
\((n,d)\), in the space of closed lists. The term "exact depth" refers to
the least number of positive steps of a nonzero functional for these
spanning lists, equivalently the least \(k\) in the trunk's depth predicate.

An explicit choice gives polynomial perturbation margins. Take the downward
abscissa increments to be \(d\) copies of \(1-m\), \(d-1\) copies of
\(1+m\), and \(m-2d+1\) copies of \(1\). They sum to zero. Every
proper nonempty subset sum is congruent to its cardinality modulo \(m\),
so \(g\ge1\) and \(A=m+1\). For instance every closed perturbation with
\(E_x<1/8\) and \(E_y<1/[8(m+1)]\) satisfies (2). One may choose a
single upward height \(m-d+1\) and all other upward heights one, or
distribute the same total height nearly equally. The strip count is
uniform over these choices.

## Where the strip proof stops

**OBSTRUCTION.** Dropping integrality can already invalidate the
orientation-wise conditional bound. Use the three downward steps
\((-1,-1),(-9,-1),(10,-1)\) in this cyclic order, and two labeled
upward steps of height \(3/2\) each. The gap abscissas in time order can
be taken as \(10,9,0\). Of the six equally likely weak compositions,
both \((2,0,0)\) and \((1,1,0)\) are simple with odd side on the left.
In either case the return edge from \((0,1)\) to \((10,0)\) is the lower
graph. For the second placement the upper path visits
\((10,3/2),(9,1/2),(9,2),(0,1)\) after leaving \((10,0)\).
At \(x=9\) its low endpoint has height \(1/2\), above the return line
at height \(1/10\).
For the first placement the upper path descends through \((9,2)\)
after reaching \((10,3)\). Linear interpolation gives strict separation
on the overlapping open intervals in both cases. Thus the conditional
left-odd probability is at least \(2/6>1/(n-1)=1/4\).
In the second placement the rightmost gap supplies height \(3/2\) and
meets two downward edges. This directly violates the real-weight analogue
of (1).

Even **adding the two orientations within a fixed downward cycle** can
exceed the target. Take \(n=10\), three upward steps of height \(7/3\),
and the downward cycle consisting of \((15,-1)\), five copies of
\((-1,-1)\), and \((-10,-1)\), in that order. Root just after the first
step, at \((15,0)\). The remaining path ends at \((0,1)\) and moves
strictly left at each downward step and vertically up at each insertion.
It is simple as an open path. The functional \(15y+x-15\) vanishes
on the closing edge. It increases by 35 at an insertion and decreases
by the successive amounts \((16,16,16,16,16,25)\) at downward steps.
Strictly positive or strictly negative proper partial sums therefore
suffice for simplicity of the closed polygon.

There are \(\binom{9}{3}=84\) equiprobable insertion patterns.
A positive excursion must start with an insertion. If \(j,k\) downward
steps have occurred before the second and third insertions, respectively,
its exact tests are \(0\le j\le k\), and the respective partial totals of
the decreases are less than 35 and 70. This gives \(j\le2,k\le4\) and
\(5+4+3=12\) patterns. Negative excursions are counted by reversing
the word (its total is zero). The reversed decreases give
\(j\le1,k\le3\), hence \(4+3=7\) patterns. These events are disjoint,
so the conditional simple fraction is at least \(19/84>2/9\).
The list itself has depth one, since just one step advances horizontally.
The example isolates the failure of a fixed-cycle bound for arbitrary
heights even when all upward steps are identical. Averaging over downward
cycles remains available in the original problem.

## A counting target for real upward heights

There is still a finite strip test for arbitrary real \(h_i>0\) of sum
\(m\), keeping the downward drop equal to one. Root before a specified
upward label at height zero and fix the cyclic order of the upward labels.
Divide \([0,1]\) at 0, 1 and the fractional parts of the cumulative upward
heights. For each open interval \(B\) of this division, every strip
\(l+B\), \(l\in\mathbb Z\), is free of vertices, since inserting the
downward steps only shifts heights by integers. Let \(c_i(B)\) count
the copies of \(B\) spanned by upward label \(i\) in the upward-only
partial-height path. This is also its count in any interleaving. In
particular \(\sum_i c_i(B)=m\).

Every downward step \(j\) traverses exactly one copy of \(B\) since its
drop is one and its endpoint phases are division points. Let \(z_j(B)\)
be the larger abscissa at the two ends of that portion of the step, and
let \(x(i)\) be the insertion abscissa of upward label \(i\). Matching
strands in the individual strips as above proves, for left-odd simplicity,
\[
   \sum_{i:\,x(i)\ge X}c_i(B)
           \ \ge\ \#\{j:z_j(B)\ge X\}
       \qquad\text{for every }B\text{ and }X.
\]
This includes ties by taking limits to the strip boundaries. Only the
finitely many abscissas appearing on either side need to be tested. In
the integer case there is a single phase interval, giving the endpoint
matching used in (1). With real heights the capacities are fixed before
the interleaving, but the downward samples depend on the preceding
upward labels. The next question is whether the simultaneous inequalities
have probability at most \(1/(n-1)\) after averaging over the downward
cycle and the interleaving. The ten-step example rules out taking this
bound separately on each downward cycle.
