Status: PROVED-INFORMAL (OpenAI Codex). The full depth-two strictness result and the drift bounds below await formalization.

# Drift windows and strictness at depth two

For a uniform labeled cyclic order of a closed list of \(n\ge3\) nonzero planar
vectors, write \(p(s)\) for the probability of simplicity. We prove a multi-edge
bound in the high-drift case of the directional-variance note, give a critical-depth
family on which adaptive leverage peeling never reaches a diffuse or high-drift
remainder, and prove
\[
 p(s)\le {2\over n-1}-{1\over(n-1)(n-2)(n-3)(n-4)}
 \qquad(n\ge6,\ \text{closed Tukey depth exactly }2).
\]
The unconditional exponent at intermediate depth remains open.

## 1. A geometric window bound

Fix a set \(J\) of \(j\ge1\) labels and a linear coordinate \(x\). Write \(R\)
for the other \(m=n-j\ge1\) labels. For a uniform cyclic order of \(R\), let
\(\epsilon_h\) be the probability that some consecutive interval of length
between \(h\) and \(m\), inclusive, has nonpositive \(x\)-sum. An interval
uses each position at most once. For \(1\le h\le n/4\),
\[
 p(s)\le\epsilon_h+
 {8hj\over n}+{2hj(j-1)\over n-1}
       +{4hj(j-1)H_{n-1}\over n-1}.                                      \tag{1}
\]
In particular, only one factor of the window length occurs, even when several
exceptional steps point in unrelated directions.

We first prove (1) in general position (distinct vertex abscissas and no three
vertices collinear in any order). After removing \(J\) from the random cycle,
its induced \(R\)-cycle is uniform. Off the exceptional event in the definition
of \(\epsilon_h\), every \(J\)-free interval of length at least \(h\) advances
strictly in \(x\).

**Hull lemma.** For a simple cycle with this advance property there is a supporting
chord from some vertex \(P\) to a different vertex \(Q\) such that the first
\(h\) steps after \(P\) and the last \(h\) steps before \(Q\) each meet \(J\).
All vertices other than \(P,Q\) are strictly on one side of its line.

*Proof.* We recall a finite orientation test. Color the complement of a simple
polygon by the parity of crossings of a ray to infinity, using a generic direction.
This is locally constant off the polygon: at an internal vertex the two incident
edges either exchange one crossing or change the count by two (equivalently take
a nearby ray avoiding vertices). Crossing an edge interior flips the color. In
a sufficiently small vertex disk the two incident radii split the disk into two
sectors; the left sides of the two oriented edges connect in the same sector.
Thus the odd color is on a consistent side along the entire polygon. At a strict
exposed vertex the sector containing the exterior supporting half-plane is even,
by escape to infinity; the other, convex sector is odd. Consequently the turn of
the oriented edges at every strict exposed vertex has the same sign, positive
if odd is left and negative if odd is right.

Choose the upper hull chain if odd is left, and the lower if odd is right.
At any interior vertex \(v\) of this chain, at least one of the preceding or
following \(h\) steps meets \(J\). Indeed, if neither does, consider the arc
from time \(v-h\) to \(v+h\) (using time indices temporarily). Its first point
is strictly left of every point indexed \(v,\ldots,v+h\), by advance on intervals
of lengths \(h,\ldots,2h\). Its last point is strictly right of every point
indexed \(v-h,\ldots,v\). Thus the arc's leftmost and rightmost vertices occur
strictly before and strictly after \(v\), respectively. Keep the subarc between
these extrema. In the upper-hull case close it by going vertically down at
the right, horizontally left well below the subarc, and vertically up at the
left. Strict extremality of the abscissas and simplicity of the subarc give a
simple polygon. A finite-slope strict upper supporting line at \(v\) still
supports it (choose the closing level below this line throughout the strip).
Its bottom edge points left with even color below, so this polygon has odd on
the right. Its turn at \(v\) would have to be negative, although the same two
edges in the original polygon make a positive turn. Closing above gives the
opposite contradiction on the lower hull.

Traverse the chosen *geometric* hull chain from rightmost to leftmost. At the
rightmost vertex the next \(h\) steps must meet \(J\), and at the leftmost
the preceding \(h\) must meet \(J\), by advance. Stop at the first vertex
after the rightmost whose preceding \(h\) meet \(J\). It and its predecessor
give \(Q,P\), since the predecessor's following \(h\) meet \(J\). Their common
hull edge gives strict support. The traversal does not assume that their
time indices are adjacent. \(\square\)

*Counting.* Write \(k\) for the positive cyclic time distance from \(P\) to \(Q\).
For fixed starting time and \(1\le k<n\), condition on the unordered labels
\(S\) of this arc, then on cyclic orders of \(S,S^c\). The roots of these two
cycles are independent uniform choices. Relative to the normal of \(\sum_S s_i\),
both arcs have total projection zero. For each supporting sign there is at most
one root per arc giving all proper prefix projections strictly on the required
side (a unique cyclic extremum). This includes a singleton arc. Thus strict
support costs at most \(2/[k(n-k)]\), also after conditioning on either unrooted
cycle. There are \(n\) possible starting times.

For \(k<2h\) and \(S\cap J\ne\varnothing\), the subset condition costs at most
\(kj/n\). Summing gives at most \(8hj/n\) since \(n-k\ge n/2\).
If instead \(S\cap J=\varnothing\), both windows can meet \(J\) only when
\(k<h\). One mark must lie just before the arc and another just after, in the
two extensions of length \(h-k\). These are disjoint, and the positive cyclic
distance between those marks through the arc is at most \(2h\). The probability
of *any* such ordered pair in the full cycle is at most \(2hj(j-1)/(n-1)\).
This exception is counted once for all short arcs.

For \(k\ge2h\) the two windows lie disjointly inside \(S\). In the unrooted
\(S\)-cycle there must be two distinct marks within positive cyclic distance
\(2h\) across the cut. Given \(u=|S\cap J|\), this costs at most
\(2hu(u-1)/(k-1)\) by uniform relative positions. The subset mean of \(u(u-1)\)
is \(j(j-1)k(k-1)/[n(n-1)]\). Multiply by the conditional root bound and \(n\),
then sum \(1/(n-k)\) to obtain the last term of (1). In particular, independence
between a marked seam and a projected extremum is never required.

For a degenerate list, make a sufficiently small closed general-position
perturbation preserving every originally simple order (trunk openness) and every
strictly positive subset \(x\)-sum (finitely many strict inequalities). This can
be done in fixed coordinates with \(x\) as first coordinate, by avoiding the
finite exceptional hyperplanes and determinant zero sets as in the trunk
general-position lemma. Then the probability of failure of advance can only
decrease. This proves (1) with the original \(\epsilon_h\); for zero functional
the assertion is trivial when \(h\le m\), and when \(h>m\) the counting bound is
already at least one. Collinear closed walks have probability zero.

**One exceptional edge.** If \(J\) consists of a single edge and the tail has
positive total \(x\)-sum \(L\), there is a direct bound
\[
                         p(s)\le\epsilon_h+4h/m.                           \tag{2}
\]
Use a transverse coordinate \(y\) annihilating the exceptional edge; root just
after that edge, so the remaining path goes from \(0\) to \((L,0)\).
For \(h\le i\le m-h\) both the initial and terminal segments of steps advance
in \(x\). Thus \(0<x_i<L\) at all these vertices. Simplicity requires their
heights to be strictly of one sign: a zero or a sign change crosses the closing
segment, including between consecutive central vertices by interpolation.
For a fixed unrooted tail cycle, fix one minimum and one maximum of the cyclic
heights, even in a tie. In the positive case the fixed minimum must lie outside
the central indices (the root height is zero after translation), and in the
negative case the fixed maximum must lie outside. Each alternative allows at
most \(2h\) of the \(m\) rotations. If \(2h\ge m\) the bound is trivial.
This argument obtains the window fraction itself, without a square-root loss.

For a small check where a larger window is necessary, use the tail
\((-1,-1),(4,5)\) followed by eight copies of \((2,-1/2)\), then close
by \((-19,0)\). Every cyclic tail interval of length at least two has positive
abscissa sum. This order is simple: the rising edge recrosses height zero at
\(x=-1/5\), left of the closing segment, and the last eight steps stay above
it until their endpoint. The closing edge has vertices strictly on both sides.
With one mark and \(h=1\) it would be the only possible marked chord.

## 2. Applying advance to the high-drift normalization

Normalize the retained \(x\)-sum to one and set
\[
 V=\sum_R x_i^2,\quad b=\max(0,\max_R(-x_i)),\qquad
 \lambda=\min(1/(2V),1/b)
\]
with \(1/0=+\infty\). Then
\[
                         \epsilon_h\le m^2 e^{-h\lambda/(2m)}.              \tag{3}
\]
Indeed \(e^{-z}\le1-z+z^2\) for \(z\ge-1\): for \(z\ge0\) use the second
derivative bound one, and for \(-1\le z\le0\) bound the terms of degree
at least two in the exponential series by \((e-2)z^2\).
Hence the population average of \(e^{-\lambda x_i}\) is at most
\(1-\lambda/(2m)\). For a uniform sample of \(\ell\) distinct labels the
mean product of positive weights is at most the \(\ell\)-th power of their
arithmetic mean. To verify this, fix the sum on the compact nonnegative
simplex and minimize the sum of squares among maximizers of the elementary
symmetric polynomial of degree \(\ell\). Averaging unequal entries cannot
decrease that polynomial (their product has nonnegative coefficient and all
other terms depend only on their sum), so the minimizer is constant.
Exponential Markov now bounds nonpositive advance by \(e^{-\ell\lambda/(2m)}\).
There are at most \(m^2\) intervals. This discrete proof controls all relevant
times and requires no independence of adjacent windows.

In Failure Mode 1 of the prompt, \(V=1/M^2<1/B\) and \(b\le1/B\), so
\(\lambda\ge B/2\). Take \(h=\lceil20m\ln(n)/B\rceil\). Equations (1)--(3)
give, for instance,
\[
 p(s)\le n^{-3}+600\,j^2(1+\ln n)^2/B .
\]
If \(h>n/4\) this last bound is trivial (use \(B\le K_R\le m/2\) and the
definition of \(h\)); otherwise use \(H_{n-1}\le1+\ln n\).
For \(j=1\), (2) gives \(n^{-3}+4h/m\). Neither argument requires diffuseness
of the transverse bridge. Taking \(J\) to be a depth-witness half-plane gives
advance at \(h=1\) after a sign-preserving generic perturbation, but the resulting
quadratic mark count alone does not improve the trunk low-depth bound.

**Critical-scale checks.** When every positive retained step outweighs all
negative travel, a nonpositive window consists entirely of nonpositive steps.
In Remark 6.8 remove the single giant and use \(x=2X+Y\): for \(M>3dn\) both
positive types outweigh the \(3(d-1)\) backward travel. In the two-axis tiny-step
list remove both giants and use \(x=X+Y\); the positive size is two and the
backward travel is \(2(d-1)\varepsilon<2\). At \(d\asymp\sqrt n\) a run of
six rare labels has probability at most \(m(O(d)/m)^6=O(n^{-2})\) by uniform
sampling without replacement. Thus (2) gives \(O(1/n)\) in Remark 6.8 and
(1) gives \(O(\log n/n)\) in the two-axis example, both consistent with the
sharper exact counts.

For the concentrated-flux family of the directional-variance note remove
the unit giant and reverse the horizontal coordinate. There are \(2d^2+1\)
positive increments \(T/(2d^2+1)\), \(T=1+(d-1)/d^2\), and \(d-1\)
negative increments of magnitude \(d^{-2}\), less than three positive
increments. A nonpositive interval of length \(\ell\) needs at least \(\ell/4\)
rare labels. Its probability is at most \(2^\ell(1/(2d))^{\ell/4}\) by
choosing the rare positions. For \(d\ge64\) this is at most \(d^{-\ell/8}\).
With \(h=64\) the union bound over \(m^2\) windows is \(O(n^{-2})\); hence
this former simultaneous metric/chord obstruction actually has \(p(s)=O(1/n)\).

## 3. Failure of adaptive peeling at every scale

Take three unit rays at angles \(0,2\pi/3,4\pi/3\). For each
\(k=0,\ldots,d-1\) put one step of length \(4^{-k}\) on each ray.
On the first ray only, subdivide its last step into \(s=d^2\) steps of
lengths proportional to \(1,1/4,\ldots,4^{-(s-1)}\), preserving their sum.
The list is closed, \(n=3d-1+d^2\), and its depth is \(d\): every nonzero
functional takes both signs, each ray has at least \(d\) labels, and either
minority ray can be isolated. This works for arbitrarily large \(d\).

For **every** retained subset that spans the plane, \(K_R\le 4\) and
\(M_R^2=\|\sum_R Q_R^{-1/2}s_i\|^2\le16/3\). Indeed on each ray the
lengths in decreasing order decay by a factor at most \(1/4\), even across
the subdivision join. If \(L\) is the largest retained length then
\({\rm tr}(Q_R)\le3 L^2/(1-1/16)\); projection onto its own direction shows
\(K_R\le{\rm tr}(Q_R)/L^2<4\). For every functional \(\phi\) the absolute
projected sum on each ray is at most \(4/3\) of its largest absolute projected
step. Cauchy-Schwarz across three rays gives
\((\sum_R\phi(s_i))^2\le (16/3)\sum_R\phi(s_i)^2\). The supremum of this
ratio is \(M_R^2\), by whitening. Every possible peeling order therefore
retains bounded effective size and bounded standardized drift until rank loss.
This is an obstruction to a mandatory stopping scale for these statistics,
not a lower bound on the probability of simplicity.

## 4. Strictness at depth two for all \(n\ge6\)

Write \(m=n-2\). We show that for some choice of the two marked labels, a
fraction at least \(1/[(m-1)(m-2)]\) of the downward cycles lose at least
one of their \(2m\) available simple placements. There are \(m(m+1)\) total
placements per cycle, giving the bound at the head of the note.

We use the verified depth-two charging proof and the preceding note's
zonotope criterion. Here are the geometric inputs precisely. Normalize an
isolated marked pair to horizontal \(A=(\alpha,0)\) and vertical \(B=(0,\beta)\),
with all reversed remaining steps \(z\) advancing in \(w=x+y\). Use graph
ordinate \(f=\alpha y-\beta x\). The two marked slopes are \(a=-\beta<b=\alpha\).
The open normalization is achieved by taking the isolating functional as
\(x+y\), scaling the positive coordinates along the two basis vectors.
Every gap of the reversed downward cycle has capacity two. For a separated
placement charged at one marked slot, its two incident graph pieces straddle
that slot line, and the two pieces at the *other* marked slot lie on the
same side of its slot line. These are exactly the clauses of
IsA0Pos, IsB0Neg (charge horizontal), IsA1Neg, IsB1Pos (charge vertical)
in Rwd/DepthTwo.lean. At a slot of slope \(s\) the two end differences have
signs of \(-(f'_- -s)\) and \(f'_+-s\). Thus a charge requires slopes on
the same side of \(s\) at its own gap, and on opposite sides of the other
marked slope at the other gap. Adjacent placements at a gap compare the graph
to two wedges, one with initial/final slopes \(a,b\), the other with \(b,a\);
each can contribute at most once and only with strict one-sidedness.

We work first in general position. Each marked coordinate must be positive
on some other original step as well, since depth is at least two. Thus
both high reversed steps (\(z_x<0,\ f'>b\)) and low reversed steps
(\(z_y<0,\ f'<a\)) exist. If there are two of each, prescribe two disjoint
low-to-high adjacencies; they occur with probability \(1/[(m-1)(m-2)]\)
by contracting both ordered pairs. At most one such transition can receive
both charges by Section 3 of the directional-variance note: no separated
charge works, and the upper wedge requires a unique global minimum.

Otherwise interchange the marked axes if needed so there is a unique low
reversed step, say \(-C\). In the basis \(A,B\), the original \(C\) has
negative first and positive second coefficient (it is unmarked and lies
strictly on the negative side of the isolating functional). Consequently
\(B\) is strictly inside the positive cone of \(A,C\). Write the remaining
original steps as \(-w_i\), \(1\le i\le n-3\). In the basis \(A,C\) every
\(w_i\) has both coefficients positive. Indeed its \(C\)-coefficient is
positive by uniqueness of the low step and general position. For the other
coefficient apply the original isolating functional, positive on \(A,w_i\)
and negative on \(C\). In these coordinates **both** pairs \(A,B\) and
\(C,B\) can be isolated: take a functional close to the first or second
coordinate, respectively, slightly negative on the unused axis.

Call \(w_i\) shallow on the \(A\)-side of the interior ray \(B\), steep on
the \(C\)-side. Both types exist: testing a functional vanishing on \(B\)
and its negative requires at least two strictly positive original labels
on each side, while \(A,C\) supply only one each. No \(w_i\) is on the
ray \(B\) in general position. For each mixed pair \(u,v\), with \(u\)
steep and \(v\) shallow, uniquely write
\[
                              B=r u+t v,\qquad r,t>0 .
\]

**Case 1.** Some mixed pair has \(\max(r,t)\ge1\). Exchange the roles of
\(A,C\) and of \(u,v\) if necessary to arrange \(r\ge t,\ r\ge1\).
Use marked pair \(A,B\). In this normalization \(u\) is high, \(-C\) is
low, and \(v\) is another reversed step. Prescribe the three consecutive
reversed steps \(-C,u,v\), an event of probability \(1/[(m-1)(m-2)]\).
At the transition from \(-C\) to \(u\) no separated charge works. Starting
the period with \(u,v\), the graph passes through \(u+(t/r)v=B/r\).
This is an interior abscissa, since the period ends with \(-C\) of positive
width. At \(B/r\) the graph touches the upper wedge on its initial vertical
leg, including the corner if \(r=1\). The upper wedge fails strict
one-sidedness. Hence that vertex loses a charge. This also explains why
equality of coefficients or contact at a waypoint is sufficient.

**Case 2.** Every mixed pair has \(0<r,t<1\). A separated insertion of \(B\)
in any mixed gap of the \(w_i\)'s is impossible in a simple walk. In physical
traversal the three steps there are \(-u,B,-v\) or their reversal. With origin
at the end of \(-u\), the point \(r u=B-t v\) is interior to both flanking
edges. Separation ensures the other marked step has not split this triple.

There are \(n-3\ge3\) vectors \(w_i\). By exchanging \(A,C\) choose at least
two shallow ones. In the \(A,B\) fiber, prescribe these specific two labels as
the two neighbors of \(-C\) in a specified order. This costs the same
\(1/[(m-1)(m-2)]\). All \(w_i\) have slope above \(a\), because their
\(B\)-coefficient is positive in the \(A,B\) basis. The shallow ones have
slope below \(b\), the steep ones above \(b\), by the sign of their
\(A\)-coefficient. The step \(-C\) has slope below \(a\). Therefore every
gap crossing the slope \(b\) is now a mixed \(w_i,w_j\) gap. At least one
exists, since both types occur.

There is **no separated charge to a horizontal slot anywhere in this cycle**.
Its vertical partner would require a gap crossing slope \(b\), where insertion
of \(B\) was just proved fatal. Fix any mixed gap. It also cannot receive a
separated vertical charge since its slopes straddle \(b\). Finally it cannot
receive both adjacent charges. For a shallow-to-steep transition, the wedge
starting with \(b\) and ending with \(a\) lies below the graph near the start
and above it near the end. For a steep-to-shallow transition, use the wedge
starting with \(a\) and ending with \(b\): the same two strict comparisons
hold. Thus at most one placement is charged at this gap. This finishes the
deficit count in both cases.

For the passage to arbitrary closed lists, depth at least two persists under
small closed perturbations: the second-largest projection on each unit normal
is positive and has a positive minimum by continuity and compactness. Use the
trunk sign-preserving perturbation for a depth-at-most-two witness to make
the two exceptional steps strictly positive, all others strictly negative,
and the list general position. Take it within the neighborhood preserving
every originally simple order. The perturbed list still has depth exactly two,
so the same uniform numerical gap transfers back. This includes repeated
vectors, boundaries of the half-plane witness, and all ties. The use of
\(n\ge6\) is essential in Case 2: at \(n=5\) the two shallow neighbors may
not exist, consistently with the verified pentagon maximizer.

As a finite arithmetic check of the two branches, take \(w_i=(4,1),(3,1),(1,4)\),
\(A=(8-B_x,0), C=(0,6-B_y)\). For \(B=(1,1)\) every mixed representation
has both coefficients below one; for \(B=(4,4)\) the pair \((3,1),(1,4)\)
has a coefficient above one. Direct integer segment tests on the six downward
cycles for the \(A,B\) marking give respectively 4--5 and 5--7 simple placements
per cycle, against capacity 8. The proof uses the deficiency events above,
independently of this check.
