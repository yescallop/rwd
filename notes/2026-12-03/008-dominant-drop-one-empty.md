# One empty gap with unequal widths and a dominant drop

**PROVED-INFORMAL.** Take a closed list with (kge3) nonvertical
steps and (m) positive vertical steps. One distinguished step is
(u=(a,-H)), with (a>0). All other nonvertical steps have strictly
positive drops of total (D), where (D) is less than the smallest
vertical label height. Their signed horizontal widths are arbitrary.
Condition on any attainable multiset of the (k) vertical gap heights
having exactly one zero. In each traversal sense,
[
                 Pr(	ext{simple in that sense})le {1over k(k-1)}.
]
For generic widths there is equality. The conditions and proof are
invariant under reflection if the distinguished width is negative.
In particular the sharp one-empty constant (1/30) extends to unequal
widths at (k=6) in this regime.

Use oriented cycles. Call a simple order left-odd when its local odd
ray-parity side is on the left. If the gap just before (u) is
occupied, its upper endpoint (the start of (u)) is the unique highest
vertex. In fact, starting at the bottom of (u), with height zero,
every vertex before that final upward string has height at most
((H+D)-h_{min}<H). The final string increases strictly to (H).
At this vertex the turn from upward to (u) has determinant
(-a h<0). The sector above the vertex is exterior, so a left-odd
polygon makes a positive turn there. This uses only local ray parity.
Thus the gap before (u) must be empty. This part holds for any number
of empty gaps.

The required gap is empty with probability (1/k). Conditional on
this, delete (u) and read the remaining (k-1) blocks starting at
its lower endpoint, each an occupied upward string followed by one
nonvertical step. The two orders of the remaining labeled steps and
of the tagged gap heights are independently uniform. This follows
from the uniform gap composition and independent vertical-label order,
using tags also for equal heights. Thus conditional on the resulting
cyclic order of paired blocks, the root is uniform.

The total block displacement is (-u). In coordinates with base
point the bottom of (u), put (f(x,y)=Hx+ay=det(u,(x,y))).
The verticals strictly increase (f). Each block has positive net
vertical rise. The first (k-2) blocks, apart from the initial
point, lie in the open height band ((0,H)): their peaks are at
most (H+D-h_{min}<H), and their endpoints have positive height.
The first vertical starts strictly on the (f>0) side after leaving
the bottom. A simple path cannot then reach (f=0) within that band,
since the line segment there is part of (u). Hence every proper
block boundary has (f>0). Exactly one cyclic root at most can
have all proper partial sums strictly positive for zero total.
This gives the second factor, including ties. Reversing the order
reflects the closed path through a point and reverses its traversal.
It preserves the gap multiset and interchanges the senses.

Conversely, suppose the scalar block vertices on the residual cycle
are distinct. Root at their minimum. Each block first strictly
increases (f) and then varies it linearly, so its interior stays
on the positive side (a final nonvertical step parallel to (u)
can be excluded in the generic assertion). The residual path itself
is embedded. Its nonvertical steps occupy disjoint height intervals
in their traversal order, since between successive such steps is a
rise larger than (D). More explicitly, the peak just before one
such step is below the endpoint of the next, by a rise minus the sum
of their drops. A vertical string can therefore meet only its two
incident nonvertical steps. Consecutive vertical strings have distinct
abscissas because the intervening width is nonzero, and nonconsecutive
strings have disjoint height intervals. Subdivision within a string
preserves embeddedness. Closing by (u) gives a simple left-odd
polygon, since its other vertices lie on the left of (u).

For fixed drops and heights the distinctness exceptions are finitely
many proper affine hyperplanes in the widths, keeping (a) and the
sum of the other widths fixed. A tie on a proper consecutive set of
blocks involves a proper nonempty subset of the remaining widths,
which can be varied against a width outside that subset. Thus equality
holds simultaneously for all attainable one-empty multisets at
generic widths. For exact depth three take three right and three
left steps, (mge5), and all drops positive as above. Match three
right-left pairs to distinct verticals to get three disjoint strictly
enclosing triples. A near-horizontal functional isolates the three
right steps. Generic choices within these sign constraints include
unequal widths.

The other empty-gap counts require a further argument. In particular
if two bare nonvertical steps occur consecutively in the residual
path, their block boundaries can fall outside the height band.
