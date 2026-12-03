# Sharpness when every rise falls below the combined secondary drop

**PROVED-INFORMAL.** For every $m\ge11$ there are full-dimensional open
sets of exact-depth-three lists, $n=m+3$, with every rise strictly
between the larger and the sum of the two secondary drops, satisfying
\[
  p(s)\ \ge\ \frac{2}{n-1}\,
                    \frac{(m-7)(m-10)}{m(m+1)} .
\]
Consequently the leading coefficient two in the
[uniform upper bound](2026-12-03-three-descents-leading-constant.md)
is sharp even when **no** single rise covers the combined drop.

Take $m$ rising steps $(x_i,1)$, exactly three negative $x_i$ and the
others positive, summing to zero and having no nonempty proper zero
subsum. Such choices exist by excluding finitely many proper
hyperplanes in the relatively open sign region. The three descending
steps are vertical, with two secondary drops $3/5$ and a distinguished
drop $m-6/5$. There are three disjoint enclosing triples by pairing
each descending label with a positive and a negative rising width.
The height marking gives the matching upper bound on depth.

Root after the distinguished label. The rising order is uniform.
In each rising cycle its horizontal bridge has two strict excursion
roots, at the minimum and maximum. Their fraction is $2/m$. Fix such
a linear rising order. Insert the two labeled secondary steps at
distinct internal gaps, leaving at least two rising steps between
them, and require the rising widths on both sides of each occupied
gap to have the same sign. The resulting polygon is simple.
Indeed all intermediate points of the resulting open path, apart
from its joins with the distinguished vertical, are strictly to one
side of its line by the excursion. Away from the height intervals
traversed by the two short drops, the open path is strictly rising
on each traversing edge and covers a regular height only once. The
two drop intervals are strictly disjoint: their top levels differ by
at least $2-3/5>3/5$. Each adjacent rising edge covers the whole
drop interval, since its rise is one. At those levels the only pieces
are that downward step and its two neighboring rises (also by
continuity at the interval endpoints). Their common sign of horizontal
width puts the two open rising flanks on opposite sides of the short
vertical. They meet it only at their prescribed joins. This checks
the whole path including contacts at extremal levels.

Of the $m-1$ internal gaps at most six change horizontal sign, as
each such gap meets one of three negative widths. There are at least
$m-7$ choices for the first secondary, and at least $m-10$ for the
second after excluding that gap and its two neighbors. With the
distinguished root fixed, all $(m+1)(m+2)$ interleavings of the two
labeled steps with the rising order are equiprobable, including
ordered insertions in a common gap. Multiplication by $2/m$ gives
the stated inequality. All the counted simple orders persist under
a common sufficiently small closed perturbation. The height margins
and three enclosing triples are strict, so the perturbed lists can
have all directions distinct. The two secondary slopes still have
only three rising slopes on one side. The disjoint-quadruple count in
[the separated-gap criterion](2026-12-03-separated-secondary-gaps.md)
is just $O(m^2)$ here, below its sufficient order-$m^3$ threshold.
