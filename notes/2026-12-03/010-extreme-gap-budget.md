# An exact count using both extreme gaps

**PROVED-INFORMAL.** Consider any closed labeled list consisting of vertical
steps $(0,h_i)$, $h_i>0$, and steps $(a_j,-b_j)$, $b_j>0$.
Write $d,m$ for their respective numbers and $n=d+m\ge3$. Suppose a
specified vertical label $i_*$ satisfies
\[
                    \sum_{i\ne i_*} h_i \le \min_j b_j .
\]
Then $p(s)\le 2/(n-1)$. The heights and drops can all be real and the
downward steps can have different directions and lengths.

First assume all insertion gaps of a fixed downward cycle have distinct
abscissas. Orient a simple polygon with odd side to the left. Its maximum
gap must contain an upward run. Otherwise its two downward flanks meet at
the rightmost point, with the incoming flank moving right and the outgoing
flank moving left. A horizontal cut just above that point would have a
downward crossing furthest right. Alternation requires this crossing to
be upward. At the minimum gap there can be no vertical insertion. A regular
horizontal cut through the interior of such a run would have an upward
crossing furthest left, whereas the first crossing must be downward.
These cut rules use the elementary consistent-side ray parity for simple
polygons.

Let the incoming and outgoing downward edges at the maximum be
$v=(a,-b)$, $w=(-c,-f)$ with $a,c,b,f>0$, and let $H>0$ be the
total inserted in that gap. If $H\le\min(b,f)$, put
\[
               \lambda=\frac{cH}{cb+af},\qquad
               \mu=\frac{aH}{cb+af}.
\]
Both coefficients are strictly between zero and one, and
$\lambda v+\mu w=(0,-H)$. Thus in coordinates based at the end of
$v$, the point $-\lambda v=(0,H)+\mu w$ belongs to the interiors
of both downward flanks. Simplicity forces the maximum gap to contain
$i_*$. The exact threshold for this crossing is
$H<(cb+af)/\max(a,c)$, which can give the same conclusion on individual
cycles with larger secondary heights.

Conditional on the downward cycle, choose a uniform weak composition of
$d$ into $m$ gaps and an independent uniform linear order of the vertical
labels. The chance the minimum gap is empty is $(m-1)/(n-1)$.
Conditional on this, the other $m-1$ gaps are exchangeable, and the unique
gap containing $i_*$ is uniform among them. The probability of both
necessary conditions is exactly $1/(n-1)$. Reflection proves the same
bound for the other orientation. This count holds separately on each
downward cycle with distinct gaps.

For $m\ge2$ perturb only the horizontal increments in their sum-zero
hyperplane to avoid all zero proper nonempty subset sums. This makes all
gap abscissas distinct simultaneously and preserves the heights, drops,
and all previously simple orders by openness. For $m=1$, closure makes
the list collinear, so its simple probability is zero.

For example, take $m\ge 2d\ge6$, with at least $d$ positive and $d$
negative horizontal increments summing to zero. The drops can be prescribed
arbitrarily. Choose $d-1$ positive heights satisfying the displayed
condition, and set the last by closure. There are $d$ disjoint strictly
origin-enclosing triples, while the vertical functional has precisely $d$
positive steps. Thus these lists have exact depth $d$, including the
square-root scale. The proof extends the integer unit-strip result in a
different direction by allowing arbitrary drops under a total-height bound.
