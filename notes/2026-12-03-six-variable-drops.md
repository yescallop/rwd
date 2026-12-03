# Exact depth three with six independent downward drops

**PROVED-INFORMAL.** Take three labeled steps $(1,-a_i)$, three
$(-1,-b_i)$ and $m\ge3$ vertical steps $(0,h_j)$, with all $a_i,b_i,h_j$
positive and $\sum h_j=\sum(a_i+b_i)$. Put $n=m+6$. Then
\[
                           p(s)\le {2\over n-1}.
\]
The six sloping edges can have six different directions. Each vertical
step forms a strictly enclosing triple with any right and left step.
Three disjoint triples give depth at least three, and a functional close
to horizontal isolates the three right steps. Thus the depth is three.
Invertible linear changes of coordinates preserve the conclusion. More
generally $\min a_i+\min b_i>0$ allows a vertical shear making all six
drops positive. This extends the
[equal-drop calculation](2026-12-03-three-by-three-rays.md).

## Extremal gaps and disjoint peaks

Remove the vertical steps, leaving a cyclic binary word with three right
steps and three left steps. Root it uniformly among its six slots. Its
20 sign words are equiprobable. Conditional on the signs, the two
triples of drops are independently permuted in their slots. The vertical
gap counts have the uniform weak-composition law, with an independent
permutation of the vertical labels. Conditional on the unordered multiset
of six gap heights (including zeros), they are exchangeable and independent
of all core assignments. Write $e$ for the number of zeros and $K=6-e$.

Work with the odd side on the left. At each global minimum in abscissa
the gap must be empty, since a vertical upward segment there would have
its odd side in the exterior half-plane. At every global maximum the gap
must be occupied. At a bare maximum the incoming right step and outgoing
left step have negative determinant, whereas the odd sector at an exposed
maximum must be inside the west half-plane and give a positive turn.
These statements apply separately at tied extrema. They use the finite
ray-parity rule for an embedded polygon. Reflection exchanges the two
traversal senses, interchanging the populations of three.

Call a right-to-left switch a peak, including ones below the maximum.
If its right and left drops are $a,b$ and its gap has height $H>0$,
simplicity requires $H>a+b$. Indeed at distance $t=H/(a+b)$ left
from the gap their sloping flanks meet if $t\le1$. At equality the
nonadjacent closed segments still meet. Different peaks use disjoint
right and left labels. Complete these peak pairs to a matching of all
three pairs of slots by a rule depending only on the sign word. The
three pair demands $D_i=a+b$ are exchangeable, and sum to the total
height of the vertical labels.

Fix the empty set of slots and let $t$ be the number of occupied peaks.
If $K\ge3$, assign distinct occupied gap heights to the $t$ peak demands,
and sample $3-t$ further distinct occupied heights to complete three
comparisons. This can be done by choosing the additional slots before
assigning the height values. The three comparisons are exchangeable.
All three strict wins are impossible by the total-height identity.
The chance the $t$ designated comparisons all win is at most
$(3-t)/3$, including $t=0,3$. For $K<3$ use the bound one.

## The core with one peak

Such a core consists of a single right run and a single left run.
From its top abscissa down to its bottom there are three unit strips.
Let $D_1,D_2,D_3$ pair the right and left drops in each strip in this
order. Conditional on an empty bottom gap, list the five other gap
heights $H_1,\ldots,H_5$ from right to left, with any fixed order at
each tied level. There is one top gap, then two gaps at each of the two
intermediate levels. Necessarily
\[
                  H_1>D_1,\qquad H_1+H_2+H_3>D_1+D_2.
\]
To see the signs, at a regular vertical slice the right-going crossing
is lower and the left-going crossing is upper by ray parity. Their
height difference is the net rise of the arc to the right of the slice.
Take the limit from the right at each intermediate level. The two limit
points belong to different core visits, so equality violates simplicity.
The full drops in the included strips and exactly the gaps strictly to
the right give the two displayed differences.

These inequalities cost at most $1/3$, even conditional on the multiset
of heights and the bottom gap being empty. Split the five heights in
their exchangeable order into three consecutive groups with a uniformly
rotated size vector $(1,2,2)$, independently of the demands. Every
rotation uses at least one slot in the first group and at least three
in the first two. The displayed strict inequalities therefore imply
strict positivity of the first two cumulative group totals minus demands.
That difference triple is cyclically exchangeable and totals zero. At
most one of its three roots is strictly positive at both proper prefixes,
since it must follow a unique minimum of the cyclic partial heights.
Zeros among the heights and ties in the demands cause no issue.

## Finite count

For transparency the following are the four contributions to the
upper bound $g_e$ for one traversal sense, conditional on $e$. Rows
are indexed by the numbers of peaks, global maxima and global minima.
Each entry already includes the frequency of the binary words.

| peaks, maxima, minima | $e=0$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| 1,1,1 | 0 | 1/60 | 1/30 | 1/20 | 1/15 | 1/20 |
| 2,2,1 | 0 | 1/60 | 1/50 | 3/200 | 1/50 | 0 |
| 2,1,2 | 0 | 0 | 1/150 | 1/50 | 3/50 | 1/20 |
| 3,3,3 | 0 | 0 | 0 | 0 | 0 | 0 |
| $g_e$ | 0 | 1/30 | 3/50 | 17/200 | 11/75 | 1/10 |

To reproduce the table, the profile multiplicities are $6,6,6,2$.
For each word, average over all $\binom6e$ empty sets. Count zero unless
all minima are empty and all maxima occupied. Otherwise use $(3-t)/3$
when $K\ge3$ and one when $K<3$. In the first row take the smaller of
this average and $e/18$, from the bottom-gap probability $e/6$ and the
strip bound. Then multiply by the profile frequency. This enumeration
conditions only on the *positions* of the empty gaps.

Finally $e$ has mass $\binom6e\binom{m-1}{5-e}/\binom{m+5}5$, and
$\mathbb E e=30/(m+5)$. To check $\mathbb E g_e\le1/(m+5)$,
expand the numerator of $\mathbb E(e/30-g_e)$ in the basis
$\binom{m-3}{j}$ using Vandermonde. Its coefficients for $j=0,1,2,3$
are $3/10,1/2,1/2,1/10$, and the higher coefficients vanish. This
also handles $m=3$ and the negative individual difference at $e=4$.
Summing the two traversal senses proves the theorem.
