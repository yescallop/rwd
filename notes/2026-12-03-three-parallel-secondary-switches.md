# Three parallel labels: singleton switches pay for a double at the extreme

**PROVED-INFORMAL.** Take three positive vertical steps of heights
$h_1,h_2,H$ and $m$ other steps $(x_j,-b_j)$ with $b_j>0$,
forming a closed list of length $n=m+3$. If
\[
                            \min_j b_j\ \ge\ \max(h_1,h_2),
\]
then $p(s)\le2/(n-1)$. This allows $h_1+h_2$ to exceed every
downward drop. It gives the exact upper bound, including in the
sparse-angle regime, for the parallel lists in the
[sharpness construction](2026-12-03-three-descents-sparse-sharpness.md)
after flipping heights. Widths are arbitrary.

Perturb only horizontal widths in their zero-sum hyperplane to make
proper nonempty subsums nonzero; all originally simple orders persist.
We may take at least three widths of each sign: otherwise a nearly
horizontal functional, negative on the upward vertical, isolates at
most two labels, and the depth-at-most-two result applies. Thus $m\ge6$.
The cases $m\le2$ also follow from the small cases. Treat the collinear
case directly if there is only one downward label.

Fix the oriented downward cycle. Its $m$ gap abscissas are distinct.
In the left-odd sense its maximum gap must be occupied and its minimum
gap must be empty. This is the horizontal-slice test of the
[extreme-gap note](2026-12-03-extreme-gap-budget.md): a bare maximum
has a negative turn, and an upward string at the minimum would have
its odd side outside the supporting line. Both extremal gaps are
switches of the sign of $x_j$.

At **any** switch flanked by descending steps $v,w$, inserting just
one secondary of height $h_i$ gives a crossing. Indeed $(0,-h_i)$
is a strictly positive combination $\lambda v+\mu w$, since the
widths have opposite sign. We have $\lambda b_v+\mu b_w=h_i$ and
$b_v,b_w\ge h_i$, so each coefficient is strictly below one, also
at equality of heights. Thus the two descending segments meet in
their interiors across the inserted edge. The same test applies to
either type of switch.

There are $m(m+1)(m+2)$ equiprobable insertions of the three labeled
steps, by successive insertion. Those with $H$ in the maximum gap
and the minimum empty number $m(m+1)$: start with $H$ there and
insert the two others in sequence avoiding the minimum. This is the
exact one-sense budget. If $H$ is absent from the maximum, both
secondaries must be there by the singleton test. Their order and the
remaining gap for $H$ give at most $2(m-2)$ additional possibilities.

If there are at least four switches, designate two other switch
gaps using the downward order alone. Within the budgeted placements,
the event that a specified one of these gaps contains a singleton
secondary has size $2(m-1)$: choose its label, and insert the other
in a gap distinct from this gap and the minimum, counting both sides
of $H$ in the maximum. The intersection of the two singleton events
has size two. Hence at least $4m-6$ budgeted placements fail.

For $a$ positive widths a uniform rooted binary sign word has exactly
two switches with probability $m/\binom ma$, since the positive run
can start at any position. With at least three widths of each sign
this is at most $2/(m-1)<1/2$, using $\binom ma\ge\binom m2$.
Thus the average saving is at least $(4m-6)/2>2(m-2)$. It pays for
all the additional placements above. Reversal interchanges the senses.

For the unequal three-ray model, normalize the total on each of the
three rays to one in units of that ray's own total vector. Choose
one ray having three labels of fractions $a_1\le a_2\le a_3$.
Write $b_*,c_*$ for the smallest fractions on the other two rays.
If
\[
                         a_2(1/b_*+1/c_*)\le1,
\]
the exact bound holds. Choose the first total vector as upward unit
in height and assign the other two total vectors drops $\beta,1-\beta$
with $\beta b_*\ge a_2$ and $(1-\beta)c_*\ge a_2$. Such a height
functional exists because the three total vectors sum to zero and
span the plane. A transverse coordinate vanishing on the first ray
gives precisely the geometry above. This criterion applies to
arbitrary individual widths on the other rare ray and arbitrary
heights on the abundant ray.
