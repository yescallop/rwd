# Separating the secondary gaps halves the rise threshold

**PROVED-INFORMAL.** Use a height coordinate with three descending
labels $u,t_1,t_2$ and $m\ge4$ rising labels. Suppose every rise is
strictly higher than the **larger** of the two secondary drops
$\delta_i=-(t_i)_y$. There is no requirement that a single rise cover
their sum. Among the rising labels count the ordered quadruples
$(b,c,d,e)$ of distinct labels for which the slopes of $b,c$ strictly
bracket $\sigma(t_1)$ and the slopes of $d,e$ strictly bracket
$\sigma(t_2)$. Write $N$ for this count, where $\sigma(v)=v_x/v_y$.
Then $p(s)\le2/(n-1)$ whenever
\[
                     N\ \ge\ 16m(m-1)(m-2).                  \tag{1}
\]
For example, if both sides of each secondary slope contain at least
$\epsilon m$ rising labels for fixed $\epsilon>0$, (1) holds for all
sufficiently large $m$. Indeed in choosing the second directed pair
the first removes at most two labels from either side, giving
$N\ge4(\epsilon m)^2(\epsilon m-2)^2$ for $\epsilon m\ge2$.
This allows **every** rise to fall below $\delta_1+\delta_2$.

Use the [three-descent run-reversal map](2026-12-03-three-descents-tall-rises.md)
and fix a rising cyclic order. First consider target placements in
distinct, nonneighboring gaps of that order. The two secondary labels
are then separated by at least two rises in each cyclic direction.
Every contiguous substring of a single residual period containing at
least one rise has positive total height: a substring with one
secondary loses at most the larger drop, and a substring containing
both has at least two rises. Each nonempty descending run is a singleton.
Here the map leaves the residual cycle unchanged.

For a candidate slot in such a singleton run, every vertex of another
run lies strictly within the height band of $u$. Indeed both the forward
and complementary substrings to it contain a rise. The path after the
first rise and before the last stays in this band by the same strict
inequalities on its vertices. The adjacent rises each cover the single
drop. Thus the complete middle-arc sign and the endpoint comparisons
at this cut hold exactly as in the three-descent proof. At a slot
between two rises, every nonempty proper prefix and suffix contains
a rise, so an entire simple residual open path has to be on one side
of $u$. Consequently the earlier two-preimage bound applies: at
most one run per sense, one slot per sense in embedded runs, and a
defective singleton localizes all preimages to its two slots.

If both singleton gaps bracket the respective slopes, each has an
interior crossing between its bounding rises (the positive cone
coefficients are less than one since each rise exceeds the singleton
drop). Two such defects give zero preimages. Relative to a budget of
two per residual cycle, each such placement saves two.

The exceptional placements put the two secondaries in the same gap
or neighboring gaps. There are exactly $4m$ of these, including both
orders in a common gap. **Every** residual image, including these,
has at most ten preimages. At a slot with two rising labels immediately
before and two immediately after it, the inverse makes no reordering.
Every proper nonempty prefix of the residual path is either entirely
rising or includes its first two rises, whose sum exceeds both drops
combined. The same applies to suffixes. Thus such a successful cut
must be a strict global minimum or maximum of $f(x,y)=(-u_y)x+u_x y$
on the residual cycle, giving at most two slots. Each secondary
label disqualifies just four slots from this argument, and each slot
specifies at most one inverse, yielding the additional eight. Testing
the four neighboring label types on the image is valid: reordering
descending labels within a run leaves all types in their old positions.
The exceptional surplus therefore totals at most $32m$ per rising cycle.

Averaged over uniform rising cycles, the number of double defects
counted above is $N/[(m-1)(m-2)]$. Contract the two specified, disjoint
directed rising adjacencies to see their exact joint probability.
Their two gaps are automatically distinct and nonneighboring as the
four labels are distinct. Place $t_1$ in the first and $t_2$ in the
second. This counts each eligible placement exactly once on its rising
cycle. Condition (1) makes the saving cover the possible surplus, so
there are at most two preimages per residual cycle on average. The
factorial ratio gives the result; closed horizontal perturbation
preserves the strict comparisons used to count $N$ and all originally
simple cycles.
