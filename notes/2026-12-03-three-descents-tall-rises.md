# Three descending labels and arbitrarily directed tall rises

**PROVED-INFORMAL.** Suppose some height coordinate on a closed planar
list has exactly three strictly descending labels $u,t_1,t_2$ and all
other labels rise. If each rise exceeds the **sum of the drops of**
$t_1,t_2$, then $p(s)\le 2/(n-1)$. Lengths, slopes, and the horizontal
component of $u$ are unrestricted. This removes the angular exclusion
in [tilted run reversal](2026-12-03-tilted-run-reversal.md) for three
descending labels. The proof counts both senses together.

By openness of simplicity we may perturb in the closed-list subspace,
preserving the strict height hypotheses. We use distinct slopes of all
individual labels and exclude equality of a rising slope with that of
$t_1+t_2$. These are proper polynomial exclusions for the sizes of
interest, by varying horizontal components against a spare label at
fixed heights. We may suppose at least three rises, since otherwise
the known small cases apply. If either secondary slope is outside the
range of the rising slopes, a functional leaves at most two descending
labels. In fact write $\sigma(v)=v_x/v_y$. If $\sigma(t_i)$ is below
the range, take $x-r y$ for $r$ strictly between it and the range;
all rises and $t_i$ are positive. Above the range use $r y-x$.
The depth-two theorem then applies. Hence both secondary slopes are
strictly inside the range.

## Counting preimages of reordered residual cycles

Delete $u$ and reverse the two parts of its descending run as in
[the injection](2026-12-03-tilted-run-reversal.md), sending full simple
cycles of **both** senses into residual cycles. Fix the cyclic order of
the rising labels in an image. Between consecutive rising labels $b,c$
is a run of $\ell$ secondary labels, with vertices $Q_0,\ldots,Q_\ell$.
Write $L_b=x-\sigma(b)y$, and likewise for $c$. A cut $j$ of this
image has exactly one inverse construction. A left-odd inverse requires
\[
 L_b(Q_i)>L_b(Q_j)\ (i<j),\qquad L_c(Q_i)>L_c(Q_j)\ (i>j).
\]
For right-odd reverse both signs, by horizontal reflection. For each
sense at most one run supplies preimages: the value of
$f(x,y)=Hx+u_x y$, $H=-u_y$, at a left-odd cut is less than at
every vertex of every other run, and for right-odd it is greater.
As in the injection, comparisons use the corresponding inverse,
which preserves the cut vertex and all other runs.

Call a run defective if the polygonal string consisting of $b$, the
run, and $c$ fails to be embedded. Any successful inverse must cut
that run, since an inverse on another run retains this complete
string up to translation. This also holds when two runs share a
bounding rising label. Two defective runs give zero preimages.

For an embedded nonempty run there is at most one candidate per sense.
Throughout its open height range both $b,c$ are graphs of abscissa
over height. They are disjoint there and cover the entire range by
the tall-rise hypothesis. The descending run connects their opposite
ends and is strictly between them at interior levels: it cannot leave
that interval without meeting one of them, and cannot stay outside
both while connecting them. If $b$ is the left graph, all vertices
after $Q_0$ are strictly right of its line and all before $Q_\ell$
are strictly left of the line of $c$. Thus a left candidate can only
be $0$ and a right candidate only $\ell$. Interchange ends if $c$ is
the left graph. Empty runs have just one slot. Hence if every run is
embedded the entire image has at most two preimages.

For a singleton with slope $s$ the run is defective whenever $s$ is
strictly between the slopes of $b,c$. Indeed $-t$ is a positive
linear combination of $b,c$, with both coefficients less than one
by their heights, giving an interior crossing between the two rises.
Any image with only empty and singleton runs has at most two preimages:
apply the embedded case, or use the two slots of its defective run.

## The only possible surplus

If both secondary labels occupy the same gap, compare their two
orders. Denote the bounding slopes by $B,C$, the ordered secondary
slopes by $x,y$, and their weighted average by $v=\sigma(t_1+t_2)$.
It is strictly between $x,y$. With generic slopes the number $k$ of
slots passing the required comparisons in at least one sense is
\[
 k={\bf1}_{(x-C)(v-C)>0}
    +{\bf1}_{(x-B)(y-C)<0}
    +{\bf1}_{(v-B)(y-B)>0}.
\]
These are slots $0,1,2$, respectively, using negative vertical
increments in translating signs. The full string at this gap is
embedded exactly when the four numbers $x-B,v-B,y-C,v-C$ all have
the same sign. Indeed this is the strict-between-graphs test at the
two ends and the inner vertex. Linearity gives it on both subsegments
and keeps the bounding graphs strictly ordered throughout the run.
Outside its height interval the two rising segments cannot intersect
one another: $b$ ends at the top and $c$ starts at the bottom.
Thus an upper bound on all preimages is $2$ in the embedded case
and $k$ in the defective case.

Here is the full case count for the sum of those bounds over the two
secondary orders. Let $h$ count the secondary slopes strictly between
$B,C$, and let $z$ indicate that $v$ is strictly between them.

| $h$ | $z$ | combined upper bound |
|---:|---:|---:|
| 0 | 0 | 4 |
| 0 | 1 | 4 |
| 1 | 0 | 5 |
| 1 | 1 | 4 |
| 2 | 1 | 6 |

Equivalently the surplus over four is at most $h$. The table can be
checked by the following finite order-type proof. Replace the five
distinct numbers by their ranks, which preserves all tested signs.

~~~python
from itertools import permutations
seen = set()
for B, C, s, t, v in permutations(range(5)):
    if not min(s, t) < v < max(s, t):
        continue
    lo, hi = sorted((B, C))
    h = int(lo < s < hi) + int(lo < t < hi)
    bound = 0
    for x, y in [(s, t), (t, s)]:
        a = [x-B, v-B, y-C, v-C]
        k = ((x-C)*(v-C) > 0) + ((x-B)*(y-C) < 0) + ((v-B)*(y-B) > 0)
        bound += 2 if min(a) > 0 or max(a) < 0 else k
    seen.add((h, int(lo < v < hi), bound))
assert seen == {(0,0,4), (0,1,4), (1,0,5), (1,1,4), (2,1,6)}
~~~

Let $A_i$ be the set of gaps of this fixed rising cycle whose two slopes
bracket $\sigma(t_i)$, and $a_i=|A_i|$. Each $a_i\ge2$, since the
cycle visits both sides. Summed over gaps, the possible surplus for
together placements is at most $a_1+a_2$. Distinct placements with
$t_i$ in a gap of $A_i$ give two defective singletons and save two
preimages apiece below the baseline two. Their number is
$a_1a_2-|A_1\cap A_2|$, since the secondary labels are distinguished.
Consequently the saving covers the surplus:
\[
 2(a_1a_2-|A_1\cap A_2|)\ \ge\
 2\min(a_1,a_2)(\max(a_1,a_2)-1)\ \ge\ a_1+a_2.
\]
For the last inequality use both counts at least two, or bound the
middle expression below by $2\max(a_1,a_2)$. Thus at most two simple
full cycles per residual cycle on average map to this rising cycle.
Every labeled residual cycle is counted once, including both orders
when the secondaries are together. The factorial ratio gives the
asserted bound. Finite perturbation transfers it back to ties.
