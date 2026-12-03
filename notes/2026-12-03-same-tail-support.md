# Recovering support in a common outer sector

**PROVED-INFORMAL.** Suppose $m\ge6$ and each rise exceeds either
secondary drop. If the two nearest rises on each side of a proposed
cut for $u$ all have slopes above both secondary slopes, every simple
success at that cut has $u$ supporting. The same holds with all slopes
below the secondaries. No hypothesis on the slope of $u$ is needed.

Write $s=\max(\sigma(t_1),\sigma(t_2))$ for the upper-sector case.
If $\sigma(u)\le s$, the [last-level test](2026-12-03-last-level-slope-test.md)
excludes both senses outright. Otherwise choose $r$ strictly between
$s$ and the minimum of $\sigma(u)$ and the four rising slopes.
The linear functional $L=x-r y$ strictly increases on the two
secondaries and on these four rises. Write the residual path from
bottom $O$ to top $O-u$ and translate $O$ to the origin. If a
noninitial point has height $y\le0$, it occurs before completion
of the second rise, since two rises outweigh all secondary drops.
Only the first two rises and secondaries can contribute to that
prefix, hence $L>0$. On the line of $u$ we would instead have
$L=(\sigma(u)-r)y\le0$. If a nonfinal point has $y\ge H=-u_y$,
apply the same argument to the remaining displacement, whose height
is $H-y\le0$ and which uses at most the last two rises. Points in
$0<y<H$ cannot hit the line by simplicity. Thus the entire open
residual path misses the line and is on one side. Horizontal
reflection proves the lower-sector result.

**Same-tail exact regime.** Assume generic horizontal slopes and
let $r$ be the number of rising slopes below the larger secondary
slope; reflect to use the other end if desired. Write $\mu_i$ for
$2L_iR_i/(m-1)$ as in the [single-rank cutoff](2026-12-03-one-secondary-rank-cutoff.md).
The exact bound holds whenever
\[
                  (m-3)\max_i\mu_i-2m\ \ge\ 224r.
\]
In particular it holds for all sufficiently large $m$ if both
secondary ranks from the same end are bounded, with arbitrary
distinguished slope. At depth three necessarily $r\ge2$: take
$x-r' y$ just above the larger secondary slope. At most $r$ rises
and one descent can be negative. For fixed $r\ge2$ the larger
secondary has $\mu=2r(m-r)/(m-1)$, tending to $2r$.

For the proof use **plain deletion** of $u$. On nonneighboring
singleton placements this is already the moving-defect map. For
each rising cycle with $a$ brackets of a chosen secondary, the
nonneighboring saving is at least $(m-3)a-2m$: across all locations
of the fixed secondary, each bracket is eligible $m-3$ times, and
the extra cost over the eligible count is at most two per location.

Index gaps by the rise $R_i$ just before them. For each $i$ there are
four exceptional placements: both labels in gap $i$ in either order
or one in each of gaps $i,i+1$ in either order. Call a slot local if
at least one of the two steps immediately before or after it is a
secondary. At most eight slots are local. A nonlocal successful slot
is a strict global minimum or maximum of the transverse coordinate
$f=(-u_y)(x-\sigma(u)y)$, since every proper prefix and suffix of
the residual period has positive height. At every local slot of these
four placements the two nearest rises on each side lie among
$R_{i-2},\ldots,R_{i+4}$ (indices cyclic). Unless one of these seven
labels is among the $r$ low rises, the support lemma gives the
same global-extremum test at every local slot as well. A fixed raw
residual cycle has at most two supporting insertions, by the strict
extrema of its periodic transverse coordinate. Thus only $7r$ indices
can incur surplus, bounded by $4\cdot8$ each. Averaging the saving
over rising cycles proves the assertion. Finite horizontal perturbation
preserves strict height margins and originally simple orders; the
generic-rank statement can be applied to any such perturbation.
