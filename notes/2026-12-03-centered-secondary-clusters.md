# Centering the two secondary steps localizes all exterior cuts

**PROVED-INFORMAL.** Assume the individual-drop height hypothesis and
$t_1+t_2$ parallel to $u$. For every $m\ge100000$ rising labels the
exact bound $p(s)\le2/(n-1)$ holds, with no restriction on the slopes.
Parallelism of the three individual descents is unnecessary. The
large cutoff keeps the finite estimates simple.

Put $f=(-u_y)(x-\sigma(u)y)$, so $f(t_1)+f(t_2)=0$. First suppose
the secondary slopes are distinct; $\sigma(u)$ lies strictly between
them. Take generic rising slopes, none equal to those of the three
descents. This is possible by perturbing just the horizontal widths
of the rises at fixed sum, preserving centering. If the secondary
slopes coincide, all three descents are parallel and the
[parallel-switch theorem](2026-12-03-three-parallel-secondary-switches.md)
already applies.

Use raw deletion, fixing the rising cycle and indexing its gaps
after $R_i$. Since the total rising $f$ displacement is zero, its
cyclic gap coordinates $F_i$ are periodic. Select one global minimum
and one global maximum, allowing ties. In the $4m$ close placements,
indexed as in [same-tail support](2026-12-03-same-tail-support.md),
call a slot interior if it splits the short word from the first
secondary through the second (including a possible intervening rise).

At a local **exterior** slot the $f$ value equals $F_k$ for the last
rise $R_k$ before that slot: either both secondary labels or neither
have contributed relative to the rising cycle. Here $k$ is within
three cyclic indices of $i$. If the global minimum is farther than
eight indices from $i$, its vertex is unchanged in $f$ and lies at
least two rises forward and two rises backward from the cut. This
vertex belongs to the central component between the last zero and
the first $H=-u_y$. Indeed every point after the second completed
rise is strictly above zero and every point with two full rises
remaining is strictly below $H$. The regular-slice sign in the
[last-level proof](2026-12-03-last-level-slope-test.md) would require
$F_{\min}>F_k$ for a left-odd success. The maximum works for
right-odd. Thus all local exterior successes are confined to at most
$34$ indices, irrespective of the number of rising labels.

At an **interior** slot, if the seven surrounding rises
$R_{i-2},\ldots,R_{i+4}$ all have slopes strictly between the two
secondary slopes, every simple insertion is supporting. In fact
any noninitial prefix with nonpositive height involves only one
secondary (possibly partial): reaching the other uses at least two
full rises on the long way round. Only the nearest two rising
labels can contribute. If the secondary is the lower-slope one,
the displacement of a negative-height prefix has slope at most
that secondary slope: subtracting rises of greater slope from the
opposite secondary only lowers the slope of the net downward vector.
For the upper secondary the slope is at least its slope. At zero
height a nonempty such prefix has strictly nonzero horizontal
displacement. A prefix made purely of part of a secondary has its
own slope. These tests exclude the line of $u$ below and at the
bottom. The terminal suffix comparison excludes it above and at
the top. Simplicity excludes it in the open height band. Nonlocal
slots already require support by the two-rises test. Consequently,
if $b$ rising slopes lie **outside** the secondary interval, surplus
over two occurs at at most $34+7b$ exceptional indices, at a cost
of at most $32$ per index.

For completeness, take exact depth three, since smaller depth is
settled. By the [rank cutoff](2026-12-03-one-secondary-rank-cutoff.md)
only ranks with at most 36 labels on the smaller side need attention.
If both tails are on the same end, their union has size $r\le36$ and
$r\ge2$ by depth. For $m\ge100000$, the moving-bracket saving
$(m-3)2r(m-r)/(m-1)-2m$ exceeds $224r$, so the same-tail theorem
applies. Otherwise $b\le72$ and at least one rise lies on each outer
side by depth. The [distinguished-slope deficit](2026-12-03-distinguished-slope-deficits.md)
saves at least $2(m-3)(m-72)/(m-1)$ on average. This exceeds
$32(34+7\cdot72)$ for $m\ge100000$. Thus two slots per residual
cycle suffice on average. Only the height assumption, centering,
and original simple orders must persist in the perturbation, and
all three do. For smaller $m$ the explicit surplus and saving
inequalities can also be used when they cross.
