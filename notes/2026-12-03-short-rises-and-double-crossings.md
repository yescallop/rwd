# Paying for short rises with two disjoint local crossing tests

**PROVED-INFORMAL.** Consider three descending labels $u,t_1,t_2$ and
$m$ rising labels in a closed list. Call a rise tall if its height is
strictly larger than the combined drop $D$ of $t_1,t_2$. Let $t\ge2$
be the number of tall rises and $q=m-t$. Among the tall rises let $l$
have slope strictly below both secondary slopes, and $h$ strictly
above both, with slope always meaning horizontal divided by vertical
increment. Define $\mu=2lh/(m-1)$. Then $p(s)\le2/(n-1)$ whenever
\[
 \mu(\mu-1)\ \ge\
 m+(m+1)\left(8q+\frac{2q(q-1)}{t+1}\right).                 \tag{1}
\]
The $q$ other rises can have arbitrarily small heights and arbitrary
directions. For instance $l,h\ge 2m/5$ and $q\le m/100$ suffice for
all sufficiently large $m$: the coefficients of $m^2$ on the two
sides are respectively at least $0.1024$ and at most
$0.08+0.0002/0.99$. Depth is at most three throughout. For $q=0$
the unrestricted [tall-rise theorem](2026-12-03-three-descents-tall-rises.md)
is stronger.

## What survives between tall rises

Use the same map on every simple cycle: delete $u$ and reverse the
two pieces of its run of consecutive descending labels, preserving
their vectors and every rising label. Thus an image and a proposed
slot still specify at most one preimage. Fix the cyclic order of the
$m$ rising labels. Each interval between successive tall labels has
$s_i$ short rising labels and $w_i=s_i+1$ ordinary insertion gaps.
If it receives $r_i$ secondary labels, it contains $w_i+r_i$ possible
slots to restore $u$. Call this interval mixed if both $s_i,r_i>0$.

For a cut in an interval with $s_i=0$ the comparisons with its
bounding rises and all vertices in other tall intervals still hold.
In fact the cut run descends and the first and last tall rises cover
it. All vertices between these two rises have height in $(0,H)$,
$H=-u_y$, since at least one tall rise has been used and at least
one remains. The low regular slice and connectivity of the middle
arc give the same side of $f(P)=H P_x+u_x P_y$ as in the tall-rise
proof. For an interval with $r_i=0$ the portion before the first
tall rise and the portion after the last are themselves rising. For
a cut there the entire open residual path is in $(0,H)$: on the
initial and terminal pieces use strict rise and the first and last
tall margins, and between those tall rises use the preceding band
argument. Simplicity forces a strict global $f$-minimum or maximum
at that slot. This statement concerns candidate cuts, and holds
irrespective of short rises in other intervals.

Thus with no mixed interval the proof for tall rises applies: an
embedded run between tall rises gives at most one candidate per sense;
a pure rising interval also gives at most one. Candidates of the
same sense in different intervals give contradictory $f$ comparisons.
A defective descending run must itself be cut. With a mixed interval
present, the total number of preimages with a cut *outside all mixed
intervals* is still at most two. Indeed a nonmixed descending run now
has at most one secondary label. If defective it localizes all such
cuts to its two slots, and otherwise use the one-per-sense argument.
Bound preimages cutting any mixed interval by its full slot count.

## Counts on the fixed rising cycle

Use a baseline of two preimages per residual cycle, counting both
senses. There are $m(m+1)$ labeled placements of the two secondary
labels. Placements together in a gap bounded by two tall rises have
total surplus at most $2m$ over all gaps, by the five-row order-type
table in the tall-rise proof. Placements with no mixed interval and
with distinct secondary gaps have no surplus. If $Z$ ordinary gaps
join a tall rise of the low group to a tall rise of the high group,
in either order, placing the two secondaries at distinct such gaps
forces two defective singletons. This saves $2Z(Z-1)$ against the
baseline. Each rising flank individually exceeds either secondary
drop, so the crossings occur in the interiors of the rises.

The possible surplus from mixed intervals is bounded by
\[
 2(m+1)\sum_{i:s_i>0} w_i(w_i+2).
\]
Indeed such an interval contributes at most $w_i+2$ slots if hit.
For each of its $w_i$ gaps and either designated secondary label
there are $m+1$ choices for the other label, including both orders
in the same gap. This union bound does not require independent gap
placements. It can overcount an interval hit twice.

Now average uniformly over the cyclic orders of the rising labels.
By directed adjacency $\mathbb E Z=2lh/(m-1)=\mu$, so
$\mathbb E Z(Z-1)\ge\mu(\mu-1)$. Rooting at a fixed tall rise gives
a uniform weak composition of $q$ into $t$ short-run counts. Therefore
\[
 \mathbb E\sum_i s_i(s_i-1)=\frac{2q(q-1)}{t+1}.
\]
For example, for $q\ge2$ the numerator in counting one specified part
with weight $s(s-1)$ is the coefficient of $z^q$ in
$2z^2(1-z)^{-t-2}$, against $(1-z)^{-t}$ unweighted. The cases
$q=0,1$ give zero. For $s>0$ we have
$(s+1)(s+3)=s(s-1)+5s+3\le s(s-1)+8s$.
Condition (1) now covers the two possible surpluses with the indicated
double-crossing saving. The average is at most two preimages per
residual cycle, giving the claim. Horizontal perturbations preserving
closure make all needed slopes generic while preserving the strictly
counted groups and all originally simple orders. Heights, including
short rises of height exactly $D$, can be left fixed.
