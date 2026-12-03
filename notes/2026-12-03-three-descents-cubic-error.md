# Uniform cubic error under the individual-rise hypothesis

**PROVED-INFORMAL.** Suppose a closed list of length $n=m+3$ has three
descending labels $u,t_1,t_2$ and each of the $m$ rising heights
exceeds $\max(-t_{1y},-t_{2y})$. There is an absolute constant $C$
such that
\[
                       p(s)\le\frac{2}{n-1}+\frac C{n^3}.
\]
This improves the [quadratic error](2026-12-03-three-descents-leading-constant.md).
The constant from the proof is very large. The assertion concerns
the three-descent regime, not the supremum over all lists.

All counts below use raw deletion of $u$. For a fixed rising cycle
there are $m(m+1)$ residual placements. A mean total surplus $C_0$
over two preimages per placement gives excess at most
$C_0/[(n-1)m(m+1)]$ in simple probability. Work with sufficiently
large $m$ and generic horizontal widths at fixed heights. Openness
then transfers the uniform inequality to ties. Depth at most two
is settled separately. By the [rank cutoff](2026-12-03-one-secondary-rank-cutoff.md)
and [same-tail theorem](2026-12-03-same-tail-support.md), only opposite
tails with at most 36 rising labels in each need be considered.
Indeed in the same-end case $2\le r\le36$ and its saving grows
linearly in $m$ uniformly over these finitely many ranks.

Let $b\le72$ count the rises outside the secondary-slope interval.
At least one lies in each outer tail by depth. The nonneighboring
placements save, on average, at least
\[
             2(m-3)(m-72)/(m-1)\ \ge\ 2m-148
\]
by the [singleton-deficit proof](2026-12-03-distinguished-slope-deficits.md).
It remains to show the close placements have mean surplus at most
$2m+O(1)$. Use $f=(-u_y)(x-\sigma(u)y)$ and $w=f(t_1+t_2)$.
Exact centering is [already closed](2026-12-03-centered-secondary-clusters.md)
for large $m$. Reflect so $w>0$.

Choose the absolute threshold $G=10^{24}$. If at least $G$ disjoint
rising pairs have $f$ differences at least $w/32$, the
[scale estimate](2026-12-03-secondary-drift-scales.md) gives
$\mathbb E K_\pm/m\le 3\sqrt{65}\,G^{-1/4}$. By its exterior-slot
estimate and the [middle-slot estimate](2026-12-03-near-extremal-secondary-drift.md),
the mean close-placement surplus is bounded by
$32[7b+34+7\mathbb E(K_-+K_+)]$, whether or not the distinguished
slope is inside the secondary interval. The coefficient of $m$ here
is less than one. The nonneighboring saving covers it at large $m$.

Otherwise delete the endpoints of a maximal disjoint matching at
threshold $w/32$. This marks at most $2G$ rising labels, and all
remaining rising $f$ increments lie in an interval of length at
most $w/32$. If any remaining one has magnitude at least $w/4$,
the remaining increments have common sign and magnitude at least
$7w/32$. After centering by $w/m$ they have magnitude greater
than $w/8$ at large $m$. Between marked labels any such run has
at most nine vertices in a given band of length $w$, by monotonicity.
Consequently $K_\pm\le9(2G+1)$ on every rising cycle. The same
near-extremal argument gives a constant surplus before subtracting
the nonneighboring saving.

Finally suppose every unmarked rise has $|f|<w/4$. On any rising
cycle, at most $7(2G+72)$ indices have a marked or outer-tail rise
in their seven-rise neighborhood. At each such index charge the
old bound of $32$ surplus for its four close placements. At every
other index the two together orders cost at most six combined, by
the crossing with the preceding or following two-rise graph. The two
neighboring-gap orders each cost at most two except for a left-odd
success after the cluster or a right-odd success before it. Each
such type occurs at at most 17 indices on the rising cycle: two
far placements would give opposing strict transverse comparisons
with the same positive shift $w$. These are precisely the results
of the [middle-sector close count](2026-12-03-middle-sector-close-crossings.md)
and its [outside-slope extension](2026-12-03-outside-slope-close-crossings.md).
Allow an extra eight for each of the $4\cdot17$ rare cases using
the universal ten-slot bound. The close-placement surplus is at most
\[
                2m+32\cdot7(2G+72)+8\cdot4\cdot17 .
\]
Subtract the nonneighboring saving. The resulting upper bound is
absolute, independent of $m$, lengths, slopes and the chosen height
coordinate. Divide by the factorial ratio above and enlarge $C$ for
the bounded range of smaller $m$. This leaves a constant total
surplus to resolve in the worst case for an exact finite inequality.
