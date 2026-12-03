# Counting near-extremal rising gaps when the secondary drift is nonzero

**PROVED-INFORMAL.** Keep the individual-drop hypothesis and suppose
$\sigma(t_1)<\sigma(u)<\sigma(t_2)$ after ordering the secondaries.
Let $v_i=f(R_i)$, $w=f(t_1+t_2)$ for the transverse coordinate
$f=(-u_y)(x-\sigma(u)y)$. Write $b$ for the number of rising slopes
outside the secondary interval, $b<m$. On a fixed rising cycle take
the periodic gap coordinates $F_i$ for increments $v_i+w/m$.
Let $K_-,K_+$ count gaps within $|w|$ of the respective minimum
and maximum of $F$. The total possible surplus from exceptional
placements above the two-per-image budget is at most
\[
                    32\,[7b+34+7(K_-+K_+)] .                 \tag{1}
\]
This replaces the exact centering condition by a scalar counting
test on the rising labels.

Use the [centered cluster proof](2026-12-03-centered-secondary-clusters.md).
The support test at interior slots in a middle-slope neighborhood
uses only the strict sandwich of $\sigma(u)$, and is unchanged.
At a local exterior cut let $k$ be its underlying rising gap.
For a distant base vertex $j$, compare in the forward lift. The
transverse difference is $F_j-F_k-wd/m+\epsilon w$, where $d$ is
the number of rises traversed and $\epsilon$ is zero or one. Indeed
the short cluster of secondary labels is not split at either end.
The correction has absolute value at most $|w|$. For a left success
the distant global minimum therefore forces $F_k<\min F+|w|$,
unless its index is within eight of $i$. The maximum works for
right successes. Each exceptional index is within three indices
of its local cut's underlying gap, yielding the factor seven in (1).
Nonlocal successes already require support. The weak near-extremal
definition also covers ties.

**Elementary small-ball bound.** Suppose there are $g$ disjoint
pairs of rising labels whose $v$ values differ by strictly more than
$2|w|$. Under a uniform rising cycle,
\[
                \mathbb E K_\pm/m\ \le\ 3(g+1)^{-1/4}.
\]
Choose two gap indices independently and uniformly. If both are in
the same extremal band, the absolute arc sum between them is at
most $|w|$. Conditional on the cycle the chance of the first event
is $(K_\pm/m)^2$. Unconditionally the forward arc length is uniform
on $0,\ldots,m-1$ and its subset of labels is uniform at fixed
length. Bound the small-ball probability by $(m+1)/m$ times that
for a length uniform on $0,\ldots,m$. Generate the latter subset
by drawing $p$ uniformly in $[0,1]$ and including labels independently
with probability $p$: integration of the binomial masses gives
$1/(m+1)$ for each length.

Given $p$, the number $Z$ of disjoint pairs with exactly one member
selected is binomial with parameters $g$ and $q=2p(1-p)$. Reveal
the selected counts per pair and all unpaired choices. The $Z$ fair
orientations are independent. The centered increments retain the
same pair differences, each greater than the length of the target
interval. Successful orientations form an antichain under switching
from the smaller value to the larger one. Counting a uniform maximal
Boolean chain bounds their probability by
$2^{-Z}\binom Z{\lfloor Z/2\rfloor}\le\sqrt{2/(Z+1)}$.
By Cauchy--Schwarz and the binomial expansion,
$\mathbb E (Z+1)^{-1/2}\le [q(g+1)]^{-1/2}$.
Integrate, using $\int_0^1[p(1-p)]^{-1/2}dp=\pi$.
Then Jensen on $(K_\pm/m)^2$ gives the stated constant, since
$\sqrt{\pi(m+1)/m}<3$.

For example the exact conjectured bound follows if
\[
 \frac{(m-3)J}{m-1}\ \ge\
 32\,[7b+34+42m(g+1)^{-1/4}],
\]
using the directed count $J$ from the
[singleton-deficit proof](2026-12-03-distinguished-slope-deficits.md).
In particular at bounded opposite tail ranks, with the distinguished
slope between them, this closes every family with $m\to\infty$ and
$g\to\infty$ for all sufficiently large $m$. In the remaining case
with bounded maximal $g$, deleting the endpoints of a maximal such
matching leaves all rising projections in an interval of length
at most $2|w|$. Centering alone does not make that interval small
relative to the drift.
