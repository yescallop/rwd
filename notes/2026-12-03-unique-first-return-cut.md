# At most one first-return cut succeeds

**PROVED-INFORMAL.** Fix one cyclic order of any tagged polygonal blocks
of total displacement $E=(0,1)$. Among its $m$ cuts, at most **one** can
meet the incoming first-return test of the [audit](2026-12-03-first-return-audit.md).
A uniform cut therefore costs at most $1/m$. This is a deterministic
replacement for the window, persistence and width arguments.

Read the periodic lift in a fixed coordinate system. Its abscissa $x(t)$
is periodic, so all cut abscissas are comparable. Consider a successful
cut $t$, translate it to $(0,0)$ and insert the missing vertical edge
from $(0,1)$ to $(0,0)$. The test requires a simple closed polygon,
strict exposure at $(0,0)$ with $(0,1)$ inside the half-plane, a visit
to $x<0$, and forward and backward initial arms going to the right
with the forward one strictly steeper. Require the interior vertices
off the axis, as holds in the original general-position application.

The forward and backward first returns, measured from their own bases,
have heights $P,S$ with $S>0$ and $P\ge 1+S$. Indeed the backward arm
starts at height one inside the forward arc's closing side and enters
its odd region. Disjointness in the original polygon constrains its
return to $[0,P]$, and exposure and simplicity give both absolute
return heights greater than one. A strict left-side visit separates
these two arms in time; their combined durations are strictly less
than the period.

In the periodic lift immediately across $t$, the backward arm has
moved down by $E$. It closes against the axis from 0 to $S$. The
forward arm enters the odd sector of this closed arc by strict slope
order. Its return at $P>S$ lies outside. Thus it meets the backward
arm again. This contact is at $x>0$: the only axis points of either
arc are its endpoints, with distinct positive return heights, and the
forward arm cannot revisit zero at an intermediate time. The initial
flanks are distinct. In particular there exist times $a<t<b$ with
the **same planar point** and $b-a$ strictly less than one period.
All of $[a,b]$ except $t$ has abscissa strictly greater than $x(t)$,
by the first-return property. The parity facts here are just those
for a finite polygonal arc closed against a segment.

Every other cut $s$ giving an embedded open concatenation must lie
strictly inside $(a,b)$ modulo the period. Otherwise its one-period
open path contains both visits, up to a common translation, including
if $s$ is one of their times. Consequently $x(s)>x(t)$ for every such
$s\ne t$. In particular another successful cut would imply both
$x(s)>x(t)$ and $x(t)>x(s)$. The argument also permits ties among
unrelated cut abscissas. It never requires an embedded periodic window.

For the gap model this gives $(1+e-1)/(k-1)=e/(k-1)$ for a specified
non-supporting incoming flank given its empty gap, with an arbitrary
exposing tangent and after any fixed pairing. The exception is the
last block's empty tail word. If one uses the original single steps
as blocks after removing a deterministic label $u$, the favorable
slope test directly costs $1/(n-1)$, without exposing any gaps.

An independent Python enumeration of all six cuts of each of 29,869
random cyclic paths with distinct boundary abscissas and total $(0,20)$
found 166 cycles passing the test. Of these, 162 admitted other embedded
open cuts. On every successful cycle the accepted cut was unique and
strictly lower in abscissa than every other embedded open cut. Integer
orientation tests and rational exposure intervals were used; collinear
contacts were excluded from the sample's successful tests.
