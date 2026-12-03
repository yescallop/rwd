# The unique-cut lemma needs no exposing tangent

**PROVED-INFORMAL.** Fix a label $u$ in a general-position closed list and
the cyclic order of the other $m=n-1$ labels. At most two insertions of $u$
can yield a simple polygon whose predecessor $z$ and successor $v$ satisfy
$-z\in\operatorname{cone}^{\circ}(u,v)$. For a prescribed sign of
$\det(u,v)$ there is at most one, **including** the supporting-edge case.
The same counting statement holds for cuts between polygonal blocks with
the indicated first and last individual flanks. This extends the
[unique first-return cut](2026-12-03-unique-first-return-cut.md) to interior
vertices. No height projection or hull selection is required.

Fix the sign and choose $x=\pm\det(u,\cdot)$ positive on $v$. Take
$u=(0,-1)$ in these coordinates. Across the cut the remaining period $Q$
runs from $O=(0,0)$ to $E=(0,1)$. Its forward and backward initial arms
go right, and the forward slope is larger: $-z=a u+b v$ with $a,b>0$.
If all abscissas are nonnegative, the cut is the global minimum in the
periodic horizontal coordinates. It is unique under general position.
Otherwise both arms have first returns to the axis, separated in time
by a strict left-side visit. Write $P$ for the forward return's height
and $H$ for the backward return's **absolute** height in the polygon.
Simplicity implies each belongs to $(-\infty,0)\cup(1,\infty)$.
Put $S=H-1$ for the backward return height in the periodic lift.

An embedded right-half-plane arc closed with its interval on the axis
has odd parity just to the right of that interval, and even parity near
the rest of the axis. At its initial point in the periodic placement,
the sector toward the positive vertical is odd for a positive return;
the sector toward the negative vertical is odd for a negative return.
One may check this with a sufficiently small positive vertical slice,
where only the two end flanks occur. Local constancy away from the
finite union of segments then controls transfers between sectors.

* If $P>1$, the backward arm starts at height one inside the forward
  interval. Thus $0<H\le P$ by disjointness in the original polygon,
  hence $1<H\le P$. In the periodic placement the forward flank starts
  inside the backward arc's upper sector and returns at $P>S$ outside
  its interval. There is a second contact.
* If $H<0$, the forward arm starts inside the backward arc's original
  closing interval $[H,1]$. It must end in $[H,1]$, so $H\le P<0$.
  In the periodic placement the backward flank starts below the forward
  flank, inside the forward arc's lower sector. It returns at $S<P$,
  outside $[P,0]$, giving a second contact.
* The remaining case is $P<0$ and $H>1$. In the periodic placement the
  forward flank starts inside the backward arc's upper sector and
  returns below its interval. Again there is a second contact.

The contact has strictly positive relative abscissa since the two
nonzero return heights in the periodic placement differ in every case.
The two visits bound an interval shorter than one period on which the
cut is the unique horizontal minimum. Every cut giving an embedded
open period must be strictly inside this interval, or the open period
would contain both visits, even for a cut at either visit. Thus all
other embedded open cuts have strictly higher abscissa than this one.
Two successful cuts of this sign are impossible, including a separate
supporting cut (its abscissa would be the global minimum). Tied cut
abscissas cannot produce a second such cut. The general-position
assumption excludes a second vertex on a supporting axis. Reflection
handles the other sign.

An exhaustive check of all six cuts of each of 37,089 sampled integer
periods with distinct boundary abscissas and period $(0,30)$ checked
the uniqueness and strict minimum among embedded open cuts. The accepted
cuts included 813 supporting cases, 148 with both returns above the
edge, 164 with both below, and 150 with forward below and backward above.
The reversed interlacing pattern never occurred. The sample used seed
1382 and five intermediate points sampled uniformly from $[-100,100]^2$
before removing tied boundary abscissas. Integer orientations were used,
excluding nongeneric contacts on tested paths.
