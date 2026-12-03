# First returns on the two sides of the missing edge

**PROVED-INFORMAL.** In the heavy-core reduction the conditional probability
per specified non-supporting flank, given its empty gap and the unordered
gap words, is
\[
                       O(k^{-1/5})+(e-1)/(k-1).
\]
The estimate is uniform over all exposing tangents in the arc. Combined
with the existing light-pair and angular-cut estimates it gives, for
arbitrary closed planar lists,
\[
                         p^*(n)=O(n^{-1/2-1/20000}).
\]
The argument uses polygonal ray parity and exchangeability of blocks.

The probabilistic lemma applies to *any* $m$ tagged polygonal blocks
of total displacement $(0,1)$ in uniform linear order. Require an
embedded closed polygon after appending the vertical edge back to zero,
an exposing line through zero with $(0,1)$ strictly on its inner side,
a vertex in $x<0$, and initial forward and backward flanks into $x>0$
with the strict slope order (1). In general position the probability
of these simultaneous requirements is $O(m^{-1/5})$. Straight
individual pieces within a block can have arbitrary lengths. Only the
application, where the last word could be empty, adds $(e-1)/m$.

## Geometry at a cut

Use the counterclockwise incoming-flank convention. Condition also on
the pairing of the $m=k-1$ remaining core labels with their following
words. Their blocks are in uniform linear order. Translate the exposed
vertex to $O=(0,0)$ and choose linear coordinates with $E=-u=(0,1)$
and $x(p)=\det(u,p)$, up to positive rescaling. The open chain $Q$ of
blocks goes from $O$ to $E$ and the distinguished straight edge goes
from $E$ to $O$. The first core edge $v$ leaves $O$ into $x>0$.
For a nonempty last word the backward path from $E$ also enters $x>0$
along the reverse of its last tail step $z$. Furthermore
\[
                       {\rm slope}(-z)<{\rm slope}(v).
                                                                    \tag{1}
\]
Indeed protection means $-z=a u+b v$ with $a,b>0$. In the indicated
coordinates its horizontal increment is $b x(v)>0$ and its vertical
increment is $b y(v)-a$. This holds for every last tail step. An empty
last word costs $(e-1)/m$ before conditioning on the pairing or order.
Below we bound the event with (1) imposed, without conditioning the
uniform block order on having a particular last word.

Every interior visit by $Q$ to $x=0$ has height strictly greater than
one. Simplicity excludes $[O,E]$. On the rest of the line the ray below
$O$ violates the strict exposing half-plane through $O$ containing $E$.
Non-support of $u$ forces a visit to $x<0$. Hence the initial forward
arc and the initial backward arc in $x>0$ each have a first return to
$x=0$ and have disjoint time interiors. General position excludes a
vertex on this line other than $O,E$. Measured from their own starting
points, their return heights are respectively $P>1$ and $S>0$. These
conclusions require only the existence of the exposing tangent.

An embedded polygonal arc from $(0,0)$ to $(0,h)$, $h>0$, in $x>0$
except at its ends, closes to a simple polygon by the vertical segment.
Write $D$ for the largest abscissa of the arc. Just to the right of an
interior point of the closing segment the ray parity is odd. It is also
odd just inside the sector between the upward vertical and the first
outgoing edge at $(0,0)$. For instance a vertical slice at sufficiently
small positive abscissa meets precisely the two end flanks, and between
them parity is odd. This follows by finiteness of the arc and strict
positivity of $x$ away from its ends. A path starting in this region
and staying in $x>0$ cannot reach $x>D$ without meeting the arc.
If it returns to $x=0$ while avoiding the arc, its return height must
belong to $[0,h]$. Both facts follow by constancy of ray parity off the
polygon and even parity outside its bounding box or near a point of the
axis outside the closing segment. This is the elementary polygonal
parity argument used for the trunk's hull chords.

Apply this observation in two placements of the same arms.

* In the actual simple polygon the backward arm starts at height one
  on the closing side of the **forward** return arc, since $P>1$.
  It enters odd parity. Until its own return its abscissa is bounded
  by the width of the forward arc. In particular $1+S\le P$.
* In the periodic concatenation of the blocks alone the arms start at
  the **same** boundary point. Translate that point to zero. The
  backward arc now closes against $[0,S]$. By (1) the forward arm
  enters its odd sector at the bottom. If the two arms avoid each
  other apart from the joint, the forward abscissa until its return
  is bounded by the width of the backward arc. If both complete their
  returns disjointly this gives $P\le S$.

In the second placement it suffices to work within finite windows of
blocks around the cut. The two return inequalities are incompatible.
The width bounds also apply to an arm stopped before its first return.

For a sign check take the successive points
$(0,0),(30,20),(-20,30),(-19,20),(10,15),(0,10)$ and close vertically.
In these units the edge height is ten. The forward return is at $26$,
and the backward return is at $195/29$ relative to the terminal point.
Thus $10+195/29<26$. Translating the backward arm down by ten makes its
segment from $(10,5)$ toward $(-19,10)$ intersect the initial forward
segment transversely. This illustrates the two placements using the
same steps.

## Counting cuts of a periodic block order

Fix integers $1\le A<L$ with $2L<m$. Consider the lift obtained by
repeating a cyclic order of the $m$ blocks with period displacement
$E$. Its horizontal coordinate is periodic. Inserting $u$ at any
boundary gives a rooted order with the correct closure. The law of a
uniform linear block order can be generated by a uniform cyclic order
and a uniform choice of cut. All local widths below are computed from
the actual polygonal paths in the lift, including their internal edges.

Say a window is embedded if its only repeated points come from the
ordinary common endpoints of consecutive pieces. The probability that
$Q$ is simple as an open path but the $2L$-block window across its cut
fails to be embedded is at most $(2L+1)/m$. Indeed, on any fixed cycle
having any such failed window, choose one failed window deterministically.
Every cut outside its block interval leaves that entire failed path
inside $Q$ up to a single translation. Only the at most $2L+1$ boundaries
of that interval can give a simple $Q$. If the cycle has no failed
window the event is empty. We may now impose embeddedness of the local
window across a candidate cut.

If neither arm returns in its first $A$ blocks, then its first $A$
boundary abscissas are strictly positive relative to the cut. Write
$X_i$ for the horizontal displacement of block $i$. For every
$j\le A$ this requires
\[
       \sum_{s=1}^j (X_{\pi(s)}-X_{\pi(m+1-s)})>0 .
\]
Conditional on the unordered mirrored pairs, in no specified order,
these differences have uniform order and independent fair signs. The
strict persistence probability is at most $\binom{2A}{A}4^{-A}$.
For completeness, perturb the absolute magnitudes to remove all
nonempty signed zero subsums while preserving the finitely many strict
successes. The scalar cycle form of Spitzer's identity applied to the
negated walk makes survival the event that all cycle sums are negative.
Given the cycles this costs $2^{-\#\mathrm{cycles}}$ by independent
signs. Uniform permutation insertion gives
$\prod_{j=1}^A(1-1/(2j))=O(A^{-1/2})$.
[Finite scalar proof](../2026-12-02/024-sparse-seams-at-an-extremum.md)

If both returns occur within $L$ blocks then the two placements above
give $1+S\le P\le S$. Thus all still-unaccounted cuts have one return
within $A$ blocks and the other strictly beyond $L$ blocks.

First suppose the backward return is short. For every boundary $t$
define $D_t$ as the horizontal width, relative to $x_t$, up to the
first backward return to $x_t$ when the backward path starts to the
right and returns within $A$ blocks. Set $D_t=0$ when this test fails.
It is a function only of the preceding $A$ blocks in their order.
At every successful cut of this type the long forward arm, in the
embedded window across the cut, satisfies
\[
                 x_t<x(p)\le x_t+D_t
      \quad\text{throughout the next $L$ blocks after their start}.     \tag{2}
\]
Take $q_0=\lfloor L/A\rfloor$ deterministic boundary positions spaced
$A$ blocks apart in a span of length at most $L$. If $t<s$ are two
successful positions in this grid, the short arc defining $D_s$ lies
entirely within the portion bounded in (2), possibly including its
starting point. Also $x_s>x_t$. Therefore
$x_s+D_s\le x_t+D_t$ and **$D_s<D_t$**.

The widths on the grid are exchangeable: their determining $A$-block
windows are disjoint and their ordered block contents can be permuted
as whole windows in a uniform permutation. The successful positions
therefore form a strictly decreasing subsequence of an exchangeable
sequence. Its expected maximum such length is $O(\sqrt{q_0})$, even
with ties. For any $j$ positions the chance of strict decrease is at
most $1/j!$, so the tail is at most
$\binom{q_0}{j}/j!\le(e^2q_0/j^2)^j$. Sum this bound above
$j=2e\sqrt{q_0}$ and use one below the cutoff. By cyclic invariance
each grid position has the same success probability. Dividing the
expected count by $q_0$ bounds that probability by $O(\sqrt{A/L})$.

If the forward return is short, define the widths from the *following*
$A$ blocks and read the grid backward. In the actual polygon its long
backward arm enters the odd region of the forward return arc and stays
in $x>0$ for $L$ blocks. This gives exactly (2) for the previous $L$
blocks. The jump between the two placements is vertical, so their
abscissas agree. The same strict-decrease and exchangeability proof
applies in reverse grid order. Neither grid count conditions on
embeddedness, on the event at a second cut, or on any of the widths.

In particular an explicit bound, before accounting for an empty last
word, is
\[
 {2L+1\over m}+4^{-A}\binom{2A}A+
       {2\over q_0}\sum_{j=1}^{q_0}\min\left(1,{\binom{q_0}{j}\over j!}\right).
\]
Summing gives $O(L/m+A^{-1/2}+\sqrt{A/L})$ for cuts satisfying the
geometric hypotheses. Take $A=\lfloor m^{2/5}\rfloor$ and
$L=\lfloor m^{4/5}\rfloor$; bounded $m$ are absorbed in the absolute
constant. The result is uniform in the pairing. Reflection handles the
opposite orientation. Reversing the time order and negating all vectors
interchanges incoming and outgoing flanks, reverses and negates each
tail word, and preserves the uniform conditional model and protection.

## Power gain for general lists

Use the [heavy-core reduction](../2026-12-02/017-heavy-core-synthesis.md),
keeping the angular-chord term explicit. Take $\varepsilon=1/10$,
$\alpha=1/10000$, $k\asymp n^{1/2+\alpha}$ and $H=k^{1-\varepsilon}$.
In the low-triple case the retained word multisets have
$e+D=O(n^{2\alpha})$. The discarded contribution to simple probability
is $O(n^{-2})$. The $J_0$-chord costs $O(n^{-1/2-\alpha}\log^2 n)$.
The bounds for light pairs are
$O(n^{-1/2-\varepsilon/2+\alpha}+n^{-1/2-\varepsilon/96+3\alpha})$,
and a supporting heavy flank costs $O(n^{-1+\varepsilon/2+4\alpha})$.
These are the separate estimates in the
[angular sweep](../2026-12-02/022-non-supporting-exposed-edges.md) and
[minimax persistence reduction](../2026-12-02/001-2d-halfspace-persistence.md).

There are $O(k^\varepsilon D)$ heavy labels, each having a specified
neighboring empty gap with probability $e/k$ given the word multiset.
For a protected non-supporting heavy flank the conditional estimate
just proved is $O(k^{-1/5}+e/k)=O(k^{-1/5})$. A union bound over the
labels, both sides and both orientations gives
\[
 O\big(n^{2\alpha}\log n\ k^{-1+\varepsilon-1/5}\big)
      =O\big(n^{-0.54991}\log n\big).
\]
All displayed contributions are $O(n^{-1/2-1/20000})$, including the
angular-chord logarithms. The high-triple case costs $O(n^{-1})$ by the
trunk triple estimate. Every simple order of a spanning degenerate list
survives one sufficiently small generic closed perturbation; collinear
closed lists have zero simple probability. Taking the supremum and
enlarging the constant for bounded $n$ gives the assertion.
