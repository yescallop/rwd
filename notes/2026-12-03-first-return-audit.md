# First-return audit and a stronger width count

**VERIFIED (informal), with a strengthened conditional bound.** For the
polygonal block lemma in the [first-return note](2026-12-03-first-return-heavy-core.md),
the term $O(m^{-1/5})$ can be replaced by $O(m^{-1/4})$. The estimate allows
existential choice of the exposing line. It applies conditionally on the
pairing, before exposing the first or last block.

## The two placements

Fix a tagged collection of $m$ finite polygonal blocks of total $E=(0,1)$,
and give them a uniform linear order. Close their concatenation $Q$ with
the straight edge from $E$ to $O=(0,0)$. Test simultaneous simplicity,
strict exposure at $O$ by a line with $E$ on the inner side, a vertex on
the left of the vertical axis, and the two initial arms pointing right,
the forward arm strictly steeper than the reverse arm. In the application
the axis has no other vertices of $Q$. More generally impose this condition
as part of the test. The axis below $O$ is strictly outside the exposing
half-plane, and simplicity forbids contacts with $[O,E]$. All interior
axis visits thus have height greater than one. The two first returns are
in disjoint time intervals since there is a point strictly on the left.
Write $P$ for the forward height and $S$ for the backward height relative
to $E$. Both return arcs lie strictly on the right except for their ends.

An embedded arc from $(0,0)$ to $(0,h)$, $h>0$, closes with the axis.
A sufficiently small positive vertical slice meets only its two end
flanks. The interval between these intersections has odd ray parity.
Along the open closing segment the right side likewise has odd parity
(by a leftward ray and a sufficiently small neighborhood of any interior
point). A disjoint path in the right half-plane entering this region stays
there until it returns to the axis. Its abscissa is at most the maximum
of the arc, and any return height belongs to $[0,h]$. Indeed to the right
of the maximum, and near axis points outside $[0,h]$, parity is even.
These uses of parity follow by counting a generic ray against finitely
many segments. At a vertex, moving the ray past it creates/destroys two
crossings or replaces one crossing by one. This proves local constancy
away from the closed path.

In the original polygon the backward arm enters the region of the
forward arc at height $1\in(0,P)$. Its width is at most the forward
width and $1+S\le P$. In the vertical-periodic lift of the blocks alone,
translate the previous backward arm down by $E$. Its start coincides
with the forward start. The slope comparison places the forward flank
strictly above the first backward flank, inside the backward arc's
bottom odd sector. Whenever the local path is embedded, this bounds
the forward width by the backward width until either the forward arm
ends or it returns. If both returns are present it gives $P\le S$.
All comparisons concern entire arcs, including excursions inside a block.
The jump between placements changes heights only. No tangent is chosen
in the counting argument.

For an incoming protected flank $u$, take $x=\det(u,\cdot)$ in the
counterclockwise orientation and choose $y$ with $y(-u)=1$. For the
next edge $v$ and last tail step $z$ one has $x(v)>0$ and
$-z=a u+b v$, $a,b>0$. Its slope is that of $v$ minus $a/(b x(v))$.
Given the gap after $u$ empty, match the other labels with their following
words. Their linear block order is uniform. An empty last word has
probability $(e-1)/(k-1)$, including after fixing which empty tag was
used and fixing the matching. This probability is added before imposing
any event involving the order. Reflection and reverse-negation give the
other orientation and flank, with the opposite-side grouping.

## Exchangeable ranges in disjoint windows

Fix $1\le A<L$, $2L<m$. In any cyclic block order with a nonembedded
$2L$-block window, choose one such window by a fixed label rule. Every
cut yielding an embedded open $Q$ must be in that interval, since
otherwise the failed path is a translated subpath of $Q$. Thus the joint
cost of a simple cut and failure of its own centered window is at most
$(2L+1)/m$. A cycle with no failed window contributes zero to this cost.

If both arms survive $A$ blocks, their boundary partial sums give
$\sum_{i\le j}(X_i-X_{m+1-i})>0$ for every $j\le A$, with $X$ the
horizontal block increments in the random order. The mirrored differences
are independent fair signs times magnitudes in exchangeable order,
conditional on the unordered collection of unordered pairs. Perturb
magnitudes to avoid all signed zero subsums, preserving all strict
successes across finitely many words and signs. The scalar concave-majorant
cycle bijection (rotate each cycle at its detrended maximum, sort by
decreasing mean, invert by the faces) sends a nonpositive maximum,
after negation, to all cycle sums negative. Given cycles the cost is
$2^{-\#\mathrm{cycles}}$. Insertion of one label at a time gives
$\prod_{i=1}^A(1-1/(2i))\le C A^{-1/2}$. Ties therefore cause no loss.

If both returns finish within $L$ blocks the two incompatible height
inequalities exclude the cut when the centered window is embedded.
Otherwise one return is short (at most $A$), the other long (beyond $L$),
except for the cases already paid for. Suppose the backward return is
short. Write $x_0$ for the cut abscissa and $D$ for the width of this
arc. In the centered window the entire following $L$ blocks after their
start stay in $(x_0,x_0+D]$. The preceding $A$-block window has horizontal
range at least $D$ because it contains the short arc and its start.

Put $q=\lfloor L/A\rfloor$. Test the preceding $A$-block window against
$q-1$ disjoint $A$-block windows of the following stretch, skipping the
first following window. Every point of every test window is strictly
above $x_0$ in abscissa, including its two endpoints. Compactness gives
each window horizontal range strictly less than $D$. The preceding window
is therefore the **unique largest range** among $q$ exchangeable ranges.
Range means maximum minus minimum over the whole polygonal window, so it
is unchanged by horizontal translation. Whole ordered windows can be
swapped in the original uniform permutation without changing their law.
The probability of this strict record is at most $1/q$, even with ties.
The reversed test for a short forward return uses the actual polygon's
width containment, with the same abscissas in the periodic lift.
This argument never conditions exchangeability on simplicity or a return.

The total cost is at most
\[
 (2L+1)/m+4^{-A}\binom{2A}{A}+2/\lfloor L/A\rfloor .
\]
Choose $A=\lfloor m^{1/2}\rfloor$, $L=\lfloor m^{3/4}\rfloor$ and absorb
bounded $m$ into the constant. The original decreasing-subsequence bound
also works: a later successful position has strictly greater cut abscissa
and no larger absolute right endpoint, hence strictly smaller width.

## Independent finite checks

A Python check using integer determinants and rational interpolants sampled
70,000 five-interior-vertex chains with endpoints $(0,0),(0,20)$ (seed
4319, interior coordinates drawn uniformly from $[-45,50]\times[-25,74]$).
It found 79 chains passing the strict exposure, simplicity, non-support
and slope filters, and checked $20+S<P$ and both actual widths on all 79.
Exhaustive uniform orders and signs for $A=1,\dots,5$ and magnitudes all
zero, all one, $0,\dots,A-1$, and $1,3,\dots,3^{A-1}$ met the central
binomial upper bound in all 20 tests. The arguments above establish the
estimates for arbitrary lengths.
