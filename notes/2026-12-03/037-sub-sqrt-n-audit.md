# An end-to-end power bound for the randomly walked dog

**PROVED-INFORMAL after corrections.** For every closed labeled planar list
of length $n\ge3$,
\[
                 p(s)\le C n^{-1/2-1/2500}.
\]
In particular the claimed $1/20000$ saving holds uniformly. The proof below
replaces weight-dependent heavy labels and greedy matchings by four fixed
lists of large projections. The only probabilistic conditioning on words
is finite sampling without replacement. A stronger estimate for the
persistence step is possible.

## 1. The angular alternative

A uniform labeled oriented cycle gives the same simple fraction as a
uniform linear order. Every simple order persists on a neighborhood of a
spanning list. Intersect the finitely many neighborhoods and perturb
within the zero-sum subspace. We may assume that proper nonempty subset
sums are nonzero and disjoint nonempty subset sums with **proper union**
are independent. These are complements of proper polynomial zero sets:
for two subsets with a third label outside, put independent vectors on
one label of each and balance at the third. This implies distinct
vertices and no three collinear vertices simultaneously for all orders.
Collinear lists have zero simple probability. Choose generic coordinates
as needed. These reductions are also in the verified trunk.

Write $B$ for the number of strictly origin-enclosing triples. The two
trunk estimates we use are the disjoint-triple bound
$p(s)\le\exp[-(65/324)\lfloor n/3\rfloor B/\binom n3]$ and the
closed-depth bound $p(s)\le\exp[-65d(d+1)/(972(n-1))]$ at exact
depth $d$. Thus either $p(s)\le n^{-1}$ or $B=O(n^2\log n)$ and a
generic horizontal coordinate has $d=O(\sqrt{n\log n})$ positive
steps. Below $t=\lceil n^{1/2+\alpha}\rceil$ and $k=d+2t\asymp t$ for a
fixed $0<\alpha<1/2$. We work at large enough $n$ that there are at least
two tail labels. Put the positive labels and the bottom and top $t$
negative labels by slope in the core. All other labels form the tail.
The reversed tail rays span the closed oriented interval $I$ in $x>0$.
Write $J$ for the labels pointing into $I$. Each such label encloses
zero with a negative slope on either side of its own. Its contribution
is at least $t(n-d-t)$ distinct triples, giving
$|J|\le B/[t(n-d-t)]=O((n/k)\log n)$.

For a fixed traversal sense sweep the tangent to the convex hull in
the interior of $I$ from just above the lower endpoint to just below
the upper endpoint. Choose these two generic sweep directions beyond
all rays of $J$ on their respective sides. Such a choice exists since
general position excludes a core ray coincident with a reversed tail ray.
Use the counterclockwise case, with the polygon on the left of directed
hull sides. At a generic tangent $b$ its contact minimizes
$y_b=\det(b,\cdot)$. The incoming and outgoing edges $u,v$ strictly
cone over $b$: $y_b(u)<0<y_b(v)$ and $\det(u,v)>0$. For the turn sign,
the sector on the exterior side of the supporting line is even by a
ray to infinity. The odd sector between the two incident rays lies
in the inner half-plane; consistency of the odd side along a simple
polygon gives the asserted order. This is the finite ray parity argument.

At the first contact the incoming edge is outside $J$, at the last
the outgoing edge is outside $J$. If some visited vertex has both
outside $J$, their open cone contains all of $I$ by connectedness
(the boundary rays miss $I$). Neither can be a tail step since that
cone cannot contain the negative of a generator. Call this a protected
corner. Otherwise, before the first contact with marked incoming edge
there is a contact with marked outgoing edge. The chord between these
consecutive contacts is a strict supporting hull side whose forward
time arc has both end steps in $J$. This includes a one-step chord.
Distinct contacts are consecutive hull vertices by the support-line
description of a finite convex hull.

For any $j$ deterministic marks the probability of such a chord is at
most $(2+4H_{n-2})j/(n-1)$. Here are the counting details for use with
a marking unrelated to depth. A singleton costs $2j/(n-1)$ by cyclic
root uniqueness after normal projection. For an arc of length $a\ge2$
condition on its label subset with $h$ marks. Its normal projection
and that of its complement are zero-sum bridges. For a given side the
rooted costs are $(h-1)_+/[a(a-1)]$ and $1/(n-a)$ respectively.
The first uses the trunk's marked-extremum gap-swap lemma and a uniform
root, the second strict root uniqueness. They multiply by conditional
independence. Sum over $n$ starts and two sides using $\mathbb E h=aj/n$
and $\sum_{a=2}^{n-1}[(a-1)(n-a)]^{-1}=2H_{n-2}/(n-1)$.
The angular alternative therefore costs $O(k^{-1}\log^2 n)$ plus the
probability of a protected exposed corner. Reflection covers clockwise
traversal.

## 2. Two necessary gap tests

The core cycle is uniform. Its $k$ following tail words come from a
uniform weak composition of $n-k$ and a uniform tail permutation.
Conditional on the unordered tagged words, the assignment and core
cycle are independent and uniform. Give empty words distinct auxiliary
tags. Let $e$ be their count. Write $D$ for the sum over nonempty words
of the fraction of all unordered core pairs $i,j$ capturing the negative
word displacement in $[0,i]+[0,j]$.

A captured nonempty word between its capturing labels makes their
nonadjacent segments intersect: if $-W=a i+b j$, the contact is
$-a i=W+b j$ relative to the end of $i$. Conditional even on the word
slots, the number $X$ of these hits has mean $D$. Its size-biased version
is obtained by choosing a slot proportionally to its hit probability
and forcing a uniformly chosen capturing ordered pair there by two swaps.
The rest is uniform by deletion at each swap. At most eight tests change.
Thus for $L(s)=\mathbb E e^{-sX}$, $-L'(s)\ge D e^{-8s}L(s)$ and
$\Pr(X=0)\le e^{-D/8}$. Discarding $D>16\log n$ costs $O(n^{-2})$
**in simple probability**. Stars and bars gives
$\Pr(e\ge j)\le\binom{k}{j}(k-1)_{\underline j}/(n-1)_{\underline j}$.
With a sufficiently large absolute constant this discards
$e>C(k^2/n+\log n)$ at probability $O(n^{-2})$. In particular the
retained words have $e+D=O(n^{2\alpha})$.

At a protected consecutive pair $u,v$ the common gap is empty. At least
one neighboring word is captured by $u,v$. In the basis $u,v$, the
preceding word traced backward from $(-1,0)$ and the following word
traced forward from $(0,1)$ are strictly coordinate-monotone in opposite
directions. If both leave $[-1,0]\times[0,1]$, either they hit a flank
on exit, or the backward path exits across the top and the forward path
across the left. In the latter case the order of their heights reverses
on their common range of abscissas, forcing contact by continuity.
Thus if simple, one word stays inside, which is precisely capture.
Empties qualify. Let $w_{uv}$ be the fraction of all tags captured for
each protected unordered pair. Then
$\sum w_{uv}\le\binom{k}{2}(D+e)/k$. For a fixed pair, fixed order
and specified neighboring side, adjacency, central emptiness, and
capture together have probability at most $e w_{uv}/(k-1)^2$.
For counterclockwise traversal each protected unordered pair has just
one admissible order.

## 3. Large projections and the first-return input

Use the **actual two boundary rays** $b_0,b_1$ of $I$ for projection,
with $y_i=\det(b_i,\cdot)$. These rays can be used with ties.
Let $C^+$ and $C^-$ be the core labels on which both values are strictly
positive or both strictly negative, respectively. Each class contains
at least $t$ labels from the two trimmed slope groups. Protected flanks
are in opposite classes, in the order $u\in C^-,v\in C^+$ for the
counterclockwise case. For an integer $h=o(k)$, mark the $h$ largest
absolute projections in **each class, for each of the two rays**, with
fixed tie breaking. The union $F$ has at most $4h$ labels and is chosen
before any words or polygon are sampled.

For a specified flank $u\in F$ and a specified empty side the cost
of emptiness is $e/k$. Pair the remaining $m=k-1$ labels with their
following words for an incoming flank. Conditional on that matching
they form a uniform linear block order. Strict support of $u$ costs
at most $2/m$ by projecting the block boundaries normal to $u$ and
cyclically rooting. Otherwise use coordinates $-u=(0,1)$,
$x=\det(u,\cdot)$ and translate the exposed endpoint to zero. Non-support
forces a visit to $x<0$ as $v$ goes right. Every interior axis return
has height $>1$ by exposure and simplicity. A final nonempty tail step
$z$ gives $-z=a u+b v$ with $a,b>0$. Thus the backward flank goes right
at slope strictly below that of $v$.

For clarity, here is the full estimate needed from the return argument.
In the actual polygon the forward first-return arc closes against the
axis from 0 to its height $P>1$. The backward arc, starting at height
1, enters its odd region, so its abscissas stay within the forward
width and its relative return height $S$ satisfies $1+S\le P$.
In the periodic lift of the blocks alone the backward arm is translated
down by one. At their common start the slope order places the forward
arm in the backward arc's bottom odd sector. Disjointness then bounds
its width by the backward width and gives $P\le S$ if both finish.
An arc closed against the axis has odd parity just inside its closing
segment and between its two end flanks on a small positive vertical
slice; parity is even past its width or near the axis outside that
segment. This proves both containment assertions by local constancy.

Take $1\le A<L$, $2L<m$. A cycle with any failed embeddedness test
on a $2L$-block window can have simple cuts only inside that chosen
window. Consequently imposing an embedded centered window at a simple
cut loses at most $(2L+1)/m$. If neither arm returns in $A$ blocks,
the mirrored horizontal differences have all strict positive partial
sums. Conditional on unordered pairs they have random order and fair
independent signs. Perturb magnitudes preserving all strict successes.
The scalar cycle bijection in the next section says all cycles must
have negative sums for the negated walk to have maximum zero. This
costs $\mathbb E 2^{-\#\mathrm{cycles}}=4^{-A}\binom{2A}A$ by
uniform permutation insertion. If both arms return by $L$ their two
height inequalities contradict each other. In the remaining case one
arm returns by $A$ and the other stays to the right for $L$ blocks
within the width of the short arm. The $A$-block window on the short
side has larger horizontal range than every disjoint $A$-block window
on the long side after skipping the first. All points in each comparison
window have abscissa strictly greater than that of the cut. These
$\lfloor L/A\rfloor$ ranges are exchangeable before the tests, including
with ties. The specified range can be their unique maximum with probability
at most $1/\lfloor L/A\rfloor$. Use both sides, $A\asymp m^{1/2}$,
$L\asymp m^{3/4}$. The nonempty-last-word case costs $O(m^{-1/4})$.
The empty-last-word exception costs $(e-1)/m$ in the untested law.
Reverse-negation interchanges the flank roles, with reversed negated
words. Including orientations the total marked-flank cost is
\[
               O\big(h(e/k)(k^{-1/4}+e/k)\big).
\]
This proof loses no factor for selecting an exposing direction. The
[detailed return audit](011-first-return-audit.md) gives the
endpoint conventions and independent checks.

## 4. A finite projection persistence estimate

For fixed vectors with two scalar coordinates interpolate linearly
by $f_\theta$, $0\le\theta\le1$. For the prefixes of a uniform
word of the vectors, the minimum over $\theta$ of their maximum
(including zero) has the distribution of
\[
       \min_{\theta}\sum_{C}\max(0,f_\theta(V_C)),
\]
where $C$ are the cycles of a fresh uniform permutation and $V_C$
their vector totals. We give details since interchanging a marginal
one-dimensional identity with a minimum would be invalid.

Choose the *leftmost* minimizer $\theta_*$ of the word maximum $g$.
In the scalar path at that parameter, with time as horizontal
coordinate, take maximal upper concave hull faces. Turn each face
word into a cycle. At $\theta_*$ their means decrease strictly,
and the sum of positive cycle totals equals the maximum. Write
$H(\theta)$ for that sum of positive parts at any parameter. For
each hull-face endpoint $j$, $H(\theta)\ge f_\theta(S_j)$ for all
$\theta$, because its prefix is a union of cycles.
At $\theta_*$ every active prefix is a face endpoint, generically
as justified below. Thus the maximum of the active affine lines
has its minimum at $\theta_*$ by the one-sided slope test (at a
boundary use just the inward derivative). If $\theta_*>0$ that
maximum has strictly negative left slope, since $g$ is piecewise affine
and this is its leftmost minimum. Hence $H$ recovers the same leftmost
minimizer and value, even if zero is an active prefix. With $\theta_*$
recovered, decreasing means recover the cycle order, and rotating each
cycle at its unique detrended maximum recovers the word. This is an
injection between two sets of size $r!$. A single fixed scalar projection
uses the same face bijection without the minimizer step.

Here are sufficient genericity checks for this inversion. At the ends
of the parameter interval exclude zero nonempty subset sums, coincident
means of disjoint nonempty subsets, and zero slopes of nonempty prefix
lines. At an interior leftmost minimum at least two different prefix
lines meet (a sole constant zero line would extend the minimum left).
For nested prefixes their difference is a nonempty subset $D$ with
$f_{\theta_*}(V_D)=0$. Exclude a tie of a third prefix: the coefficient
vector for another nested-prefix difference is independent of $1_D$
unless its two ends are the same two prefixes. Exclude equal projected
means of disjoint subsets and equal means of a proper part and its
whole: their difference has both signs and is independent of $1_D$.
These exclusions at a root are finitely many nonzero determinant
polynomials in the two coordinates. Thus at the tied maximum there are
at most two active vertices (the ends of the horizontal top face);
no other face has an internal equality either. Endpoint projections
obey the same strict-face property by the disjoint-mean condition.
The complement of the exceptional sets is dense. Both sorted finite
lists of minimax values are continuous (uniformly in the parameter on
a compact interval), giving the identity with all ties. These generic
perturbations concern the signed vectors *in this identity*, independently
of closure or sign assumptions in its subsequent use.

Consider now uniformly permuted layers $\sigma_i c_i+\tau_i w_i$,
with independent fair signs. Suppose $z$ core differences $c_i$ have
both coordinates at least $1/4$ after individual sign normalization.
The chance that **some** projection has all prefix sums at most 2 is
$O((1+z)^{-1/48})$. Condition on signs, apply the identity, then fix
the auxiliary cycles. Each cycle containing at least 129 good differences
has, for any fixed parameter, a symmetric signed sum of variance
$V\ge129/16>8$ and fourth moment at most $3V^2$.
Cauchy-Schwarz gives probability at least $1/12$ of square exceeding
$V/2$, hence probability at least $1/24$ of exceeding 2. Different
cycles use independent signs. Write $K$ for the number of these cycles.
The acceptable parameters for each cycle form an interval. If they
intersect, the leftmost point is 0 or an endpoint determined by one
cycle. Conditioning on that cycle alone gives a bound
$(K+1)(23/24)^{K-1}\le C(23/24)^{K/2}$.

Delete all but the $z$ good labels from cycle notation. The induced
permutation is uniform by insertion. Thus $K=N-J$ where $N$ counts
all its cycles and $J$ counts those of length at most 128. For
$q=23/24$, Cauchy-Schwarz gives
$\mathbb E q^{K/2}\le(\mathbb E q^N\,\mathbb E q^{-J})^{1/2}$.
Insertion gives $\mathbb E q^N=\prod_{i\le z}(1-(1-q)/i)
\le(1+z)^{-1/24}$. Expanding over chosen small cycles gives
$\mathbb E q^{-J}\le\exp((q^{-1}-1)H_{128})$: a specified profile
of $a_j$ selected $j$-cycles has expected multiplicity
$\prod_j(j^{a_j}a_j!)^{-1}$ if it fits and zero otherwise.
This proves the estimate. Two exact rational checks on five-vector
lists, including repeated projection ties, gave identical distributions
on all 120 orders and all 120 permutations in cycles.

## 5. Applying persistence to both unmarked flanks

Fix a protected pair outside $F$, its central empty tag and a specified
captured neighboring word $W$. If on the left, the initial left suffix
is $W,u$ and the right prefix is $v$. In each of $r=\lfloor(k-2)/2\rfloor$
layers extend the left by a core and its preceding word, the right by
a word and its following core. All remaining slots used are distinct.
For a right capture interchange the initial roles of the word and the
layer conventions. Given the unordered core pairs, unordered word pairs,
their association and unused slots, the layers are in uniform order and
their left-minus-right core and word differences have independent fair
orientations. This conditions on the two local tags and labels only.

Put $a_i=y_i(v-u)>0$ and use coordinates $X=y_0/a_0$, $Y=y_1/a_1$.
An exposing tangent in $I$ normalizes to a convex combination
$\theta X+(1-\theta)Y$. At a minimum the enlarged left suffix is
nonpositive and the right prefix is nonnegative. Since
$-W=\lambda u+\mu v$, $0\le\lambda,\mu\le1$, their initial right
minus left buffer is at most twice the span in either projection.
Indeed $|y_i(W)|\le a_i$. Every partial sum of the layered differences
in the exposing projection is therefore at most 2.

On $\theta\ge1/2$ interpolate instead between $X$ and $(X+Y)/2$.
At least one of $|X(u)|,X(v)$ is at least $1/2$. There are $h$ other
labels in its sign class at least this large in absolute $X$ since
the flank is outside $F$. All of the opposite class apart from the
other flank, at least $t-1$, give differences with this set that, in
positive orientation, have $X\ge1/2$, $Y>0$. Both new coordinates
are thus at least $1/4$. Let $Z$ count these matched pairs.
To handle odd size, adjoin a dummy and delete its pair. In the resulting
uniform perfect matching on $K_0=k+O(1)$ slots, each of the $h$ labels
has probability $b/(K_0-1)$ of an opposite partner, $b\ge t-1$.
Two specified labels both succeed with probability
$b(b-1)/[(K_0-1)(K_0-3)]$. Hence $\mathbb E Z\gg h$ and
$\operatorname{Var}Z=O(h+h^2/k)=O(h)$. Chebyshev and Section 4
give conditional persistence $O(h^{-1/48})$. On $\theta\le1/2$ use
$Y$ and $(X+Y)/2$, selecting ranks for $Y$. Sum over both halves,
orientations, sides and pairs using Section 2. The resulting unmarked
cost is $O((e/k)(e+D)h^{-1/48})$.

## 6. Power bookkeeping and source audit

Take $\alpha=1/2048$ and $h=\lfloor k^{1/5}\rfloor$. The angular cost
is $O(n^{-1/2-1/2048}\log^2 n)$. The unmarked cost is
$O(n^{-1/2+3\alpha-(1/2+\alpha)/240})$, whose saving exceeds
$1/2500$. The marked cost has terms $O((e/k)k^{-1/20})$ and
$O(h(e/k)^2)$, each smaller. Add the discarded $O(n^{-1})$, absorb
the angular logarithm, enlarge the constant for bounded $n$, and take
the supremum over lists.

* The [exposed-corner reduction](../2026-12-02/012-exposed-corner-reduction.md)
  uses valid rectangle and random-gap tests. Its fixed-direction mirrored
  layers remain exchangeable after fixing the captured tag; fixing the
  exposing tangent as a function of the sampled order would lose this.
* The [angular sweep](../2026-12-02/022-non-supporting-exposed-edges.md)
  requires the proper-union qualification in Section 1. Complementary
  nonempty subsets always have opposite sums. Its edge-count and sweep
  implications used here survive the correction.
* The [minimax argument](../2026-12-02/001-2d-halfspace-persistence.md) is
  valid with the leftmost convention. Its interpolation claim as written
  covers the swept subarc between its two *interior* tangents. It does
  not cover the outer slivers of $I$. Using the actual boundary rays as
  in Sections 3 and 5 gives the full interval. The synthesis's simultaneous
  strict one-sided signs on *all* tail labels at interior tangents are
  impossible when both extremal tail rays occur; a boundary ray gives a
  zero, which is harmless in our proof. Its shorthand rate for the entire
  angular exception also drops the $n^{-1/2-\alpha}\log^2 n$ term.
* For the [heavy-core count](../2026-12-02/016-heavy-core-suppression.md)
  the sum of nonempty incident weights is at most $(k-1)D$. Empty
  weights at a label are at most $e=o(k^{1-\varepsilon})$ at the
  originally specified parameters. Thus the count $2k^\varepsilon D$
  is valid. The alternating-chord and micro-case bounds are unnecessary
  for the claimed theorem. In the original threshold proof the light
  bound comes by sorting pair weights by endpoint span, greedily deleting
  at most $2H$ weight per edge, and summing
  $w_j(\sum_{i\le j}w_i)^{-1/48}$ by an integral. Section 3 removes
  this step altogether.
* The [first-return application](012-first-return-heavy-core.md)
  uses only the existence of an exposing line with $E$ strictly inside.
  Its order of return heights, window translation and exchangeability
  withstand the audit. The explicit final choice in that note absorbs
  the angular logarithms; the generic exponent claims at the ends of
  earlier reduction notes require a separate angular check. None of the
  four other December 3 approaches is a premise of this theorem.
