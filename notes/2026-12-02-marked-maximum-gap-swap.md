# A sharp marked-maximum inequality by swapping gaps

**Proved informally.** For every closed planar list of depth at most \(d\),
\[
           p(s)\le \frac{2d+4dH_{n-2}}{n-1}.                         \tag{1}
\]
In particular every \(n\ge3\) satisfies
\[
           p^*(n)\le \frac{80(1+\ln n)}{\sqrt n}.                    \tag{2}
\]
The improvement comes from counting the marked ends of a supporting arc
together. The one-dimensional inequality used for this count is sharp,
including its constant. Keeping track of which arc carries the convex hull
also gives, for every depth bound \(d\ge3\),
\[
           p(s)\le\frac{2d}{n-1}\bigl(3+\ln(d(d-1))\bigr).             \tag{5}
\]
Thus at each fixed depth the decay is \(O_d(1/n)\).

## 1. A marked maximum in a scalar bridge

Take a uniform oriented cyclic order of \(k\ge2\) labeled real increments
of total zero, of which \(u\ge1\) are marked. Vertex heights are defined up
to translation. The probability of a **unique** highest vertex with both
incident increments marked is at most
\[
                            \frac{u-1}{k-1}.                            \tag{3}
\]
The same assertion holds for the minimum by negation. With no marks the
event is empty. No genericity or nonzero-increment assumption is needed.

For \(u=1\) the two incident labels are distinct and the event is impossible.
Otherwise root at a fixed marked label, condition on the cyclic order of the
marks, and view the unmarked labels as words in the \(u\) gaps following
them. The lengths are a uniform weak composition of \(k-u\), with a uniform
linear ordering of the unmarked labels filling it. In particular, conditional
on the unordered collection of words, their assignment to gaps is exchangeable.
Give even the empty words distinct random tags, so this assignment is a
uniform permutation. Write \(e\) for the number of empty words.

Retain only the starting and ending heights of each gap word. These depend on
each word only through its sum. Call a gap the winner if its larger endpoint
height is strictly greater than every endpoint height in every other gap.
The original event requires an empty winning gap: the highest vertex is the
seam between two consecutive marks and every endpoint of every other gap is
a different vertex. Ignoring interior heights can only enlarge the event.

Suppose gap \(i\) is an empty winner, and take its height as zero. Swap its
word with the word in **any** gap \(j\). Then \(i\) is still the unique
winning gap. For \(j=i\) this is immediate. Otherwise read from the start of
\(i\) and let \(y\) be the sum of the word formerly at \(j\). Gap \(i\) now has
endpoint heights \(0,y\). The endpoints strictly between the two gaps are
shifted by \(y\), so they are strictly below \(y\). Both new endpoints at
\(j\) equal its old ending height, strictly below zero. The remaining gap
endpoints are unchanged and strictly below zero. Thus every competitor lies
strictly below \(\max(0,y)\), for either sign of \(y\) and also at \(y=0\).

Every assignment with an empty winner gives \(u\) swaps. From an image
assignment its winner identifies \(i\), and \(j\) must be one of the \(e\)
positions now holding an empty word. Given \(j\) the swap is invertible.
Double counting therefore bounds the conditional probability by \(e/u\).
Its expectation is the probability a specified gap is empty, namely
\(\binom{k-2}{u-2}/\binom{k-1}{u-1}=(u-1)/(k-1)\).

Equality is attained by one marked increment \(-(u-1)\), \(u-1\) marked
increments \(+1\), and \(k-u\) unmarked zeros, for every \(2\le u\le k\).
The maximum is strict precisely when the gap immediately preceding the
negative mark is empty. This recovers the extremal example in the
[earlier obstruction note](2026-12-01-barriers-and-finite-exploration.md).

## 2. Counting supporting chords

Use the trunk's general-position setting with \(N\ge3\) steps and an arbitrary
set of at most \(d\) marks. A chord is directed from a vertex to the vertex
\(k\) steps later, \(1\le k<N\). Require its outgoing first and incoming last
labels to be marked and all other vertices to lie strictly on one side
of its line. Its existence has probability at most
\[
                       A_1(N,d)=\frac{2d+4dH_{N-2}}{N-1}.               \tag{4}
\]

For \(k=1\) the union bound costs at most \(2d/(N-1)\). Given a particular
marked edge, project the remaining steps onto its normal. In each cyclic
order there is at most one root for each side giving strict support.

For \(2\le k<N\), fix a starting time and condition on the unordered set
\(S\) of first-arc labels. Write \(u\) for its number of marks. Project both
arcs onto a normal of \(\sum_{i\in S}s_i\), which is nonzero by general
position. Both scalar lists have total zero. Their cyclic orders and the
uniform roots within them are independent conditional on \(S\). For a
specified supporting side the first arc must start at its unique cyclic
extremum with both incident increments marked. By (3) and the uniform
root, this has probability at most \((u-1)_+/[k(k-1)]\). The complementary
arc costs at most \(1/(N-k)\), including a singleton complement.

Sum over the \(N\) starting times and two sides and use
\(\mathbb E (u-1)_+\le\mathbb E u\le kd/N\). The contribution is at most
\[
      2d\sum_{k=2}^{N-1}\frac1{(k-1)(N-k)}
                     =\frac{4dH_{N-2}}{N-1}.
\]
This proves (4) for the chord event under an arbitrary marking, allowing
the walk to self-intersect. For a simple walk the trunk supplies such a
chord when the positive steps of a depth witness are marked. The trunk's
closed general-position perturbation preserves every originally simple
order and can keep at most \(d\) positive steps. Collinear closed lists
have simple fraction zero. This proves (1).

## 3. The unconditional bound

For \(n\ge24\) use \(t=\lfloor n/12\rfloor\) disjoint triples and
\(N=n-2t\ge5n/6\) units in the
[triple-contraction proof](2026-12-02-disjoint-triples-and-supporting-chords.md).
That proof needs only an upper bound for the contracted marked-chord event,
conditional on its unordered units. Hence (4) applies directly and gives,
at exact depth \(d\),
\[
                   p(s)\le 2 A_1(N,d)e^{-d^2/(120n)}.
\]
The cited perturbation argument preserves the lower depth as well.
Since \(H_{N-2}\le1+\ln n\) and \(N-1\ge3n/4\), the right side is at most
\(16(1+\ln n)d e^{-d^2/(120n)}/n\). Maximizing over \(d\) costs
\(\sqrt{60n/e}<5\sqrt n\). For \(3\le n<24\), (2) follows from \(p(s)\le1\).

## 4. Which arc carries the hull

Use general position and coordinates in which the \(d\) positive horizontal
steps are marked and all remaining steps point strictly left. For a simple
cycle the marked supporting chord \(P Q\) can be chosen with **all convex-hull
vertices on the complementary time arc from \(Q\) to \(P\)**, including the
endpoints. This extra assertion concerns the original simple polygon.

Here are finite polygonal details. A simple polygon has a consistent interior
side, determined by the odd parity of crossings of a ray to infinity. The
parity is locally constant off the polygon and flips across an edge interior.
At a vertex the two local sectors join the corresponding sides of the
incoming and outgoing edges. Hence the odd side is consistently left or
consistently right. At a strict exposed vertex the outer sector reaches
infinity and is even. The smaller, convex sector is therefore odd, so the
determinant of the incoming and outgoing steps is positive for odd on the
left, negative for odd on the right. This elementary parity argument is
also given in the [drift-windows note](2026-12-02-drift-windows-and-depth-two.md).

When odd is left take the lower hull chain from leftmost to rightmost, and
when odd is right take the upper chain in the same direction. At each
interior chain vertex at least one incident step points right. Indeed, for a
strict lower support of slope \(c\) at that vertex the incoming and outgoing
increments have respective signs \(-,+\) in \(y-cx\). If both horizontal
increments are negative their determinant is negative, contrary to the
positive exposed turn. The upper case reverses the signs. The leftmost
vertex has marked outgoing step and the rightmost has unmarked outgoing
step. Stop at the first chain vertex with unmarked outgoing step. It has
marked incoming step, also if it is the rightmost vertex. It and its chain
predecessor give \(Q\) and \(P\). Every other vertex lies strictly on the
polygon's odd side of the directed chord \(P Q\).

If the forward time arc from \(P\) to \(Q\) is a singleton it skips no
vertices. Otherwise close that arc by the segment \(Q P\). It is a simple
polygon because the arc is simple and the strict supporting line meets it
only at the two endpoints. Its odd side is opposite to the original
polygon's odd side: on the closing edge the open half-plane away from the
arc reaches infinity, while the traversal \(Q P\) reverses \(P Q\).
Any original hull vertex internal to the arc would remain strictly exposed
in the smaller polygon and would retain both incident steps, forcing its
turn to have both signs. This proves the assertion, without a cyclic-order
assumption about the hull vertices.

**Counting with horizontal span.** Let \(T\) be the total positive
horizontal displacement. Some positive step has displacement at least
\(T/d\), so the horizontal range of the polygon is at least \(T/d\).
The complementary arc visits both horizontal extrema. Its label set \(S^c\)
therefore satisfies \(E=\{\sum_{i\in S^c}|x_i|\ge T/d\}\), where \(x_i\)
is the horizontal increment. This condition depends only on the subset.

In the notation of Section 2 put \(N=n\), \(r=k-1\), \(j=n-k\), and
\(m=n-1=r+j\). For any given mark conditioned to belong to \(S\), the
complement is a uniform \(j\)-subset of the other \(m\) labels. Its expected
absolute horizontal mass is at most \(2Tj/m\), since the total absolute
mass is \(2T\). Markov's inequality and summation over the marks yield
\(\mathbb E[u\mathbf1_E]\le(kd/n)\min(1,2dj/m)\).
At the other end, \((u-1)_+\le u(u-1)/2\), whose expectation is
\(k(k-1)d(d-1)/(2n(n-1))\) when there are exactly \(d\) marks.
Thus the longer-arc sum in Section 2, now for the selected chord of a
simple polygon, is at most
\[
       2d\sum_{r+j=m\atop r,j\ge1}
             \frac{\min(1,(d-1)r/(2m),2dj/m)}{rj}.
\]
Use \(1/(rj)=(1/r+1/j)/m\). For \(c\ge1\), the decreasing-integrand bound
\[
  \sum_{i=1}^{m-1}\min(1/i,c/m)
        \le \int_0^m\min(1/x,c/m)\,dx=1+\ln c
\]
applies with \(c=(d-1)/2\) for the \(1/r\) term and \(c=2d\) for the
\(1/j\) term. Restoring the singleton term \(2d/m\) proves (5).
The same inequalities hold if fewer than \(d\) labels are positive,
using \(d\) as an upper bound throughout. The depth-preserving upper-bound
perturbation from Section 2 transfers the estimate to degenerate lists.
For depth three (5) gives \(6(3+\ln 6)/(n-1)\). The exact constant two and
an unconditional power improvement remain open.

## 5. The harmonic loss for the chord event alone

The distinction between (4) and (5) is necessary even for a minimizing
marking. Given \(m\ge d\ge2\), let \(n=m+3d\), \(\eta=1/(16d^2)\), and
\(M=(m+2d\eta)/d\). Use \(m\) ordinary steps \(D=(-1,0)\), \(d\) steps of
each type \((-\eta,2\eta),(-\eta,-2\eta)\), and \(d\) marks. Each mark
has horizontal displacement \(M\). Its vertical displacement is \(1/d\)
on \(d-1\) labels and \(-(d-1)/d\) on one label \(F\). The list closes.
Horizontal projection marks precisely those \(d\) labels. A functional
\(ax+by\) with \(a<0\) is positive on all \(D\)'s. If \(a\ge0\) and some mark
is nonpositive, then \(|b|\ge a\) since \(M\ge1\) and each marked vertical
displacement has modulus below one. For a nonzero functional one of the two
types of small steps then contributes \(d\) strictly positive values.
Thus the depth is exactly \(d\).

Read backwards immediately before \(F\). For \(1\le j\le m\), the probability
of encountering \(j\) ordinary labels followed by a mark \(A\) is
\[
                 \frac{d-1}{n-1}\frac{(m)_j}{(n-2)_j},
\]
with falling factorials. These events are disjoint. In forward time the gap
between \(A\) and \(F\) consists of these \(j\) labels. Every vertex outside
the gap is strictly below its horizontal line. In fact, if the small steps
contribute zero height, the gap is the unique highest gap of the marked
cycle, above every other gap by at least \(1/d\). Restoring the small steps
changes any height difference by at most \(4d\eta<1/d\).

Make a sufficiently small closed general-position perturbation. For every
one of these orders all outside vertices remain strictly below the line
between the gap endpoints, with the end of the gap strictly to the left
of its start. These are finitely many strict inequalities, and exact depth
and the marking persist. Conditional on the outside word, the gap labels
and their cyclic order, exactly one of their \(j\) uniform roots puts all
internal vertices strictly below the same chord, by the scalar bridge
rotation argument. The chord from gap end to gap start then has marked
outgoing and incoming steps \(F,A\). Thus the marked-chord probability is
at least
\[
              \frac{d-1}{n-1}\bigl(H_{n-2}-H_{3d-2}\bigr).                \tag{6}
\]
Indeed \(\sum_{j=1}^m (m)_j/[j(n-2)_j]\) counts in expectation the cycles
formed entirely by \(m\) designated labels in a uniform permutation of
\(n-2\) labels, by counting the cyclic orders on each \(j\)-subset.
Erasing the designated labels deletes exactly those cycles and leaves a
uniform permutation. The expected number of cycles on \(l\) labels is
\(H_l\): in the usual uniform insertion construction the new label starts
a new cycle with probability \(1/l\). Subtraction gives (6).

Even requiring every three-step window to avoid a bad triple leaves a
probability of order at least \((\ln n)/\sqrt n\) on this construction at
\(d=\lfloor\sqrt n/20\rfloor\), \(m=n-3d\), for large \(n\).
Restrict to \(2\le j\le\lfloor n/(12d)\rfloor\). The ratio
\((m)_j/(n-2)_j\) is at least \(1-j(3d-2)/(n-2)\ge1/2\) by a union bound
in a sample without replacement. Conditional on the two boundary marks and
the designated gap labels, the complementary positions strictly between
\(F\) and \(A\) are uniformly filled, independently of the gap order.
There are \(n-j-2\) such positions. For any pair among the \(3d\) nonordinary
labels other than the fixed pair \(F,A\), the probability of distance at most
two along this complementary path is at most \(4/(n-j-3)\), by exposing the
position of one label first (the fixed endpoint if there is one). The two
fixed endpoints are far apart along the path, and crossing the designated
gap takes at least three steps in cyclic position distance. Hence the chance
that any pair is too close is at most \(4\binom{3d}{2}/(n-j-3)<1/2\).
On the remaining orders each three-step window has at most one nonordinary
label. Its directions lie in an open semicircle, also after a sufficiently
small perturbation, since no nonordinary direction is opposite \(D\).
The independent favorable root still costs \(1/j\). Summing over the
restricted \(j\)'s proves the claim. A proof using just the existence of a
marked chord and avoidance of bad triples therefore encounters the full
logarithmic loss in (2).
