Status: PROVED-INFORMAL (OpenAI Codex). Finite counting and planar proofs, pending Lean formalization.

# Inserting small steps into a closed walk

Write \(p\) for the simple fraction of labeled cyclic orders of nonzero steps summing to zero.
All cyclic orders are oriented. The normalization of interest is \((n-1)p\).
Three results below concern different scale hypotheses.

* A block of small labels, in one angular gap of a coarser list, can be added without
  increasing this normalization. The coarse polygon may be nonconvex.
* For one long closing edge and short steps parallel to it, there is an exact gap count
  under an explicit longitudinal separation hypothesis. This gives the conjectured upper
  bound throughout the multiscale example of Remark 6.8, including at the square-root scale.
* For the two-axis tiny-step example, a different conditional count proves the conjectured
  upper bound when \(n\ge100(d-1)+12\). It gives the leading relative loss
  \(2(d-1)^2/n\) at sparse growing depth and the limiting relative probability
  \(\exp(-2c^2)\) when \((d-1)/\sqrt n\to c>0\).

## 1. A small-step insertion inequality

**Theorem.** Let \(v_1,\ldots,v_k\), \(k\ge3\), be a closed list spanning the plane.
Assume that for each nonsimple cyclic order two of its edges cross transversely in their
relative interiors. Let \(K\) be a closed cone of angular width strictly less than \(\pi\)
whose unit directions lie in a single open component of the circle with the **rays**
of the \(v_i\) removed. There exists \(\eta>0\) with the following property. Replace the
old vectors by \(v'_i\), insert any \(t\) new nonzero labeled vectors \(z_j\) with
\(-z_j\in K\), and require the resulting list to close. If
\[
 \sum_i\|v'_i-v_i\|+\sum_j\|z_j\|<\eta ,
 \qquad n=k+t ,
\]
then
\[
                    (n-1)p_{\rm new}\le(k-1)p_{\rm old}.
\]
Thus any coarse list satisfying the hypotheses and the conjecture gives the exact
conjectured **upper bound** for these refinements, with no restriction on \(t\).

**Corner lemma.** In every simple order there are consecutive steps \(u,v\) whose
strict positive cone contains all the unit directions of \(K\).

*Proof.* Choose the horizontal rightward direction anywhere in the same open angular
component, avoiding all lines between distinct vertices of this polygon. Heights of
vertices are then distinct. Cut the boundary at its bottom and top into two arcs
\(A,B\), with the polygon traversing \(A\) upwards from bottom to top and \(B\)
back to bottom (individual edges may go either way). At a regular height count modulo
two the pairs of points, one on each arc at that height, with the \(A\)-point left of
the \(B\)-point. This parity is constant strictly between bottom and top. Between
vertex heights no points from different arcs can pass each other, by simplicity.
At an interior vertex of an arc, either one point continues or two points appear or
disappear on the same side of every point of the other arc. This proves the assertion
also across vertex heights. Near either extreme there is just one point on each arc.
Their left-right order is therefore the same at both extremes.

At the top, scale the incoming and outgoing edge vectors by positive factors so their
vertical displacements are \(+1,-1\). Their horizontal sum points from the extrapolated
incoming branch to the outgoing branch on the horizontal line one unit below the top.
At the bottom the analogous sum points from the \(B\)-branch to the \(A\)-branch one
unit above the bottom. These horizontal sums have opposite signs by the order just
proved (equivalently use a sufficiently small common height difference). One corner
therefore contains the rightward direction strictly in its positive cone. The two
boundary rays of this cone are old step rays, so the whole chosen open angular
component lies inside it. This proves the lemma. \(\square\)

*Proof of the theorem with margins.* Root a coarse polygon at the start of a fixed
old label. Conditional on its cyclic order, the numbers of new labels in its \(k\)
gaps are a uniform weak composition of \(t\). Indeed, specifying the counts and the
linear order of the \(t\) new labels specifies the refined cycle bijectively.
The coarse cyclic order itself is uniform.

For each nonsimple order fix a crossing as in the hypothesis. Let \(\sigma\) be the
minimum absolute value of the four orientation determinants for all the chosen
crossings (each edge tested against both endpoints of the other). Put
\(D=\sum_i\|v_i\|\). Each actual old-edge endpoint moves by less than \(\eta\)
from its coarse position, by the triangle inequality on the intervening steps.
At the root compare also the last endpoint to the coarse root, using closure.
Each orientation changes by at most \(4\eta(D+\eta)\) by bilinearity.
Preserving the four signs preserves a proper crossing: each line separates the
other segment's endpoints, so their unique line intersection lies inside both.

For each simple order fix a corner from the lemma. Let
\(\Delta=\min|\det(u,v)|\) over these corners, and let \(\rho\) be the minimum
of \(|\det(u,b)|,|\det(b,v)|\) over the corners and unit \(b\in K\).
Both minima are positive by strict inclusion and compactness. One may take
\[
 \eta=\min\{1,\ \min_i\|v_i\|/2,\ \sigma/[8(D+1)],\ \Delta/[4(D+1)],\ \rho/2\},
\]
omitting minima from empty families. For a nonempty insertion at the chosen corner
put \(w=-\sum z_j\) over that gap. It is nonzero since \(K\) is pointed and has
width less than \(\pi\), and \(w/\|w\|\in K\). In \(w=a u'+b v'\), both coefficients
are positive: the unit-direction numerator determinants in Cramer's rule retain
their signs by the \(\rho\) margin, and the denominator changes by at most
\(2D\eta+\eta^2<\Delta/2\). Each coefficient is at most
\(2\|w\|(D+1)/\Delta<1\). With origin at the end of \(u'\), the point
\(-a u'=-w+b v'\) is interior to both old edges. Thus simplicity requires an
empty chosen gap, regardless of the order or number of the inserted labels there.
Its probability is
\(\binom{t+k-2}{k-2}/\binom{t+k-1}{k-1}=(k-1)/(n-1)\).
Summing over the simple coarse orders proves the inequality. \(\square\)

The transverse-crossing hypothesis concerns only failed orders. A sufficient
finite test is that in every cyclic order the vertices before closure are distinct
and no three are collinear. Indeed adjacent segments then meet only at their common
endpoint, and any nonadjacent intersection is interior and transverse. The theorem
can be iterated at successive scales whenever the current coarse list passes its
hypotheses. Lists with tied contacts require their own check.

## 2. Exact count with one long closing edge

Use independent linear coordinates \(x,y\), with \(e=(1,0)\) in these coordinates.
Suppose the list has one distinguished step \(-Le\), \(L>0\), and \(t\) other
steps \(-a_j e\), \(a_j>0\), with \(T=\sum a_j\). Its \(k=n-1-t\) remaining
steps \(u_i\) satisfy
\[
                x(u_i)>T,\qquad \sum_i u_i=(L+T)e .
\]
Parallel and repeated vectors, and ties of subset sums, are allowed.
If every \(y(u_i)=0\), then \(p=0\): a closed collinear walk reverses on a
positive-length interval. Otherwise \(k\ge2\).

Root just after the distinguished step. Read the core steps \(u_1,\ldots,u_k\)
in their sampled linear order. Let \(S_i=\sum_{j\le i} y(u_j)\).
Call the order an excursion if \(S_1,\ldots,S_{k-1}\) are all strictly positive
or all strictly negative. For an excursion let \(h\) count the internal gaps
\(i=1,\ldots,k-1\) for which \(y(u_i)y(u_{i+1})\le0\). Then exactly
\[
 p=\mathbb E_{\rm linear\ core}\left[
  {\bf1}_{\rm excursion}\,
  \frac{\binom{k+t-h}{t}}{\binom{k+t}{t}}\right] ,
 \qquad p\le\frac{2}{n-1}.
\]
The integrand is defined as zero for nonexcursions.

*Proof.* The remaining chain goes from \(0\) to \(Le\). In every internal
gap its entire trace has \(0<x<L\): in either direction toward an endpoint
there is at least one complete core step, which exceeds all backward travel.
A zero internal height therefore hits the closing segment. Opposite nonzero
internal heights at consecutive gaps force a crossing between them. Simplicity
thus requires an excursion. Conversely an excursion puts the entire chain off
the closing line except the initial and final horizontal strings. These extend
outward from the two ends of the closing segment, in the same traversal
direction as that segment. This also covers an empty end gap.

Pieces of the remaining chain separated in time by a complete intervening
core step have strictly ordered \(x\)-coordinates, by the same travel bound.
Within a gap the short steps all point the same way. It suffices therefore
to inspect each pair of consecutive core edges and its intervening string.
For an empty gap the core edges proceed strictly forward in \(x\).
For a nonempty gap and equal nonzero height signs, height progresses strictly
on each core edge in the same direction, with the string at the joining height.
If either sign is zero, the forward horizontal core edge overlaps the string.
For opposite signs write \(a u_i+b u_{i+1}=Ge\), where \(G>0\) is the backward
travel in the gap. Positive coefficients exist by cancelling the opposite heights
and normalizing in \(x\). Both are strictly below one since
\(G\le T<\min(x(u_i),x(u_{i+1}))\). This gives the same interior intersection
as in Section 1. The first and last core edges of an excursion have nonzero
height increments, so also meet the outward end strings only at their joins.
This proves simplicity is equivalent to the excursion and the emptiness of all
\(h\) specified gaps.

There are \(k+1\) slots including the end slots. Uniform weak compositions give
the displayed ratio. Among the \(k\) rotations of a labeled core cycle, a positive
excursion must start at its unique minimum cyclic height, a negative one at its
unique maximum. Conversely each such unique extremum works. Hence the excursion
fraction is at most \(2/k\), including with ties. The first and last increments
of an excursion have opposite signs, so \(h\ge1\), even with intervening zeros.
The gap ratio is at most \(k/(k+t)\); multiplication gives \(2/(n-1)\). \(\square\)

**Remark 6.8 at critical depth.** Take the vectors in that remark, with \(M>3dn\).
Use longitudinal coordinate \(x(X,Y)=(2X+Y)/3\), transverse coordinate
\(y(X,Y)=Y-X\), and \(e=(1,1)\) in the original plane. Here \(L=M,\ t=T=d-1\).
The \(d\) rightward steps have longitudinal size \((M+2d-2)/(3d)\);
the \(n-2d\) vertical ones have size \((2M+d-1)/(3(n-2d))\). Both exceed \(T\)
for \(1\le d\le n/3\). The theorem gives the exact upper bound at every such depth.
For both three-ray examples in this note the closed Tukey depth equals the
smallest ray multiplicity. Indeed zero sum with positive lengths forces every
closed half-plane through zero to contain a ray. For any chosen ray, the
linear functional taking value \(+1\) on unit vectors along the other two
exists by independence and is strictly negative on the chosen ray by closure.
Its nonpositive half-plane isolates that ray, proving the count. Here the
multiplicities are \(d,d,n-2d\).
Moreover, along any sequence with \(d/\sqrt n\to c\in(0,\infty)\),
\[
               \limsup (n-1)p/2 \ \le\ \exp(-2c^2).
\]
There is equality in this limit along sequences with \(\gcd(d,n-2d)=1\).

Indeed put \(k=n-d\). In the core cycle let \(R\) count runs of the \(d\)
negative-height steps. An excursion root cuts one sign change, leaving
\(h=2R-1\). Thus the exact formula is a cyclic expectation of the gap ratio
times the number of unique extrema (zero, one, or two), divided by \(k\).
The expectation of \(d-R\), the number of directed negative-negative adjacencies,
is \(d(d-1)/(k-1)\) by uniform successors. Markov's inequality gives
\(R/d\to1\) in probability. The ratio is
\(\prod_{j=1}^{t}(1-h/(k+j))\). Its logarithm differs from \(-ht/k\) by
\(O((ht^2+h^2t)/k^2)=o(1)\) uniformly, using \(h\le2d,\ t<d\) and
\(|\log(1-z)+z|\le z^2\) for \(0\le z\le1/2\) (integrate \(z/(1-z)\)).
The product thus tends in probability to \(\exp(-2c^2)\), also in expectation
since it lies in \([0,1]\) (split at any fixed error tolerance). Finally
\((n-1)/k\to1\). In the coprime case a height-balanced nonempty subset of the
core must be the full core: the counts of the two constant heights must be in
ratio \(d:(n-2d)\). All cyclic heights are distinct and both extrema contribute.

## 3. Two giant axes and two tiny axes

For clarity take the rebalancing with \(m=n-2-2r\) unit diagonals \(D=(1,1)\),
giants \(H=(-m+r\epsilon,0), V=(0,-m+r\epsilon)\), and \(r=d-1\) tiny steps
of each negative axis type of length \(\epsilon\). Suppose \(r\ge1,\ 0<r\epsilon<1\)
and \(n\ge100r+12\). Then \(p\le2/(n-1)\). Here the two reversed tiny rays
straddle the diagonal core ray, outside the single-gap hypothesis. The depth
is \(r+1\) by the preceding three-ray calculation and \(m\ge r+1\).

*Proof.* Write \(N=m+2=n-2r\). In the cycle with tinies removed the two giants
must be adjacent for the fine cycle to be simple. In fact start the horizontal
giant at the origin, and let \(j\) diagonals occur before the vertical giant,
with tiny horizontal and vertical travels \(a,b\) on that arc. For \(1\le j<m\),
both \(j-a,j-b\) are strictly between \(0\) and \(m-r\epsilon\).
The vertical giant at horizontal coordinate \(-m+r\epsilon+j-a\), starting
at height \(j-b\), crosses the horizontal giant in both interiors.
Adjacency in the core has probability \(2/(N-1)\).

Condition on any adjacent core order. Of its \(N\) gaps, \(N-3\) are flanked
by two diagonals. Count by \(X\) the diagonal-diagonal gaps containing exactly
two tiny labels of opposite type. Any counted gap is fatal: the small path
ends at displacement \(-\epsilon D\), on the preceding diagonal. Thus any
one counted gap witnesses failure of the full polygon.

In a fixed gap, a specified ordered pair of distinct tiny labels forms the
entire contents with probability \((N-1)/[(n-1)(n-2)(n-3)]\). To see this,
divide the count \((2r-2)!\binom{n-4}{N-2}\) with that gap fixed by
\((2r)!\binom{n-1}{N-1}\). Consequently
\[
 E=\mathbb E X=\frac{2r^2(N-3)(N-1)}{(n-1)(n-2)(n-3)}.
\]
Conditional on one such gap and its labels, the remaining slots and labels
are uniform; remove the gap and two labels. The mean number of other counted
gaps is
\[
 F=\frac{2(r-1)^2(N-4)(N-2)}{(n-4)(n-5)(n-6)} .
\]
Hence \(\mathbb E X^2=E(1+F)\), and Cauchy-Schwarz applied to
\(X{\bf1}_{X>0}\) gives \(\Pr(X>0)\ge E/(1+F)\).
For \(r\ge2\) this proves the more precise bound
\[
       p\le\frac{2}{N-1}\left(1-\frac{1.8\,r^2/n}{1+3r^2/n}\right).
\]
Indeed \(N-3,N-1\ge0.95n\) and \(n-6\ge0.9n\), yielding \(E\ge1.8r^2/n\)
and \(F\le3r^2/n\). The subtracted fraction exceeds \(2r/(n-1)\):
after dividing by \(r/n\), the left side is at least
\(1.8r/(1+0.03r)\ge3.6/1.06\), whereas \(2n/(n-1)<2.1\).
This cancels the denominator change from \(N-1\) to \(n-1\).
For \(r\to\infty,\ r=o(\sqrt n)\), the relative loss compared to \(2/(n-1)\)
is therefore at least of order \(r^2/n\); the normalization costs only \(O(r/n)\).

For \(r=1\) there are \(N(N+1)\) equally likely placements of the two labels.
The doubletons above eliminate \(2(N-3)\) placements. For core orientation
\(H,V\) there are another \(N-1\) with a singleton vertical tiny just before
\(H\) and the horizontal tiny in any other gap. The diagonal ending before that
tiny intersects \(H\) at offset \((-\epsilon,-\epsilon)\) from the end of the
diagonal, since \(m-\epsilon>\epsilon\). Swap axes for orientation \(V,H\).
These disjoint counts total at least \(2N\) for \(N\ge7\), giving the required
conditional failure probability \(2/(N+1)=2r/(n-1)\) or greater. For \(r=0\)
there are no insertions and giant adjacency already gives \(2/(n-1)\). \(\square\)

**Sharp crossover for these lists.** Uniformly in the choice \(0<r\epsilon<1\),
\[
 \frac{(n-1)p}{2} =
 \begin{cases}
  1-(2+o(1))r^2/n & r\to\infty,\quad r=o(\sqrt n),\\
  \exp(-2c^2)+o(1) & r/\sqrt n\to c\in(0,\infty).
 \end{cases}
\]

*Proof.* Still condition on a core order with adjacent giants. Except on an event
of probability at most
\[
       B=\frac{3(2r)}{n-1}+N\frac{(2r)_3}{(n-1)_3},
\]
the three gaps incident to the giants are empty and all other gaps have size at
most two. Here \((a)_j\) is a falling factorial (zero if \(0\le a<j\)).
In a uniform weak composition the chance of at least \(j\) labels in a specified
gap is \((2r)_j/(n-1)_j\), by reserving \(j\) slots there and counting residual
compositions. The displayed estimate follows by a union bound.

Off that exceptional event, simplicity is equivalent to \(X=0\).
Swap coordinates if necessary to put the giants in order \(H,V\). From the end of
\(V\) the diagonal chain goes from \((0,0)\) to \((S,S)\), \(S=m-r\epsilon\);
the giants close it along the top and left sides of this square. Every internal
gap is strictly inside the square in both coordinates, since there is a full
diagonal on either side and total backward travel in each coordinate is less
than one. The open parts of the diagonal edges are therefore also inside.
Pieces separated by a complete diagonal step have strictly ordered coordinates.
Within a gap of length at most two, different tiny directions give exactly the
collision counted by \(X\); a pure horizontal or vertical string meets its
flanking diagonals only at the joins (use the constant coordinate of the string,
strictly increasing along both diagonals). This exhausts intersections.
Thus the conditional success probability differs from \(\Pr(X=0)\) by at most \(B\).

If \(r\to\infty,\ r=o(\sqrt n)\), then \(B=o(r^2/n)\). The bounds
\(E/(1+F)\le\Pr(X>0)\le E\) and the exact expressions above give
\(\Pr(X>0)=(2+o(1))r^2/n\). In the critical regime \(B=o(1)\).
For every fixed \(j\ge1\) and all sufficiently large \(n\) one has
\[
 \mathbb E (X)_j =
 \frac{(N-3)_j\,2^j(r)_j^2 (N-1)_j}{(n-1)_{3j}}
 \longrightarrow (2c^2)^j .
\]
Indeed choose \(j\) ordered distinct diagonal-diagonal gaps, assign an ordered
opposite-type pair to each without reusing labels, and apply the specified-pair
gap probability successively, removing one gap and two labels at each stage.
At even and odd truncation orders \(J\), the partial sums
\(\sum_{j=0}^J(-1)^j\mathbb E(X)_j/j!\) respectively upper and lower bound
\(\Pr(X=0)\): pointwise for \(X=x>0\) the sum is
\((-1)^J\binom{x-1}{J}\) by Pascal's rule, and for \(x=0\) it is one.
First let \(n\to\infty\) for fixed \(J\), then let both parities of \(J\)
tend to infinity in the exponential series. This gives
\(\Pr(X=0)\to\exp(-2c^2)\). In both regimes the normalized unconditional
probability equals the conditional success probability times
\((n-1)/(N-1)=1+O(r/n)\), proving the claims. \(\square\)

## Remaining issue

The insertion inequality gives an induction step when there is an angularly and
metrically separated group to remove. A general intermediate-depth list need not
admit such a group. Section 2 uses closure to select a global excursion, and
Section 3 uses closure to force giant adjacency before counting local failures.
Neither estimate supplies this global event for an arbitrary list. The
unconditional asymptotic exponent and the full intermediate-depth problem remain open.
