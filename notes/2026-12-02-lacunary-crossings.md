Status: PROVED-INFORMAL (OpenAI Codex). The unconditional exponent remains open.

# Crossings across scale gaps

We give an exponential simplicity bound for the three-ray peeling obstruction,
a conditional crossing bound for arbitrary planar lists, and two multiscale
insertion inequalities. One permits batches in different angular sectors and
gives exponent \(3/4\) for robust successive scale gaps. The other tracks the
cyclic order of the edge directions and permits nonclosed, nongeneric coarse
prefixes. All orders are uniform oriented cycles of distinct *labels*.

## 1. Crossings across random gaps

Choose **any** \(k\ge3\) core labels, with remaining \(t=n-k\) labels.
Generate a cyclic order by assigning the core labels uniformly to \(k\) numbered
cyclic slots and inserting a word of other labels in each following gap. Take a
uniform weak composition of \(t\) for the word lengths and independently a
uniform permutation of the \(t\) labels to fill the words. Every labeled cycle
has the same number \(k\) of representations. In particular the core assignment
remains uniform conditional on *all* the words.

For a nonempty word in gap \(i\) with vector sum \(W_i\), define \(q_i\) as
the fraction of unordered pairs of distinct core labels \(u,v\) for which
\[
                     -W_i\in[0,u]+[0,v].
\]
Here labels in vector formulas denote their steps. Put \(q_i=0\) for an empty
gap, even if other gaps have zero displacement. Then
\[
            \Pr(\text{simple}\mid\text{words})\le
                         \exp\!\left(-\tfrac18\sum_i q_i\right).          \tag{1}
\]
There is no size, closure, or direction assumption on a gap word. To see the
geometric obstruction, with origin at the end of \(u\), write
\(-W_i=a u+b v\), \(0\le a,b\le1\). The point \(-a u=W_i+b v\) belongs to
both flanking edges. They are nonadjacent since the gap is nonempty and there
is another core label outside. This includes endpoint contact, parallel
edges, and a nonempty word returning to its start.

**Dependence calculation.** Let \(X\) count the hits and \(D=\sum_i q_i\).
If \(D>0\), select a gap \(i\) with probability \(q_i/D\), sample an ordered
core pair uniformly from its hitting pairs, and force the two sampled labels
into those slots of a uniform core assignment by two successive swaps.
Conditional on the sampled pair the remaining arrangement is uniform: at
each forced position, deleting that position after the swap leaves a uniform
permutation of the other labels (each result has the same number of preimages).
Thus the resulting count \(X'\) satisfies
\(\mathbb E[X f(X)]=D\mathbb E f(X')\), by conditioning separately on each
hit. At most four positions change and each touches two gaps, so \(X'\le X+8\).
For \(L(s)=\mathbb E e^{-sX}\), \(s\ge0\), this gives
\(-L'(s)/L(s)\ge D e^{-8s}\). Integrate from zero to infinity to obtain
\(\Pr(X=0)\le e^{-D/8}\). The \(D=0\) bound is immediate. This proves (1).

**A split criterion in terms of half-plane counts.** Let \(T\) be the sum of
the *norms* of all inserted steps, take \(b=4T/k\), and define
\[
  h=\min_{\|\phi\|=1}\#\{u\text{ in core}:\phi(u)>b\}.
\]
For \(t\ge15k\) there is the unconditional bound on the original list
\[
                   p(s)\le 2^{-k}+\exp[-h(h+1)/(32(k-1))].                \tag{1a}
\]
Both the split and the invertible linear coordinates used for the norms
are free choices. Only the *average* available tail mass \(T/k\) sets the
depth-test radius. In particular a core of size \(k=O(d^{2-\epsilon})\)
retaining \(h=\Omega(d)\) at this radius gives exponential suppression
in \(d^\epsilon\), for any fixed \(0<\epsilon\le1\).

To verify the coverage count, fix \(p=-W\ne0\) of norm at most \(b\). Every
open half-plane through \(p\) contains at least \(h\) core endpoints. With
origin at \(p\), put \(a=-p\) and \(x_i=s_i-p\). The open left half-plane
of \(a\) contains at least \(h\) directions \(x_i\). Choose its \(h\)
counterclockwise-most directions in decreasing angular order, breaking ties
arbitrarily. For choice number \(r+1\), at most \(r\) directions of that
half-plane lie strictly to its left. At least \(h-r\) directions \(x_j\)
strictly to its left must therefore come from outside. The angular signs
\(\det(a,x_i)>0,\ \det(x_i,x_j)>0,\ \det(x_j,a)\ge0\) imply that zero
belongs to their triangle: for strict signs use the three positive determinant
coefficients in the linear dependence, and at equality \(x_j\) is opposite
to \(a\). In original coordinates \(p\in\operatorname{conv}(0,s_i,s_j)\),
hence the pair hits. Each unordered pair here has just one endpoint from the
chosen half-plane. Summation gives \(h(h+1)/2\) pairs. A nonempty zero-sum
gap hits every pair.

At most \(T/b=k/4\) gaps have norm sum exceeding \(b\). The weak-composition
estimate in the next paragraph gives at least \(k/2\) occupied gaps except
with probability \(2^{-k}\). At least \(k/4\) thus have
\(q_i\ge h(h+1)/[k(k-1)]\); apply (1). No assumption on simplicity or
closure of the core enters (1a).

**The three-ray family.** In Section 3 of the drift-windows note, take all the
unsplit labels as core, so \(k=3d-1,\ t=d^2\). Let the three unit vectors be
\(A,B,C\), with \(A+B+C=0\). Each nonempty gap has displacement \(aA\)
with \(0<a\le4^{-(d-1)}\). Every pair consisting of one \(B\)-label and one
\(C\)-label hits: each has length at least \(a\), and \(-aA=aB+aC\).
There are \(d^2\) such pairs, hence \(q_i\ge2/9\) for every occupied gap.
For \(d\ge45\) we have \(t\ge15k\). The probability that \(h\) specified gaps
are empty is \((k-1)_{\underline h}/(k+t-1)_{\underline h}\) by stars and bars,
at most \(16^{-h}\) (zero when all gaps are required empty).
If fewer than \(k/2\) gaps are occupied, at least \(\lceil k/2\rceil\) are
empty. A union bound over their choices costs at most \(2^{-k}\). Therefore
\[
                 p(s)\le 2^{-k}+e^{-k/72},\qquad k=3d-1.                 \tag{2}
\]
In particular the entire family has \(p(s)=O(e^{-c\sqrt n})\); the finitely
many smaller \(d\) affect only the absolute prefactor. The mechanism uses the
total length of the subdivided step. Its individual pieces can have *any*
positive sizes with that sum.

## 2. Inserting a batch of small steps in arbitrary directions

Use the robust coarse hypotheses of Section 1 of the small-steps note: a
closed spanning \(k\)-list, \(k\ge3\), and a transverse interior crossing
in each nonsimple coarse order. Let the reversed directions of the inserted
steps range over a compact subset of the circle avoiding the oriented coarse
rays. This subset may meet any number of angular sectors. Rebalance the old
steps and insert \(t\ge1\) new labels to close, with total norm of adjustments
and insertions sufficiently small. Write \(p_k,p_n\) for the two probabilities.
For \(t=1\), \(p_n\le(1-1/k)p_k\). For \(t\ge2,\ n=k+t\),
\[
 p_n\le p_k\left[
  1-\frac{t(k-1)}{(n-1)(n-2)}
   +\binom t2\frac{(k-1)(k-2)}{(n-1)(n-2)(n-3)(n-4)}
                         \right].                                       \tag{3}
\]

*Proof.* For each simple coarse order and each occupied angular sector, the
Corner Lemma of that note supplies an old corner whose strict positive cone
contains the sector. Assign each new label one such forbidden gap. If that
label is the **only** insertion in its assigned gap, the old edges intersect.
Indeed write the negative new step as \(a u'+b v'\) in the perturbed flanking
edges. Strict angular inclusion gives \(a,b>0\), and small total length gives
\(a,b<1\). Nothing elsewhere on the walk changes this local test. For an
explicit tolerance use the minimum of the tolerances in Section 1 of the
small-steps note over the finitely many occupied sectors, using the closed
angular hull of the allowed directions in each sector. Each such hull is
strictly inside the sector (spanning closure makes ray gaps narrower than
\(\pi\)). The transverse crossing margin also preserves every coarse failure,
independently of directions. These applications use only the individual
corner and crossing estimates from that proof.

Conditional on the coarse order, the probability of one specified label alone
in its assigned gap is \((k-1)/[(n-1)(n-2)]\), by counting the other labels
in the remaining \(k-1\) gaps. For two labels assigned the same gap the joint
event is impossible. For distinct assigned gaps, remove the first gap and
its label and apply the singleton formula with \(k-1,n-2\). The first two
terms of inclusion-exclusion prove (3); for one insertion the assigned gap
has probability \(1/k\). \(\square\)

**Iteration.** If \(1\le t\le k/10\), one has
\[
             p_n\le (k/n)^{3/4}p_k,\qquad
             (n-1)p_n\le e^{3(t/k)^2}(k-1)p_k.                            \tag{4}
\]
For the first bound the singleton probability is at least \(100/(121k)\),
using \((k-1)/(n-2)\ge10/11\) and \(1/(n-1)\ge10/(11k)\).
For \(t\ge2\) the doubleton intersection term per pair is at most \(1/k^2\)
because \(n-3\ge k-1,\ n-4\ge k-2\). The conditional failure probability
on a simple coarse order is at least
\((100/121-1/20)t/k\ge3t/(4k)\), and
\(1-3t/(4k)\le(1+t/k)^{-3/4}\) by convexity. For the second inequality the
shortfall between \(t/(n-1)\) and the singleton sum is
\(t(t-1)/[(n-1)(n-2)]\). With the pair correction this costs at most
\(3(t/k)^2/2\); multiply by \((n-1)/(k-1)\le2\) and use \(1+x\le e^x\).
The single-insertion bound gives both conclusions directly for \(t=1\).

Consequently successive robust layers of size at most one tenth of the
current core give \(p_n\le(k_0/n)^{3/4}p_{k_0}\). If also
\(t\le k^\alpha\) for fixed \(0\le\alpha<1\), they give \(O(1/n)\) from a
fixed initial list: sum \((t/k)^2\le t k^{\alpha-2}\) over layers and bound
by \(2^{2-\alpha}\sum_{i\ge k_0}i^{\alpha-2}<\infty\), since each
\(k\le i<k+t\) is used once. These are estimates at actual layer margins;
the number of inserted labels alone says nothing about those margins.
An empty gap is not necessary for a mixed batch: subdivide each side of a
triangle just after its start or just before its end so that every coarse gap
gets one tiny continuation, reducing the original lengths accordingly.
The filled triangle is still simple.

## 3. An all-list inequality from the order of the directions

Here is a separate test that does not need transversality of coarse *walks*
or closure of the intermediate prefixes. Rank the labels \(s_1,\ldots,s_n\)
in any fixed order. For now assume no two directions are opposite; repeated
directions are fine. For \(r>k\ge3\) form the subset-sum enclosure
\[
                        Z_r=-s_r+\sum_{\ell>r}[0,-s_\ell].
\]
Among unordered pairs \(i,j<r\) for which \(-s_r\) lies in the **strict**
positive cone between two independent vectors \(s_i,s_j\), let \(U_r\) be
those with \(Z_r\not\subseteq[0,s_i]+[0,s_j]\). Then
\[
             (n-1)p(s)\le k-1+\sum_{r=k+1}^n \frac{2|U_r|}{r-2}.          \tag{5}
\]
Testing the inclusion requires only the extrema of two linear coordinates
on a sum of segments. Using exact subset sums instead of their convex hull
gives the same inclusion test by convexity.

*Proof.* Join consecutive directions of a cycle by the shorter circular arcs.
The sum of their signed angles divided by \(2\pi\) is an integer \(I\).
For a simple closed polygon it is odd. Here is an elementary parity argument.
Parametrize the polygon \(\gamma\) periodically with period \(n\), one unit
per edge. The directions of \(\gamma(t+\delta)-\gamma(t)\) are continuous
in \(t,\delta\) for \(0<\delta<n\) by simplicity. Their integer winding as
\(t\) runs through a period is constant for \(\delta\) in any closed subinterval
of this range: subdivide time finely enough that directions on each mesh piece
lie in a short arc, using uniform continuity; the sum of short signed changes
is continuous in \(\delta\) and is a multiple of \(2\pi\). For \(\delta<1\)
this winding is \(I\), since a secant through a vertex sweeps directions of
positive interpolations of two consecutive edges. For \(\delta=n/2\) the
second half of the direction path is the antipode of the first. The angle
change over the first half is an odd multiple of \(\pi\) (add short changes
on a mesh), and the second half repeats that change. This proves oddness
without the polygonal turning theorem.

Insert labels in rank order, each uniformly in a gap of the previous cycle.
Inserting \(s_r\) toggles the parity of \(I\) precisely in gaps whose endpoint
pair strictly cones over \(-s_r\). Indeed replacing one short arc by two
changes its signed angle by zero or \(\pm2\pi\); rotating the first endpoint
to angle zero and the second to \(\theta\in(0,\pi)\), the nonzero case is
exactly when the new angle is in \((\pi,\pi+\theta)\). Reflection gives
the other orientation; coincident endpoints never toggle. Whenever \(I\) is
odd the direction path covers the circle (missing one point gives a single
angle branch and zero winding), so at least one gap toggles. The queried
direction is never an old endpoint by the no-opposites hypothesis.

In a simple *final* cycle every toggle at rank \(r>k\) must use a pair in
\(U_r\). Otherwise between the old flanks in the final order there are \(s_r\)
and some subset of later labels. The enclosure certifies their negative sum
lies in the flanking parallelogram, forcing intersection as in (1).
Starting odd at rank \(r\), the probability of no later toggle is at most
\(\prod_{i=r+1}^n(i-2)/(i-1)=(r-1)/(n-1)\). Final simplicity either has
no toggle after \(k\) and starts that interval odd, or has a last toggle at
some \(r>k\) and is odd immediately afterwards. At rank \(r\) the unordered
neighbor pair of the new label is uniform over the \(\binom{r-1}{2}\) pairs.
Multiply its exceptional-pair bound by the conditional no-later-toggle bound
and sum the disjoint last-toggle possibilities. This proves (5). For lists
with opposite directions the inequality can be applied to arbitrarily small
generic closed perturbations using openness of simplicity; the right side
must be evaluated on the perturbations. Formula (1) handles ties directly.

For example suppose nonparallel directions have absolute angular sine at
least \(\sigma>0\), there are no opposite labels, and each step after rank
\(k\) has length at most \(\sigma/4\) times the minimum earlier length.
Then all \(U_r\) are empty. The total later norm is at most
\(\sigma\|s_r\|/3\) by the geometric series. In either Cramer numerator
expressing \(-s_r\) in an enclosing pair, this perturbation preserves the
sign since the opposite sine is at least \(\sigma\). The coefficient of
\(s_i\) is at most
\((1+\sigma/3)\|s_r\|/(\sigma\|s_i\|)<1\), and likewise for \(s_j\).
These conditions can be tested after any invertible linear map.

In particular a protected ranking starting with three labels proves the exact
conjectured **upper bound**, even when successive small directions occupy
different sectors. There are examples of exact depth three and arbitrarily
large \(n\) with a *unique* marking triple. On the three unit rays of (2)
start with one label per ray, add lengths \(16^{-1},16^{-2},\ldots\) up
to the desired finite length, with two additional labels on ray one and
at least three additional labels on each of rays two and three. Adjust the
three initial lengths to make the total on each ray one. All three initial
lengths are at least \(14/15\); the ratio test holds with \(\sigma=\sqrt3/2\).
Every nonzero functional takes both signs, and each ray can be isolated,
so the smallest positive-side count is three. Only the three ray-one labels
can constitute that positive set. Thus the overlapping-marking reduction of
the depth-two argument cannot be assumed even at arbitrarily large \(n\);
(5) resolves this subclass by a different constraint. It gives no exact
estimate for arbitrary depth-three rankings with many exceptional pairs.

## 4. What determinant loss forces, and the nearly collinear case

Let \(Q=\sum s_i s_i^T\) on the current remainder. Removing \(u\) multiplies
\(\det Q\) by \(1-u^TQ^{-1}u\) when \(Q\) is nonsingular: whiten and compute
the two eigenvalues of \(I-vv^T\). Equality of leverage to one is exactly
rank loss. Starting in whitened coordinates, after \(h\) removals of leverage
at least \(1/L\), \(L\ge1\), the residual matrix \(P\) satisfies
\[
            0\preceq P\preceq I,\qquad \det P\le e^{-h/L}.
\]
This remains true if rank loss occurs along the way. Set \(\eta=e^{-h/(4L)}\).
Either \(\lambda_{\max}(P)\le\eta\), in which case the sum of the remaining
lengths is at most \(\sqrt{2n\eta}\), or
\(\lambda_{\min}(P)/\lambda_{\max}(P)<\eta^2\). In the latter case there is
a unit functional on which the sum of absolute projections is at most
\(\sqrt{n\lambda_{\min}(P)}\), by Cauchy-Schwarz. The estimate in the first
case follows by applying the same inequality to lengths and taking the trace.
Even the first case has to be compared with the actual crossing margins to
invoke (3). The second case is a strip estimate, not a two-coordinate scale gap.
For instance the coefficients expressing the negative of \((0,-\epsilon)\) in
the cone of \((1,0),(-1,\epsilon^2)\) are both \(1/\epsilon\). A linear change
of coordinates cannot change these coefficients.

**Exact rank one.** Suppose all but \(j\) steps are on a line, with both
signs represented there. In their induced cycle choose one sign transition of
each orientation. Both different gaps must contain an exceptional label or
there is immediate backtracking. Conditional on the collinear cycle,
reserving one insertion at each gap in the uniform composition gives
\[
                        p(s)\le {j(j-1)\over(n-1)(n-2)}.
\]
For \(j<2\) the bound is zero; if the entire list is collinear it is zero
as well. This gives \(O(1/n)\) when \(j=O(\sqrt n)\). For a one-ray tail
there need not be a sign transition; (1) applies using the *length* of each
occupied gap. In any rank-one collapse the original depth is at most
\(\lfloor j/2\rfloor\), by testing both signs of a normal to the line.

### A comparable-length critical-depth test

Here is a list on which both previous metric and window estimates stall even
though all lengths are between 1 and 5. Bound (1) detects its crossings.
For \(b=0,\ldots,d-1\), set \(a_b=8^{-b}\) and take
\[
                   (1,-a_b),\quad(1,-2a_b),\quad(-2,3a_b).
\]
Add \(d^2\) pairs \((1,-h_i),(-1,-h_i)\) with \(h_i=8^{-(d+i)}\),
\(0\le i<d^2\), and add \(\delta=2\sum_i h_i< (2/7)a_{d-1}\) to the
ordinate of the last \((-2,3a_{d-1})\). The resulting \(n=3d+2d^2\) steps
sum to zero. Each original triple still positively spans: the opposite of its
third vector has abscissa two and ordinate strictly between \(-4a_b\) and
\(-2a_b\). Every nonzero functional thus has at least \(d\) strictly positive
labels, and the vertical functional has exactly \(d\).

For every spanning subset let \(Y=\max |y_i|\) in it. If its earliest occupied
level is \(b\) (extend the level index to the extra pairs), then \(Y\ge8^{-b}\).
There are at most three labels per level and \(|y_i|\le4\cdot8^{-b}\) there.
Consequently \(\sum y_i^2\le 3Y^2+48Y^2/63<4Y^2\) and
\(\sum |y_i|\le 3Y+12Y/7<5Y\). The vertical projection alone gives \(K_R<4\).
For a remainder of size \(m\ge400\) after \(j\) deletions the absolute
covariance correlation is at most \(10/\sqrt m\le1/2\), since
\(|x_i|\in[1,2]\), \(|\sum x_i y_i|\le10Y\). Hence
\[
 M_R^2\le2\left(4j^2/m+25\right):
\]
normalize the two diagonal quadratic masses to one, use minimum eigenvalue
at least \(1/2\), and use \(|\sum_R x_i|\le2j,\ |\sum_R y_i|\le5Y\).
Even in the *initially whitened* coordinates each label has length at least
\(|x_i|/\sqrt{\sum x_i^2}\ge1/(2\sqrt n)\). Keeping half the labels leaves
total length at least \(\sqrt n/4\) in those coordinates.

For clarity the advance-window test of the drift-windows note also cannot
give \(o(n^{-1/2})\) here, even choosing the projection adaptively from the
list. Work for sufficiently large \(d\), put \(l=\lfloor d/8\rfloor\), and
sample \(l\) distinct labels uniformly. With probability at least \(1/10\)
exactly one comes from the \(3d\) triples' labels: the probability is at
least \((3dl/n)(1-(l-1)3d/(n-l))\) by specifying its position and using
the union bound for the others. For any functional \(ux+vy\), with conditional
probability at least \(1/3\) the singleton's ordinate has sign opposing \(v\)
(either sign works for \(v=0\)). Its magnitude exceeds all the extra labels'
combined vertical travel. Independently of that singleton, the \(l-1\)
extra labels have probability at least \(1/5\) of horizontal sum at least
two in magnitude in the direction opposing \(u\). Indeed sampling with
replacement gives fair independent signs. For at least 16 signs this
one-sided probability is at least \(1/4\): for even size discard the central
atom, and for odd size discard the two central atoms, each of mass at most
\(\binom{9}{4}/2^9<1/4\) for odd size at least 9 by the ratio formula.
For even size the central atom is at most \(1/2\) by the same formula.
The coupling loss from a repeated *label* is at most
\(\binom{l-1}{2}/(2d^2)<1/128\). The core abscissa has modulus at most two.
Thus a uniform \(l\)-sample has nonpositive projected sum with probability
at least \(1/150\).

For any deletion set of size \(j\le\sqrt d\) the chance of sampling a deleted
label is at most \(jl/n=o(1)\), uniformly. Conditional on avoiding it we
obtain an \(l\)-window in a uniform remainder cycle. So every window cutoff
\(h\le l\) has error bounded below by a positive constant. If \(h>l\), the
explicit \(hj/n\) term (or \(h/(n-1)\) for a single deletion) already has
order at least \(n^{-1/2}\) for \(j\ge1\). For \(j>\sqrt d\) the
\(hj(j-1)/(n-1)\) term of the multi-edge estimate alone suffices. This is
a limitation on those estimates, independent of the actual simplicity event.

**Return gaps give stretched-exponential decay.** Use the \(k=3d\) original
labels as core and the \(t=2d^2\) extras as insertions. Whenever a nonempty
gap word balances the two horizontal signs it has negative vertical sum and
zero horizontal sum. Write \(-W=(0,H)\), so \(0<H\le\delta\).
For every pair \((-2,3a_i),(1,-a_j)\) with \(i\le j\), including the upward
adjustment if needed, the coefficients of \((0,H)\) are
\(H/(3a_i-2a_j)\) and twice this (increase the denominator for the adjusted
label). Both lie in \((0,1)\) since \(3a_i-2a_j\ge a_{d-1}>2\delta\).
There are \(d(d+1)/2\) such pairs, so \(q_i\ge1/9\) for each balanced,
nonempty gap. Given \(Z\) such gaps, (1) bounds survival by \(e^{-Z/72}\).

To count them, take independent geometric word lengths with mass
\(q(1-q)^r\) at \(r\ge0,\ q=k/n\), and independent fair horizontal signs.
Condition on total length \(t\) and equally many of the two signs. This gives
the required composition and sign law; assign the actual labels uniformly
within each sign. The conditioning event has probability at least
\(q/[(n+1)(t+1)]\ge(n+1)^{-3}\). Indeed the length probability is
\(q\binom nk q^k(1-q)^t\ge q/(n+1)\) since \(k\) is a binomial mode by
the adjacent-term ratio, and the fair central sign count is also a mode.
Before conditioning, each gap independently balances nontrivially with
probability
\[
 \pi=q\sum_{a\ge1}(1-q)^{2a}\binom{2a}{a}/4^a
     =q\big((1-(1-q)^2)^{-1/2}-1\big).
\]
The equality is the binomial series (or expand \((1-x)^{-1/2}\) by its
coefficient recurrence). For \(q\le1/8\), \(\pi\ge\sqrt{q}/(2\sqrt2)\).
Taking expectations gives the explicit bound
\[
        p(s)\le(n+1)^3
           \exp\!\left[-(1-e^{-1/72})\,k\sqrt q/(2\sqrt2)\right],
           \qquad d\ge11 .
\]
The exponent before the polynomial prefactor has order \(-\sqrt d\).
This test uses mixed-sign horizontal returns and works with distinct, nonzero
vertical ordinates at arbitrarily small scales.

## 5. A depth-three test outside the protected-ranking case

Consider the same three unit rays \(A,B,C\), now with three equal \(A\)-steps
of length \(m/3\), and \(m\) unit steps each of \(B,C\), \(m\ge4\).
This closed list has exact depth three and just one marking triple, as above.
It has **no** all-protected ranking with \(k=3\) in (5). If the first three
contain all rays, at rank four the total mass of the new ray still to be
inserted, including that label, is at least \(2m/3\). If a ray first appears
later, its corresponding mass at first appearance is \(m\).
In either case choose the two earlier endpoints on the other two rays at the
first such test (rank four in the first case, first appearance of the third
ray in the second). Taking all later labels of the new ray and none of the
other two gives equal required lengths at both endpoints, exceeding their
available lengths (each at most \(m/3\)). Thus (5)'s right-hand numerator
strictly exceeds two. Nevertheless for \(N=2m,\ n=N+3\) one has
\[
                p(s)\le
       \frac{5184 H_{N+1}^2}{(N+1)(N+2)(N+3)}.                            \tag{6}
\]
In particular this gives the conjectured upper bound for \(N\ge512\):
\((1+\ln(N+1))/N\) decreases and at 512 is less than \(1/51\).

*Proof.* In coordinates along \(-A\) and perpendicular to it, the two ordinary
step types advance by \(1/2\) and have transverse signs \(+1,-1\) after rescaling.
The three backward steps each have longitudinal length \(N/6\).
Conditional on their labeled cyclic order, the ordinary run sizes \(b_1,b_2,b_3\)
are a uniform weak composition of \(N\), independent of the ordinary sign order.
At either end of a run of size \(b\), the first \(\lfloor b/3\rfloor\)
ordinary signs read from that end must have all nonzero partial sums.
A zero would return to the adjacent closing segment within longitudinal distance
\(\lfloor b/3\rfloor/2\le N/6\), violating simplicity, also at equality.
The two tested portions are disjoint. There are at least \(N/3\) untested signs.

Generate fair independent signs, then condition on balance. For \(r\) fair
signs the no-zero probability is \(c_{\lfloor r/2\rfloor}\), with
\(c_h=\binom{2h}{h}/4^h\). Indeed after a positive first step the remaining
partial sums must be nonnegative. For each nonnegative endpoint, reflecting
the prefix through the first hit of \(-1\) bijects the excluded paths with
unrestricted paths to the endpoint two higher; subtraction telescopes over
endpoints to the middle binomial coefficient. Negative first steps give
the same count. This also gives probability one at \(r=0\).
The recurrence \(c_h=(1-1/(2h))c_{h-1}\) gives
\(1/(2\sqrt h)\le c_h\le1/\sqrt{h+1}\) for \(h\ge1\) by induction and
squaring. The maximum atom of \(l\) fair signs is at most
\(1/\sqrt{\lfloor l/2\rfloor+1}\): use the upper bound for even \(l\)
and averaging two neighboring atoms to pass to odd \(l\).
Hence conditioning on total balance inflates the tested event by at most
\(\sqrt{6/N}/c_{N/2}\le\sqrt{12}<4\), using the untested signs.
Each pair of tested portions costs at most
\(1/(\lfloor b/6\rfloor+1)\le6/(b+1)\) before conditioning.
Finally use
\[
  \frac{N+3}{(b_1+1)(b_2+1)(b_3+1)}
     =\sum_{i<j}\frac1{(b_i+1)(b_j+1)}.
\]
Summed over all compositions the right side is at most \(3H_{N+1}^2\).
Divide by \(\binom{N+2}{2}\) and multiply by \(4\cdot6^3\) to obtain (6).
This argument uses the *actual segment lengths* at both ends of each run.
The signs in a general depth-three list need not be fair unit increments.

## Scope and checks against the earlier families

In Remark 6.8 the large vertical population is a one-ray remainder after
discarding the other \(2d\) labels; the mixed-sign rank-one estimate does
not apply. In the two-axis family the many diagonal steps likewise form a
one-ray remainder. In both, the earlier closure and drift estimates give
\(O(1/n)\) at the critical scale (the tiny-axis family also has its explicit
finite bound in the small-steps note). In applying (1), a small inserted step
need not kill a corner whose cone misses its negative, and a balanced *empty*
word contributes nothing. Thus (1) alone imposes no uniform exponential
suppression on those families. For the exact peeling obstruction (2), even
the worst possible sum of an occupied word works. For the comparable-length
example only a minority of the gap words need work, and their probability
is controlled before conditioning on the totals.

To turn these results into an unconditional power improvement would require
a uniform alternative forcing large gap-hit intensity, sufficiently many
robust layers, or few exceptional angular pairs (or another global test).
The determinant identity supplies neither such an alternative nor the crossing
margins in (3) or (5). Also, a diffuse high-drift remainder with merely
logarithmic \(B\) need not yield a polynomial rate from the previous
\(O(j^2(1+\log n)^2/B)\) estimate. Exhausting the three-ray example alone
does not exhaust that parameter regime.
