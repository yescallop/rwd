# Two non-supporting flank deletions can succeed together at cost 1/n

**OBSTRUCTION.** For arbitrarily large $n$ there are general-position
closed lists of depth $\Theta(\sqrt n)$, $B=O(n^2)$ enclosing triples,
and two *fixed* labels $u,v$ for which the following joint event has
probability $\Theta(1/n)$. They occur consecutively in that order at
a protected exposed corner, both outer words are nonempty, both flanks
are non-supporting, the polygon is simple, and deleting either flank
gives its unique admissible cut. This rules out a product estimate or
even $o(1/n)$ for each fixed ordered pair under those assumptions.
The example has a bounded number of macroscopic flanks. A rank-dependent
aggregate estimate is still possible.

Start with the successive vertices
\[
 (-6,0),(0,0),(0,6),(-1,5),(2,10),(-10,12),(-12,-2),(-5,2)
\]
and return to the start. The first two steps are $u=(6,0),v=(0,6)$.
Put $g=(10,11)$. The vertex heights $\det(g,p)$ in the indicated order
are $66,0,60,61,78,230,112,75$. Both coordinate axes have vertices
strictly on both sides. Only the cone of the two consecutive steps
$u,v$ contains $g$. These are strict tests: the eight steps in order
are $(6,0),(0,6),(-1,-1),(3,5),(-12,2),(-2,-14),(7,4),(-1,-2)$.
The cone test uses the signs of $\det(s_i,g),\det(g,s_{i+1})$ relative
to $\det(s_i,s_{i+1})$. The polygon is simple; this also follows by
the usual pair of opposite-side determinant tests on the 20 nonadjacent
segment pairs. Exact integer checks of both tests gave only the first
cone and no intersecting pair.

Take $M$ bulk copies of $-\epsilon g$, and add $M\epsilon g$ to the
fifth original step. Fix $M$ first and take $\epsilon$ sufficiently
small. In **every** interleaving with this cyclic order of the eight
originals and with the $u,v$ gap empty, the polygon is simple. To see
this, coalesce each occupied bulk run. Away from small disjoint disks
about the original vertices simplicity persists by positive separation
of nonincident compact segments. At an occupied gap between old steps
$p,q$ a new contact between those two steps requires
$\lambda p+\mu q=j\epsilon g$ for $0\le\lambda,\mu\le1$, $j>0$.
The cone test excludes it at all seven eligible gaps. The inserted
run meets each incident edge only at its join, by nonparallelism.
All choices at fixed $M$ are finite. The exposed corner and strict
crossings of its flank lines by other vertices persist; the inserted
runs stay close to noncorner vertices, uniformly over all choices.

Now add $r=\lfloor\sqrt M/20\rfloor$ copies of each of two still
smaller vectors $\delta(2,1),\delta(1,2)$, subtracting their total
from the fifth step. Require each tiny label to have a bulk label on
both sides in the final cycle. Thus each is a singleton in a gap
between two originally parallel, consistently directed bulk edges.
Inserting the transverse tiny step puts those flanks on distinct parallel
lines. It meets both only at the joins. All other separation tests on
the already simple bulk polygon persist for sufficiently small $\delta$
at fixed $M,\epsilon$. One direct justification is to take disjoint
neighborhoods of its finitely many vertices, including collinear bulk
subdivision vertices. A new intersection in the limit must occur at
the same old position. Apart from unmodified joins, only the three
pieces of a singleton insertion can limit to such a join, and those
three pass the parallel-line test. Corrections to the fifth step tend
to zero and that step never flanks a tiny insertion. This preserves
strict exposure in a neighborhood of direction $g$ as well.

For the probability, identify $(u,v)$ as one object conditional on
their oriented adjacency, of probability $1/(n-1)$ where $n=M+2r+8$.
The seven macro objects have the prescribed cyclic order with probability
$1/6!$. Conditional on that order their positions are a uniform subset
up to cyclic rooting; the sequence of the three types (bulk, tiny, macro)
has the same rotation-invariant law as before conditioning. The expected
number of directed tiny-to-tiny, tiny-to-macro and macro-to-tiny
adjacencies is
\[
          [2r(2r-1)+28r]/(n-2).
\]
This is below $1/4$ for all sufficiently large $M$. Require also that
the two objects just outside $(u,v)$ be untrimmed bulk labels. Immediate
macro neighbors cost $O(1/M)$ in the fixed macro cyclic order by the
uniform composition of nonmacro labels; tiny neighbors have already
been excluded. Bulk labels occupy their slots in uniform order, so
a deterministic set of $o(M)$ trimmed bulk labels costs $o(1)$ on
these two slots. A uniform positive fraction of the adjacent-pair
orders with the fixed macro order therefore meets all requirements.

The three directions $(2,1),(1,2),-g$ strictly enclose zero, giving
$r$ disjoint enclosing triples, while the functional $x+y$ has at
most $2r+8$ positive labels. The resulting depth is $\Theta(\sqrt n)$.
There are no enclosing triples with two bulk labels under sufficiently
small generic closed perturbation: all other rays have positive angular
separation from $g$, and the bulk itself stays in an open semicircle.
The remaining triples number $O(M(r+8)^2+(r+8)^3)=O(n^2)$.
A single sufficiently small perturbation preserves all successful orders,
strict signs, and the disjoint triples. At a minimizing horizontal
coordinate there are at most $2r+8$ positives. In its negative open
semicircle all nonbulk negative rays are outside the small interval
of the negative bulk rays, by their angular separation. Trimming
$t\asymp n^{2/3}/(1+\log n)$ at each end removes those exceptional
rays: even counting all $2r+8$ exceptions leaves fewer than $t$
on either side. The residual tail consists of bulk rays, with $o(M)$
bulk labels outside it. Its opposite interval lies strictly in the
cone of $u,v$ and within the exposure neighborhood. Both exterior
neighbors were required to belong to this tail. Thus the earlier
probability count applies to the actual deterministic trim.

In particular, conditional on $u,v$ being consecutive there is a
constant lower bound for *both* non-supporting cut tests and all the
stated geometry together. The $O(n^{-2})$ simple mass of discarded
word multisets in the two-thirds proof can also be subtracted. The
two single-deletion experiments use different residual cycles, and
their common adjacency alone can realize the full cost.
