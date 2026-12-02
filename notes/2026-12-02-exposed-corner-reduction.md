# A power gain at an exposed corner and the remaining incident edge

**PROVED-INFORMAL / PARTIAL.** The adjacent pair of actual supporting edges in
the three-supporting-edges obstruction can be handled once simplicity is
imposed. More generally, for arbitrary closed lists the following reduction
applies after the usual general-position perturbation. Apart from
\(O(n^{-1/2-1/2048})\) in simple probability, either the high-triple bound
has already settled the list or a specific extremum has an incident edge
from a small exceptional set, and that edge's own line fails to support
the polygon. The extremum is the one whose oriented exposed turn covers a
fixed tangent opposite the bulk directions. Below we specify both the tangent
and the information used to select the exceptional labels. The probability
of this remaining event is open.

## Core estimate

Use a fixed core of \(k\ge4\) labels. Let \(T\) consist of the remaining
labels. Assume their directions lie in an open semicircle. Call a core pair
protected if its two independent vectors strictly positively span \(-v\) for
every \(v\in T\), meaning \(-v\) is a combination of the pair with both
coefficients positive. Choose a fixed tangent \(b\) in the cone of the
reversed tail, so that a protected pair strictly cones over \(b\).
Use scalar height \(y(s)=\det(b,s)\).

Condition on the unordered multiset of the \(k\) tagged tail words in the
core gaps. The uniform core cycle and the uniform assignment of words
remain independent. Write \(e\) for the number of empty words. For protected
pairs give edge \(ij\) weight \(w_{ij}\) equal to the fraction of words with
\(-W\in[0,s_i]+[0,s_j]\), **including** empties. Other pairs have weight zero.
Put \(M=\sum w_{ij}\). For \(H>0\), call a label heavy if the sum of its
incident weights exceeds \(H\). There are at most \(2M/H\) heavy labels.

For either fixed height extremum, the conditional probability that a simple
polygon has a protected pair there and that both flanks are light is at most
\[
               C\,{e\over k}\,{H^{1/32}M^{31/32}\over k-1}.            \tag{1}
\]
The conditional probability of a protected pair there with a heavy **strictly
supporting** flank is at most
\[
                         {8eM\over k(k-1)H}.                           \tag{2}
\]

To prove (1), consider a maximum, with the minimum obtained by negating
heights. Write the flanks as \(u,v\) in traversal order, with
\(y_u>0>y_v\), and \(a=y_u-y_v\). They must be adjacent in the core cycle,
and their common gap must be empty. This costs \(e/[k(k-1)]\). By the corner
rectangle lemma at least one of the two neighboring words must fit the flank
parallelogram. For a specified side this costs at most \(kw_{uv}/(k-1)\).
[Corner rectangle](2026-12-02-corner-rectangle.md)

Even after fixing this neighboring tag, the scalar competition estimate
survives. Suppose the tag is on the left and has displacement \(W\). Start
the left suffix with \(W,u\) and the right prefix with \(v\). Their initial
height difference is at most \(2a\), because \(-W=\lambda u+\mu v\) with
\(0\le\lambda,\mu\le1\). Extend outwards in
\(\lfloor(k-2)/2\rfloor\) disjoint layers. A layer on the left adds the
next core label and the word preceding it. On the right it adds the next
word and the core label after it. All these word slots are distinct and
avoid the two fixed tags. A tag on the right interchanges the roles.
At a maximum every resulting suffix minus prefix is nonnegative.

Conditional on the unordered matching of the remaining core labels and the
unordered matching of the remaining words, pair the two kinds of pairs by
their layers. Conditional also on this association, the layers have uniform
order. Within each layer the core difference and word difference have
independent fair signs times their magnitudes, independently across layers.
If the core difference has magnitude at least \(a/2\), their sum retains
at least that magnitude with probability at least one half. Conditional on
the resulting magnitudes their signs are again independent and symmetric,
with arbitrary fair signs assigned to zeros.

In particular if there are \(l\) disjoint competing core pairs of span at
least \(a\), avoiding the flanks, the probability of this extremum conditional
on the two specified tags and flanks is \(\le C(1+l)^{-1/32}\). Here are
the changes to the mirrored-position proof. Its matching bound gives at
least \(l/8\) core differences of magnitude \(a/2\) except with probability
\(e^{-l/20}\). Independent thinning keeps at least \(l/32\) except with
probability \(Ce^{-cl}\) (apply exponential Markov to independent Bernoulli
variables). In the cycle-decomposition estimate use 33 large labels per
long cycle: their variance exceeds \(2(2a)^2\), so a signed cycle sum
exceeds the new buffer \(2a\) with probability at least \(1/24\). The bounded
short-cycle moment now uses \(H_{32}\). This gives the same exponent.
[Mirrored-position and cycle estimates](2026-12-02-sparse-seams-at-an-extremum.md)

Order the positive-weight light-light pairs by decreasing scalar span.
For an edge with cumulative weight \(s\) up to and including it, deleting
its endpoints costs at most \(2H\) in weight. Greedy matching of the
remaining prefix deletes at most \(2H\) per selected pair. Thus
\(1+l\ge s/(2H)\). Sum the adjacency, empty-gap, and neighboring-tag costs
times this survival bound. The sum of \(w_{ij}s^{-1/32}\) is at most
\(\int_0^M x^{-1/32}\,dx\). Allow both neighboring sides. This proves (1).
It also covers zero total weight, when the tested event is empty.

For (2) fix one heavy label, already known from the unordered words.
Either neighboring gap of this label is empty with probability \(e/k\) for
each specified side. Conditional on this emptiness, root at the label and
group each other core label with its following word if the empty gap was
after the fixed label, or with its preceding word if it was before.
The remaining \(k-1\) labels and \(k-1\) words are in independent uniform
orders. Given their pairings the resulting units have uniform linear order.
Strict support of the fixed edge requires one of at most two roots of their
projected bridge. This costs at most \(2/(k-1)\), including when a tied
extremum destroys a root. Sum the two sides and the heavy labels. Only the
known multiset of words was used to select these labels.

## Application without a scale hypothesis

It suffices to bound general-position lists since every simple order of a
spanning list survives a common generic closed perturbation. Collinear closed
lists have simple probability zero. Work for large \(n\). If the fraction of
origin-enclosing triples is at least \(40\ln(n)/n\), the trunk disjoint-triple
bound gives \(p(s)\le n^{-1}\). Otherwise the count of such triples is
\(O(n^2\ln n)\) and a minimizing coordinate has \(d=O(\sqrt{n\ln n})\)
positive steps. Take \(\alpha=1/1024\), \(t=\lceil n^{1/2+\alpha}\rceil\).
In the slope order of the negative steps discard the lowest and highest
\(t\) to the core, together with all positive steps. The remaining tail
directions span a closed angular interval of width less than \(\pi\).
Let \(I\) be the opposite closed interval. The core size is
\(k=d+2t\asymp n^{1/2+\alpha}\). The deterministic set \(J_0\) of labels
pointing into \(I\) has
\[
                       |J_0|=O(n^{1/2-\alpha}\ln n).
\]
Each such label is positive in the minimizing coordinate and forms at
least \(t(n-d-t)\) enclosing triples by taking one negative slope from each
side of its own. [Angular cuts](2026-12-02-simultaneous-hull-witnesses.md)

Choose \(b\) generically in the interior of \(I\), avoiding all step lines
and nonzero proper subset-sum directions. A simple cycle has a unique
vertex on the support parallel to \(b\) with its odd side facing the polygon
when oriented by \(b\). Its incoming and outgoing steps strictly cone over
\(b\), by the sign of the turn at an exposed vertex. The choice between the
two extrema depends only on the orientation of the polygon. If neither
incident ray belongs to \(I\), their open positive cone contains all of
\(I\): the connected interval contains \(b\) and meets neither boundary ray.
Neither step can then be a tail label, whose opposite lies in \(I\).
Thus either a \(J_0\) label is incident or the pair is protected.

Let \(D\) be the sum over nonempty tail words of the fraction of **all**
core pairs captured by that word's reversed displacement in their closed
parallelogram. Conditional on the word multiset, \(D\ge16\ln n\) contributes
at most \(n^{-2}\) in simple probability by the random-gap avoidance estimate.
Indeed the bound holds even conditional on the assigned positions of the
words. Also
\[
 \Pr(e\ge j)\le \binom{k}{j}{(k-1)_j\over(n-1)_j}
      \le \left({\mathrm e k(k-1)\over j(n-1)}\right)^j ,
\]
using uniform compositions and falling factorials, for \(1\le j<k\).
We may take \(e=O(k^2/n+\ln n)\) at cost \(O(n^{-2})\). Hence outside
these exceptions \(e+D=O(n^{2\alpha})\) and
\(M\le (D+e)\binom{k}{2}/k\). [Random-gap avoidance](2026-12-02-lacunary-crossings.md)

Use \(H=\sqrt k\). The bound (1) is
\[
 O\big((e/k)k^{-1/64}(e+D)^{31/32}\big)
   =O\big(n^{-1/2+3\alpha-1/128}\big).
\]
Bound (2) is \(O((e/k)(e+D)/\sqrt k)\). Each is
\(O(n^{-1/2-1/2048})\), also after summing the two orientations.
A strictly supporting \(J_0\) label costs at most \(2|J_0|/(n-1)\)
unconditionally, by the unique roots of its complementary projected bridge.
This too is \(O(n^{-1/2-1/2048})\).

Consequently the remaining simple orders have an incident **non-supporting**
edge at the prescribed exposed vertex from one of the following sources.

- A label in the deterministic angular set \(J_0\).
- For a protected corner, a heavy core label chosen from the unordered
  gap words. There are at most \(2M/\sqrt k=O(n^{1/4+(5/2)\alpha})\)
  such labels on the retained word multisets.

In particular the simple contribution where **both incident edges actually
support** is \(O(n^{-1/2-1/2048})\) for these cuts on arbitrary lists in
general position. The earlier construction gave order \(n^{-1/2}\) false
positives for precisely this type of corner. An exposed vertex with an
incident non-supporting hub is the case left by the proof.
[Three-supporting-edges obstruction](2026-12-02-three-supporting-edges.md)
