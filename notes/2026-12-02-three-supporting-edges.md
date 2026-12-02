# Separated hull arcs and the obstruction from three supporting edges

**PROVED-INFORMAL / PARTIAL.** Two random cuts give a product bound for two
edge-disjoint marked hull arcs. If their intervening gaps have lengths \(g,h\),
the bound counts the pair with weight \((g+1)(h+1)\). For the angular cuts
below, common witnesses and pairs with \((g+1)(h+1)\ge n^{9/5}\) together
cost \(O(n^{-3/5}(1+\ln n)^2)\) in the low-triple-count regime. Large triple
counts already give \(O(n^{-1})\) for simplicity. This reduces the power
question to simple orders whose witnesses cluster in cyclic time.

**PROVED-INFORMAL / OBSTRUCTION.** Fix a window length \(b\ge3\). For every sufficiently
large \(n\) there is a general-position closed list of exact Tukey depth
\(d=2\lfloor\sqrt n/4\rfloor\) on which at least
\[
       \frac{e^{-b-1/2}/512-o(1)}{\sqrt n}
       \tag{1}
\]
of all labeled cyclic orders have the following properties simultaneously.

- Three actual edges positively span the plane. For each, every vertex other than
  its endpoints is strictly on its left. Two of these edges are consecutive and
  belong respectively to two **disjoint minimum-depth markings**.
- The turning number is \(+1\), and every cyclic window of at most \(b\) steps is
  simple as an open chain.
- Two edges cross in their relative interiors, with \(\Omega(\sqrt n)\) intervening
  steps in **both** cyclic directions.

Every nonzero linear functional is strictly positive on one of the three supports.
Thus *all* half-plane markings simultaneously have a marked singleton hull arc with
the same orientation and with every hull vertex on its complementary arc. For
disjoint markings the witnesses are necessarily edge-disjoint. This strengthens
the one-marking obstruction and applies directly to the two angular cuts with
empty intersection. The shared endpoint is important. [Earlier simultaneous hull
lemma](2026-12-02-simultaneous-hull-witnesses.md)

The exponent in (1) is sharp for the event in the first two bullets, even if one
retains just positive spanning by strict supporting edges and the three-step test.
The construction also has bounded directional-variance parameter on **every**
spanning subset. The theorem concerns false positives of the hull conditions.
An unconditional improvement for simplicity and the exact depth-three bound remain open.

## Counting separated hull arcs

Let \(M_1,M_2\) be any two fixed label sets of sizes \(u,v\) in a
general-position closed list. A witness for a marking is a forward time arc
whose first and last labels are marked and whose chord strictly supports the
walk, meaning all other vertices are strictly on one side. A singleton qualifies.
Sum over **ordered** pairs of edge-disjoint witnesses, the first for \(M_1\)
and the second for \(M_2\). Write \(g,h\) for the numbers of unused steps in
the gaps between them. Then
\[
       \mathbb E\sum_{\rm pairs}(g+1)(h+1)
           \le 4uv(1+H_{n-1})^2 .                                    \tag{2}
\]
Overlapping label sets and adjacent time arcs are allowed.

First consider a uniform **linear** order of \(L\) steps with \(w\) marked.
The expected number of witnesses for this open path is at most
\(2(w/L)(1+H_{L-1})\), with \(H_0=0\). To see this, fix an arc length
\(\ell\) and average over its \(L-\ell+1\) possible starts. Equivalently
choose a uniform \(\ell\)-subset, give it a uniform cyclic order and root,
and insert it at a uniform cut of an independently ordered complement.
Project onto a normal of the subset sum. The inserted block has zero projected
sum, so all vertices of the complement keep their projected heights.
For a specified supporting side the cut must be the unique extremum of this
linear complement. This costs at most \(1/(L-\ell+1)\), cancelling the number
of starts. The empty complement has one cut.

For \(\ell=1\) the selected label must also be marked, giving \(2w/L\)
after both sides. For \(\ell\ge2\) let \(s\) be the subset's mark count.
The internal root must be the unique cyclic extremum with both incident
steps marked. The sharp scalar gap-swap bound and the independent uniform
root cost at most \((s-1)_+/[\ell(\ell-1)]\) for each side. The internal
ordering is independent of the complement and cut given the subset.
Since \(\mathbb E s=\ell w/L\), the length-\(\ell\) contribution is at most
\(2w/[L(\ell-1)]\). Summing proves the open-path estimate. [Scalar marked
maximum inequality](2026-12-02-marked-maximum-gap-swap.md)

Now take two distinct uniformly chosen **ordered** cut vertices of the original
cycle. They define two linear blocks of lengths \(L,n-L\). Conditional on
their label sets the two linear orders are independent and uniform. If \(w_1\)
counts \(M_1\) in the first and \(w_2\) counts \(M_2\) in the second, then
\[
   \mathbb E\left[\frac{w_1w_2}{L(n-L)}\,\middle|\,L\right]
     =\frac{uv-|M_1\cap M_2|}{n(n-1)} .
\]
This follows by placing two distinct labels in the specified blocks. Every
original pair survives as two open-path witnesses when the first cut is in
the gap preceding its first arc and the second cut is in the other gap.
Including the endpoint choices gives exactly \((g+1)(h+1)\) such ordered
cuts out of \(n(n-1)\). Linearity of expectation and the product of the two
open-path bounds prove (2).

**Reduction for arbitrary lists.** It suffices to work in general position by
the trunk perturbation preserving every simple order. Let \(B\) count
origin-enclosing triples and \(q=B/\binom n3\). If \(q\ge40\ln(n)/n\), the
disjoint-triple estimate with \(\lfloor n/3\rfloor\) triples gives \(p(s)\le
n^{-1}\) for all sufficiently large \(n\). Otherwise
\(B=O(n^2\ln n)\) and \(d=O(\sqrt{n\ln n})\) by the trunk triple count.
Use a minimizing horizontal coordinate with \(d\) positive steps. In the
slope order of the negative steps take the two cuts of the simultaneous hull lemma at
\(t=\lceil n^{3/5}\rceil\) from the two ends. For large \(n\), \(2t<n-d\).
Their markings have sizes at most \(d+t=O(n^{3/5})\) and intersection size
\[
             z\le B/[t(n-d-t)]=O(n^{2/5}\ln n).
\]
Indeed each common mark forms an enclosing triple with any two negative
steps on opposite sides of its slope, giving at least \(t(n-d-t)\) choices.
The lemma supplies a common marked chord or an edge-disjoint pair on every
simple order. A common chord costs at most \((2+4H_{n-2})z/(n-1)\) by the
single-chord count. Pairs with weight at least \(n^{9/5}\) cost at most
\(4(d+t)^2(1+H_{n-1})^2/n^{9/5}\) by (2). Thus, uniformly in this regime,
\[
 p(s)\le O\big(n^{-3/5}(1+\ln n)^2\big)
      +\Pr\left(\begin{array}{l}
        \text{simple, with no common witness, and every}\\
        \text{edge-disjoint witness pair has }(g+1)(h+1)<n^{9/5}
       \end{array}\right).
\]
The remaining probability is uncontrolled. The construction below shows why
even simultaneous support for all angular markings allows a square-root
contribution from nonsimple orders. [Angular cut and hull lemma](2026-12-02-simultaneous-hull-witnesses.md)

## Construction

Write \(k=\lfloor\sqrt n/4\rfloor\), \(K=4k\), and \(m=n-K=16k^2+O(k)\).
Use \(k\) labels of each of four kinds and \(m\) initially horizontal labels.
Here \(\tau\in(0,1/4)\) and the \(a_j>0\) will be chosen small.
\[
\begin{array}{c|c}
 C_j^+,C_j^- &(1-\tau/(2k),\ h_j^+),\quad(1-\tau/(2k),\ h_j^-)\\
 A_j,B_j &(-1,a_j),\quad(-1,-a_j)\\
 D &(\tau/m,0).
\end{array}
\]
Choose \(h_j^\pm\) within one percent of \(\pm8^{-j}\), with total sum zero and
no nonempty proper subset of the \(2k\) heights summing to zero. In the relative
open box about the paired values in the sum-zero hyperplane, each forbidden
equality is a proper hyperplane. Let \(\Delta>0\) be the least absolute proper
nonempty subset sum. Take \(a_j=\eta8^{-j}\), with
\(a_1<\min(\Delta/(100k),|h_k^+|/8,|h_k^-|/8)\). The list closes in both coordinates.

One more strict condition is needed. For every negative-height \(C\)-step \(u\),
positive-height \(C\)-step \(v\), and \(A_j\), require
\[
       (1-g,-a_j)\in\{\lambda u+\mu v:0<\lambda,\mu<1\}
                 \qquad(0\le g\le\tau).                         \tag{3}
\]
At \(\eta=\tau=g=0\), the point \((1,0)\) is a strict convex combination of
\((1,h^-)\) and \((1,h^+)\). Both coefficients are strictly between zero and one.
Their continuity and the finite number of label choices give (3) uniformly by
taking \(\eta,\tau\) sufficiently small and positive.

The functional \(-x\) marks just the \(2k\) leftward labels. Conversely one can
pack \(2k\) disjoint origin-enclosing triples, pairing each \(A_j\) with a
\(C^-\) and a \(D\), and each \(B_j\) with a \(C^+\) and a fresh \(D\).
Indeed the slope of the reversed leftward step lies strictly between the two
rightward slopes. Every nonzero functional is positive on at least one label per
triple. For sufficiently small \(\alpha>0\), the cuts \(y-\alpha x\) and
\(-y-\alpha x\) mark respectively \(A,C^+\) and \(B,C^-\). These are the cuts
past the lowest and highest \(k\) rightward slopes. All signs and triple
inclusions used here are strict, so the exact depth and both markings persist.

## Two gaps in a cyclic bridge

First expose the oriented cyclic order of the \(2k\) labels of type \(C\).
Their cumulative heights have unique highest and lowest vertices by the subset
condition. Call the insertion gaps at these vertices the high and low gaps.
The low gap follows a \(C^-\) and precedes a \(C^+\).

Insert the \(2k\) leftward labels. Require exactly two in the high gap, an \(A\)
then a \(B\), and exactly one in the low gap, an \(A\). Finally insert the \(m\)
labels \(D\) in the \(K\) gaps of this enlarged cycle. Require the gap between
the high \(A,B\) to be empty and all other gaps to contain at least \(b\) labels
\(D\). Reserve an additional \(k\) in each of the two gaps bordering the low \(A\).

**Upper supports.** Translate the start of the high \(A\) to zero and write
the consecutive vectors as \((-1,a),(-1,-a')\). Their lines have equations
\[
                   y=-ax,\qquad y=a+a'(x+1).
\]
The horizontal string before them lies at \(y=0\), \(-\tau\le x\le0\).
The string after them lies at \(y=a-a'\), \(-2\le x\le-2+\tau\). Direct
substitution puts each vertex strictly below each line except at that edge's
own endpoints. This also checks the joined vertex and the two outer endpoints.
At any vertex outside the high gap the coarse height is lower by at least
\(\Delta\). The leftward steps change a height difference by at most \(2ka_1\),
and the full horizontal travel is \(4k\). These bounds keep the vertex strictly
below both lines, including the intercept \(a+a'\) of the second. Both
leftward edges therefore have the entire polygon on their left.

**Lower support and crossing.** At the low gap the horizontal string just before
the low \(A\) is at the global minimum. Its vertices are the only ones at that
height. Within the gap the \(A\) raises the height, and outside it the coarse
clearance \(\Delta\) exceeds \(2ka_1\). Let \(u,v\) be the two flanking
\(C\)-steps and \(W\) the entire intervening displacement. Then
\(-W=(1-g,-a_j)\) for \(0\le g\le\tau\). By (3), \(-W=\lambda u+\mu v\).
With origin at the end of \(u\), the common interior point is
\(-\lambda u=W+\mu v\). The two buffers give at least \(2k\) intervening
positions, and the other arc contains at least \(K-3\) exceptional labels.

**Windows and turning.** A tested window meets at most one exceptional label
or the high pair, with horizontal strings at its ends. A single exceptional
step changes height, separating its two strings. For the high pair the left and
right strings have disjoint abscissa intervals and each misses the nonincident
edge by the same abscissa check. The pair itself makes a strict turn.
A string alone advances strictly. For the turning number every isolated
excursion in direction space \(D,v,D\) cancels. The only remaining turns,
\(D,A,B,D\), are all strictly positive and less than \(\pi\), so their sum is
\(2\pi\).

## Perturbation and the third edge

There are finitely many orders subject to these gap conditions. Preserve all
their strict supports, interior crossings, and simple windows in one sufficiently
small closed perturbation. For windows this uses positive distance between
nonadjacent compact edges and the absence of adjacent opposite directions.
Turning is stable by continuity of the short turns and integrality. Every vertex
outside the low horizontal string must stay above **every** line through two
distinct vertices of that string, oriented to the right. These are finitely many
strict comparisons because initially all these lines are horizontal. Keep all
\(D\)-steps rightward and inside the strict positive cone of \(-A_i,-B_j\) for
every pair.

One can simultaneously retain the multiscale variance obstruction. Give the
\(D\)-heights successively eightfold decreasing positive magnitudes starting
arbitrarily far below \(a_k\), compensating their sum on one \(C\)-label.
Then take a still smaller generic closed perturbation. General position follows
by avoiding the finite proper algebraic exceptional sets for subset sums and
disjoint-subset determinants as in the trunk. The resulting height magnitudes
lie within ten percent of levels decreasing at least fourfold, at most two per
level. In any subset with largest height magnitude \(M\),
\[
          \sum y_i^2\le
          \left(2+2(1.1/0.9)^2\sum_{j\ge1}16^{-j}\right)M^2<3M^2 .
\]
For a spanning subset \(R\), put \(Q_R=\sum_R s_i s_i^T\). Cauchy-Schwarz
gives \(s_i^TQ_R^{-1}s_i\ge y_i^2/\sum_R y_j^2\), hence
\(K_R=1/\max_R s_i^TQ_R^{-1}s_i<3\). The high and low gap designations
throughout refer to the original \(C\)-heights. [Directional-variance test](2026-12-01-directional-variance.md)

Fix all exposed orders, gap sizes, and assignments except the order of the
\(r\) labels in the low string. That order is uniform. With probability at least
\(1/2\) one of its actual edges belongs to its lower convex hull. Here is the
finite counting argument. Take a uniform permutation of its labels in disjoint
cycle notation. For each cycle project onto the upward normal to its sum, then
root its cyclic word at the unique minimum of the projected bridge. Join the
rooted words in increasing order of their slopes of total displacement. The
resulting rightward path lies strictly above each block chord internally. Its
lower convex chain consists exactly of the block chords, by their strictly
increasing slopes. Conversely the lower chain recovers the cyclic words.
General position supplies distinct slopes and strict internal minima. This
bijection produces a uniform linear order. Singleton blocks correspond to
fixed points. For \(r\ge2\) their count \(F\) has \(\mathbb EF=1\) and
\(\mathbb EF(F-1)=1\) by counting fixed labels and ordered pairs, so
\(\Pr(F>0)\ge1/2\) by Cauchy-Schwarz. For \(r=1\) it is certain.

By the preserved comparisons the resulting lower edge strictly supports the
whole polygon on its left. Its vector and the two high vectors positively span
the plane by the cone condition. This argument conditions only on data that
leave the low string's internal permutation uniform.

## Probability and matching upper bound

At each insertion, gap lengths form a uniform weak composition, independently
of the uniform order of the incoming labels. This follows by rooting at a
fixed old label and using the gap words to reconstruct the full cycle.
Write \((v)_j=v(v-1)\cdots(v-j+1)\). Conditional on any \(C\)-cycle, the
probability of the prescribed high and low lengths and types is
\[
       \frac{(2k)_3(2k-1)_2}{(4k-1)_5}\,
       \frac{k^2(k-1)}{(2k)_3}\ \longrightarrow\ \frac1{256}.
\]
Reserving three labels and removing two slots gives the length ratio
\(\binom{4k-6}{2k-3}/\binom{4k-1}{2k-1}\).
At the last insertion put \(R=b(K-1)+2k\). The probability of the empty
seam and all buffers is
\[
       \frac{K-1}{m+K-1}\frac{(m)_R}{(m+K-2)_R}
        =\frac{1+o(1)}{\sqrt n}\,e^{-b-1/2}.
\]
Indeed the logarithm of the product is
\(-\sum_{i<R}\log(1+(K-2)/(m-i))=-(K-2)R/m+o(1)\) since
\(K,R=O(\sqrt m)\). Multiplying by the conditional fixed-point bound proves (1).

For comparison, let \(E\) require positively spanning strict supporting edges
and simple three-step windows on an arbitrary list. Then
\[
                        \Pr(E)\le 20/\sqrt n .                         \tag{4}
\]
In general position mark a minimum positive half-plane of size \(d\). On \(E\)
at least one marked edge is strictly supporting. For \(n\ge24\) use the uniform
partition into \(t=\lfloor n/12\rfloor\) triples and the remaining singletons.
Conditional on the expanded cycle, a designated witness remains a singleton
with probability \(1-3t/n\ge3/4\) by cyclic slot symmetry. It still supports
the contracted walk, whose vertices are a subset of the original vertices.

Conditional on the unordered units, a fixed marked singleton supports on
either side with probability at most \(2/(n-2t-1)\), by the unique maximum
and minimum roots of the complementary projected bridge. The unit order is
independent of internal triple orders. With \(Y\) bad triples the latter pass
with probability at most \((2/3)^Y\). The trunk's disjoint-triple estimate gives
\(\mathbb E(2/3)^Y\le e^{-d^2/(120n)}\) for this \(t\), since the bad triple
fraction is at least \(d(d+1)/((n-1)(n-2))\), the exponential coefficient
is \(65t/324\), and \(t\ge n/24\). Thus
\[
     \Pr(E)\le\frac43\frac{2d}{n-2t-1}e^{-d^2/(120n)}
       \le \frac{32}{9n}\sqrt{60n/e}<\frac{20}{\sqrt n}.
\]
Small \(n\) are trivial. On any degenerate list the defining strict supports,
positive spanning, and simple three-step windows of each successful order
persist in a common generic closed perturbation. This proves (4) for all lists.
[Disjoint-triple counting and contraction](2026-12-02-disjoint-triples-and-supporting-chords.md)

The construction also tests the specific choice \(t=\lceil n^{3/5}\rceil\)
in the reduction. All \(D\)-slopes lie strictly between the slopes of
every reversed \(A,B\) pair. Hence an enclosing triple needs at least two
non-\(D\) labels, and \(B=O(nK^2)=O(n^2)\) here (with \(B\) the triple
count). Both cuts now fall inside the \(D\)-slope range, so their markings
are disjoint and still separate all the upper \(A\) witnesses from the upper
\(B_j\) witnesses. By (2), orders admitting even one pair of weight
\(\ge n^{9/5}\) have probability \(O(n^{-3/5}(1+\ln n)^2)=o(n^{-1/2})\).
Subtracting this from (1) leaves its leading lower bound intact even when
**every** pair for these two cuts is required to cluster.

**Next step.** Condition on the exposed corner and test the displacement of a
different gap against its two flanking edges. On this family even the unconditioned
test gives exponential suppression of actual simplicity. With the \(K\) non-\(D\)
labels as core, every occupied gap hits every \(A,B\) pair. Before perturbation
its reversed displacement is \((-g,0)\) with \(0<g\le\tau<1\), strictly
inside the flanking parallelogram. Keep these finitely many strict inclusions in
the perturbation. The pair-hit fraction exceeds \(1/8\). At least \(K/2\) gaps
are occupied except with probability \(2^{-K}\) for \(m\ge15K\), so the
existing gap estimate yields \(p(s)\le2^{-K}+e^{-K/128}\). The open question
is how to obtain a second crossing constraint after the two hull witnesses
share a vertex, for arbitrary step magnitudes. [Random-gap crossing estimate](2026-12-02-lacunary-crossings.md)
