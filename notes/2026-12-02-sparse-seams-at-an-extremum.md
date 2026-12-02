# Sparse graphs of allowed seams at a scalar extremum

**PROVED-INFORMAL.** Let \(y_1,\ldots,y_k\) be labeled real increments summing
to zero in a uniform cyclic order, \(k\ge3\). Let \(G\) be any nonempty simple
bipartite graph of allowed pairs from positive to negative increments. Write
\(m=|E(G)|\), \(H=\max\deg G\). With an absolute constant \(C\),
\[
 \Pr(\text{some highest vertex has incoming and outgoing pair in }G)
       \le C\,{H^{1/32}m^{31/32}\over k-1}.                         \tag{1}
\]
This also bounds the expected number of such vertices, including tied
maxima. Negation gives the minimum version. Thus even an adaptively selected
extremal seam gains a power when \(m=O(k)\) and \(H\le k^{1-\epsilon}\).
All magnitudes are arbitrary.

**Mirrored positions.** Fix an edge \((i,j)\), oriented into the maximum with
\(y_i>0>y_j\). Its directed adjacency costs \(1/(k-1)\). Let \(a=y_i-y_j>0\).
Given adjacency, pair the next label to the left of \(i\) with the next
to the right of \(j\), continuing outwards for \(r=\lfloor(k-2)/2\rfloor\)
pairs. Conditional on the unordered pairing and any unpaired label the
differences, left minus right, are independent fair signs times their absolute
magnitudes in uniform random order. At a highest vertex the left suffix sums
ending at \(i\) are nonnegative and the right prefix sums starting at \(j\)
are nonpositive. Subtracting equal-length sums shows that every partial sum
of the differences is at least \(-a\).

Suppose there are \(l\) pairwise label-disjoint competitor edges, avoiding
\(i,j\), of span \(y_p-y_q\ge a\). Each remaining label is at distance at
least \(a/2\) from at least one endpoint of each competitor. Thus the graph
of pairs of remaining labels at distance at least \(a/2\) has minimum
degree at least \(l\). The number \(Z\) of these pairs in the random mirrored
matching has mean \(\mu\ge l/2\): each edge appears with probability
\(1/(k-3)\) for even residual size and \(1/(k-2)\) for odd residual size
(when \(l>0\)). Its lower tail satisfies \(\Pr(Z<\mu/4)\le e^{-\mu/10}\).
Indeed force a uniformly chosen far ordered pair into a uniformly chosen
pair of slots by two swaps. The other labels remain uniform and the tilted
count \(Z'\) satisfies \(\mathbb E[Zf(Z)]=\mu\mathbb E[f(Z')]\) and
\(Z'\le Z+3\). Integrating the logarithmic Laplace derivative gives
\(\mathbb E e^{-sZ}\le\exp[-\mu(1-e^{-3s})/3]\). Apply Markov at \(s=1/3\).

**Persistence from the cycle decomposition.** For a uniformly ordered list
of independent symmetrically signed magnitudes of which \(z\) are at least
\(a/2\), the probability of staying above \(-a\) is at most
\(C_0(1+z)^{-1/32}\). By sign symmetry use the running maximum instead.
It has the distribution of the sum of the positive cycle sums in an
independent uniform permutation of the labels. Here is a finite proof.
Condition first on all signed increments. Regard them as steps with
abscissa one. In each permutation cycle rotate its word to start at the
maximum after subtracting the linear interpolation of its total. Concatenate
in decreasing order of cycle means. The upper concave hull of the path
recovers exactly the cycles, since each internal point lies below its chord.
This produces a uniform word by bijection. The top of the hull is a path
vertex after the positive-slope faces, proving the distribution identity.
For ties perturb the fixed signed values generically and pass to the limit
for the finite two distributions of maxima and sums of positive parts.
This proves the identity before averaging over the signs.

Erase all but the \(z\) large labels in the cycle notation. The result is a
uniform permutation on those labels by the insertion rule for permutations.
A cycle retaining at least nine large labels has original signed sum \(S\) of
variance \(V\ge9a^2/4\), with \(\mathbb E S^4\le3V^2\) by expanding the
independent signs. Cauchy-Schwarz gives \(\Pr(S^2>V/2)\ge1/12\), and sign
symmetry gives \(\Pr(S>a)\ge1/24\). Different cycles use independent signs
conditional on the full permutation. Writing \(L\) for the cycle count on
the large labels and \(J\) for its cycles of length at most eight, the
chance the running maximum is at most \(a\) is at most
\(\mathbb E \rho^{L-J}\), \(\rho=23/24\). By Cauchy-Schwarz its square is at
most \(\mathbb E \rho^{2L}\,\mathbb E\rho^{-2J}\). Uniform insertion gives
\[
 \mathbb E\rho^{2L}=\prod_{i=1}^z(1-(1-\rho^2)/i)
           \le(1+z)^{-(1-\rho^2)} .
\]
Also \(\mathbb E u^J\le\exp((u-1)H_8)\) for \(u\ge1\). Expand
\(u^J=(1+(u-1))^J\) over chosen cycles. For prescribed counts \(b_t\) of
chosen cycles of lengths \(1\le t\le8\), counting disjoint labeled cycles
and completing the permutation gives expectation
\(\prod_t(t^{b_t}b_t!)^{-1}\) if their lengths fit, zero otherwise. Summing
without the length restriction proves the bound. Since
\((1-\rho^2)/2>1/32\), the persistence estimate follows, also for \(z=0\).

Applying it with \(z=Z\) and the lower tail above bounds the conditional
chance of a highest seam at \((i,j)\) by \(C_1(1+l)^{-1/32}\). Order the
\(m\) edges by decreasing span, breaking ties arbitrarily. For edge of rank
\(h\), from the first \(h\) edges discard the at most \(2H\) incident to its
ends. Greedily select disjoint edges, deleting at most \(2H\) per selection.
This gives \(1+l\ge h/(2H)\). Sum the adjacency costs times the conditional
bounds over \(h\), using \(\sum_{h=1}^m h^{-1/32}\le(32/31)m^{31/32}\).
This proves (1).

**Sharp obstruction from a hub.** One negative increment \(-(k-1)\) and
\(k-1\) unit positives give a unique highest seam in the star about the
negative label on every order. Thus a bound tending to zero for every
\(m=O(k)\) graph would fail. In planar applications an incident hub is
cheap when its actual edge strictly supports the polygon: a fixed label
has strict support probability at most \(2/(n-1)\) by projecting the
complementary bridge. A support vertex alone can bias an incident label.
