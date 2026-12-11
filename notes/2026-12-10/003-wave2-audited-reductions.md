# Wave 2: audited short-cloud and hull-order reductions

**Status:** PROVED-INFORMAL in the stated scopes, independently audited; exact
finite tests where identified. **Attribution:** wave researchers and fresh
auditors, GPT-6.2 Astra. **Baseline:** de25a24587532cebf0c9a351da46893ddc9f19d5.
Wave 2 milestone retains the complete independent arguments and exact replays
(ctrl/inbox/w2_mark_audit.md, w2_crp_audit.md, and the corresponding scratch replays).
These are not new Lean theorems or a change to the verified probability bounds.

## Exact short-cloud count, conditional marked gains

Use a labeled zero-sum proper-union determinant-GP core of length m and exact
depth three. Choose t off all ray lines in an open gap, and retain the minimum
markings for which t can be put strictly on the unmarked side. Let U_t be
their nonempty union; neither bracketing ray may lie in U_t, and assume all
retained absorption targets are proper-union GP as well.

An occupied gap in a simple core word causes a local crossing precisely when
the open cone of its two steps contains -t. Every nonsimple core word already
has an interior transverse crossing. The bad-corner count b is odd and positive
by polygonal turning, and is less than the word length by cyclic sign
alternation if every gap were bad. The number of labeled oriented cycles
(count rotations once, keep both orientations) for a length-m list after
inserting q short cloud steps is therefore
\[
  q! F_s(q), \qquad
  F_s(q)=\sum_b H_b(s,t)\binom{q+m-b-1}{m-b-1}.
\]
Indeed there are m-b allowed gaps and q! label orderings times the weak
compositions into these gaps. For **each fixed q**, take the steps sufficiently
short, preserve closure by positive rescaling of the two bracketing original
steps, and then split the cloud directions generically. Finite positive
clearance and transverse crossings persist. The target formula holds
simultaneously: nonincident absorption and the cloud compensation add vector
increments on their unchanged neighboring rays. Joint genericity follows by
avoiding finitely many nonzero determinant/subsum polynomials in the cloud
coordinates. No single step size is claimed to work for all q.

In the basis \(\binom{q}{l}\) put
\(A_l=\sum_b H_b(s,t)\binom{m-b-1}{l}\), and let \(A'_l\) be the corresponding
quantity on a target of length m−1, zero outside support. Vandermonde and
multiplication by \(q\) give the gain \((m+q-2)F_{s_k}(q)-F_s(q)\) coefficients
\[
 Z_{kl}=(m-2+l)A'_l+l A'_{l-1}-A_l .
\]
The top possible coefficient is \((m-2)H_1(s_k,t)-H_1(s,t)\); if zero,
use the last nonzero coefficient. Strict eventual losses for every retained ray
would falsify that marked-absorption mechanism, not necessarily MainConjecture.
No all-marked loss has been found. As an exact independent check, the M9
two-step split realization gave oriented cycles (310264; 45984,51360,33984)
for the source and its three targets.

**Full-reserve Hall, conditional.** Group words by the oriented cyclic order
after deleting all marked labels. Each simple target reserves \(m-2-f\) slots
after serving its \(f\) surviving source lifts; born targets retain every slot,
and orphan demand counts each source lift. With no local netting, common
nonnegative ray weights summing to one define a single transport problem.
For a row cut Q its weighted excess is demand(Q) minus reserve(N(Q)), where N
adds one cyclic adjacent background swap (or no swap). Max-flow/min-cut and
finite minimax give an exact test and a rational obstruction supported on at
most |U| cuts. The full cut proves at least one winning ray **if** every cut
passes for one common weighting. Neither the audit nor finite fixtures show
that such a weighting always exists. See also the independently rechecked
[netting failure](002-wave1-finite-barriers.md#marked-absorption-dont-cancel-capacity-locally-before-transport).

## Exact hull order and two barriers to relaxing locations

On a proper-union-GP labeled closed planar list, cut an oriented cyclic word
at its actual hull corners, when these occur in CCW order. The inter-corner
words form the cycles of a successor permutation. Conversely sort all cycle
sums counterclockwise; in each cycle the unique strict-minimum prefix-height
rotation gives the only start having all proper prefixes left of that side.
Place each cycle at its **actual initial corner** and test strict interior for
internal waypoints, not for the two endpoints. These constructions are inverse
on the full-containment event for at least three cycles. GP makes the cuts and
rotations unique (a singleton is a one-cycle). Given the full support partition,
cyclic orders are independent and uniform. If F is the expectation of the
product of full-containment probabilities on such partitions, \(n!F\) counts
CCW cyclic words. Each has n labeled roots; reversal gives equally many CW
words, disjoint from the first class. Simplicity implies one hull order, hence
\(p(s)\le 2nF\). The [Lean hull-edge law](../../Rwd/ThreeRay/HullSpitzer.lean)
already proves Raney roots and edge counts, not this global correspondence.
Independent map/word inverse checks at n=7,8,9 yielded 156, 959, and 6641
CCW cycles, respectively.

- **Diffuse root-forgetting obstruction.** With \(k=\lfloor n^{2/5}\rfloor\),
  \(m=n-2k,D=m/k\), start with m copies of (1,1), k of (-D,0) and k of (0,-D),
  and take sufficiently small closed GP perturbations. The audited event
  with three macroscopic cycles on which **all** short cyclic subarc sums
  lie in \(P-P\) and every multisection has at most one outside part per cycle
  has probability \(\Omega(1/n)\). The three length windows cost \(\Theta(1/n)\);
  an exceptional but constant-probability range of block sums gives a large
  inradius of \(P-P\), and a centered-bridge maximal estimate controls all
  short arcs. This is not an anchored-containment or simplicity lower bound.
- **Deterministic-pair obstruction.** On the smooth-rank family
  \(M=v^2,m=v-1,A=M/m,r_j=\lfloor M/j\rfloor\) for \(j=2,\ldots,v\), every
  preassigned pair has positive noncrossing probability uniform in n;
  a fixed-size collection can avoid crossings jointly. This defeats the
  audited two-test deterministic anchor/carrier relaxation even optimizing
  across all carrier counts K. In the explicit one-giant/two-tiny-cluster
  family, the audited conclusion is only the large-K barrier
  \(T\ge 1/100-2/(K+1)\); bounded K is not settled by that argument.

## Exact three-ray projection obstruction

For weights A=(242,443,288,28), B=(261,376,364), C=(122,879), the three words
\(A_0 C_0 A_1 B_i A_2 B_{i+1} A_3 B_{i+2} C_1\) (B indices mod 3) independently
pass 3H. All have the same A-labeled, C-unlabeled projection after erasing B.
A target preserving that projection after removing one B has two B symbols,
both forced into the two gaps between successive A's. Only two C phases are
available. Thus no universal injection keeping this projection exists to that
destination, even allowing unrestricted B-slot moves. The whole-class
Vandermonde bound is not refuted; the argument concerns this transport only.
