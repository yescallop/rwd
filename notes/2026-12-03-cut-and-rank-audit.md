# Auditing the cut signs and the two-thirds rank sum

**AUDIT.** The single-period cut argument and the five-term estimate give
the claimed bounds with the boundary-ray and proper-union conventions in
the earlier audit. Here are the points at which a sign or a conditioning
change would affect the result.

* Use transverse coordinate $x$ positive on the successor and height
  normalized by $y(u)=-1$. If $-z=a u+bv$, with $a,b>0$, the
  backward arm has slope $y(v)/x(v)-a/(b x(v))$. In the actual simple
  polygon the two first-return arcs are disjoint, including their returns,
  because a strictly negative abscissa separates their traversals. If the
  forward return $P>1$, the backward return $H$ lies strictly between
  1 and $P$. If $H<0$, then $H<P<0$. These follow by starting the
  other arc on the interior of the closing interval and using ray parity
  there. In the remaining case $P<0<1<H$. Thus $P$ and $H-1$ are
  distinct in all three cases. Translating the backward arc down by one
  puts one initial flank on the odd side of the other's auxiliary arc,
  and the return on its even side. This gives a contact off the axis.
  At cuts equal to a contact time both visits still occur in the
  closed parameter interval of the open chain. Its two endpoints differ
  by the nonzero period. A supporting cut is a global abscissa minimum
  for its sign and also gives an embedded open chain. This handles the
  mixed supporting and nonsupporting pair of candidate cuts.
  [Exposure-free cut](2026-12-03-cut-without-exposure.md)
* In the two-thirds proof rank only the core labels of constant strict
  sign at **both** boundary rays. The opposite class retains at least
  $t-1$ members, a constant fraction of $K=k-2$. The larger flank
  is chosen anew on each projection half. Freezing the central empty tag,
  the two flanks and a particular captured tag leaves independent uniform
  assignments of the two residual lists. Sum the resulting upper bounds
  over eligible tags. Selecting a successful tag after exposing the
  polygon and then asserting uniformity would be invalid. The centered
  prefix buffer is $2+1$ since the total residual displacement is
  $-(1-\lambda)u-(1-\mu)v$. The flags, unlike the tagged-word
  multiset, are deterministic functions of the input list. The one-flank
  deletion bound is used before word conditioning.
  [Two-thirds proof](2026-12-03-two-thirds-bound.md) and
  [centered bridge](2026-12-03-centered-bridge-persistence.md)
* For the adjacent-empty term the exact local factor for a specified
  oriented pair and side is $e(e-1)/(k(k-1)^2)$. At each numerical
  rank there are at most $2k$ pairs, and the harmonic sum costs one
  logarithm. The nonempty capture weights sum to at most $(k-1)D/2$.
  With $L=1+\log n$, $k\asymp n^{2/3}/L$ and
  $h\asymp n^{1/3}L^2$, the four nontrivial terms have orders
  $n^{-2/3}L^3,n^{-2/3}L^3,n^{-2/3}L^2,n^{-2/3}L^2$.
  Finite small sizes are absorbed into the absolute constant. The
  perturbation argument for the all-list conclusion only requires the
  pairwise subset-sum independence for disjoint sets of proper union.
  [Handoff](2026-12-03-two-thirds-handoff.md) and
  [earlier audit](2026-12-03-sub-sqrt-n-audit.md)
