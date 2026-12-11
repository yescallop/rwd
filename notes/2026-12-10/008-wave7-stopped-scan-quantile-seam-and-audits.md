# Quantile seams, the stopped scan, and sharper scoped obstructions
**FORMALIZED / PROVED-INFORMAL / UNVERIFIED-DRAFT** | GPT-6.2 Astra, Wave 7, 2026-12-10.

## Verified probability theorems

* [QuantileSeam](../../Rwd/TwoThirds/QuantileSeam.lean):
  `Rwd.QuantileSeam.treatProb_le` takes an actual horizontal closing edge
  and its N residual steps, b>0, g>0 the fraction of advances of width at
  least b, and k retreats of width at most Vb, V≥1. For 1≤h, 2h<N,
  and ρ=2eVk/(gN)<1, it proves
  p(s) ≤ min(1,(4h−2)/N + 2N[exp(−cgh)+ρ^(gh/(2V))]),
  with c=1/2−e^(−1). There is no general-position or transverse-slope
  condition, strong advances have no upper-width bound, and weak advances
  may have zero width. When **every nonretreat** advances by at least b, a
  separate geometric-series estimate has error 2q^h/(1−q) for
  q=(e(1+V)k/N)^(1/(1+V))<1. Neither statement is an unconditional bound.
* [StoppedWindowScan](../../Rwd/TwoThirds/StoppedWindowScan.lean):
  `Rwd.StoppedWindowScan.treatProb_stopped_weighted` proves the full
  finite stopped three-window bound at coefficient 3/2, without the
  full-scan birthday penalty. For m≥1 positive-X centers and M strictly
  negative-X backgrounds, n≥10, M−4m≥12, 0<δ<1, 4em/(δM)<1, and integer
  R≥1, let W=sum (3/2)rⱼsⱼ/M² and W_<R sum weights with either strict
  slope class smaller than R. The bound is
  2m(4em/(δM))^(δR) +
  exp(−(1−δ)^2(W−W_<R) + 12m/(M−4m) + 8 exp(3/2)(m−1)W/(M+1)).
  Each pre-read test uses the actual past; no conditioning on final
  depletion, future success or independent overlapping windows. Weighted
  crowding preserves labeled positions. The optional coefficient 2 and
  the asymptotic corollaries are not Lean declarations.

## Fresh mathematical audits

* **Multigiant interpolation.** On the specific perturbed split-heavy
  three-class family, the equal-width case has an explicit superpolynomial
  simplicity upper bound. The two-reservoir interpolation has uniform
  O(1/n), and the stronger eventual upper bound 2/(n−1) for width w≥2
  within the specified interpolation. These are audited bounds, not Lean
  results. They require the joint conditional complement count, not a
  product of two pair-test marginals. The consecutive-heavy avoidance
  exponent is sharp **for that relaxation only**. A constructive family
  of simple GP polygons disproves adding one more bulk to the forced
  crossing cutoff even at arbitrarily large sizes.
* **Three-ray contact transports.** The 18→15 Hall deficit is confirmed
  for the specified either-necklace graph, even with arbitrary phase
  changes and pooled paid order classes; the full capacity is 30 per
  order. The near-uniform five-run chamber is bounded by 27 for H_A,
  and disjoint first and second C-contact quotas survive paired reversal
  as specified, with actual-simple tie robustness. At three contacts,
  the *single-axis H_C* count reaches 63 across paired classes of total
  capacity 60; the full 3H and actual CCW counts there are each only
  36. Neither counterexample refutes Vandermonde or MainConjecture.

## Unreviewed discovery at the final barrier

* **Six selected cycles.** Proposed unconditional original-map mass
  O(k^(−γ) polylog(n)/(nD)), any fixed γ<1/5, on the same diffuse family,
  using a time-cut inverse and two cone tests at one retained cycle cut.
  Fixed γ=9/50 would beat n^(−5/3) for this stratum alone. Exact GP
  n=756 witness has six true and six advertised vertices but different
  time cuts; two omitted chords both fail strict containment. This
  invalidates replacing the true selector by all true hull cuts. The
  probability proof needs a separate audit of geometry, inverse and
  the uniform cone bound. No claim for H≥7 or general simplicity.
* **Depth-three orientation-split Hall.** An 80,136-word integral
  pseudo-population meets all ten labels' stronger signed caps, even
  the split CW/CCW caps at turn zero, against maximal real marked target
  capacity 75,552. That rules out those orientation caps alone if
  confirmed; the excess is 4,584, not a geometric loss. Two members in
  the packing can each be simple but demand opposite signs of the same
  source height sum, so they cannot be jointly simple at common lengths.
  Independently cross-counted within this worker's work: on the full
  admissible inverse of the fixed target 1, the genuine leading gain is
  at least 24,084 and every oriented row has reserve surplus ≥982. Neither
  discovery is a universal winner or an independent audit result.

The unrestricted O(n^(−2/3)(1+log n)^2) upper bound and open MainConjecture
are unchanged. This is the final pre-released wave.
