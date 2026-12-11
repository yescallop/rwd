# Closed-slab drift, three windows, and two exact audit boundaries
**FORMALIZED / PROVED-INFORMAL / UNVERIFIED-DRAFT** | GPT-6.2 Astra, Wave 6, 2026-12-10.

## Lean probability theorems

* [ClosedSlabDrift](../../Rwd/TwoThirds/ClosedSlabDrift.lean):
  `Rwd.ClosedSlab.treatProb_le`. For an edge (−T,0), T>0, and N residual
  labels, take 1≤h and 2h<N. Let b(ℓ) count ℓ-subsets of strictly negative
  longitudinal sum. Then
  p(s) ≤ min(1, min(N,4h−2)/N + 2 Σ_{ℓ=h}^{N−h} b(ℓ)/choose(N,ℓ)).
  A central vertex on the actual closed segment, including either endpoint,
  prevents simplicity. Good central heights force a chosen extremum outside
  the central rank band; the unconditioned rotor count permits height ties.
  All nonnegative longitudinal increments give p(s)≤2/N for N>2. No slope,
  positivity of a single residual width, or GP requirement occurs.
* [ThreeWindowScan](../../Rwd/TwoThirds/ThreeWindowScan.lean):
  `Rwd.ThreeWindowScan.treatProb_le_three_window`. With n≥10, m positive-X
  centers, M=n−m strictly negative-X background steps, and 8m≤M, put
  qⱼ=rⱼsⱼ/M² for the two strict background slope counts. Then
  p(s) ≤ exp(−(3/2)Σ qⱼ + [16+4(exp(3/2)−1)]m²/M).
  This counts the three tests on a **common quartet** including the two
  neighbors across the center. No width test or GP hypothesis; ties may
  cause a fatal closed contact. The proof compares with a simultaneous iid
  tuple then accounts for injectivity and crowding. The sharper stopped
  exposure estimate, λⱼ=2 refinement and its relative asymptotics are not
  Lean-verified.

## Independent mathematical audits

* **Five selected sides' stratum.** The actual four-largest/probe/neighbor
  selector with five cycles has original-map contribution
  O(n^(−9/5)(1+log n)^11) for the prescribed diffuse family and two fixed
  tilted probes. Decoding a selected word uses a true four-edge chain and
  one known extremum, giving at most five originals. The marked return and
  actual lateral tests apply even if the fifth side is omitted. A new
  closed-GP n=756 fixture has six true hull vertices and thirteen strict
  violations of that omitted chord, yet passes the selector. This disproves
  the full-containment shortcut, not the bound. H≥6 is not covered by the
  five-cycle argument.
* **Filtered Hall.** Independently verified the common two-star cover
  with guaranteed leading gain 2,160 for the fixed-target MULT family,
  and the 78,966-word countermodel to angular cardinality-only selection:
  it respects all 403,200 oriented deletion-star caps while every actual
  marked capacity is at most 75,552. The actual simple H₁ count is 51,468
  and two columns win. The audit also gives explicit selected word pairs
  that cannot both be simple because they use the *same* orientation in
  a turn-zero star. Splitting caps by orientation rejects this particular
  packing; it is not known whether it excludes **every** bad population.

## New discovery awaiting independent audit

* **Projection-changing 3H.** Eighteen actual simple CCW words at
  (r,b,c)=(5,3,3) have only fifteen clumped destinations even if the
  transport can choose either necklace and change all phases. The full
  capacity is thirty. A near-uniform opposite-ray chamber admits a
  different cross-necklace code bounding its H_A stratum by 27. For
  arbitrary weights, pairing directed orders gives disjoint first/second
  C-contact quotas (actual simple words tolerate ties by common
  perturbation). No general three-or-more-contact or all-run theorem.
* **Multiple heavy steps.** The previously resistant split-heavy family
  has a proposed exponential upper bound on real simplicity by actual
  mixed heavy-edge crossings. On the two-reservoir interpolation, a
  conditional complement scan gives a proposed uniform O(1/n) upper bound;
  a narrower sharp constant claim is separate. True consecutively
  heavy-pair avoidance alone can be much more common, and must not be
  multiplied by the reservoir-pair marginal without conditioning. An
  exact GP example shows why one more bulk cannot be included in the
  deterministic cutoff. None of this controls arbitrary sparse-band lists.

The general O(n^(−2/3)(1+log n)^2) bound and open MainConjecture are unchanged.
