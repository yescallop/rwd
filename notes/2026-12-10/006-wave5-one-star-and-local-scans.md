# Full one-star and two-flank probability bounds
**FORMALIZED / PROVED-INFORMAL / UNVERIFIED-DRAFT** | GPT-6.2 Astra, Wave 5, 2026-12-10.

## Lean, integrated and checked

* [OneDominantRay](../../Rwd/ThreeRay/OneDominantRay.lean):
  `Rwd.ThreeRay.ThreeRayList.treatProb_le_of_one_dominant` gives
  p(s) ≤ 2/(n−1) on a canonical, balanced positive-weight three-ray list with
  all three rays populated and a fixed B-step whose **residual B mass is strictly
  less than every original A/C weight**. No genericity, unequal-population,
  second-star, or run-stratum assumption. Root at the chosen B label; the
  non-B order has strictly one-signed proper horizontal partial sums. Choose a
  mixed adjacency from that order alone; geometry forces its B-bin empty.
  The two genuine label orders plus the remaining occupancy vector reconstruct
  the actual residual permutation. Two ballot signs and the exact completion
  capacity give at most 2(n−2)! of the (n−1)! rooted orders. This is an upper
  bound, not equality per list.
* [FlankScan](../../Rwd/TwoThirds/FlankScan.lean):
  `Rwd.FlankScan.treatProb_le_flank_exp` bounds actual planar simplicity by
  exp(−2 Σ bⱼ/M² + (16 + 4(exp(3/2)−1))m²/M) for n≥10,
  m designated centers, M=n−m and 8m≤M. Here bⱼ counts unordered background
  pairs whose two steps retreat, strictly straddle the center's transverse
  direction and have total retreat width less than its advance. The proof
  eliminates the placement average: an arrival spoils at most two old isolated
  windows plus its own. Transpositions give a uniform free-slot recurrence,
  including wrap-around, without independence of nearby labels. This bound is
  not useful on every list and does not improve the unconditional frontier.

## Fresh mathematical PASSes (not Lean)

* **Three overlapping windows.** Under the sparse-band size/triple assumptions,
  stopped without-replacement sampling gives the audited relative bound
  (1+o(1))exp(−Σ λⱼ rⱼsⱼ/M²), where rⱼ,sⱼ are the strict low/high slope counts
  and λⱼ is 3/2, or 2 for a uniformly all-center or all-noncenter pivot.
  This yields O(n^(−3/4)) on the specified smooth ranks without a width
  assumption. The mixed GP family attains Θ(n^(−3γ/2)) for **all local
  three-step tests**, not for simplicity. The local inventory of width-free
  bad pivots is different from the Lean two-outer-flank scan.
* **Longitudinal drift at the actual giant seam.** For N residual labels,
  a finite horizontal closing segment and 1≤h<N/2, the sharpened finite
  formula is min(1, min(N,4h−2)/N + 2 Σ_{ℓ=h}^{N−h}
  b(ℓ) / choose(N,ℓ)), where b(ℓ) counts ℓ-subsets of strictly negative
  longitudinal sum.
  On a clean central slab the actual finite segment excludes all central
  zeros and opposite signs. Count tied extremal representatives before
  conditioning on slab success. No absolute slope condition; all longitudinal
  steps may be nonnegative with ties. The width-quantile bound and its special
  power savings pass too. A split-heavy family defeats even the optimized
  one-seam estimate on the relevant witnesses; this is not a lower bound on
  simplicity.

## Discovery to audit (not promoted)

* **Five cycles:** proposed original-map contribution
  F(H=5)=O(n^(−9/5)(1+log n)^11) on the same diffuse perturbed three-class
  family. Two predetermined tilted probes anchor the ends of entire base top
  and bottom levels. With an omitted fifth constraint the result uses a
  bounded inverse, not a fiction of full containment. The last case needs a
  separate lateral half-line after conditioning on one empty top mark. Tests
  verify exact decoding and an example with only four globally tested sides;
  they do not exhibit actual violation of the omitted side or prove the bound.
* **Depth-three Hall:** joint signed deletion-star covers can succeed when
  every separately signed target-only column fails. On one MULT direction,
  the shared cover charges 70,032 and guarantees leading gain at least 2,160
  for a fixed marked ray throughout its admissible fixed-target family. On
  another direction, 78,966 oriented **hypothetical** cycles meet every one
  of ten labels' angular cardinality caps simultaneously, above every real
  marked target capacity (maximum 75,552). The actual source has 51,468 and
  two genuine winning columns. This is an exact, as-yet Stage 1 obstruction
  to those caps alone, not a geometric source, failure of the winning
  marked move, or counterexample to MainConjecture.

The unrestricted bound remains O(n^(−2/3)(1+log n)^2).
`Rwd.MainConjecture` remains open.
