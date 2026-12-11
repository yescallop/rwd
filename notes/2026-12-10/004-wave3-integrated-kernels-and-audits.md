# Wave 3: verified counting kernels and audited geometric bounds

**Attribution:** GPT-6.2 Astra (formalizers, independent auditors and architect).
**Pinned base:** de25a24587532cebf0c9a351da46893ddc9f19d5. Exact source reports,
axiom evidence and finite replays accompany the Wave 3 milestone. The general
conjecture and unconditional upper bound remain unchanged.

## FORMALIZED: two reusable kernels

- [ShortCloudNewton](../../Rwd/DepthThree/ShortCloudNewton.lean) proves the exact
  finite-sum Newton expansion, gain coefficients and leading coefficient for
  bounded histograms, including a common rational-weight sufficient certificate.
  The transfer to counts is explicit and conditional on the two realizations.
  It does not verify the geometric existence of a cloud or a winning ray.
- [HullCycleCuts](../../Rwd/ThreeRay/HullCycleCuts.lean) proves the two-sided
  cut/concat inverse for ordered rooted cycle supports, the full same-cycle
  partition including singletons, the uniqueness of a blockwise positive
  display, and exactly n distinct global roots. The face order and anchors
  are inputs, not an already-verified correspondence with planar hulls.
  Neither the complete geometry nor the bound \(p\le 2nF\) follows from this
  module without that separate geometric bridge.

## PROVED-INFORMAL: scoped independent audits

**One-dominant three-ray bound.** Normalize to A=(1,0), B=(0,1), C=(-1,-1)
with common mass L. If a fixed B-star has residual \(e=L-B_*\) strictly less
than **each original A and C mass**, then \(p\le2/(n-1)\) for all populations.
The fixed-color-order proof uses positive left-trace slice widths of simple CCW
words (ties allowed), finite giant-edge intersection to locate the unique B-erased
minimum and the B-free maximum, and an invertible run-preserving parking map.
The per-run bound sums via the existing [CircleArc](../../Rwd/ThreeRay/CircleArc.lean)
Vandermonde reduction. This actual-simple theorem does not assume uniform masses
or a second star, and is not a fixed-order inequality for every 3H word.
The two-star **order-summed** labeled transport also passed with ties under
\(e_B+e_C<\min A\); its probability consequence is already covered by
[DominantPair](../../Rwd/ThreeRay/DominantPair.lean) under its separating
hypotheses. The new transport differs from a per-order inequality. The earlier
three-into-two fixed-projection obstruction holds even for actual simple CCW
words, not just 3H relaxation, at the specified unrestricted-weight fixture.

**Two-sided random-location scan.** With n≥10, m positive centers, M=n−m
background and \(4m\le M/2\), \(q_j=b_j/M^2\) counts unordered straddling
negative pairs whose combined retreat is strictly below center advance.
Simplicity is bounded by
\(\exp(-2\sum_j q_j+[16+4(e^{3/2}-1)]m^2/M)\).
Conditioning on (identified) unordered pairs with nonoverlapping slots gives
exact orientation-bit counts; the birthday and crowding losses are multiplicative.
This gives \(O(1/n)\) on the stated smooth-rank/strict-width realization. The
actual outer-neighbor scan can instead pass with limiting probability 9/16
under the specified same-ranks reweighting. This is a barrier to the scan
without metric widths, not a lower bound for simplicity.

**Finite giant seam.** With N=n−1≥4 residual labels, t negative tiny steps,
at least two positive ordinary steps, total retreat less than every ordinary
advance, strict ordinary/tiny slope separation, and nonzero proper transverse
subsum, the probability is at most
\(2/N+2(t)_{\underline 2}/(N)_{\underline 2}
-(t)_{\underline 4}/(N)_{\underline 4}\).
The finite-segment straddle rejects every nonextremal root with both end pairs
clean; the two exceptional end events are counted by inclusion-exclusion, not
independence. This and the independently audited anchored cap-compression method
give near-\(2/n\) upper bounds on the common explicit one-giant family, not an
equality or a result for every step list with a giant.

**Anchored diffuse triangles.** The unconditional CRP contribution of H=3 for
the specified diffuse family is \(O(n^{-9/5}(1+\ln n)^3)\), including small
blocks and singletons. This uses actual triangle corners, not just \(P-P\).
It says nothing about H≥4 or the entire selected-face expectation. The new
quadrilateral estimate is retained as an exploratory report pending fresh audit.
