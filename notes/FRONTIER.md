# Research Frontier: characterizing the maximizers

## Settled in Lean

`import Rwd` exports [`Rwd.mainConjecture : Rwd.MainConjecture`](../Rwd/MainLie/Main.lean):
for every $n \ge 3$, the maximum treat probability is $2/(n-1)$. The proof
covers every admissible planar step list, with no general-position or
distinct-vector assumptions. It uses positive dissections, signed ray crossings,
and a factorial bound for words admitting a positive binary bracketing.
See the [initial settlement](2026-12-11/001-main-conjecture-positive-bracketing.md)
and the [compact proof](2026-12-11/002-phase1-compact-proof-pruning.md).

## Open: which step lists attain the bound?

The theorem determines the optimum and verifies an explicit attaining family.
It does not classify all maximizing lists. Relabeling and invertible linear maps
preserve the probability, so a structural classification may use these symmetries.

**Verified equality examples.**

- The explicit [`Rwd.conjecturedList`](../Rwd/Conjecture.lean) and its images under
  relabeling and invertible linear maps.
- The [generic open-half-plane family](../Rwd/HalfPlane.lean): a linear
  functional is strictly positive on one step and strictly negative on all
  others, and no nonempty proper subset of the other steps sums to a multiple
  of the distinguished step.
- The [`depthTwoPentagon`](../Rwd/SmallCases.lean), which attains $1/2$ at $n=5$
  and fails even the closed half-plane condition.

**Research directions.**

1. **Separate the two equality conditions.** With $m=n-1$, the exact criterion
   `MainLie.treatProb_eq_target_iff` says that any chosen root has
   $2(m-1)!$ simple orders at equality. At root label zero, the proof bounds
   this count first by the union of the positive tails and their reversals, then
   by twice the positive-tail count, then by $2(m-1)!$. Saturation therefore
   forces the full positive-tail count and makes every candidate in that union
   come from a simple rooted order. Classify when both losses vanish.
   The [count and strictness lemmas](../Rwd/MainLie/Main.lean) are starting
   points; the structural classification is not a Lean theorem.
2. **Work by depth and handle ties explicitly.** Look for strictness
   certificates using a deficient positive-tail count or an unrealized
   candidate. Compare half-plane maximizers with the five-step exception,
   and test which patterns could persist at greater closed depth. Use the
   [closed-depth tools](../Rwd/HighDepth.lean) and
   [general-position perturbation](../Rwd/LowDepth.lean) together with
   [openness](../Rwd/DepthTwo.lean): a nearby list can have additional simple
   orders, so generic equality does not prove equality at a degenerate limit.
3. **Check new equality candidates exactly.** Count labeled cyclic orders, not
   vector multisets, and use independent exact checks on finite fixtures. A
   proposed new family needs a proof; sampled near-maximizers and examples
   of failed proof strategies do not classify the equality cases.

## Historical research

The previous upper-bound frontier is superseded by the general theorem. The
pre-pruning Lean modules and the preceding frontier remain available at commit
`2341f69`. The [dated research logs](README.md#research-logs) record which results
were verified in Lean, audited informally, computational, or conjectural.
The earlier notes are indexed below for reference.

- **2026-12-01:** [barriers and finite exploration](2026-12-01/001-barriers-and-finite-exploration.md); [directional variance](2026-12-01/002-directional-variance.md).
- **2026-12-02:** [cap occupation obstruction](2026-12-02/003-cap-occupation-obstruction.md); [depth three bounds and orbit obstructions](2026-12-02/006-depth-three-bounds-and-orbit-obstructions.md); [disjoint triples and supporting chords](2026-12-02/007-disjoint-triples-and-supporting-chords.md); [drift windows and depth two](2026-12-02/008-drift-windows-and-depth-two.md); [exact n9 exploration](2026-12-02/011-exact-n9-exploration.md); [lacunary crossings](2026-12-02/019-lacunary-crossings.md); [marked maximum gap swap](2026-12-02/020-marked-maximum-gap-swap.md); [sparse seams at an extremum](2026-12-02/024-sparse-seams-at-an-extremum.md); [three supporting edges](2026-12-02/026-three-supporting-edges.md).
- **2026-12-03:** [four same sense cuts](2026-12-03/013-four-same-sense-cuts.md); [opposite tail drift obstruction](2026-12-03/023-opposite-tail-drift-obstruction.md); [relay handoff map](2026-12-03/026-relay-handoff-map.md); [six variable drops](2026-12-03/034-six-variable-drops.md); [sparse short rises leading constant](2026-12-03/035-sparse-short-rises-leading-constant.md); [unequal width slice obstruction](2026-12-03/051-unequal-width-slice-obstruction.md); [frontier cross check](2026-12-03/053-frontier-cross-check.md); [one short rise](2026-12-03/058-one-short-rise.md).
- **2026-12-04:** [one short rise one one](2026-12-04/003-one-short-rise-one-one.md); [two short rise one one](2026-12-04/004-two-short-rise-one-one.md); [forward return orbit transitions](2026-12-04/014-forward-return-orbit-transitions.md); [literature bridges (specific section)](2026-12-04/018-literature-bridges.md#switching-and-cyclic-rooting-in-the-three-ray-model); [conical absorption depth three](2026-12-04/019-conical-absorption-depth-three.md); [separated return audit](2026-12-04/020-separated-return-audit.md); [separated return audit (specific section)](2026-12-04/020-separated-return-audit.md#3-an-obstruction-to-universal-averaging-of-cone-test-cuts); [singleton deformation loss](2026-12-04/023-singleton-deformation-loss.md); [marked ray absorption](2026-12-04/025-marked-ray-absorption.md); [pooled marked ray absorption](2026-12-04/027-pooled-marked-ray-absorption.md); [marked ray union](2026-12-04/028-marked-ray-union.md).
- **2026-12-06:** [spitzer crp and depth lower bound](2026-12-06/002-spitzer-crp-and-depth-lower-bound.md).
- **2026-12-07:** [all pairs merging and sandwich lemma](2026-12-07/006-all-pairs-merging-and-sandwich-lemma.md); [gated b n8 and 3h psi bounds](2026-12-07/011-gated-b-n8-and-3h-psi-bounds.md); [rbar counterexample and single step lean](2026-12-07/019-rbar-counterexample-and-single-step-lean.md); [run slot disproof and circle arc](2026-12-07/022-run-slot-disproof-and-circle-arc.md); [circle arc 3h vandermonde](2026-12-07/023-circle-arc-3h-vandermonde.md); [depth3 fulltc wmult disproof and wint](2026-12-07/049-depth3-fulltc-wmult-disproof-and-wint.md); [depth3 wint disproof and oneshortrise pivot](2026-12-07/053-depth3-wint-disproof-and-oneshortrise-pivot.md); [twothirds wave53b reset falsified and exponent ceiling](2026-12-07/076-twothirds-wave53b-reset-falsified-and-exponent-ceiling.md).
- **2026-12-08:** [twothirds wave55a depth band and open chain refutation](2026-12-08/005-twothirds-wave55a-depth-band-and-open-chain-refutation.md); [twothirds wave57a exponent wall and heavy light split](2026-12-08/011-twothirds-wave57a-exponent-wall-and-heavy-light-split.md).
- **2026-12-10:** [one short rise formalization](2026-12-10/001-one-short-rise-formalization.md); [wave1 finite barriers](2026-12-10/002-wave1-finite-barriers.md); [wave2 audited reductions](2026-12-10/003-wave2-audited-reductions.md); [wave3 integrated kernels and audits](2026-12-10/004-wave3-integrated-kernels-and-audits.md); [wave4 seam and anchored hall audits](2026-12-10/005-wave4-seam-and-anchored-hall-audits.md); [wave5 one star and local scans](2026-12-10/006-wave5-one-star-and-local-scans.md); [wave6 closed slab three window and barriers](2026-12-10/007-wave6-closed-slab-three-window-and-barriers.md); [wave7 stopped scan quantile seam and audits](2026-12-10/008-wave7-stopped-scan-quantile-seam-and-audits.md).
