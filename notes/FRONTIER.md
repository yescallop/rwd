# Research Frontier: Complete Solution & Epilogue

Both questions of the **Problem of the Randomly Walked Dog** are completely
settled and verified in Lean 4 without `sorry`, custom axioms, or general-position
assumptions.

## Settled in Lean (9 files, 1,573 lines)

1. **Optimal treat probability (`Rwd.mainConjecture : Rwd.MainConjecture`)**
   — [`Rwd/MainLie/Main.lean`](../Rwd/MainLie/Main.lean): for every $n \ge 3$,
   the maximum treat probability over all admissible planar step lists is
   $p^*(n) = 2 / (n - 1)$, attained by [`Rwd.conjecturedList`](../Rwd/Conjecture.lean).
2. **Complete maximizer classification (`Rwd.StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry`)**
   — [`Rwd/MainLie/Main.lean`](../Rwd/MainLie/Main.lean): for every $n \ge 3$
   and every admissible `s : StepList n` (allowing repeated vectors, ties, and
   collinearities), $p(s) = 2/(n-1)$ if and only if `s.HasMaximizingGeometry`,
   meaning one of two geometric alternatives holds:
   - **`HasTransverseOpenHalfPlane` (the only family for $n \ne 5$):** a linear
     functional puts one step $s_a$ strictly on one side of a line through the
     origin and all other $n - 1$ steps strictly on the opposite side, and no
     nonempty proper subset of the remaining steps sums to a multiple of $s_a$.
   - **`HasStrictPentagon` ($n = 5$ only):** after relabeling, the five steps
     form an `IsStrictAlternatingFive` list satisfying $\det(s_i, s_{i+1}) > 0$
     and $0 < \det(s_i, s_{i+2}) < \det(s_{i+2}, s_{i+3})$ for all $i \pmod 5$
     (exemplified by [`Rwd.integerPentagon`](../Rwd/MainLie/Main.lean)).
     Moreover, [`StepList.Pentagon.classify`](../Rwd/MainLie/Main.lean)
     characterizes every winning ordering of a strict pentagon: a permutation is
     simple iff its cyclic order has an even number of diagonal ($\pm 2$) jumps.

Semantic equivalence of the compacted definitions (`walk`, `IsSimpleWalk`,
`treatProb`, `maxTreatProb`, `MainConjecture`, `HasMaximizingGeometry`) to the
audited statements is checked by [`scripts/Reference.lean`](../scripts/Reference.lean)
as part of `python3 scripts/check.py`. See
[001-complete-maximizer-classification.md](2026-12-15/001-complete-maximizer-classification.md)
and [README.md](../README.md#formalization-status) for the full module map.

## Optional Follow-up Cousins (Out of Scope)

The original problem is complete. Natural variants that remain open for future
curiosity include:

- **Unit-length steps:** maximizing $p(s)$ when every step has Euclidean length
  $\|s_i\|_2 = 1$ (e.g., at $n = 4$ every unit-length closed walk is a rhombus
  and falls strictly below $2/3$, whereas at $n = 5$ the regular pentagon
  attains $1/2$).
- **Minimum general-position probability:** determining $\inf p(s)$ over generic
  admissible lists (where no proper subset sums to zero and no two steps are
  collinear).
- **Distinct-value sampling:** drawing uniformly among distinct remaining step
  *vectors* rather than list indices (noted in [`audits/README.md`](../audits/README.md)).

## Historical research

The earlier upper-bound and partial-classification frontiers are superseded by
the two general theorems above. The pre-pruning Lean modules and preceding
frontier remain available in Git history at commit `2341f69`, and the `v1.0.0`
upper-bound release is tagged at `52a7391`. The
[dated research logs](README.md#research-logs) record each historical milestone
and its verification status:

- **2026-12-01:** [barriers and finite exploration](2026-12-01/001-barriers-and-finite-exploration.md); [directional variance](2026-12-01/002-directional-variance.md).
- **2026-12-02:** [cap occupation obstruction](2026-12-02/003-cap-occupation-obstruction.md); [depth three bounds and orbit obstructions](2026-12-02/006-depth-three-bounds-and-orbit-obstructions.md); [disjoint triples and supporting chords](2026-12-02/007-disjoint-triples-and-supporting-chords.md); [drift windows and depth two](2026-12-02/008-drift-windows-and-depth-two.md); [exact n9 exploration](2026-12-02/011-exact-n9-exploration.md); [lacunary crossings](2026-12-02/019-lacunary-crossings.md); [marked maximum gap swap](2026-12-02/020-marked-maximum-gap-swap.md); [sparse seams at an extremum](2026-12-02/024-sparse-seams-at-an-extremum.md); [three supporting edges](2026-12-02/026-three-supporting-edges.md).
- **2026-12-03:** [four same sense cuts](2026-12-03/013-four-same-sense-cuts.md); [opposite tail drift obstruction](2026-12-03/023-opposite-tail-drift-obstruction.md); [relay handoff map](2026-12-03/026-relay-handoff-map.md); [six variable drops](2026-12-03/034-six-variable-drops.md); [sparse short rises leading constant](2026-12-03/035-sparse-short-rises-leading-constant.md); [unequal width slice obstruction](2026-12-03/051-unequal-width-slice-obstruction.md); [frontier cross check](2026-12-03/053-frontier-cross-check.md); [one short rise](2026-12-03/058-one-short-rise.md).
- **2026-12-04:** [one short rise one one](2026-12-04/003-one-short-rise-one-one.md); [two short rise one one](2026-12-04/004-two-short-rise-one-one.md); [forward return orbit transitions](2026-12-04/014-forward-return-orbit-transitions.md); [literature bridges (specific section)](2026-12-04/018-literature-bridges.md#switching-and-cyclic-rooting-in-the-three-ray-model); [conical absorption depth three](2026-12-04/019-conical-absorption-depth-three.md); [separated return audit](2026-12-04/020-separated-return-audit.md); [separated return audit (specific section)](2026-12-04/020-separated-return-audit.md#3-an-obstruction-to-universal-averaging-of-cone-test-cuts); [singleton deformation loss](2026-12-04/023-singleton-deformation-loss.md); [marked ray absorption](2026-12-04/025-marked-ray-absorption.md); [pooled marked ray absorption](2026-12-04/027-pooled-marked-ray-absorption.md); [marked ray union](2026-12-04/028-marked-ray-union.md).
- **2026-12-06:** [spitzer crp and depth lower bound](2026-12-06/002-spitzer-crp-and-depth-lower-bound.md).
- **2026-12-07:** [all pairs merging and sandwich lemma](2026-12-07/006-all-pairs-merging-and-sandwich-lemma.md); [gated b n8 and 3h psi bounds](2026-12-07/011-gated-b-n8-and-3h-psi-bounds.md); [rbar counterexample and single step lean](2026-12-07/019-rbar-counterexample-and-single-step-lean.md); [run slot disproof and circle arc](2026-12-07/022-run-slot-disproof-and-circle-arc.md); [circle arc 3h vandermonde](2026-12-07/023-circle-arc-3h-vandermonde.md); [depth3 fulltc wmult disproof and wint](2026-12-07/049-depth3-fulltc-wmult-disproof-and-wint.md); [depth3 wint disproof and oneshortrise pivot](2026-12-07/053-depth3-wint-disproof-and-oneshortrise-pivot.md); [twothirds wave53b reset falsified and exponent ceiling](2026-12-07/076-twothirds-wave53b-reset-falsified-and-exponent-ceiling.md).
- **2026-12-08:** [twothirds wave55a depth band and open chain refutation](2026-12-08/005-twothirds-wave55a-depth-band-and-open-chain-refutation.md); [twothirds wave57a exponent wall and heavy light split](2026-12-08/011-twothirds-wave57a-exponent-wall-and-heavy-light-split.md).
- **2026-12-10:** [one short rise formalization](2026-12-10/001-one-short-rise-formalization.md); [wave1 finite barriers](2026-12-10/002-wave1-finite-barriers.md); [wave2 audited reductions](2026-12-10/003-wave2-audited-reductions.md); [wave3 integrated kernels and audits](2026-12-10/004-wave3-integrated-kernels-and-audits.md); [wave4 seam and anchored hall audits](2026-12-10/005-wave4-seam-and-anchored-hall-audits.md); [wave5 one star and local scans](2026-12-10/006-wave5-one-star-and-local-scans.md); [wave6 closed slab three window and barriers](2026-12-10/007-wave6-closed-slab-three-window-and-barriers.md); [wave7 stopped scan quantile seam and audits](2026-12-10/008-wave7-stopped-scan-quantile-seam-and-audits.md).
- **2026-12-11:** [initial settlement of the main conjecture](2026-12-11/001-main-conjecture-positive-bracketing.md); [phase-1 compact proof pruning](2026-12-11/002-phase1-compact-proof-pruning.md).
- **2026-12-15:** [complete maximizer classification and compact book proof](2026-12-15/001-complete-maximizer-classification.md).
