/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic
public import Rwd.Equivalences
public import Rwd.Symmetries
public import Rwd.Conjecture
public import Rwd.HalfPlane
public import Rwd.DepthTwo
public import Rwd.SmallCases
public import Rwd.HighDepth
public import Rwd.Seven
public import Rwd.Eight
public import Rwd.LowDepth
public import Rwd.RangeRetaining
public import Rwd.UniqueCut
public import Rwd.TwoThirds.MinimaxSpitzer
public import Rwd.TwoThirds.CenteredBridge
public import Rwd.TwoThirds.ProtectedCorner
public import Rwd.TwoThirds.Assembly
public import Rwd.TwoThirds.Tails
public import Rwd.TwoThirds.AngularAlternative
public import Rwd.TwoThirds.CoreTailDisintegration
public import Rwd.TwoThirds.Main
public import Rwd.TwoThirds.ChordTrap
public import Rwd.TwoThirds.DyadicShellSplit
public import Rwd.TwoThirds.UniversalBallot
public import Rwd.TwoThirds.LowerHullExclusion
public import Rwd.TwoThirds.CyclicShiftBridge
public import Rwd.TwoThirds.HalfPlaneDepth
public import Rwd.TwoThirds.WhitenedDrift
public import Rwd.TwoThirds.ContractedChord
public import Rwd.TwoThirds.CenteredBridgeCube
public import Rwd.TwoThirds.GiantSeamBound
public import Rwd.TwoThirds.FlankScan
public import Rwd.TwoThirds.ClosedSlabDrift
public import Rwd.TwoThirds.ThreeWindowScan
public import Rwd.TwoThirds.QuantileSeam
public import Rwd.TwoThirds.StoppedWindowScan
public import Rwd.ThreeRay.ThreeRunExclusion
public import Rwd.ThreeRay.Combinatorics
public import Rwd.ThreeRay.TwoRun
public import Rwd.ThreeRay.Unimodal
public import Rwd.Umlaufsatz.PolygonTurning
public import Rwd.Umlaufsatz.PolygonUmlaufsatz
public import Rwd.Umlaufsatz.EarCut
public import Rwd.Umlaufsatz.DiagSplit
public import Rwd.Umlaufsatz.Induction
public import Rwd.Umlaufsatz.Main
public import Rwd.ThreeRay.TheoremA
public import Rwd.ThreeRay.Fiber
public import Rwd.ThreeRay.FiberBounds
public import Rwd.ThreeRay.FiberThreeRun
public import Rwd.ThreeRay.UnimodalFiber
public import Rwd.ThreeRay.Bound
public import Rwd.Umlaufsatz.TurningClique
public import Rwd.DepthThree.ParallelU
public import Rwd.DepthThree.ParallelUGeneral
public import Rwd.DepthThree.TallRisesComb
public import Rwd.DepthThree.TallRisesGeom
public import Rwd.DepthThree.TallRisesWalk
public import Rwd.DepthThree.TallRisesAssembly
public import Rwd.DepthThree.TallRises
public import Rwd.DepthThree.IndividualDropModel
public import Rwd.DepthThree.IndividualDropSep
public import Rwd.DepthThree.IndividualDropTog
public import Rwd.DepthThree.IndividualDropTogBounds
public import Rwd.DepthThree.IndividualDropTypeBounds
public import Rwd.DepthThree.IndividualDropCount
public import Rwd.DepthThree.IndividualDrop
public import Rwd.ThreeRay.HullSpitzer
public import Rwd.ThreeRay.HullCycleCuts
public import Rwd.ThreeRay.OneDominantRay
public import Rwd.ThreeRay.Unbalanced
public import Rwd.ThreeRay.GeneralK
public import Rwd.ThreeRay.GeneralKPoly
public import Rwd.ThreeRay.TripleSparsity
public import Rwd.ThreeRay.DominantPair
public import Rwd.ThreeRay.DominantPairGeneral
public import Rwd.ThreeRay.ConeDominantPair
public import Rwd.ThreeRay.MultiTinyCComb
public import Rwd.ThreeRay.MultiTinyC
public import Rwd.ThreeRay.MultiTinyCGeneral
public import Rwd.ThreeRay.Synthesis
public import Rwd.ThreeRay.HexOrder
public import Rwd.ThreeRay.CircleCount
public import Rwd.ThreeRay.GiantCTournament
public import Rwd.ConicalTail.SubpermDisintegration
public import Rwd.ConicalTail.CutAndInsertBias
public import Rwd.ConicalTail.HeavyCoreTightGap
public import Rwd.ConicalTail.HeavyCoreCoupling
public import Rwd.ConicalTail.DeterministicMarkovCore
public import Rwd.ConicalTail.DeterministicMarkovCoreGeom
public import Rwd.ConicalTail.ThreeConeHeavyCore
public import Rwd.ConicalTail.ConeGapCrossing
public import Rwd.ConicalTail.ConeGapChernoff
public import Rwd.ConicalTail.ConeGapComposition
public import Rwd.ConicalTail.ConeGapSelection
public import Rwd.ConicalTail.ConeComplementCore
public import Rwd.ConicalTail.ConeComplementSingleton
public import Rwd.ConicalTail.ConeComplementMultiGap
public import Rwd.ConicalTail.ConeComplementClosure
public import Rwd.ConicalTail.ConeComplementSubGap
public import Rwd.ConicalTail.ConeComplementGeneralSubGap
public import Rwd.ConicalTail.ThreeConeClosure
public import Rwd.ConicalTail.ThreeConeDepth
public import Rwd.ConicalTail.GeneralConicalTailClosure
public import Rwd.ConicalTail.GeneralConicalTailLinear
public import Rwd.ConicalTail.ThreeConeUpperBoundedClosure
public import Rwd.ConicalTail.ThreeConeUpperBoundedLinear
public import Rwd.ConicalTail.ThreeConeOutlierLinear
public import Rwd.ConicalTail.PosStepRankEnergy
public import Rwd.ConicalTail.PosStepRankSpread
public import Rwd.ConicalTail.StrictTripleExactDecomp
public import Rwd.ConicalTail.SparseConeDichotomy
public import Rwd.ConicalTail.XSparseConeFilteredTail
public import Rwd.ThreeRay.UpperBoundedPolyBand
public import Rwd.MainConjectureReduction
public import Rwd.MainLie.Tree
public import Rwd.MainLie.Cycle
public import Rwd.MainLie.Geometry
public import Rwd.MainLie.Rooted
public import Rwd.MainLie.Score
public import Rwd.MainLie.Shuffle
public import Rwd.MainLie.Main
public import Rwd.GiantStep.Model
public import Rwd.GiantStep.Crossing
public import Rwd.GiantStep.Combinatorics
public import Rwd.GiantStep.Fiber
public import Rwd.GiantStep.CaseA
public import Rwd.GiantStep.RunExp
public import Rwd.GiantStep.GeneralModel
public import Rwd.GiantStep.GeneralCrossing
public import Rwd.GiantStep.GeneralBounds
public import Rwd.GiantStep.GeneralClosure
public import Rwd.GiantStep.PolylogBand
public import Rwd.GiantStep.AllDepth
public import Rwd.Fiber.RayCast
public import Rwd.Fiber.PeriodicLift
public import Rwd.Fiber.UniversalDichotomy
public import Rwd.Fiber.NonSimpleFiber
public import Rwd.Fiber.SignedZeroSum
public import Rwd.Fiber.AdjacencyImplication
public import Rwd.Fiber.NearMaxFiber
public import Rwd.ThreeRay.AdjacentSplit
public import Rwd.ThreeRay.MinStepSandwich
public import Rwd.ThreeRay.RunSlot
public import Rwd.ThreeRay.CircleArc
public import Rwd.ThreeRay.XRay3H
public import Rwd.DepthThree.MarkedRayFiber
public import Rwd.DepthThree.ShortCloudNewton
public import Rwd.DepthThree.PluckerReciprocity
public import Rwd.DepthThree.ConeFailFiber
public import Rwd.DepthThree.ReflexConservation

/-!
# The Problem of the Randomly Walked Dog

Root library module importing the full Lean 4 formalization of the *Problem of the Randomly
Walked Dog*:
* `Rwd.Basic`: admissible step lists, continuous polygonal walks, simplicity, and treat probability.
* `Rwd.Equivalences`: equivalent characterizations of simplicity (Proposition 2.5) and backtracking.
* `Rwd.Symmetries`: relabeling, `GL₂(ℝ)`, and dihedral `D_n` invariances (Proposition 3.1).
* `Rwd.Conjecture`: attainment of `maxTreatProb`, Conjecture 4.1, and the `2/(n-1)` lower bound.
* `Rwd.HalfPlane`: general upper bounds for collinear lists, opposite pairs, and the closed
  half-plane (Tukey depth `1`) regime, exact equality on the generic open half-plane cone, and the
  monotone two-chain crossing lemma.
* `Rwd.DepthTwo`: openness of walk simplicity, lower semicontinuity of `treatProb`, the closed
  Tukey-depth-2 upper bound (`treatProb ≤ 2/(n-1)` for all `n ≥ 3`), and reduction of
  `MainConjecture` to Tukey depth `≥ 3`.
* `Rwd.SmallCases`: confirmation of the conjecture for `n = 3, 4, 5, 6`, reductions of
  `MainConjecture` to `n ≥ 6` (depth `≥ 2`) and `n ≥ 7` (depth `≥ 3`), and the explicit depth-2
  maximizer `depthTwoPentagon`.
* `Rwd.HighDepth`: general closed Tukey depth `HasClosedDepth`, universal 3-step self-intersection
  lemma, sharp origin-enclosing triple lower bound, size-bias swap coupling on disjoint triples,
  linear-depth exponential decay, and full confirmation of `MainConjecture` for `d ≥ 4 √(n log n)`.
* `Rwd.Seven`: exact confirmation of `MainConjecture` for `n = 7` (`p*(7) = 1/3`) without turning
  numbers via the monotone bimodal opposite-turn crossing lemma, algebraic `IsAlternatingSeven`
  uniqueness, and a kernel-verified finite certificate, reducing `MainConjecture` to `n ≥ 8`.
* `Rwd.Eight`: exact confirmation of `MainConjecture` for `n = 8` (`p*(8) = 2/7`) without turning
  numbers via the 4-step corner-rectangle and 4-extremum monotone 1D-IVT crossing lemmas,
  algebraic 2-chirotope classification (`IsChirotopeEightA`, `IsChirotopeEightB`), and pure-kernel
  static witness certificates, updating the intermediate-depth band reduction to `n ≥ 9`.
* `Rwd.LowDepth`: harmonic sum bound, general-position perturbation, universal extremum-orientation
  obstruction, hull-carrying supporting chord with marked ends, zero-sum cyclic root uniqueness,
  sharp marked-maximum gap-swap inequality (`card_markedEnds_negRoot_le`), linear-in-depth and
  fixed-depth `O_d(1/n)` bounds (`treatProb_le_of_closedDepth`, `treatProb_le_fixedDepth`), and
  random triple-contraction multiplication giving `maxTreatProb n ≤ 80 (1 + log n) / √n → 0`
  (`treatProb_le_uniform`, `maxTreatProb_le_uniform`, `tendsto_maxTreatProb_zero`).
* `Rwd.RangeRetaining`: strict origin-enclosing triple count preservation under perturbation,
  sharp fixed-depth marked supporting chord and complementary horizontal mass count without
  simplicity (`card_hasMarkedSupportingChordMass_le`), range-retaining triple contraction
  product bound (`treatProb_le_rangeRetaining`), and exact `2/(n-1)` threshold for triple-rich
  lists (`treatProb_le_two_div_of_strictEnclosingTriples`).
* `Rwd.UniqueCut`: exposure-free unique-cut lemma (at most one insertion per sign of
  `det2 u v`, including supporting cuts) via elementary finite-segment ray parity on the
  periodic lift, together with the polygonal-block corollary using actual individual flanks.
* `Rwd.TwoThirds.*`: finite 2D minimax Spitzer identity (`MinimaxSpitzer`), centered planar bridge
  persistence (`CenteredBridge`, `CenteredBridgeCube`: `O((1 + log K)^3 / |G|)`), protected-corner
  assignments (`ProtectedCorner`), five-term optimization and affine corner capture (`Assembly`),
  flagged-flank and empty-gap tails (`Tails`), angular sweep (`AngularAlternative`),
  weak-composition disintegration (`CoreTailDisintegration`), contracted supporting-chord and
  unconditional `O(n^(-2/3) (1 + log n)^2)` upper bound (`Main`, `ContractedChord`,
  `CenteredBridgeCube`), plus supporting-chord, dyadic-shell, ballot, lower-hull, cyclic-shift,
  half-plane, and whitened-drift building blocks (`ChordTrap`, `DyadicShellSplit`,
  `UniversalBallot`, `LowerHullExclusion`, `CyclicShiftBridge`, `HalfPlaneDepth`, `WhitenedDrift`).
* `Rwd.Umlaufsatz.*`: simple polygon turning angles (`PolygonTurning`), ear-cut and lex-min chord
  splitting (`PolygonUmlaufsatz`, `EarCut`, `DiagSplit`, `Induction`), the discrete Hopf Umlaufsatz
  (`Main`: `SimplePoly.turningSum_eq_pm_two_pi`), and the universal turning-number clique dichotomy
  (`TurningClique`).
* `Rwd.DepthThree.*`: unconditional exact `2/(n-1)` confirmations for all `(n - 3)`-parallel step
  lists (`ParallelU`, `ParallelUGeneral`, all `n ≥ 4`), all-`n` arbitrary-direction tall-rise
  depth-3 lists (`TallRises*`), and the strictly stronger all-`n` arbitrary-direction
  individual-drop depth-3 lists (`IndividualDrop*`), plus marked-ray deletion-fiber, Plücker
  reciprocity, Whitney-parity cone-failure, and reflex-coverage conservation identities
  (`MarkedRayFiber`, `PluckerReciprocity`, `ConeFailFiber`, `ReflexConservation`).
* `Rwd.Fiber.*`: JCT-free all-depth general planar fiber theorems via horizontal ray-casting on the
  periodic lift (`RayCast`, `PeriodicLift`, `UniversalDichotomy`, `NonSimpleFiber`,
  `SignedZeroSum`, `AdjacencyImplication`, `NearMaxFiber`).
* `Rwd.ThreeRay.*`: compensated paired insertion and fiber bounds (`ThreeRunExclusion`..`Bound`),
  exact convex-hull Spitzer law (`HullSpitzer`), complete unconditional depth-`≤ 3` three-ray
  closure (`Unbalanced`), polynomial unbalanced general-`k` closure (`GeneralK`, `GeneralKPoly`),
  triple sparsity (`TripleSparsity`), dominant-pair and multi-tiny-`C` exact closures
  (`DominantPair*`, `ConeDominantPair`, `MultiTinyC*`), unified master closure (`Synthesis`),
  `K`-free `n^{1/3} (log n)^{2/3}` closure (`UpperBoundedPolyBand`), hexagonal order (`HexOrder`),
  circular arc duality (`CircleCount`), discrete Karamata / giant-`C` tournament
  (`GiantCTournament`), and general adjacent-split, minimum-step sandwich, run-slot, circle-arc
  Vandermonde, and 1D `3H` extremum-locking tools (`AdjacentSplit`, `MinStepSandwich`, `RunSlot`,
  `CircleArc`, `XRay3H`).
* `Rwd.ConicalTail.*`: subpermutation disintegration, cut-and-insert size-bias coupling, heavy-core
  robust-triple closure (`DeterministicMarkovCore*`, `ThreeConeHeavyCore`), cone-gap and
  cone-complement multi-gap/sub-gap bounds (`ConeGap*`, `ConeComplement*`), exact `x`-separated
  triple decomposition and sparse-cone dichotomy (`PosStepRank*`, `StrictTripleExactDecomp`,
  `SparseConeDichotomy`, `XSparseConeFilteredTail`), parameter-free linear-`K` conical-tail closure
  (`GeneralConicalTailLinear`), and `K`-free lower-bound-free `n^{1/3} (log n)^{2/3}` upper-bounded
  and outlier-tolerant 3-cone closures (`ThreeConeUpperBoundedLinear`, `ThreeConeOutlierLinear`).
* `Rwd.GiantStep.*`: general-weight giant-step 3-ray crossing dichotomy, small-`δ` involution,
  First-Gap Non-Empty IVT linear end-spill (`PolylogBand`), and unconditional all-depth full-`δ`
  closure for all `3 ≤ d ≤ n / 3` and bounded-spread weights (`AllDepth`).
* `Rwd.MainConjectureReduction`: consolidated `x`-separated general-position structural reduction
  of `MainConjecture` (`mainConjecture_iff_gp_xsep_no_sharp_conicalTail`).
-/
