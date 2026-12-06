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
public import Rwd.ThreeRay.HullSpitzer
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
* `Rwd.MinimaxSpitzer`: finite two-dimensional minimax Spitzer identity (multiset and
  threshold-count forms) for arbitrary labeled vectors in `ℝ²`, via upper concave hull cycle
  decomposition at the leftmost minimizing direction and Lipschitz continuity transfer.
* `Rwd.CenteredBridge`: centered-bridge persistence estimate `C(B₀, c₀, γ) (1 + log K)^4 / |G|`
  via minimax Spitzer transfer to the independent cycle model, leftmost-feasible adaptive-direction
  bound, deterministic slot-swap Littlewood--Offord anti-concentration, size-biased good-pair lower
  tail, and finite cycle MGF / exact factorial-moment Bonferroni truncation.
* `Rwd.ProtectedCorner`: tagged word assembly with exact `e!` fibers, uniform independent
  residual assignment law (`1 / (k (k - 1)^2)`), exposure-to-persistence reduction for the
  centered, negated residual bridge, and conditional `O((1 + log k)^4 / r)` bounds on each half
  and the full cone (including `r = 1`).
* `Rwd.TwoThirdsAssembly`: five-term optimization to `O(n^{-2/3} (1 + log n)^3)`, harmonic
  pair-rank summation for the adjacent-empty and unflagged two-nonempty-neighbor branches, and
  affine-coordinate 1D-IVT corner-rectangle capture.
* `Rwd.TwoThirdsTails`: flagged-flank `O(h/n)` bound via `UniqueCut`, stars-and-bars empty-gap
  `1/n^2` tail bound, captured nonempty-word obstruction, and size-bias 2-swap coupling
  `P(X = 0) ≤ exp(-D/8)`.
* `Rwd.AngularAlternative`: direct disjoint-triple bound (`B ≤ 3 n^2 log n` when `p(s) > 1/n`),
  `k = d + 2t` core/tail slope partition, boundary rays `b₀, b₁`, and marked-interval triple bound
  `|J| * t * (n - d - t) ≤ B`, and the angular-sweep supporting-chord vs. protected-corner
  dichotomy (`treatProb_le_supportingChord_add_two_protectedCorner`).
* `Rwd.CoreTailDisintegration`: exact cyclic-shift and `β`-averaged weak-composition
  disintegration (`sum_comp_tail_assemblePerm_eq`), size-bias nonempty-capture bound
  (`card_simple_assemblePerm_le_exp`), projection-rank flagging (`flaggedCoreSet`), and the
  retained-multiset conditional protected-corner bound (`card_unflaggedProtected_assemblePerm_le`).
* `Rwd.TwoThirds`: unconditional `O(n^(-2/3) (1 + log n)^3)` upper bound for all `n ≥ 3`
  (`maxTreatProb_le_two_thirds`, `StepList.treatProb_le_two_thirds`).
* `Rwd.ThreeRunExclusion`: normalized three-insertion geometric exclusion via 1D-IVT
  first- and last-height crossings, cyclic shift and traversal-reversal/reflection
  invariance (`not_both_isSimpleWalk_threeInsert`), and the swap-involution per-pair and
  per-fiber three-run bounds (`card_simple_threeInsert_pair_le_six`,
  `sum_card_simple_threeInsert_le`).
* `Rwd.ThreeRayCombinatorics`: exact cyclic run-count moments (`sum_runCount_eq`,
  `sum_runCount_mul_sub_one_eq`, `card_runCount_eq_one`), compensated and separated quadratic
  negativity (`compensatedQuad_neg`, `compensatedQuad_3_19_corrected`, `separatedQuad_neg`),
  interleaving sum identity, and fixed-ray generic perturbation (`exists_generic_threeRay_close`).
* `Rwd.ThreeRayTwoRun`: two-run paired geometric exclusion and per-fiber two-run bound
  (`sum_card_simple_twoInsert_le`, Theorem B).
* `Rwd.ThreeRayUnimodal`: unimodal per-pair bound (`card_simple_threeInsert_pair_le_unimodal`)
  and same-ray 3-rotation identity (`sum_unimodalPairBound_sameRay`, Theorem D).
* `Rwd.PolygonTurning`, `Rwd.PolygonUmlaufsatz`, `Rwd.UmlaufsatzEarCut`,
  `Rwd.UmlaufsatzDiagSplit`, `Rwd.UmlaufsatzInduction`, `Rwd.UmlaufsatzMain`: elementary discrete
  Hopf Umlaufsatz (`SimplePoly.turningSum_eq_pm_two_pi`).
* `Rwd.ThreeRayTheoremA`: three-ray extremum and turning-parity theorem (`threeRay_theoremA`,
  Theorem A).
* `Rwd.ThreeRayFiber`, `Rwd.ThreeRayFiberBounds`, `Rwd.ThreeRayFiberThreeRun`,
  `Rwd.ThreeRayUnimodalFiber`: rooting identity (`card_simple_mul_eq_rooted`), fiber partition
  (`card_rooted_eq_sum_fibers`), per-fiber bounds for `r = 1, 2, 3` (`card_fiberR1_le`,
  `card_fiberR2_le`, `card_fiberR3_le`), and the `k = 1` unimodal fiber sum bound
  (`sum_card_fiberR3_unimodal_le`).
* `Rwd.ThreeRayBound`: full Theorem E(1) (`threeRay_treatProb_le`, `threeRay_stepList_treatProb_le`)
  for all three-ray populations `(3, nB, nC)` with `3 ≤ min nB nC` and
  `max nB nC ≤ 7 * min nB nC - 2` (including `(3, 19)` and arbitrary positive step lengths with
  ties), and Theorem E(2) (`threeRay_threeRunProb_le`) for `3 ≤ nB ≤ nC ≤ 7 * nB - 6`.
-/
