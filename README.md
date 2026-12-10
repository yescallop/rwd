# The Problem of the Randomly Walked Dog

A mathematical formalization (in LaTeX and Lean 4 + Mathlib) of the **Problem of the Randomly Walked Dog**.

## Informal Problem

A person walks their dog every day. Before a walk, the dog is asked for a list of $n$ steps, each being a positive distance with a direction. They start from home and repeat the following process $n$ times: (1) pick a random step from the list; (2) walk the step in a straight line; (3) drop the step from the list. When all steps are done, they should be back home. The dog earns a treat if they visited home exactly twice and all other points on their continuous path exactly once.

For fixed $n \ge 3$, find a list of $n$ steps that maximizes the probability of earning a treat.

*Formalization note:* As detailed in `paper/rwd.tex` (§1) and independently audited in [audits/README.md](audits/README.md), the walk takes place in $\mathbb{R}^2$ with home at $(0, 0)$, steps are drawn uniformly by list entry (allowing duplicate vectors), returning home is enforced by $\sum_{i=1}^n s_i = 0$, and departure and final arrival count as the two visits to home.

### Conjecture

For every integer $n \ge 3$, the maximum probability of earning a treat is $2/(n-1)$, achievable by the list of steps $(s_1, s_2, \dots, s_n)$ where $s_1 = (2-n, 0)$, $s_2 = (0, 2-n)$, and $s_i = (1, 1)$ for all $3 \le i \le n$.

---

## Repository Structure

The repository is structured as a Lean 4 / Lake project at the root (for first-class VS Code Lean 4 extension and Lake dependency support) alongside the companion LaTeX paper in `paper/`:

```text
.
├── .github/
│   └── PULL_REQUEST_TEMPLATE.md # Trunk vs. exploration PR checklist
├── AGENTS.md              # Concise guide and conventions for AI agents and contributors
├── README.md              # Project overview and build instructions
├── LICENSE                # Apache 2.0 license
├── .gitignore             # Ignores for Lean/Lake, LaTeX aux files, Python caches, editors
├── lean-toolchain         # Pinned Lean 4 toolchain matching Mathlib (v4.37.0-rc1)
├── lakefile.toml          # Lake configuration with Mathlib dependency and linters
├── lake-manifest.json     # Locked dependency revisions
├── Rwd.lean               # Root Lean library importing all modules
├── Rwd/
│   ├── Basic.lean         # Step lists, continuous walks, simplicity, treat probability
│   ├── Equivalences.lean  # Equivalent characterizations of simplicity & collinear consecutive steps
│   ├── Symmetries.lean    # Relabeling, GL₂(ℝ), and dihedral Dₙ invariances & quotients
│   ├── Conjecture.lean    # Maximum attainment, MainConjecture, 2/(n-1) lower bound
│   ├── HalfPlane.lean     # All-n upper bounds, half-plane cone, two-chain crossing lemma
│   ├── DepthTwo.lean      # Openness, lower semicontinuity, and closed Tukey-depth-2 bound
│   ├── SmallCases.lean    # Confirmations for n = 3..6, n ≥ 7 reduction, depth-2 maximizer
│   ├── HighDepth.lean     # General Tukey depth, 3-step crossings, swap coupling, d ≥ 4√(n ln n)
│   ├── Seven.lean         # Exact p*(7) = 1/3 without turning numbers, n ≥ 8 reduction
│   ├── Eight.lean         # Exact p*(8) = 2/7 without turning numbers, n ≥ 9 band reduction
│   ├── LowDepth.lean      # Supporting chords, gap-swap, O_d(1/n), triple contraction, 80(1+ln n)/√n
│   ├── RangeRetaining.lean # Range-retaining triple contraction & triple-rich exact 2/(n-1) threshold
│   ├── UniqueCut.lean     # Exposure-free unique-cut lemma & polygonal-block corollary
│   ├── MainConjectureReduction.lean # Consolidated x-separated general-position structural reduction
│   ├── TwoThirds/         # Unconditional O(n^(-2/3) (1 + log n)^2) upper bound & tools (17 modules)
│   ├── Umlaufsatz/        # Discrete Hopf Umlaufsatz & turning-number clique dichotomy (7 modules)
│   ├── DepthThree/        # (n - 3)-parallel, tall-rise, individual-drop, & fiber closures (18 modules)
│   ├── Fiber/             # JCT-free all-depth general planar fiber theorems (7 modules)
│   ├── ThreeRay/          # Depth-<=3, unbalanced, dominant-pair, polyband, & 3H tools (31 modules)
│   ├── ConicalTail/       # Heavy-core, linear-K conical-tail, & K-free n^(1/3) 3-cone closures (29 modules)
│   └── GiantStep/         # All-depth full-δ closure for bounded-spread giant-step 3-ray lists (12 modules)
├── paper/
│   └── rwd.tex            # Formalization paper with Lean blueprint-style references (PDF built locally)
├── audits/
│   └── README.md          # Independent audits of the Lean 4 problem statement vs. informal problem
├── notes/
│   ├── README.md          # Conventions for informal proofs, reviews, and scratch scripts
│   ├── FRONTIER.md        # Live proved frontier, open targets, dead ends, and research log
│   └── YYYY-MM-DD/        # Numbered research notes by date
└── scripts/
    └── check.py           # Automated gate: Lean/LaTeX/README sync, build, axioms, PDF check
```

## Formalization Status

Every formal definition, equivalence, invariance property, lemma, proposition, and theorem proved in `paper/rwd.tex` (Sections 2–6, along with abstract reparametrization invariance in Remark 2.4, the collinear-step lemmas of Remark 2.6, the `n ∈ {1, 2}` cases of Remark 3.2, and the `GL₂(ℝ)`-orbit of Remark 4.3) is machine-checked in Lean 4 with **zero `sorry`s**, **zero custom axioms**, and **zero warnings** under Mathlib's standard linter set (`weak.linter.mathlibStandardSet = true`). The open conjecture itself is stated as the `Prop` `Rwd.MainConjecture` and formally reduced in `Rwd.MainConjectureReduction` to `x`-separated general-position lists with `n ≥ 9`, exact closed depth `3 ≤ d ≤ ⌊4 √(n ln n)⌋`, sparse triples, and no heavy-core, conical-tail, or `K`-free `n^(1/3) (ln n)^(2/3)` three-cone obstructions. Alongside `p*(n) ≤ C n^(-2/3) (1 + ln n)^2` (`Rwd.TwoThirds.CenteredBridgeCube`) and fixed-depth `O_d(1/n)` (`Rwd.LowDepth`), the exact bound `2/(n-1)` is verified for all depth-`≤ 3` three-ray lists, polynomial unbalanced and dominant-pair three-ray families (`Rwd.ThreeRay.Synthesis`), all `(n - 3)`-parallel lists (`Rwd.DepthThree.ParallelUGeneral`), all-`n` arbitrary-direction tall-rise and individual-drop depth-3 lists (`Rwd.DepthThree.TallRises`, `Rwd.DepthThree.IndividualDrop`), all-depth bounded-spread giant-step three-ray lists (`Rwd.GiantStep.AllDepth`), and heavy-core / conical-tail / `K`-free `n^(1/3) (ln n)^(2/3)` three-cone partitions (`Rwd.ConicalTail.*`), accompanied by a JCT-free all-depth planar fiber tower (`Rwd.Fiber.*`) and structural reduction toolkits.

| Module | Key Declarations (under `Rwd.*`) | Paper Reference | Status |
| :--- | :--- | :--- | :--- |
| `Rwd.Basic` | `Plane`, `StepList`, `StepList.waypoint`, `StepList.walk`, `StepList.continuous_walk`, `StepList.preimageInWalk`, `StepList.IsSimpleWalk`, `StepList.treatProb`, `StepList.isSimpleWalk_iff_reparam`, `maxTreatProb` | Definitions 2.1–2.3, Remark 2.4 (reparam. inv.), Problem 2.7 (definition) | Verified |
| `Rwd.Equivalences` | `StepList.isSimpleWalk_iff_injOn_Ico`, `StepList.isSimpleWalk_iff_isEmbedding_circleWalk`, `StepList.isSimpleWalk_iff_pairwise_disjoint_halfOpen`, `StepList.isSimpleWalk_iff_closedStepSeg_inter`, `StepList.closedStepSeg_inter_of_pos_smul_adj`, `StepList.disjoint_halfOpenStepSeg_of_pos_smul_adj`, `StepList.not_isSimpleWalk_of_opposite_adj` | Proposition 2.5, Remark 2.6 | Verified |
| `Rwd.Symmetries` | `StepList.treatProb_relabel`, `StepList.treatProb_mapLinear`, `dihedralSubgroup`, `StepList.isSimpleWalk_comp_dihedral`, `card_dihedralSubgroup`, `StepList.card_cyclicOrdering`, `StepList.treatProb_eq_cyclicOrdering_ratio`, `StepList.isEmpty_one`, `StepList.treatProb_two_eq_zero` | Proposition 3.1, Remark 3.2 (`n = 1, 2`) | Verified |
| `Rwd.Conjecture` | `conjecturedList`, `isSimpleWalk_conjecturedList_iff`, `treatProb_conjecturedList`, `isGreatest_maxTreatProb`, `two_div_sub_one_le_maxTreatProb`, `mainConjecture_iff_forall_le`, `mainConjecture_iff_conjecturedList`, `treatProb_linear_equiv_conjecturedList` | Problem 2.7 (attainment), Proposition 4.2, Remark 4.3 (linear orbit) | Verified |
| `Rwd.Conjecture` | `MainConjecture` | Conjecture 4.1 | Open (stated) |
| `Rwd.HalfPlane` | `StepList.treatProb_eq_zero_of_collinear`, `StepList.treatProb_le_one_sub_two_div_of_opposite`, `StepList.HasClosedHalfPlane`, `StepList.treatProb_le_of_closedHalfPlane`, `conjecturedList_hasOpenHalfPlane`, `mainConjecture_iff_not_hasClosedHalfPlane`, `StepList.HasOpenHalfPlane`, `StepList.treatProb_eq_of_openHalfPlane_generic`, `StepList.not_isSimpleWalk_of_twoChain_cross` | Proposition 5.1, Theorems 5.2–5.3, Lemma 5.4 | Verified |
| `Rwd.DepthTwo` | `StepList.exists_pos_isSimpleWalk_of_close`, `StepList.exists_pos_treatProb_le_of_close`, `StepList.HasClosedDepthTwo`, `StepList.HasClosedHalfPlane.hasClosedDepthTwo`, `StepList.hasClosedDepthTwo_relabel`, `StepList.hasClosedDepthTwo_mapLinear`, `StepList.treatProb_le_of_closedDepthTwo`, `mainConjecture_iff_not_hasClosedDepthTwo` | Proposition 5.7, Theorem 5.8 | Verified |
| `Rwd.SmallCases` | `maxTreatProb_three`, `exists_not_isSimpleWalk_four`, `treatProb_four_le`, `maxTreatProb_four`, `StepList.IsAlternatingFive`, `pentagramPerm`, `fig8Perm`, `not_isSimpleWalk_pentagram`, `not_isSimpleWalk_fig8`, `exists_relabel_isAlternatingFive`, `treatProb_five_le`, `maxTreatProb_five`, `mainConjecture_iff_ge_six_and_not_hasClosedHalfPlane`, `StepList.not_hasClosedHalfPlane_of_isAlternatingFive`, `depthTwoPentagon`, `not_hasClosedHalfPlane_depthTwoPentagon`, `treatProb_depthTwoPentagon`, `treatProb_six_le`, `maxTreatProb_six`, `mainConjecture_iff_ge_seven_and_not_hasClosedDepthTwo` | Proposition 4.4, Theorem 5.5, Proposition 5.6, Theorem 5.9 | Verified |
| `Rwd.HighDepth` | `StepList.HasClosedDepth`, `StepList.HasClosedDepth.mono`, `StepList.not_hasClosedDepth_zero`, `StepList.hasClosedDepth_one_iff`, `StepList.hasClosedDepth_two_iff`, `StepList.hasClosedDepth_relabel`, `StepList.hasClosedDepth_mapLinear`, `StepList.card_pos_det2_ge_of_not_hasClosedDepth`, `StepList.IsBadTriple`, `StepList.IsBadTripleOrder`, `StepList.not_isSimpleWalk_of_isBadTripleOrder`, `StepList.six_mul_card_badTriples_ge`, `StepList.sum_two_thirds_pow_badBlockCount_le`, `StepList.treatProb_le_of_highDepth`, `StepList.treatProb_le_exp_of_linearDepth`, `StepList.treatProb_le_two_div_of_highDepth` | Definition 6.1, Lemma 6.2, Theorem 6.3 | Verified |
| `Rwd.Seven` | `StepList.not_isSimpleWalk_of_monotoneBimodal`, `StepList.IsAlternatingSeven`, `exists_relabel_isAlternatingSeven`, `treatProb_seven_le`, `maxTreatProb_seven`, `mainConjecture_iff_ge_eight_and_not_hasClosedDepthTwo`, `mainConjecture_iff_intermediate_depth` | Lemma 6.4, Theorem 6.5 | Verified |
| `Rwd.Eight` | `StepList.not_isSimpleWalk_of_cornerRectangle4`, `StepList.not_isSimpleWalk_of_fourExtremum`, `StepList.detPosEightA`, `StepList.detPosEightB`, `StepList.IsChirotopeEightA`, `StepList.IsChirotopeEightB`, `exists_relabel_isChirotopeEight`, `treatProb_eight_le`, `maxTreatProb_eight`, `mainConjecture_iff_ge_nine_and_not_hasClosedDepthTwo`, `mainConjecture_iff_ge_nine_intermediate_depth` | Lemma 6.6, Theorem 6.7 | Verified |
| `Rwd.LowDepth` | `harmonicSum`, `harmonicSum_nonneg`, `harmonicSum_mono`, `harmonicSum_le_one_add_log`, `StepList.IsGeneralPosition`, `StepList.exists_perturb_openDepth_generalPosition`, `StepList.not_isSimpleWalk_of_top_bot_left`, `StepList.exists_supporting_chord_marked_ends`, `StepList.exists_supporting_chord_marked_ends_hull`, `StepList.HasMarkedSupportingChord`, `StepList.card_hasMarkedSupportingChord_le`, `StepList.exists_orient_exposed_turn`, `prefixSum`, `card_negative_cyclic_roots_le_one`, `card_markedEnds_negRoot_le`, `StepList.treatProb_le_of_closedDepth`, `StepList.treatProb_le_fixedDepth`, `StepList.treatProb_le_uniform`, `maxTreatProb_le_uniform`, `tendsto_maxTreatProb_zero` | Lemmas 6.8–6.9, Theorems 6.10–6.11 | Verified |
| `Rwd.RangeRetaining` | `StepList.IsStrictEnclosingTriple`, `StepList.strictEnclosingTripleCount`, `StepList.HasMarkedSupportingChordMass`, `StepList.card_hasMarkedSupportingChordMass_le`, `StepList.treatProb_le_rangeRetaining`, `StepList.treatProb_le_two_div_of_strictEnclosingTriples` | Theorem 6.12 | Verified |
| `Rwd.UniqueCut` | `InOpenCone`, `insertStepPerm`, `StepList.remPrefix`, `StepList.HasDistinctCutAbscissas`, `StepList.IsGeneralPosition.hasDistinctCutAbscissas`, `StepList.IsGoodPosCut`, `StepList.IsGoodNegCut`, `StepList.IsGoodCut`, `StepList.nonsupporting_cut_abscissa_lt`, `StepList.unique_pos_cut_of_ne_abscissa`, `StepList.unique_pos_cut`, `StepList.card_goodPosCut_le_one`, `StepList.unique_neg_cut_of_ne_abscissa`, `StepList.unique_neg_cut`, `StepList.card_goodNegCut_le_one`, `StepList.card_goodCut_le_two`, `StepList.unique_pos_block_cut`, `StepList.unique_neg_block_cut`, `StepList.card_goodPosBlockCut_le_one`, `StepList.card_goodNegBlockCut_le_one`, `StepList.card_goodBlockCut_le_two` | Lemma 6.13 | Verified |
| `Rwd.TwoThirds.MinimaxSpitzer` | `proj2D`, `permPrefixSum`, `wordMaxAt`, `minimaxWordMax`, `permCycle`, `permCycles`, `cycleSumAt`, `minimaxCycleSum`, `minimax_spitzer_multiset`, `minimax_spitzer_card_le`, `minimax_spitzer_card_lt` | Theorem 6.14 | Verified |
| `Rwd.TwoThirds.CenteredBridge` | `empiricalMean`, `centeredBlockVec`, `bridgePersistEvent`, `bridgePersistProb`, `cycleModelPersistProb`, `bridgePersistProb_eq_cycleModelPersistProb`, `bridgePersistProb_le_testedCycleBandProb`, `adaptive_direction_bound`, `adaptive_direction_bound_zero`, `adaptive_direction_bound_envelope`, `SlotPairing`, `IsSeparatedCore`, `single_cycle_coin_band_le`, `tested_cycles_good_persist_le`, `goodPair_lower_tail_le`, `testedCycles`, `testedTotalLen`, `expect_exp_testedTotalLen_div_le`, `expect_choose_testedCount_eq`, `expect_two_mul_q_pow_testedCount_le`, `centered_bridge_persistence` | Theorem 6.15 | Verified |
| `Rwd.TwoThirds.ProtectedCorner` | `TaggedWords`, `TaggedWords.assemblePerm`, `TaggedWords.card_fiber_assemblePerm`, `TaggedWords.pinnedAtZeroEquiv`, `TaggedWords.card_isPinned`, `ProtectedCorner.IsExposedAfter`, `ProtectedCorner.isExposedAfterHi_implies_bridgePersistEvent`, `ProtectedCorner.isExposedAfterLo_implies_bridgePersistEvent`, `ProtectedCorner.pinnedExposedHiProb_le`, `ProtectedCorner.pinnedExposedLoProb_le`, `ProtectedCorner.pinnedExposedProb_le` | Theorem 6.16 | Verified |
| `Rwd.TwoThirds.Assembly` | `five_term_to_log_cube`, `sum_pair_inv_rank_le`, `adjacent_empty_sum_le`, `unflagged_nonempty_sum_le`, `IsCapturedInRect`, `affineCoord`, `exists_captured_neighbor_of_isSimpleWalk` | Proposition 6.17 | Verified |
| `Rwd.TwoThirds.Tails` | `StepList.IsFlaggedIncomingCorner`, `StepList.IsFlaggedOutgoingCorner`, `StepList.card_flaggedIncomingCorner_le`, `StepList.card_flaggedOutgoingCorner_le`, `StepList.card_flaggedFlank_le`, `weakComp`, `zeroCount`, `card_weakComp`, `card_weakComp_many_zeros_le`, `weakComp_many_zeros_prob_le_inv_sq`, `not_isSimpleWalk_of_captured_nonempty_between`, `adjHitCount`, `adjMeanHits`, `prob_zero_hits_le_exp` | Proposition 6.18 | Verified |
| `Rwd.TwoThirds.AngularAlternative` | `StepList.badTripleCount`, `StepList.treatProb_le_exp_badTriples`, `StepList.card_badTriples_le_of_treatProb_gt_inv`, `StepList.negSlope`, `StepList.negRank`, `StepList.botTrim`, `StepList.tailSet`, `StepList.topTrim`, `StepList.coreSet`, `StepList.card_botTrim`, `StepList.card_topTrim`, `StepList.card_coreSet`, `StepList.exists_tailInterval_and_marked_triple_bound`, `StepList.IsProtectedExposedCorner`, `StepList.exists_markedSupportingChord_or_protectedCorner_of_ccw`, `StepList.exists_markedSupportingChord_or_protectedCorner`, `StepList.treatProb_le_supportingChord_add_two_protectedCorner` | Proposition 6.19 | Verified |
| `Rwd.TwoThirds.CoreTailDisintegration` | `card_filter_mul_eq_of_cyclic_inv`, `compPrefix`, `taggedWordsOfComp`, `emptyTags_card_taggedWordsOfComp`, `sum_comp_tail_assemblePerm_eq`, `taggedMeanCaptures`, `card_simple_assemblePerm_le_exp`, `card_isPinned_and_isExposedAfter_eq`, `projRank`, `projTopSet`, `flaggedCoreSet`, `card_flaggedCoreSet_le`, `card_unflaggedProtected_assemblePerm_le` | Proposition 6.20 | Verified |
| `Rwd.TwoThirds.Main` | `maxTreatProb_le_two_thirds`, `StepList.treatProb_le_two_thirds` | Theorem 6.21 | Verified |
| `Rwd.TwoThirds.ContractedChord`, `Rwd.TwoThirds.CenteredBridgeCube` | `StepList.prob_simple_hasMarkedSupportingChord_le_exp`, `StepList.prob_simple_hasMarkedSupportingChord_le_div`, `maxTreatProb_le_twoThirds_sevenThirds`, `StepList.treatProb_le_twoThirds_sevenThirds`, `adaptive_direction_bound_het`, `centered_bridge_persistence_cube`, `ProtectedCorner.pinnedExposedProb_le_cube`, `card_unflaggedProtected_assemblePerm_le_cube`, `maxTreatProb_le_twoThirds_logSq`, `StepList.treatProb_le_twoThirds_logSq` | Theorem 6.22 | Verified |
| `Rwd.ThreeRay.ThreeRunExclusion` | `gapHeight`, `threeInsertStepList`, `threeInsertPerm`, `not_both_isSimpleWalk_threeInsert_order1`, `reflectV`, `shiftResidual`, `revReflectResidual`, `isSimpleWalk_threeInsert_shift`, `isSimpleWalk_threeInsert_revReflect`, `not_both_isSimpleWalk_threeInsert`, `IsSimpleThreeInsertAssignment`, `card_simple_threeInsert_pair_le_six`, `sum_card_simple_threeInsert_le` | Theorem 6.23 | Verified |
| `Rwd.ThreeRay.Combinatorics` | `runCount`, `sum_runCount_eq`, `sum_runCount_mul_sub_one_eq`, `card_runCount_eq_one`, `compensatedQuad_neg`, `compensatedQuad_3_19_corrected`, `separatedQuad_neg`, `interleaving_sum_eq_twelve`, `IsGenericThreeRay`, `exists_generic_threeRay_close` | Proposition 6.24 | Verified |
| `Rwd.ThreeRay.TwoRun` | `twoInsertStepList`, `twoInsertPerm`, `IsSimpleTwoInsert`, `sum_card_simple_twoInsert_le` | Theorem 6.25 | Verified |
| `Rwd.ThreeRay.Unimodal` | `IsUnimodalResidual`, `unimodalPairBound`, `card_simple_threeInsert_pair_le_unimodal`, `interiorCutPairs`, `rayPrefixSum`, `sum_unimodalPairBound_sameRay` | Theorem 6.26 | Verified |
| `Rwd.Umlaufsatz.PolygonTurning`, `Rwd.Umlaufsatz.Main` | `SimplePoly.turningSum`, `SimplePoly.turningSum_eq_pm_two_pi` | Theorem 6.27 | Verified |
| `Rwd.ThreeRay.TheoremA` | `OnThreeRay`, `transCount`, `threeRay_theoremA` | Theorem 6.28 | Verified |
| `Rwd.ThreeRay.Fiber`, `Rwd.ThreeRay.FiberBounds`, `Rwd.ThreeRay.FiberThreeRun`, `Rwd.ThreeRay.UnimodalFiber` | `threeRayStepList`, `card_simple_mul_eq_rooted`, `fiberR`, `card_rooted_eq_sum_fibers`, `card_fiberR1_le`, `card_fiberR2_le`, `card_fiberR3_le`, `sum_card_fiberR3_unimodal_le` | Proposition 6.29 | Verified |
| `Rwd.ThreeRay.Bound` | `threeRay_treatProb_le_generic`, `threeRay_treatProb_le`, `threeRayThreeRunProb`, `threeRay_threeRunProb_le_generic`, `threeRay_threeRunProb_le`, `threeRay_stepList_treatProb_le` | Theorem 6.30 | Verified |
| `Rwd.ThreeRay.Unbalanced`, `Rwd.ThreeRay.GeneralKPoly`, `Rwd.ThreeRay.Synthesis`, `Rwd.ThreeRay.ConeDominantPair` | `threeRay_treatProb_le_unbalanced`, `threeRay_treatProb_le_all_normalized`, `threeRay_stepList_treatProb_le_all`, `threeRay_generalK_poly_treatProb_le_symm`, `threeRay_stepList_treatProb_le_master`, `threeRay_dominantPair_anyTwoRays_treatProb_le`, `threeRay_multiTinyC_anyTwoRays_treatProb_le`, `cone_dominantPair_treatProb_le` | Theorem 6.31 | Verified |
| `Rwd.DepthThree.ParallelUGeneral` | `treatProb_le_of_nSub3_parallel` | Theorem 6.32 | Verified |
| `Rwd.DepthThree.TallRises`, `Rwd.DepthThree.IndividualDrop` | `treatProb_le_of_three_descents_tall_rises`, `treatProb_le_of_three_descents_individual_drop` | Theorem 6.33 | Verified |
| `Rwd.GiantStep.GeneralClosure`, `Rwd.GiantStep.PolylogBand`, `Rwd.GiantStep.AllDepth` | `GiantStepGeneralClosure.generalGiantStep_treatProb_le_poly_band`, `GiantStepPolylogBand.generalGiantStep_treatProb_le_polylog_band`, `GiantStepAllDepth.generalGiantStep_treatProb_le_of_four_d_cube`, `GiantStepAllDepth.generalGiantStep_treatProb_le_all_depth` | Theorem 6.34 | Verified |
| `Rwd.ConicalTail.*`, `Rwd.ThreeRay.UpperBoundedPolyBand` | `ThreeConeHeavyCore.treatProb_le_two_div_of_threeCone_heavyCore`, `GeneralConicalTailLinear.treatProb_le_two_div_of_conicalTail_sharp`, `ThreeConeUpperBoundedLinear.treatProb_le_two_div_of_threeCone_upperBounded_linear`, `ThreeConeUpperBoundedLinear.treatProb_le_two_div_of_threeCone_upperBounded_polyBand`, `ThreeConeOutlierLinear.treatProb_le_two_div_of_threeCone_outlierTolerant_linear`, `ThreeConeOutlierLinear.treatProb_le_two_div_of_threeCone_outlierTolerant_polyBand`, `ThreeRayUpperBoundedPolyBand.treatProb_le_two_div_of_threeRay_upperBounded_linear`, `ThreeRayUpperBoundedPolyBand.treatProb_le_two_div_of_threeRay_upperBounded_polyBand` | Theorem 6.35 | Verified |
| `Rwd.MainConjectureReduction` | `StepList.exists_exact_closedDepth`, `exists_gp_xsep_exactDepth_ge`, `mainConjecture_iff_gp_xsep_no_sharp_conicalTail` | Theorem 6.36 | Verified |
| `Rwd.Umlaufsatz.TurningClique`, `Rwd.ThreeRay.HullSpitzer`, `Rwd.ThreeRay.CircleCount`, `Rwd.ThreeRay.GiantCTournament` | `StepList.card_simple_insertStepPerm_le_two_of_W_zero`, `StepList.expected_exposedVertexCount_eq`, `card_circleCount_add_complement_eq`, `sum_choose_sub_exceedLen_le` | Proposition 6.37 | Verified |
| `Rwd.Fiber.*` | `Fiber.fiber_card_le_and_dichotomy`, `Fiber.fiber_card_le_sub_two_of_not_isSimpleStretch`, `Fiber.isSimpleStretch_of_fiber_card_eq`, `Fiber.dist_m_sub_one_signed_sum_zero`, `Fiber.isSimpleStretch_of_adj_simple`, `Fiber.not_both_outer_stretches_fail` | Proposition 6.38 | Verified |
| `Rwd.DepthThree.*`, `Rwd.ThreeRay.*` | `DepthThree.fiber_delta_eq`, `DepthThree.treatProb_le_of_weighted_fiber_delta`, `DepthThree.treatProb_le_of_zero_orphans`, `DepthThree.plucker_adjacent_absorption_lt_one`, `DepthThree.prod_alphaL_cyc_eq_prod_alphaR_cyc`, `DepthThree.prod_alphaL_cyc_lt_one`, `DepthThree.card_coneFail_eq_one_add_two_mul`, `DepthThree.card_fiberSimpleGaps_le_sub_two_mul`, `DepthThree.treatProb_le_of_real_weighted_two_mul_mMinus`, `DepthThree.reflexCoverCount_insert_eq`, `DepthThree.sum_fiber_two_mul_reflexCover_eq`, `ThreeRay.mul_sum_adjSameRayCount_eq`, `ThreeRay.treatProb_le_of_sum_adjSameRay`, `ThreeRay.treatProb_le_of_sum_adjPairSubset`, `ThreeRay.not_isSimpleWalk_of_sandwich`, `ThreeRay.card_fiberSimpleGaps_eq_runSlot`, `ThreeRay.treatProb_le_of_runSlot_sum`, `ThreeRay.fullG_runSlot_le`, `ThreeRay.treatProb_le_of_circleArc_vandermonde`, `ThreeRay.ThreeRayList.triple_extremum_locking` | Proposition 6.39 | Verified |
| `Rwd.TwoThirds.*` | `nonempty_harmonic_sum_le`, `supportingChord_flank_lt`, `dyadic_slope_shell_split`, `card_isStrictPosWalk_le_factorial`, `card_strictPosPrefix_le_factorial_div`, `exists_incident_nonpos_dot_of_cw_dualMax`, `nonpos_dot_of_cw_supporting_edge`, `mul_card_strictNegWalk_filter_eq`, `card_isStrictNegWalk_eq_factorial`, `exists_halfPlane_deep_subset_pos`, `card_strictPosProj_le_factorial_div`, `quadForm_ge_quarter_mul_card`, `card_blocks_avoiding_cut_ge` | Proposition 6.40 | Verified |

### Lean–LaTeX Cross-Referencing

`paper/rwd.tex` follows the Lean community blueprint convention (`\lean{...}`, `\leanok`, `\uses{...}`):

- Each definition, proposition, remark, problem, and conjecture carries `\lean{...}` listing its exact Lean declaration(s) and `\uses{...}` recording its dependencies.
- Items whose listed Lean declarations are verified without `sorry` carry `\leanok`; the open conjecture (`Conjecture 4.1`) carries `\lean{Rwd.MainConjecture}` without `\leanok`.
- The macros are defined via `\providecommand`, so `paper/rwd.tex` compiles cleanly with standard `pdflatex` while remaining compatible with `leanblueprint` / `plasTeX`.

---

## Building the Project

### Lean 4 Formalization

1. **Install `elan` (Lean version manager)** if not already installed:
   ```bash
   curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
   source "$HOME/.elan/env"
   ```
2. **Fetch the precompiled Mathlib cache** (avoids compiling Mathlib from source):
   ```bash
   lake exe cache get
   ```
3. **Build and verify all Lean modules**:
   ```bash
   lake build
   ```

### Reusing a published Lean build

For a new Linux x86-64 research session, check out the exact baseline commit,
install its pinned toolchain, then run:

```bash
lake -q exe cache get
bash scripts/restore_lean_cache.sh
```

The restore script downloads the project build from the `snapshot-<commit>`
prerelease, verifies its SHA-256 checksum, and checks that Lake can use it without
a rebuild. If the cache is unavailable or stale, run `lake -q --wfail build`.
Run the full verification gate after making changes.

To prepare or publish a snapshot from a current local Linux x86-64 build,
run one of the following commands:

```bash
bash scripts/publish_snapshot.sh --prepare /tmp/rwd-snapshot
bash scripts/publish_snapshot.sh --publish
```

Both commands run the full verification gate. The archive includes build
artifacts for tracked Lean modules, and the PDF comes from the paper check.
For `--publish`, first push the commit and authenticate with GitHub CLI
and Git. The script publishes the archive, its SHA-256 digest, and
`rwd.pdf` as a prerelease tagged `snapshot-<full commit SHA>`.

### LaTeX Paper

Requires a standard TeX Live installation (`pdflatex` with `amsmath`, `amssymb`, `amsthm`, `mathtools`, `geometry`, `enumitem`, `xcolor`, `booktabs`, `xltabular`, `tikz`, `hyperref`, `cleveref`, `lmodern`, `microtype`):

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error rwd.tex
pdflatex -interaction=nonstopmode -halt-on-error rwd.tex
```

### Automated Verification

Run the full verification gate (1-to-1 Lean/LaTeX/README sync, pure ASCII & line-length hygiene, `lake -q --wfail build`, kernel `#print axioms` audit on all paper declarations, and clean `pdflatex` compilation):

```bash
python3 scripts/check.py
```

For ongoing mathematical exploration, open targets, and known barriers/dead ends, see [notes/FRONTIER.md](notes/FRONTIER.md) and [AGENTS.md](AGENTS.md).

---

## Credits

The Lean 4 formalization, mathematical proofs, problem-statement audits, and companion LaTeX paper in this repository were developed with the assistance of **Claude Opus 5.5**, **Gemini 4 Carbon**, **Gemini 4 Neon**, **GPT-6.1 Sol**, **GPT-6.2 Astra**, and **GPT-6.2 Sol**.
