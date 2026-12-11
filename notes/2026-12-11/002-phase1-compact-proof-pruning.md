# Phase 1: Compact Ray-Winding Proof and Pruned Lean Trunk

Following the initial Lean 4 settlement of `Rwd.MainConjecture` in commit `2341f69`
([001](001-main-conjecture-positive-bracketing.md)), Phase 1 pruned superseded partial
upper-bound modules and simplified the formal proof to a self-contained, purely algebraic
Lean 4 library while preserving the audited core and maximizer-characterization tools.

## Size Reduction

| Metric | Initial Settlement (`2341f69`) | Phase 1 Pruned |
|---|---:|---:|
| Lean files (including `Rwd.lean`) | 152 | 17 |
| Total Lean lines | 176,650 | 8,510 |
| Four frozen audited core files | 1,718 | 1,718 |
| Main proof spine (above core) | 8,962 (incl. `Umlaufsatz` deps) | 3,977 |
| Five maximizer-support modules | 18,354 | 2,782 |

## Proof Simplifications

1. **Turning-angle-free ray-winding dissection (`MainLie/{Polygon,Ray,DissectionSupport,Dissection}`).**
   Replaced the 7,208-line `Rwd/Umlaufsatz/` stack (`Complex.Arg`, `Real.pi`, `turningSum`)
   with direct signed half-open ray-crossing counts (`segCross0`, `triWind`, `polygonWind`).
   At a lexicographically minimal vertex `v_0` with positive corner determinant, either a
   maximal-`baryA` interior vertex splits `P` along a diagonal into two strictly smaller
   polygons inheriting `v_0`, or the empty ear `Q` is cut off. If `Q` reversed orientation,
   strong induction on `Q.reverse` yields a positive bracketing whose top triangle forces
   positive winding at a near-chord probe inside the empty ear, contradicting zero winding
   transported from `v_0`.
2. **Characteristic-2 Lie-bracket Jacobi-comb bound (`MainLie/Tree`).**
   Unified `Tree`, `Score`, and `Shuffle` (761 lines) into a single 545-line module:
   evaluate positive trees as iterated commutators in `MonoidAlgebra (ZMod 2) (FreeMonoid α)`,
   show linear independence from the strict signed-area leader `score`, and expand via Jacobi
   into the `(m - 1)!` right-combs anchored at label `0`.
3. **Public equality and strictness hooks (`MainLie/Main`).**
   Exported `RootedSimple`, `treatProb_eq_rootedSimple`, `card_rootedSimple_le`,
   `treatProb_le_positiveCount`, `treatProb_lt_of_positiveCount_lt`,
   `treatProb_eq_target_iff`, `goodTail_of_isSimpleWalk`, and
   `Rwd.mainConjecture : Rwd.MainConjecture`.

## Retained Modules (17 Files, 8,510 Lines)

- **Audited core (byte-for-byte unchanged, 1,718L):** `Rwd/{Basic,Equivalences,Symmetries,Conjecture}.lean`.
- **Main proof spine (3,977L):** `Rwd/MainLie/{Tree,Cycle,Polygon,Ray,DissectionSupport,Dissection,Main}.lean`.
- **Maximizer-support infrastructure (2,782L):**
  - `Rwd/HalfPlane.lean`: `HasOpenHalfPlane`, `HasClosedHalfPlane`, `conjecturedList_hasOpenHalfPlane`,
    `treatProb_eq_of_openHalfPlane_generic`, `treatProb_eq_zero_of_collinear`,
    `treatProb_le_one_sub_two_div_of_opposite`, `not_isSimpleWalk_of_twoChain_cross`.
  - `Rwd/DepthTwo.lean`: `exists_pos_isSimpleWalk_of_close`, `exists_pos_treatProb_le_of_close`, `HasClosedDepthTwo`.
  - `Rwd/SmallCases.lean`: `IsAlternatingFive`, `exists_relabel_isAlternatingFive`,
    `not_isSimpleWalk_pentagram`, `not_isSimpleWalk_fig8`, `depthTwoPentagon`,
    `not_hasClosedHalfPlane_depthTwoPentagon`, `treatProb_depthTwoPentagon`.
  - `Rwd/HighDepth.lean`: `HasClosedDepth` (with monotonicity, depth-1/2 characterizations,
    relabeling/`GL₂(ℝ)` invariance) and `IsBadTriple`, `IsBadTripleOrder`,
    `not_isSimpleWalk_of_isBadTripleOrder`.
  - `Rwd/LowDepth.lean`: `IsGeneralPosition`, `exists_perturb_openDepth_generalPosition`.
- **Root import (33L):** `Rwd.lean` publicly imports all 16 submodules.

## Local Verification

- **Clean rebuild:** `lake clean rwd && lake -q --wfail build` passed with exit code `0` and zero warnings (1m52s).
- **Standalone kernel & exhaustive axiom audit:** verified `Rwd.mainConjecture : Rwd.MainConjecture`
  (`∀ n ≥ 3, Rwd.maxTreatProb n = 2 / ((n : ℝ) - 1)`) and audited all **335 named theorems**
  (**1,417 total constants**) across all 17 `Rwd` modules via `Lean.collectAxioms`; all depend
  solely on `[propext, Classical.choice, Quot.sound]`.
- **Protected & style checks:** `Rwd/{Basic,Equivalences,Symmetries,Conjecture}.lean`,
  `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `paper/rwd.tex`, `README.md`,
  `AGENTS.md`, `audits/README.md`, and `scripts/check.py` remain byte-for-byte unchanged;
  zero lines exceed 100 characters; zero `sorry`/`axiom`/`native_decide`/linter overrides.
- **Next (Phase 2):** synchronize `paper/rwd.tex`, `README.md`, `AGENTS.md`, and `scripts/check.py`
  with the pruned 17-file Lean library.
