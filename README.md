# The Problem of the Randomly Walked Dog

A mathematical formalization (in LaTeX and Lean 4 + Mathlib) of the **Problem of the Randomly Walked Dog**.

## Informal Problem

A person walks their dog every day. Before a walk, the dog is asked for a list of $n$ steps, each being a positive distance with a direction. They start from home and repeat the following process $n$ times: (1) pick a random step from the list; (2) walk the step in a straight line; (3) drop the step from the list. When all steps are done, they should be back home. The dog earns a treat if they visited home exactly twice and all other points on their continuous path exactly once.

For fixed $n \ge 3$, find a list of $n$ steps that maximizes the probability of earning a treat.

*Formalization note:* As detailed in `paper/rwd.tex` (§1) and independently audited in [audits/README.md](audits/README.md), the walk takes place in $\mathbb{R}^2$ with home at $(0, 0)$, steps are drawn uniformly by list entry (allowing duplicate vectors), returning home is enforced by $\sum_{i=1}^n s_i = 0$, and departure and final arrival count as the two visits to home.

### Conjecture

For every integer $n \ge 3$, the maximum probability of earning a treat is $2/(n-1)$, achievable by the list of steps $(s_1, s_2, \dots, s_n)$ where $s_1 = (2-n, 0)$, $s_2 = (0, 2-n)$, and $s_i = (1, 1)$ for all $3 \le i \le n$.

---

**Solved.** Lean proves that the maximum treat probability is $2/(n-1)$
for every $n \ge 3$. Download the [latest verified PDF](https://github.com/yescallop/rwd/releases/latest/download/rwd.pdf)
or see [Formalization Status](#formalization-status) for the theorem and proof outline.

## Repository Structure

The Lean library contains 17 files: the root module and 16 submodules.
The companion manuscript, audits, and dated research notes are separate.

```text
.
├── .github/
│   ├── PULL_REQUEST_TEMPLATE.md
│   └── workflows/lean_action_ci.yml
├── AGENTS.md                  # Contributor guide
├── README.md
├── LICENSE                    # Apache 2.0
├── .gitignore
├── lean-toolchain             # Lean 4 v4.37.0-rc1
├── lakefile.toml
├── lake-manifest.json         # Locked dependency revisions
├── Rwd.lean                   # Publicly imports all 16 submodules
├── Rwd/
│   ├── Basic.lean             # Step lists, walks, simplicity, and probability
│   ├── Conjecture.lean        # Audited statement, attainment, and sharp example
│   ├── DepthTwo.lean          # Openness and the depth-two predicate
│   ├── Equivalences.lean      # Equivalent descriptions of simplicity
│   ├── HalfPlane.lean         # Half-plane maximizers and crossing tests
│   ├── HighDepth.lean         # Closed depth and bad-triple crossing test
│   ├── LowDepth.lean          # General position and perturbation
│   ├── MainLie/
│   │   ├── Cycle.lean         # Positive bracketings and gluing along a chord
│   │   ├── Dissection.lean    # Positive dissection of simple polygons
│   │   ├── DissectionSupport.lean # Edge runs and ear orientation by winding
│   │   ├── Main.lean          # Rooted counts, strictness tests, and main theorem
│   │   ├── Polygon.lean       # Simple polygons, ears, and diagonal cuts
│   │   ├── Ray.lean           # Signed ray crossings
│   │   └── Tree.lean          # Area leaders and the Jacobi-comb count
│   ├── SmallCases.lean        # Five-step crossing tests and a pentagon maximizer
│   └── Symmetries.lean        # Relabeling, linear maps, and dihedral invariance
├── paper/
│   └── rwd.tex                # Companion paper with Lean references
├── audits/
│   └── README.md              # Index of independent problem-statement audits
├── notes/
│   ├── README.md              # Research notes and dated log index
│   ├── FRONTIER.md            # Maximizer characterization and historical links
│   └── YYYY-MM-DD/            # Dated research notes
└── scripts/
    ├── check.py               # Full verification gate
    ├── publish_snapshot.sh
    └── restore_lean_cache.sh
```

## Formalization Status

The original proposition `Rwd.MainConjecture` is proved as
[`Rwd.mainConjecture`](Rwd/MainLie/Main.lean). It applies to every admissible
planar list, including repeated vectors. No restriction on directions, depth,
or general position is required. The list in the original conjecture attains
the bound; a full characterization of all maximizing lists remains open.

```lean
import Rwd

#check Rwd.mainConjecture -- Rwd.MainConjecture
```

The proof fixes a root label. For a simple walk, the remaining order or its
reverse has a binary bracketing in which every split has a positive
determinant. The geometric step uses ears, diagonals, and signed ray crossings.
A positive bracketing's word is the unique maximum-score term of its
commutator expansion, where the score sums determinants of ordered pairs.
The expansions for distinct such words are linearly independent, and the
Jacobi identity places them in a span of at most $(n-2)!$ combs. Reversal
then gives at most $2(n-2)!$ simple orders among the $(n-1)!$ rooted orders.
The explicit maximizing list supplies the matching lower bound.

| Module | Key Declarations (under `Rwd`) | Scope | Status |
| :--- | :--- | :--- | :--- |
| `Rwd.Basic` | `Plane`, `StepList`, `StepList.waypoint`, `StepList.walk`, `StepList.continuous_walk`, `StepList.preimageInWalk`, `StepList.IsSimpleWalk`, `StepList.treatProb`, `StepList.isSimpleWalk_iff_reparam`, `maxTreatProb` | Step lists, walks, simplicity and probability | Verified |
| `Rwd.Equivalences` | `StepList.isSimpleWalk_iff_injOn_Ico`, `StepList.isSimpleWalk_iff_isEmbedding_circleWalk`, `StepList.isSimpleWalk_iff_pairwise_disjoint_halfOpen`, `StepList.isSimpleWalk_iff_closedStepSeg_inter`, `StepList.closedStepSeg_inter_of_pos_smul_adj`, `StepList.disjoint_halfOpenStepSeg_of_pos_smul_adj`, `StepList.not_isSimpleWalk_of_opposite_adj` | Equivalent simplicity criteria and adjacent edges | Verified |
| `Rwd.Symmetries` | `StepList.treatProb_relabel`, `StepList.treatProb_mapLinear`, `dihedralSubgroup`, `StepList.isSimpleWalk_comp_dihedral`, `card_dihedralSubgroup`, `StepList.card_cyclicOrdering`, `StepList.treatProb_eq_cyclicOrdering_ratio`, `StepList.isEmpty_one`, `StepList.treatProb_two_eq_zero` | Linear and dihedral symmetries | Verified |
| `Rwd.Conjecture` | `isGreatest_maxTreatProb`, `MainConjecture`, `conjecturedList`, `isSimpleWalk_conjecturedList_iff`, `treatProb_conjecturedList`, `two_div_sub_one_le_maxTreatProb`, `mainConjecture_iff_forall_le`, `mainConjecture_iff_conjecturedList`, `treatProb_linear_equiv_conjecturedList` | Audited target, lower bound and extremal list | Verified |
| `Rwd.HalfPlane` | `StepList.HasClosedHalfPlane`, `StepList.HasOpenHalfPlane`, `StepList.treatProb_eq_of_openHalfPlane_generic`, `conjecturedList_hasOpenHalfPlane`, `StepList.treatProb_eq_zero_of_collinear`, `StepList.treatProb_le_one_sub_two_div_of_opposite`, `StepList.not_isSimpleWalk_of_twoChain_cross` | Half-plane maximizers and geometric obstructions | Verified |
| `Rwd.DepthTwo` | `StepList.HasClosedDepthTwo`, `StepList.exists_pos_isSimpleWalk_of_close`, `StepList.exists_pos_treatProb_le_of_close` | Openness and closed depth-two condition | Verified |
| `Rwd.SmallCases` | `StepList.IsAlternatingFive`, `exists_relabel_isAlternatingFive`, `StepList.not_hasClosedHalfPlane_of_isAlternatingFive`, `pentagramPerm`, `fig8Perm`, `not_isSimpleWalk_pentagram`, `not_isSimpleWalk_fig8`, `depthTwoPentagon`, `depthTwoPentagon_isAlternatingFive`, `not_hasClosedHalfPlane_depthTwoPentagon`, `treatProb_depthTwoPentagon` | Five-step order obstructions and pentagon maximizer | Verified |
| `Rwd.HighDepth` | `StepList.HasClosedDepth`, `StepList.HasClosedDepth.mono`, `StepList.not_hasClosedDepth_zero`, `StepList.hasClosedDepth_one_iff`, `StepList.hasClosedDepth_two_iff`, `StepList.hasClosedDepth_relabel`, `StepList.hasClosedDepth_mapLinear`, `StepList.IsBadTriple`, `StepList.IsBadTripleOrder`, `StepList.not_isSimpleWalk_of_isBadTripleOrder` | Closed Tukey depth and bad triples | Verified |
| `Rwd.LowDepth` | `StepList.IsGeneralPosition`, `StepList.exists_perturb_openDepth_generalPosition` | General position and perturbation | Verified |
| `Rwd.MainLie.Tree` | `MainLie.Tree`, `MainLie.Tree.word`, `MainLie.Positive`, `MainLie.Good`, `MainLie.goodPerms`, `MainLie.Tree.Flips`, `MainLie.score`, `MainLie.Positive.leading`, `MainLie.WordAlgebra.eval_eq_sum_flips`, `MainLie.WordAlgebra.coeff_word`, `MainLie.WordAlgebra.coeff_eq_zero_of_ge`, `MainLie.WordAlgebra.br_jacobi`, `MainLie.WordAlgebra.comb`, `MainLie.WordAlgebra.br_mem_anchored`, `MainLie.WordAlgebra.eval_mem_anchored`, `MainLie.card_goodPerms_le_factorial` | Positive words, score leaders and Jacobi bound | Verified |
| `Rwd.MainLie.Cycle` | `MainLie.CyclicGood`, `MainLie.good_replace`, `MainLie.cyclicGood_rotate`, `MainLie.cyclicGood_append_of_cuts`, `MainLie.cyclicGood_triangle` | Cyclic positivity and cut gluing | Verified |
| `Rwd.MainLie.Polygon` | `SimplePoly`, `SimplePoly.edge`, `SimplePoly.injective_v`, `SimplePoly.ofInjectiveAndInter`, `SimplePoly.ofStepList`, `SimplePoly.lexLe`, `SimplePoly.exists_lexMin`, `SimplePoly.det2_ne_zero_of_lexMin`, `SimplePoly.shift`, `SimplePoly.reverse`, `SimplePoly.edge_reverse`, `SimplePoly.lexMin_reverse`, `SimplePoly.det2_reverse_at_rev`, `SimplePoly.InClosedTri`, `SimplePoly.baryA`, `SimplePoly.baryB`, `SimplePoly.baryC`, `SimplePoly.closedSeg_inter_tri_of_no_vert`, `SimplePoly.earCut_edge_inter_tri`, `SimplePoly.earCut`, `SimplePoly.closedSeg_diag_disjoint_of_max_baryA`, `SimplePoly.diag_bary_pos`, `SimplePoly.splitLeft`, `SimplePoly.splitRight` | Simple polygons, ears and internal diagonals | Verified |
| `Rwd.MainLie.Ray` | `Fiber.segCross0`, `Fiber.edgeWind`, `Fiber.chainWind`, `Fiber.segCross0_neg`, `Fiber.segCross0_triangle`, `Fiber.segCross0_tri_nonneg`, `Fiber.segCross0_tri_pos`, `Fiber.segCross0_eq_zero_of_fst_nonpos`, `Fiber.edgeWind_sub_eq`, `Fiber.chainWind_sub_eq`, `exists_ear_probe` | Signed ray counts and triangle/ear probes | Verified |
| `Rwd.MainLie.DissectionSupport` | `SimplePoly.negEdgeWind`, `SimplePoly.polygonWind`, `SimplePoly.triWind_nonneg`, `SimplePoly.triWind_one`, `SimplePoly.polygonWind_eq_zero_of_left`, `SimplePoly.polygonWind_eq_of_seg_disjoint`, `SimplePoly.edgeRun_sum`, `SimplePoly.wind`, `SimplePoly.wind_fork`, `SimplePoly.wind_nonneg_of_positive`, `SimplePoly.wind_eq_polygonWind`, `SimplePoly.ear_probe_inside`, `SimplePoly.earCut_segment_disjoint`, `SimplePoly.exists_wind_pos_near_chord`, `SimplePoly.earCut_reverse_not_cyclicGood` | Winding and the empty-ear orientation test | Verified |
| `Rwd.MainLie.Dissection` | `SimplePoly.cyclicGood_edges_of_lexMin` | Positive cyclic dissection | Verified |
| `Rwd.MainLie.Main` | `mainConjecture`, `MainLie.RootedSimple`, `MainLie.treatProb_eq_rootedSimple`, `MainLie.GoodTail`, `MainLie.tailVectors`, `MainLie.goodTail_of_isSimpleWalk`, `MainLie.card_rootedSimple_le`, `MainLie.treatProb_le_positiveCount`, `MainLie.treatProb_eq_target_iff`, `MainLie.treatProb_lt_of_positiveCount_lt` | Rooting, strictness and the complete theorem | Verified |

### Lean–LaTeX Cross-Referencing

`paper/rwd.tex` uses the Lean blueprint conventions `\lean{...}` for declarations,
`\uses{...}` for dependencies, and `\leanok` for verified results. The
manuscript's Lean tags, Table 1, and the declaration table above are checked
for agreement by `scripts/check.py`.

---

## Building the Project

Install `elan` for the pinned Lean toolchain, Python 3, and TeX Live with
`pdflatex` and the packages listed in `paper/rwd.tex`. From the repository root:

```bash
lake -q exe cache get
python3 scripts/check.py
```

The first command fetches precompiled Mathlib dependencies. The second runs the
full gate: manuscript and README synchronization, source hygiene checks, a
warning-fatal Lean build, a kernel axiom audit, and a cold paper build (two to
four LaTeX passes). By default the PDF is checked in a temporary directory.
To save it, run `python3 scripts/check.py --paper --paper-output paper/rwd.pdf`;
omit `--paper` to run the full gate and save the PDF. The individual checks are `--sync`,
`--lean`, `--axioms`, and `--paper`. A static check alone does not verify the Lean
build or the PDF.

For a clean rebuild of this project while keeping dependencies, use
`lake clean rwd` before rerunning the gate. Avoid an unqualified Lake clean
when preserving the Mathlib cache.

### Reusing a Published Lean Build

For a tagged release (e.g. `v1.0.0`) or commit with a Linux x86-64 build archive,
fetch the precompiled Mathlib cache as above and run:

```bash
bash scripts/restore_lean_cache.sh
```

The script resolves any matching `v*` release tag on `HEAD` (falling back to
`snapshot-<commit>`), verifies the SHA-256 checksum, and checks that Lake can
use the build. If no compatible archive is available, run the full verification
gate with the precompiled Mathlib cache in place.

To package release assets locally, run
`bash scripts/publish_snapshot.sh --prepare /tmp/rwd-release`. To publish to
GitHub (requiring GitHub CLI authentication and a pushed commit), use
`--release vX.Y.Z` for an annotated full release (`--latest`) or `--publish`
for a commit-keyed prerelease (`snapshot-<commit>`). All modes run the full
verification gate.

For the remaining mathematical questions and dated research notes, see
[`notes/FRONTIER.md`](notes/FRONTIER.md) and [`AGENTS.md`](AGENTS.md).

---

## Credits

The Lean 4 formalization, mathematical proofs, problem-statement audits, and companion LaTeX paper in this repository were developed with the assistance of **Claude Opus 5.5**, **Gemini 4 Carbon**, **Gemini 4 Neon**, **GPT-6.1 Sol**, **GPT-6.2 Astra**, and **GPT-6.2 Sol**.
