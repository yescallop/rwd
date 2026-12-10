# AGENTS.md

Concise operating guide for humans and AI agents working on **The Problem of the Randomly Walked Dog (`rwd`)**.

## 1. Project Overview & Two-Zone Boundary

Core goal: resolve `Rwd.MainConjecture` (`Conjecture 4.1`), asserting $p^*(n) = 2/(n-1)$ for all $n \ge 3$. **Start every new session by reading `notes/FRONTIER.md`** for the current proved frontier, prioritized open targets, and known dead ends.

Maintain a strict boundary between two zones:

1. **Verified Trunk (`Rwd.lean`, `Rwd/*.lean`, `paper/rwd.tex`)**: Single sorry-free Lean 4 verification standard. Every formal result in `paper/rwd.tex` must be proved in Lean without `sorry`, custom axioms, or warnings, and synchronized 1-to-1 with Table 1 and `README.md`. Never put Python-only certificates, unformalized claims, or "remaining proof obligations" into `paper/rwd.tex`, and never import experimental/dead-end Lean files into `Rwd.lean`.
2. **Exploration & Handoff Zone (`notes/`)**: Informal proof sketches, independent reviews, dead-end post-mortems, and small scripts (`notes/scripts/`). See `notes/README.md`.

## 2. Repository Layout

- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Pins `leanprover/lean4:v4.37.0-rc1` + Mathlib (`relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `pp.unicode.fun = true`, `maxSynthPendingDepth = 3`). Do not bump toolchain/Mathlib unintentionally.
- `Rwd.lean`: Root module publicly importing every `Rwd/*.lean` submodule (`public import Rwd.<Mod>`).
- `Rwd/` (see `README.md` for full declaration tables):
  - `Basic.lean`, `Equivalences.lean`, `Symmetries.lean`: Core definitions (`Plane := ℝ × ℝ`, `det2`, `StepList`, `walk`, `IsSimpleWalk`, `treatProb`, `maxTreatProb`), 4-way simplicity equivalence, relabeling/`GL₂(ℝ)`/dihedral `D_n` symmetries.
  - `Conjecture.lean`, `SmallCases.lean`: `MainConjecture`, `2/(n-1)` lower bound (`conjecturedList`), confirmations for `n = 3..6`, depth-2 pentagon maximizer.
  - `HalfPlane.lean`, `DepthTwo.lean`: Collinear/opposite bounds, depth-1 & depth-2 `2/(n-1)` upper bounds, open cone of maximizers, two-chain crossing lemma, openness/lower semicontinuity.
  - `HighDepth.lean`: General closed Tukey depth `HasClosedDepth`, 3-step self-intersection lemma, sharp bad-triple bound, size-bias swap coupling on disjoint triples (`sum_two_thirds_pow_badBlockCount_le`), exponential decay `exp(-65 d(d+1)/(972(n-1)))`, exact `2/(n-1)` for `d ≥ 4 √(n ln n)`.
  - `Seven.lean`: Monotone bimodal opposite-turn crossing lemma (`not_isSimpleWalk_of_monotoneBimodal`), algebraic `7`-ray chirotope uniqueness (`IsAlternatingSeven`, `exists_relabel_isAlternatingSeven`), pure-kernel finite certificate, exact `p*(7) = 1/3` (`treatProb_seven_le`, `maxTreatProb_seven`), and `8 ≤ n` reduction.
  - `Eight.lean`: 4-step corner-rectangle and 4-extremum monotone 1D-IVT crossing lemmas (`not_isSimpleWalk_of_cornerRectangle4`, `not_isSimpleWalk_of_fourExtremum`), algebraic 2-chirotope classification (`IsChirotopeEightA`, `IsChirotopeEightB`, `exists_relabel_isChirotopeEight`), pure-kernel static witness certificates, exact `p*(8) = 2/7` (`treatProb_eight_le`, `maxTreatProb_eight`), and sharpened band reductions (`9 ≤ n`, `mainConjecture_iff_ge_nine_intermediate_depth`).
  - `LowDepth.lean`: General-position perturbation, ray-crossing obstruction, supporting chords with marked ends & hull-carrying complementary arcs, cyclic-root uniqueness, sharp scalar marked-maximum gap-swap lemma (`card_markedEnds_negRoot_le`), linear-in-depth bound `(2d + 4d H_{n-2})/(n-1)`, fixed-depth `O_d(1/n)` bound `2d(3 + ln(d(d-1)))/(n-1)` (`treatProb_le_fixedDepth`), random disjoint triple-contraction multiplication giving `maxTreatProb n ≤ 80(1 + ln n)/√n → 0`.
  - `RangeRetaining.lean`: Marked supporting-chord mass count, range-retaining triple-contraction product bound, and an exact bound for triple-rich lists.
  - `UniqueCut.lean`: Exposure-free unique-cut lemma, nonsupporting strict-minimum theorem, and polygonal-block corollaries.
  - `MainConjectureReduction.lean`: Consolidated `x`-separated general-position structural reduction of `MainConjecture` (`mainConjecture_iff_gp_xsep_no_sharp_conicalTail`).
  - `TwoThirds/`: Finite 2D minimax Spitzer identity, centered planar bridge persistence (`CenteredBridge`, `CenteredBridgeCube`), protected-corner assignments, angular sweep, core–tail disintegration, triple-contracted supporting chords (`ContractedChord`), unconditional upper bound `maxTreatProb n ≤ C n^(-2/3) (1 + ln n)^2` for all `n ≥ 3`, plus supporting-chord, dyadic-shell, ballot, lower-hull, cyclic-shift, half-plane, and whitened-drift building blocks.
  - `Umlaufsatz/`: Simple polygon turning angles, ear-cut and lex-min chord splitting, discrete Hopf Umlaufsatz (`turningSum = ±2π`), and universal turning-number clique dichotomy (`TurningClique`).
  - `DepthThree/`: Unconditional exact `2/(n-1)` bounds for all `(n - 3)`-parallel step lists (`ParallelUGeneral`, all `n ≥ 4`), all-`n` arbitrary-direction tall-rise (`TallRises*`) and strictly stronger individual-drop (`IndividualDrop*`) depth-3 lists, plus marked-ray deletion-fiber, Plücker reciprocity, Whitney-parity cone-failure, and reflex-coverage conservation identities.
  - `Fiber/`: JCT-free all-depth general planar fiber theorems via horizontal ray-casting on the periodic lift (`RayCast`, `PeriodicLift`, `UniversalDichotomy`, `NonSimpleFiber`, `SignedZeroSum`, `AdjacencyImplication`, `NearMaxFiber`).
  - `ThreeRay/`: Complete unconditional depth-`≤ 3` three-ray closure (`Unbalanced`), polynomial unbalanced general-`k` (`4 k² n_B ≤ n_C`, `GeneralKPoly`), dominant-pair & multi-tiny-`C` exact closures (`DominantPair*`, `ConeDominantPair`, `MultiTinyC*`), unified synthesis (`Synthesis`), `K`-free `n^{1/3}(ln n)^{2/3}` closure (`UpperBoundedPolyBand`), convex-hull Spitzer law (`HullSpitzer`), circular arc duality (`CircleCount`), discrete Karamata / giant-`C` tournament (`GiantCTournament`), and general adjacent-split, minimum-step sandwich, run-slot, circle-arc Vandermonde, and 1D `3H` extremum-locking tools (`AdjacentSplit`, `MinStepSandwich`, `RunSlot`, `CircleArc`, `XRay3H`).
  - `ConicalTail/`: Heavy-core robust-triple coupling (`DeterministicMarkovCore*`, `ThreeConeHeavyCore`), exact `x`-separated triple decomposition & sparse-cone dichotomy (`PosStepRank*`, `StrictTripleExactDecomp`, `SparseConeDichotomy`), parameter-free linear-`K` conical-tail closure (`GeneralConicalTailLinear`), and `K`-free lower-bound-free `n^{1/3}(ln n)^{2/3}` upper-bounded and outlier-tolerant 3-cone closures (`ThreeConeUpperBoundedLinear`, `ThreeConeOutlierLinear`).
  - `GiantStep/`: General-weight giant-step 3-ray crossing dichotomy, small-`δ` involution, First-Gap Non-Empty IVT linear end-spill (`PolylogBand`), and unconditional all-depth (`3 ≤ d ≤ n/3`) full-`δ` closure for bounded-spread weights (`AllDepth`).
- `paper/rwd.tex`: Unified companion paper (`leanblueprint` macros `\lean`, `\leanok`, `\uses`; `paper/rwd.pdf` is gitignored and built locally).
- `notes/FRONTIER.md`: Current verified results, prioritized open targets, and barriers to active approaches.
- `notes/YYYY-MM-DD/LOG.md`: Dated research logs indexed in `notes/README.md`.
- `scripts/check.py`: Automated verification gate (sync, Lean build, axiom audit, LaTeX build).

## 3. Build, Verification & Token Hygiene

- **One-command verification gate** (run before finishing any trunk edit):
  ```bash
  python3 scripts/check.py          # all: --sync, --lean, --axioms, --paper
  python3 scripts/check.py --sync   # fast static sync, line-length, ASCII & sorry check
  ```
- **Lean 4 / Lake**: Binaries live in `$HOME/.elan/bin` (may require running outside a restricted sandbox). **Never compile Mathlib from source** — fetch precompiled caches with `lake exe cache get` if `.olean` files are missing. Iterate on one module with `lake -q build Rwd.<Module>`; verify cleanly with `lake -q --wfail build`.
- **LaTeX**: Compile inside `paper/` twice with `pdflatex -interaction=nonstopmode -halt-on-error rwd.tex >/dev/null`, inspect diagnostics via `grep -nE 'Warning|Overfull|Missing character|^!' paper/rwd.log`, visually inspect modified PDF pages, and delete temporary TeX files (`*.aux`, `*.log`, `*.out`, etc.).
- **Output & Token Hygiene**: Always pass `-q` to `lake`; silence routine `pdflatex` stdout; filter command logs with `grep` instead of reading raw output from line 1; check `git diff --stat` or `grep -n` before reading slices of large files.

## 4. Lean 4.37 + Mathlib Coding Standards

1. **Module header**: License block, `module`, `public import ...`, module docstring `/-! ... -/`, and `@[expose] public section` (in `Rwd/*.lean`).
2. **Zero `sorry`, zero custom axioms, zero warnings**: State open conjectures as `def ... : Prop` (never `axiom` or `sorry`). Every paper-referenced declaration must use only `[propext, Classical.choice, Quot.sound]`.
3. **Mathlib linter pitfalls**:
   - Keep every line ≤ **100 characters** (`linter.style.longLine`).
   - Prefer `push Not` over `push_neg`; prefer `let` / `have` over `letI` / `haveI` in `Prop` proofs.
   - Avoid numeric projections (`.1`/`.2`) on `Subtype` (use `.val`/`.property`), `open Classical` at section scope (use `open Classical in` or tactic `classical`), and deprecated names (`dif_pos`, `if_pos`, `LinearEquiv.ofLinear`).
   - Remove unused variables, unused `simp` args, and redundant tactics; declare variables explicitly (`relaxedAutoImplicit = false`).

## 5. Mathematical Modeling Conventions

- **Ambient space & indexing**: `Rwd.Plane := ℝ × ℝ` (coordinate-friendly algebraic/affine proofs over trigonometry); `0`-based `Fin n` in Lean vs. `1`-based `[n]` in `paper/rwd.tex`.
- **Simplicity**: `StepList.IsSimpleWalk` uses `Set.encard` (`ℕ∞`), but proofs should normally work via `isSimpleWalk_iff_pairwise_disjoint_halfOpen` or `isSimpleWalk_iff_closedStepSeg_inter`.
- **Key reusable tools for the open band** (`mainConjecture_iff_ge_nine_intermediate_depth`: `9 ≤ n`, `¬ s.HasClosedDepth 2`, `s.HasClosedDepth ⌊4 √(n ln n)⌋`): `exists_pos_treatProb_le_of_close`, `exists_perturb_openDepth_generalPosition`, `treatProb_mapLinear`, `treatProb_eq_cyclicOrdering_ratio`, `not_isSimpleWalk_of_twoChain_cross`, `not_isSimpleWalk_of_monotoneBimodal`, `not_isSimpleWalk_of_cornerRectangle4`, `not_isSimpleWalk_of_fourExtremum`, `not_isSimpleWalk_of_isBadTripleOrder`, `sum_two_thirds_pow_badBlockCount_le`, `not_isSimpleWalk_of_top_bot_left`, `exists_supporting_chord_marked_ends`, `exists_supporting_chord_marked_ends_hull`, and `card_markedEnds_negRoot_le`.

## 6. Manuscript, Exploration & Handoff Rules

1. **Keep the manuscript unified and concise**: Integrate new verified theorems cleanly into `paper/rwd.tex`, trim or replace superseded bounds rather than bolting addenda onto the end, keep the abstract compact (~150 words), and keep `paper/rwd.tex` 100% pure ASCII (`--`, `---`, no raw Unicode dashes).
2. **Blueprint synchronization**: Tag every formal statement with `\label{...}`, `\lean{Full.Lean.Name, ...}` (literal underscores, never `\_`), `\leanok` (only if sorry-free; omit on `MainConjecture`), and `\uses{...}`. Keep Table 1 (`\label{tab:leanmap}`) and `README.md` synchronized 1-to-1.
3. **Handoffs & `notes/`**: Record nontrivial informal proofs, independent reviews, or dead-end analyses concisely under `notes/` (no large data/JSON dumps). In that day's `notes/YYYY-MM-DD/LOG.md`, add a one-line entry stating the status and linking to the work. Update the relevant entry in `notes/FRONTIER.md` when the result changes the proved frontier, the priorities, or a barrier to an active approach.
4. **Integration archives**: After verifying and integrating a handoff ZIP, remove the input archive from the working tree.

## 7. Git Commit & Attribution Conventions

- Write concise, descriptive commit messages.
- Credit each AI model that meaningfully assisted a commit with a separate `Assisted-by` Git trailer. Use its exact model name without a vendor prefix (including version and variant, e.g., `Claude Opus 5.5`, `Gemini 4 Neon`, `GPT-6.2 Astra`), sorted case-insensitively in lexicographical order. Verify the name before committing. List all trunk-contributing models in `README.md` Credits using the same naming and lexicographical order.
  ```text
  Assisted-by: <Model Name>
  ```
