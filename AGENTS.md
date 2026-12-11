# AGENTS.md

Concise operating guide for humans and AI agents working on **The Problem of the Randomly Walked Dog (`rwd`)**.

## 1. Project Overview & Two-Zone Boundary

The maximum-probability problem is solved by `Rwd.mainConjecture : Rwd.MainConjecture`: $p^*(n)=2/(n-1)$ for all $n \ge 3$. The live research goal is to characterize all maximizing lists. **Start every new session by reading `notes/FRONTIER.md`** for the current results and priorities.

Maintain a strict boundary between two zones:

1. **Verified Trunk (`Rwd.lean`, `Rwd/**/*.lean`, `paper/rwd.tex`)**: Single sorry-free Lean 4 verification standard. Every formal result in `paper/rwd.tex` must be proved in Lean without `sorry`, custom axioms, or warnings, and synchronized 1-to-1 with Table 1 and `README.md`. Never put Python-only certificates, unformalized claims, or "remaining proof obligations" into `paper/rwd.tex`, and never import experimental/dead-end Lean files into `Rwd.lean`.
2. **Exploration & Handoff Zone (`notes/`)**: Informal proof sketches, independent reviews, dead-end post-mortems, and small scripts (`notes/scripts/`). See `notes/README.md`.

## 2. Repository Layout

- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Pins `leanprover/lean4:v4.37.0-rc1` + Mathlib (`relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `pp.unicode.fun = true`, `maxSynthPendingDepth = 3`). Do not bump toolchain/Mathlib unintentionally.
- `Rwd.lean`: Root module publicly importing all 16 submodules.
- `Rwd/` (see `README.md` for the declaration table):
  - `Basic.lean`, `Equivalences.lean`, `Symmetries.lean`, `Conjecture.lean`: Audited core: planar walks and simplicity, probability, relabeling and linear/dihedral invariance, the original statement, attainment, and the sharp example.
  - `MainLie/Tree.lean`, `MainLie/Cycle.lean`: Positive binary words, the factorial count from the area-leader and Jacobi arguments, and gluing across cuts.
  - `MainLie/Polygon.lean`, `MainLie/Ray.lean`, `MainLie/DissectionSupport.lean`, `MainLie/Dissection.lean`: Simple polygons, ear and diagonal cuts, signed ray crossings, and the positive-dissection theorem.
  - `MainLie/Main.lean`: The rooted-count formulas, strictness tests, and `Rwd.mainConjecture`.
  - `HalfPlane.lean`, `DepthTwo.lean`, `SmallCases.lean`, `HighDepth.lean`, `LowDepth.lean`: Maximizer tools: generic open-half-plane equality, openness, the depth-two pentagon, closed-depth and bad-triple geometry, and general-position perturbation.
- `paper/rwd.tex`: Companion paper (`leanblueprint` macros `\lean`, `\leanok`, `\uses`; `paper/rwd.pdf` is gitignored and built locally).
- `notes/FRONTIER.md`: Verified results, the live maximizer-characterization problem, and links to historical research.
- `notes/YYYY-MM-DD/LOG.md`: Dated research logs indexed in `notes/README.md`.
- `scripts/check.py`: Automated verification gate (sync, Lean build, kernel axiom audit, LaTeX build).

## 3. Build, Verification & Token Hygiene

- **One-command verification gate** (run before finishing any trunk edit):
  ```bash
  python3 scripts/check.py          # all: --sync, --lean, --axioms, --paper
  python3 scripts/check.py --sync   # fast static sync, line-length, ASCII & sorry check
  ```
- **Lean 4 / Lake**: Binaries live in `$HOME/.elan/bin`. **Never compile Mathlib from source.** Fetch precompiled dependency caches with `lake -q exe cache get`. Iterate on one module with `lake -q --wfail build Rwd.<Module>`. For a project-only clean, use `lake clean rwd`; avoid an unqualified Lake clean when preserving dependency caches. Run the full gate before integration.
- **LaTeX**: The paper check compiles in a temporary directory until references stabilize (two to four passes). To inspect the PDF locally, run `python3 scripts/check.py --paper --paper-output paper/rwd.pdf`. Omit `--paper` to run the full gate and save the PDF.
- **Output & Token Hygiene**: Always pass `-q` to `lake`; silence routine `pdflatex` stdout; filter command logs with `grep` instead of reading raw output from line 1; check `git diff --stat` or `grep -n` before reading slices of large files.

## 4. Lean 4.37 + Mathlib Coding Standards

1. **Module header**: License block, `module`, `public import ...`, module docstring `/-! ... -/`, and `@[expose] public section` (in `Rwd/**/*.lean`).
2. **Zero `sorry`, zero custom axioms, zero warnings**: State open conjectures as `def ... : Prop` (never `axiom` or `sorry`). Every paper-referenced declaration must use only `[propext, Classical.choice, Quot.sound]`.
3. **Mathlib linter pitfalls**:
   - Keep every line ≤ **100 characters** (`linter.style.longLine`).
   - Prefer `push Not` over `push_neg`; prefer `let` / `have` over `letI` / `haveI` in `Prop` proofs.
   - Avoid numeric projections (`.1`/`.2`) on `Subtype` (use `.val`/`.property`), `open Classical` at section scope (use `open Classical in` or tactic `classical`), and deprecated names (`dif_pos`, `if_pos`, `LinearEquiv.ofLinear`).
   - Remove unused variables, unused `simp` args, and redundant tactics; declare variables explicitly (`relaxedAutoImplicit = false`).

## 5. Mathematical Modeling Conventions

- **Ambient space & indexing**: `Rwd.Plane := ℝ × ℝ` (coordinate-friendly algebraic/affine proofs over trigonometry); `0`-based `Fin n` in Lean vs. `1`-based `[n]` in `paper/rwd.tex`.
- **Simplicity**: `StepList.IsSimpleWalk` uses `Set.encard` (`ℕ∞`), but proofs should normally work via `isSimpleWalk_iff_pairwise_disjoint_halfOpen` or `isSimpleWalk_iff_closedStepSeg_inter`.
- **Equality and strictness**: `MainLie.treatProb_eq_rootedSimple` and `MainLie.treatProb_eq_target_iff` give the exact rooted quota at any designated label. Use `MainLie.goodTail_of_isSimpleWalk` with `MainLie.treatProb_lt_of_positiveCount_lt` for strictness. `StepList.treatProb_eq_of_openHalfPlane_generic` and `treatProb_depthTwoPentagon` are certified equality examples; they do not classify all maximizers.

## 6. Manuscript, Exploration & Handoff Rules

1. **Keep the manuscript unified and concise**: Integrate new verified theorems cleanly into `paper/rwd.tex`, trim or replace superseded bounds rather than bolting addenda onto the end, keep the abstract compact (~150 words), and keep `paper/rwd.tex` 100% pure ASCII (`--`, `---`, no raw Unicode dashes).
2. **Blueprint synchronization**: Tag each formal statement with `\label{...}`, `\lean{Full.Lean.Name, ...}` (literal underscores, never `\_`), and `\uses{...}`. Use `\leanok` only for kernel-verified results. The proof of the main theorem is `Rwd.mainConjecture`. Keep Table 1 (`\label{tab:leanmap}`) and `README.md` synchronized 1-to-1.
3. **Handoffs & `notes/`**: Record nontrivial informal proofs, independent reviews, or dead-end analyses concisely under `notes/` (no large data/JSON dumps). In that day's `notes/YYYY-MM-DD/LOG.md`, add a one-line entry stating the status and linking to the work. Update the relevant entry in `notes/FRONTIER.md` when the result changes the proved frontier, the priorities, or a barrier to an active approach.
4. **Integration archives**: After verifying and integrating a handoff ZIP, remove the input archive from the working tree.

## 7. Git Commit & Attribution Conventions

- Write concise, descriptive commit messages.
- Credit each AI model that meaningfully assisted a commit with a separate `Assisted-by` Git trailer. Use its exact model name without a vendor prefix (including version and variant, e.g., `Claude Opus 5.5`, `Gemini 4 Neon`, `GPT-6.2 Astra`), sorted case-insensitively in lexicographical order. Verify the name before committing. List all trunk-contributing models in `README.md` Credits using the same naming and lexicographical order.
  ```text
  Assisted-by: <Model Name>
  ```
