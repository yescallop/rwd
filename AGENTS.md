# AGENTS.md

Concise operating guide for humans and AI agents working on **The Problem of the Randomly Walked Dog (`rwd`)**.

## 1. Project Overview & Two-Zone Boundary

The maximum-probability problem is solved by `Rwd.mainConjecture : Rwd.MainConjecture`: $p^*(n)=2/(n-1)$ for all $n \ge 3$. The maximizing lists are characterized by `Rwd.StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry`. **Start every new session by reading `notes/FRONTIER.md`** for the current results and priorities.

Maintain a strict boundary between two zones:

1. **Verified Trunk (`Rwd.lean`, `Rwd/**/*.lean`, `paper/rwd.tex`)**: Single sorry-free Lean 4 verification standard. Every formal result in `paper/rwd.tex` must be proved in Lean without `sorry`, custom axioms, or warnings, and synchronized 1-to-1 with Table 1 and `README.md`. Never put Python-only certificates, unformalized claims, or "remaining proof obligations" into `paper/rwd.tex`, and never import experimental/dead-end Lean files into `Rwd.lean`.
2. **Exploration & Handoff Zone (`notes/`)**: Informal proof sketches, independent reviews, dead-end post-mortems, and small scripts (`notes/scripts/`). See `notes/README.md`.

## 2. Repository Layout

- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Pins `leanprover/lean4:v4.37.0-rc1` + Mathlib (`relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `pp.unicode.fun = true`, `maxSynthPendingDepth = 3`). Do not bump toolchain/Mathlib unintentionally.
- `Rwd.lean`: Root module publicly importing all 8 submodules.
- `Rwd/` (see `README.md` for the declaration table):
  - `Basic.lean`, `Equivalences.lean`, `Symmetries.lean`, `Conjecture.lean`: Planar walks and simplicity, probability, relabeling and linear/dihedral invariance, the original statement, and the sharp example.
  - `MainLie/Tree.lean`: Positive binary bracketings and the factorial bound by parity and signed area.
  - `MainLie/Dissection.lean`: Cutting simple polygons to obtain a positive bracketing in one orientation.
  - `FiveRays.lean`: Crossing tests and the five directions in the exceptional case.
  - `MainLie/Main.lean`: Rooted counts, the equality cases, strict-pentagon parity, attainment, and `Rwd.mainConjecture`.
- `paper/rwd.tex`: Companion paper (`leanblueprint` macros `\lean`, `\leanok`, `\uses`; `paper/rwd.pdf` is gitignored and built locally).
- `notes/FRONTIER.md`: Verified results, current priorities, and links to historical research.
- `notes/YYYY-MM-DD/LOG.md`: Dated research logs indexed in `notes/README.md`.
- `scripts/check.py`: Automated verification gate (sync, Lean build, kernel axiom audit, LaTeX build).
- `scripts/Reference.lean`: Independent comparison of the walk, winning event, probability, geometry, and both theorem statements against the previous formalization. Keep the reference definitions fixed and separate from `Rwd.lean`.

## 3. Build, Verification & Token Hygiene

- **One-command verification gate** (run before finishing any trunk edit):
  ```bash
  python3 scripts/check.py          # all: --sync, --lean, --axioms, --paper
  python3 scripts/check.py --sync   # fast static sync, line-length, ASCII & sorry check
  ```
- **Lean 4 / Lake**: Binaries live in `$HOME/.elan/bin`. **Never compile Mathlib from source.** Fetch precompiled dependency caches with `lake -q exe cache get`. Iterate on one module with `lake -q --wfail build Rwd.<Module>`. For a project-only clean, use `lake clean rwd`; avoid an unqualified Lake clean when preserving dependency caches. Run the full gate before integration. Use clean project builds for verification, not for timing.
- **LaTeX**: The paper check compiles in a temporary directory until references stabilize (two to four passes). To inspect the PDF locally, run `python3 scripts/check.py --paper --paper-output paper/rwd.pdf`. Omit `--paper` to run the full gate and save the PDF.
- **Output & Token Hygiene**: Always pass `-q` to `lake`; silence routine `pdflatex` stdout; filter command logs with `grep` instead of reading raw output from line 1; check `git diff --stat` or `grep -n` before reading slices of large files.

## 4. Lean 4.37 + Mathlib Coding Standards

1. **Module header**: License block, `module`, `public import ...`, module docstring `/-! ... -/`, and `@[expose] public section` (in `Rwd/**/*.lean`).
2. **Zero `sorry`, zero custom axioms, zero warnings**: State open conjectures as `def ... : Prop` (never `axiom` or `sorry`). Never use `admit`, `native_decide`, or linter overrides. Every declaration must use only `[propext, Classical.choice, Quot.sound]`.
3. **Mathlib linter pitfalls**:
   - Keep every line ≤ **100 characters** (`linter.style.longLine`). Shorten proofs by simplifying arguments, not by packing lines. Keep natural paragraph breaks and docstrings. Use default heartbeats throughout, including checks. Avoid `decide +kernel` and brute-force case splits.
   - Prefer `push Not` over `push_neg`; prefer `let` / `have` over `letI` / `haveI` in `Prop` proofs.
   - Avoid numeric projections (`.1`/`.2`) on `Subtype` (use `.val`/`.property`), `open Classical` at section scope (use `open Classical in` or tactic `classical`), and deprecated names (`dif_pos`, `if_pos`, `LinearEquiv.ofLinear`).
   - Remove unused variables, unused `simp` args, and redundant tactics; declare variables explicitly (`relaxedAutoImplicit = false`).

## 5. Mathematical Modeling Conventions

- **Ambient space & indexing**: `Rwd.Plane := ℝ × ℝ` (coordinate-friendly algebraic/affine proofs over trigonometry); `0`-based `Fin n` in Lean vs. `1`-based `[n]` in `paper/rwd.tex`.
- **Simplicity**: `StepList.IsSimpleWalk` uses `Set.encard` (`ℕ∞`), but proofs should normally work via `isSimpleWalk_iff_pairwise_disjoint_halfOpen` or `simple_iff_unique`. Count each junction at the start of the next step. Even a touch can violate simplicity.
- **Equality and strictness**: Count permutations of the labels, even when vectors coincide. For $n \ge 3$, `StepList.HasMaximizingGeometry` means `StepList.HasTransverseOpenHalfPlane` (strict separation **and** the nonempty proper subset test) or `StepList.HasStrictPentagon` (five steps, up to relabeling, with strict inequalities throughout). Do not assume general position.

## 6. Manuscript, Exploration & Handoff Rules

1. **Keep the manuscript unified and concise**: Integrate new verified theorems cleanly into `paper/rwd.tex`, trim or replace superseded bounds rather than bolting addenda onto the end, keep the abstract compact (~150 words), and keep `paper/rwd.tex` 100% pure ASCII (`--`, `---`, no raw Unicode dashes). Keep the paper accessible to readers with basic further mathematics. The Lean proof may use any appropriate Mathlib result. Keep the paper self-contained: define the ideas and spell out the reasoning even when Lean uses a named result in a single step. Open the paper and README with the same **Informal Problem** about the dog choosing a list of $n \ge 3$ steps on a flat plane. Keep the title, abstract, and first page free of answers. Start **Mathematical Formalization** on a new page. In the README, enclose the material from **Conjecture** up to (but not including) **Building the Project** in a closed `<details>` block.
2. **Blueprint synchronization**: Tag each formal statement with `\label{...}`, `\lean{Full.Lean.Name, ...}` (literal underscores, never `\_`), and `\uses{...}`. Use `\leanok` only for kernel-verified results. Use `\cref` for cross-references and keep the inline `[Lean: ...]` tags. Distinguish the statement `Rwd.MainConjecture` from its proof `Rwd.mainConjecture` and the classification theorem `Rwd.StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry`. Keep Table 1 (`\label{tab:leanmap}`) and `README.md` synchronized 1-to-1.
3. **Handoffs & `notes/`**: Record nontrivial informal proofs, independent reviews, or dead-end analyses concisely under `notes/` (no large data/JSON dumps). In that day's `notes/YYYY-MM-DD/LOG.md`, add a one-line entry stating the status and linking to the work. Update the relevant entry in `notes/FRONTIER.md` when the result changes the proved frontier, the priorities, or a barrier to an active approach.
4. **Integration archives**: After verifying and integrating a handoff ZIP, remove the input archive from the working tree.

## 7. Git Commit & Attribution Conventions

- Do not stage, commit, push, or publish without explicit authorization. Write concise, descriptive commit messages.
- Credit each AI model that meaningfully assisted a commit with a separate `Assisted-by` Git trailer. Use its exact model name without a vendor prefix (including version and variant, e.g., `Claude Opus 5.5`, `Gemini 4 Neon`, `GPT-6.2 Astra`), sorted case-insensitively in lexicographical order. Verify the name before committing. List all trunk-contributing models in `README.md` Credits using the same naming and lexicographical order.
  ```text
  Assisted-by: <Model Name>
  ```
