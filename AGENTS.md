# AGENTS.md

Guidance for automated coding and mathematical formalization agents working on **The Problem of the Randomly Walked Dog (`rwd`)**.

## 1. Project Overview

This repository maintains a synchronized mathematical formalization of the *Problem of the Randomly Walked Dog* in two artifacts:

1. **Lean 4 + Mathlib formalization** at the repository root (`Rwd.lean`, `Rwd/*.lean`).
2. **Companion LaTeX document** in `paper/rwd.tex` (compiled to `paper/rwd.pdf`), cross-referenced to Lean declarations via `leanblueprint`-compatible macros (`\lean`, `\leanok`, `\uses`).

The core mathematical goal is the open conjecture `Rwd.MainConjecture` (`Conjecture 4.1`): for all $n \ge 3$, the maximum treat probability over admissible zero-sum lists of $n$ nonzero vectors in $\mathbb{R}^2$ is $p^*(n) = 2/(n-1)$.

## 2. Repository Layout

- `lean-toolchain`: Pins `leanprover/lean4:v4.37.0-rc1` (matching Mathlib). Do not bump unless intentionally updating Mathlib and refreshing its cache.
- `lakefile.toml` & `lake-manifest.json`: Lake package configuration and locked dependencies. Note the strict options enabled in `lakefile.toml`:
  - `relaxedAutoImplicit = false`
  - `weak.linter.mathlibStandardSet = true`
  - `pp.unicode.fun = true`
  - `maxSynthPendingDepth = 3`
- `Rwd.lean`: Root module importing all `Rwd.*` submodules. Any new file added under `Rwd/` must be publicly imported here (`public import Rwd.<NewModule>`).
- `Rwd/Basic.lean`: Core definitions (`Plane`, 2D determinant `det2`, `det2_plucker`, `det2_grassmann`, `det2Linear`, `linearEquivOfDet2`, `StepList`, `waypoint`, `walk`, `IsSimpleWalk`, `treatProb`, `maxTreatProb`, `closedSeg` (`= segment ℝ`), `halfOpenSeg`, reparametrization invariance).
- `Rwd/Equivalences.lean`: Four-way equivalence of walk simplicity (preimage counts, injectivity on `[0, n)` / `AddCircle` Jordan-curve `Topology.IsEmbedding`, pairwise disjoint half-open segments, closed-segment intersection condition) and the backtracking obstruction.
- `Rwd/Symmetries.lean`: Relabeling invariance, `GL₂(ℝ)` (`Plane ≃ₗ[ℝ] Plane`) invariance, cyclic shift `cyclicShift` (`finRotate`), reversal `reversePerm` (`Fin.revPerm`), dihedral action `dihedralHom : DihedralGroup (m + 1) →* S_{m+1}`, `dihedralSubgroup` of order `2n`, reduction to `StepList.CyclicOrdering n`, and degenerate cases `n = 1, 2`.
- `Rwd/Conjecture.lean`: Attainment of `maxTreatProb` (`isGreatest_maxTreatProb`), `MainConjecture` (and equivalences `mainConjecture_iff_*`), `permSendingTwo`, `card_perm_cycAdj`, conjectured extremal list `conjecturedList`, proof that `treatProb = 2 / (n - 1)`, and its `GL₂(ℝ)` equivalence class.
- `Rwd/HalfPlane.lean`: All-$n$ structural theorems: collinear degeneration (`treatProb_eq_zero_of_collinear`), opposite-pair obstruction (`treatProb_le_one_sub_two_div_of_opposite`), Closed Half-Plane / Cycle Lemma bound (`HasClosedHalfPlane`, `treatProb_le_of_closedHalfPlane`, `conjecturedList_hasOpenHalfPlane`, `mainConjecture_iff_not_hasClosedHalfPlane`), full-dimensional open cone of maximizers (`HasOpenHalfPlane`, `treatProb_eq_of_openHalfPlane_generic`), and Monotone Two-Chain Crossing Lemma (`not_isSimpleWalk_of_twoChain_cross`).
- `Rwd/DepthTwo.lean`: Openness of walk simplicity (`exists_pos_isSimpleWalk_of_close`), lower semicontinuity of `treatProb` (`exists_pos_treatProb_le_of_close`), closed Tukey-depth-$\le 2$ predicate and invariances (`HasClosedDepthTwo`, `HasClosedHalfPlane.hasClosedDepthTwo`, `hasClosedDepthTwo_relabel`, `hasClosedDepthTwo_mapLinear`), Closed Tukey-Depth-2 Upper Bound (`treatProb_le_of_closedDepthTwo` via 1D $H$-periodic graph charging and Klein four-group symmetry), and reduction `mainConjecture_iff_not_hasClosedDepthTwo`.
- `Rwd/SmallCases.lean`: Confirmations for `n = 3` (`maxTreatProb_three`), `n = 4` (`exists_not_isSimpleWalk_four`, `treatProb_four_le`, `maxTreatProb_four`), `n = 5` (`StepList.IsAlternatingFive`, `pentagramPerm`, `fig8Perm`, `not_isSimpleWalk_pentagram`, `not_isSimpleWalk_fig8`, `exists_relabel_isAlternatingFive`, `treatProb_five_le`, `maxTreatProb_five`), and `n = 6` (`treatProb_six_le`, `maxTreatProb_six`), reductions `mainConjecture_iff_ge_six_and_not_hasClosedHalfPlane` and `mainConjecture_iff_ge_seven_and_not_hasClosedDepthTwo`, and explicit depth-2 maximizer `depthTwoPentagon`.
- `Rwd/HighDepth.lean`: General closed Tukey depth (`HasClosedDepth`, `HasClosedDepth.mono`, `not_hasClosedDepth_zero`, `hasClosedDepth_one_iff`, `hasClosedDepth_two_iff`, `hasClosedDepth_relabel`, `hasClosedDepth_mapLinear`, `card_pos_det2_ge_of_not_hasClosedDepth`), universal 3-step self-intersection lemma (`IsBadTriple`, `IsBadTripleOrder`, `not_isSimpleWalk_of_isBadTripleOrder`), sharp origin-enclosing triple lower bound (`six_mul_card_badTriples_ge`), stopping-time 3-block high-depth bound (`treatProb_le_of_highDepth`), linear-depth exponential decay (`treatProb_le_exp_of_linearDepth`), full confirmation for `d ≥ 30 √(n ln n)` (`treatProb_le_two_div_of_highDepth`), and intermediate-depth band reduction (`mainConjecture_iff_intermediate_depth`).
- `Rwd/SpitzerBarrier.lean`: Zero-sum cyclic root uniqueness (`prefixSum`, `card_negative_cyclic_roots_le_one`, `card_negative_cyclic_roots_eq_one`, `card_two_arc_negative_roots_le_one`), cycle-sum confinement (`cyclePosSum`, `prefixMax`, `AllCycleSumsBounded`, `allCycleSumsBounded_of_cyclePosSum_le`), finite Bohnenblust–Spitzer bijection (`exists_equiv_prefixMax_eq_cyclePosSum`, `card_prefixMax_le_eq_card_cyclePosSum_le`), elementary binomial atom bound and Beta integral (`binomial_atom_le`, `integral_pow_mul_one_sub_pow`), Beta–Binomial cycle-sum exposure bound (`cycleBarrierProb`, `cycleBarrierProb_le`), and uniform prefix-maximum barrier (`prefixMax_barrier_le`).
- `Rwd/LowDepth.lean`: Harmonic sum bounds (`harmonicSum`, `harmonicSum_nonneg`, `harmonicSum_mono`, `harmonicSum_le_one_add_log`), general-position perturbation (`IsGeneralPosition`, `exists_perturb_openDepth_generalPosition`), universal extremum-orientation ray-crossing obstruction (`not_isSimpleWalk_of_top_bot_left`), supporting chord with marked ends (`exists_supporting_chord_marked_ends`), quadratic and barrier-weighted low-Tukey-depth upper bounds (`treatProb_le_quad_of_closedDepth`, `treatProb_le_of_closedDepth`), and unconditional uniform vanishing (`treatProb_le_uniform`, `maxTreatProb_le_uniform`, `tendsto_maxTreatProb_zero`).
- `paper/rwd.tex` & `paper/rwd.pdf`: Formalization paper and compiled PDF.

## 3. Environment & Build Commands

### Lean 4 / Lake
- Lean binaries live in `$HOME/.elan/bin` (`elan`, `lean`, `lake`). If running inside a restricted sandbox, `$HOME/.elan` may be outside workspace mounts and require running outside the sandbox.
- **Never compile Mathlib from source.** If dependencies change or `.lake/packages/mathlib` lacks `.olean` files, fetch precompiled caches first (requires network/proxy):
  ```bash
  lake exe cache get
  ```
- Build a single module quickly while iterating (pass `-q` to suppress spinner/progress output):
  ```bash
  lake -q build Rwd.SmallCases
  ```
- Full project verification (use `--wfail` to fail on any warnings):
  ```bash
  lake -q --wfail build
  ```

### LaTeX
- A full TeX Live installation is on `PATH`. Compile inside `paper/` (run twice for `cleveref` / cross-references), suppressing routine TeX stdout and checking the log for diagnostics:
  ```bash
  cd paper && pdflatex -interaction=nonstopmode -halt-on-error rwd.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error rwd.tex >/dev/null
  grep -nE 'Warning|Overfull|Underfull|Missing character|^!' paper/rwd.log || true
  ```
- Clean temporary LaTeX build files (`paper/rwd.aux`, `paper/rwd.log`, `paper/rwd.out`, etc.) before finishing, leaving `paper/rwd.tex` and `paper/rwd.pdf` tidy.

### Output & Token Hygiene
- Always pass `-q` (or `--no-ansi`) to `lake` so interactive progress spinners do not flood logs or context.
- When inspecting command logs or build outputs, filter with `grep` (e.g., `grep -nE 'error:|warning:'` or small `-A` context) rather than reading raw logs from line 1.
- Suppress verbose `pdflatex` stdout and inspect `paper/rwd.log` via targeted `grep`.
- For large source files or git diffs, check `git diff --stat` or `grep -n` first and read only the needed line ranges.

## 4. Lean 4.37 + Mathlib Coding Standards

Because `lakefile.toml` enables `weak.linter.mathlibStandardSet = true` and Mathlib v4.37 uses the Lean 4 module system, follow these rules in every `.lean` file:

1. **Module system header**: Begin every file with the standard license comment block, followed by `module`, `public import ...`, a module docstring `/-! ... -/`, and (in modules with declarations under `Rwd/`) `@[expose] public section`.
2. **Zero `sorry`, zero custom axioms, zero warnings**:
   - Open conjectures must be stated as `def ... : Prop` (like `Rwd.MainConjecture`), **never** as `axiom` or `theorem ... := by sorry`.
   - Before completing any task, verify `lake build` exits with code 0 and produces **no warnings**, and confirm no `sorry` or `axiom` exists in `Rwd/` or `Rwd.lean`.
3. **Mathlib linter pitfalls to avoid**:
   - Keep every line at most **100 characters** (`linter.style.longLine`).
   - Prefer `push Not` over deprecated `push_neg`.
   - Prefer `let` (or `have` for `Prop`/typeclasses) over `letI` inside `Prop`-valued proofs (`linter.style.haveILetI`).
   - Avoid deprecated names (`dif_pos`, `dite_cond_eq_true`, `if_pos`, `if_neg`, `LinearEquiv.ofLinear`).
   - Do not leave unused `simp` arguments or redundant `<;>` combinators (`linter.unusedSimpArgs`, `linter.unusedTactic`).
   - Explicitly declare all variables (`relaxedAutoImplicit = false`).

## 5. Mathematical Modeling Conventions

- **Ambient space**: `Rwd.Plane := ℝ × ℝ` (coordinate pairs). Keep proofs coordinate-friendly (`ext <;> simp <;> ring`, `det2`) and prefer affine/algebraic arguments over unnecessary trigonometry.
- **Indexing**: Lean uses `0`-based `Fin n` whereas `paper/rwd.tex` uses `1`-based `[n] = {1, …, n}`. Be careful when translating step indices (`0, 1, …, n - 1` vs. `1, 2, …, n`) and waypoint indices (`0, 1, …, n`).
- **Preimage counts**: `StepList.IsSimpleWalk` uses `Set.encard` (`ℕ∞`) so infinite preimages (e.g., backtracking) automatically fail without separate finiteness proofs.
- **Reusable tools for future work (e.g., exact `2/(n-1)` in the intermediate Tukey-depth band $3 \le d \le \lfloor 30\sqrt{n\ln n}\rfloor$)**:
  - Use `StepList.isSimpleWalk_iff_pairwise_disjoint_halfOpen` or `StepList.isSimpleWalk_iff_closedStepSeg_inter` rather than working directly with `Set.encard`.
  - Use `StepList.exists_pos_treatProb_le_of_close` together with `StepList.exists_perturb_openDepth_generalPosition` to perturb degenerate boundary configurations into general position (`StepList.IsGeneralPosition`) without decreasing `treatProb`.
  - Use `StepList.treatProb_mapLinear` to normalize linear functionals or linearly independent steps via `GL₂(ℝ)`.
  - Use `StepList.treatProb_eq_cyclicOrdering_ratio` and `StepList.card_cyclicOrdering` to work on the $(n - 1)!/2$ unoriented cyclic orderings.
  - Use `mainConjecture_iff_intermediate_depth` to assume `7 ≤ n`, `¬ s.HasClosedDepth 2`, and `s.HasClosedDepth ⌊30 √(n ln n)⌋`, and combine `StepList.not_isSimpleWalk_of_twoChain_cross`, `StepList.not_isSimpleWalk_of_isBadTripleOrder`, `StepList.not_isSimpleWalk_of_top_bot_left`, `StepList.exists_supporting_chord_marked_ends`, `exists_equiv_prefixMax_eq_cyclePosSum`, and `prefixMax_barrier_le`.

## 6. Keeping LaTeX and Lean Synchronized

Whenever definitions, theorem statements, module names, or proof statuses change:

1. **Blueprint macros**: Tag every formal statement in `paper/rwd.tex` with:
   - `\label{...}`
   - `\lean{Full.Lean.Name, ...}` (exact fully-qualified declaration names; literal underscores are handled automatically by the preamble's `expl3` macro—do not escape them as `\_`).
   - `\leanok` **only** when every declaration listed in `\lean{...}` is proved in Lean without `sorry` (omit `\leanok` on open conjectures, and qualify partial-coverage remarks and problem definitions in Table 1).
   - `\uses{label1, label2}` for logical dependencies.
2. **Summary table**: Keep Table 1 (`\label{tab:leanmap}`) in Section 7 of `paper/rwd.tex` and the table in `README.md` synchronized with the actual modules and declarations under `Rwd/`.
3. **PDF verification**: Always recompile `paper/rwd.tex` to `paper/rwd.pdf`, verify zero errors/warnings/overfull boxes, and visually inspect any modified pages.

## 7. Git Commit Conventions

- Write concise, descriptive commit messages summarizing the changes.
- Every commit produced with AI assistance **must** credit the specific model being used via an `Assisted-by` Git trailer (and update the Credits section in `README.md` if a new model contributes):
  ```text
  Assisted-by: <Model Name>
  ```
