# The Problem of the Randomly Walked Dog

A mathematical formalization (in LaTeX and Lean 4 + Mathlib) of the **Problem of the Randomly Walked Dog**.

## Informal Problem

A person walks their dog every day. Before a walk, the dog is asked for a list of $n$ steps, each being a positive distance with a direction. They start from home and repeat the following process $n$ times: (1) pick a random step from the list; (2) walk the step in a straight line; (3) drop the step from the list. When all steps are done, they should be back home. The dog earns a treat if they visited home exactly twice and all other points on their continuous path exactly once.

For fixed $n \ge 3$, find a list of $n$ steps that maximizes the probability of earning a treat.

### Conjecture

For every integer $n \ge 3$, the maximum probability of earning a treat is $2/(n-1)$, achievable by the list of steps $(s_1, s_2, \dots, s_n)$ where $s_1 = (2-n, 0)$, $s_2 = (0, 2-n)$, and $s_i = (1, 1)$ for all $3 \le i \le n$.

---

## Repository Structure

The repository is structured as a Lean 4 / Lake project at the root (for first-class VS Code Lean 4 extension and Lake dependency support) alongside the companion LaTeX paper in `paper/`:

```text
.
├── AGENTS.md              # Guide and conventions for AI agents working on this repo
├── README.md              # Project overview and build instructions
├── LICENSE                # Apache 2.0 license
├── .gitignore             # Ignores for Lean/Lake, LaTeX aux files, and editors
├── lean-toolchain         # Pinned Lean 4 toolchain matching Mathlib (v4.37.0-rc1)
├── lakefile.toml          # Lake configuration with Mathlib dependency and linters
├── lake-manifest.json     # Locked dependency revisions
├── Rwd.lean               # Root Lean library importing all modules
├── Rwd/
│   ├── Basic.lean         # Step lists, continuous walks, simplicity, treat probability
│   ├── Equivalences.lean  # Equivalent characterizations of simplicity & backtracking
│   ├── Symmetries.lean    # Relabeling, GL₂(ℝ), and dihedral Dₙ invariances & quotients
│   ├── Conjecture.lean    # Maximum attainment, MainConjecture, 2/(n-1) lower bound
│   └── SmallCases.lean    # Verification of the conjecture for n = 3 and n = 4
└── paper/
    ├── rwd.tex            # Formalization paper with Lean blueprint-style references
    └── rwd.pdf            # Compiled PDF
```

## Formalization Status

Every formal definition, equivalence, invariance property, and baseline theorem proved in `paper/rwd.tex` (along with speed invariance in Remark 2.4, the backtracking obstruction of Remark 2.6, the `n ∈ {1, 2}` cases of Remark 3.2, and the `GL₂(ℝ)`-orbit of Remark 4.3) is machine-checked in Lean 4 with **zero `sorry`s**, **zero custom axioms**, and **zero warnings** under Mathlib's standard linter set (`weak.linter.mathlibStandardSet = true`). The open conjecture itself is stated as the `Prop` `Rwd.MainConjecture`.

| Module | Key Declarations (under `Rwd.*`) | Paper Reference | Status |
| :--- | :--- | :--- | :--- |
| `Rwd.Basic` | `Plane`, `StepList`, `StepList.waypoint`, `StepList.walk`, `StepList.continuous_walk`, `StepList.preimageInWalk`, `StepList.IsSimpleWalk`, `StepList.treatProb`, `StepList.isSimpleWalk_iff_reparam`, `maxTreatProb` | Definitions 2.1–2.3, Remark 2.4, Problem 2.7 (definition) | Verified |
| `Rwd.Equivalences` | `StepList.isSimpleWalk_iff_injOn_Ico`, `StepList.isSimpleWalk_iff_isEmbedding_circleWalk`, `StepList.isSimpleWalk_iff_pairwise_disjoint_halfOpen`, `StepList.isSimpleWalk_iff_closedStepSeg_inter`, `StepList.not_isSimpleWalk_of_opposite_adj` | Proposition 2.5, Remark 2.6 (backtracking) | Verified |
| `Rwd.Symmetries` | `StepList.treatProb_relabel`, `StepList.treatProb_mapLinear`, `dihedralSubgroup`, `StepList.isSimpleWalk_comp_dihedral`, `card_dihedralSubgroup`, `StepList.card_cyclicOrdering`, `StepList.treatProb_eq_cyclicOrdering_ratio`, `StepList.isEmpty_one`, `StepList.treatProb_two_eq_zero` | Proposition 3.1, Remark 3.2 (`n = 1, 2`) | Verified |
| `Rwd.Conjecture` | `conjecturedList`, `isSimpleWalk_conjecturedList_iff`, `treatProb_conjecturedList`, `isGreatest_maxTreatProb`, `two_div_sub_one_le_maxTreatProb`, `treatProb_linear_equiv_conjecturedList` | Problem 2.7 (attainment), Proposition 4.2, Remark 4.3 (linear orbit) | Verified |
| `Rwd.Conjecture` | `MainConjecture` | Conjecture 4.1 | Open (stated) |
| `Rwd.SmallCases` | `maxTreatProb_three`, `exists_not_isSimpleWalk_four`, `treatProb_four_le`, `maxTreatProb_four` | Proposition 4.4 | Verified |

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

### LaTeX Paper

Requires a standard TeX Live installation (`pdflatex` with `amsmath`, `amssymb`, `amsthm`, `mathtools`, `geometry`, `enumitem`, `xcolor`, `booktabs`, `tabularx`, `tikz`, `hyperref`, `cleveref`, `lmodern`, `microtype`):

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error rwd.tex
pdflatex -interaction=nonstopmode -halt-on-error rwd.tex
```
