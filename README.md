# The Problem of the Randomly Walked Dog

A mathematical formalization (in LaTeX and Lean 4 + Mathlib) of the **Problem of the Randomly Walked Dog**.

## Informal Problem

A person walks their dog every day on a flat plane, starting from home.
Before a walk, the dog chooses a list of $n \ge 3$ steps—each a direction
and a positive distance—such that taking all $n$ steps brings them back
home. The owner then takes the $n$ steps in a uniformly random order,
walking each step in a straight line. The dog earns a treat if their
continuous path never visits any point more than once, except for returning
home at the very end.

For each integer $n \ge 3$, what is the maximum probability of earning a
treat, and which lists of $n$ steps attain it?

*Formalization note:* As detailed in `paper/rwd.tex` (§1), the walk takes place in $\mathbb{R}^2$ with home at $(0, 0)$, steps are drawn uniformly by list entry (allowing duplicate vectors), returning home is enforced by $\sum_{i=1}^n s_i = 0$, and departure and final arrival count as the two visits to home. The [independent audits](audits/README.md) cover earlier formulations; they do not audit this revised presentation.

<details>
<summary>Show the answer and proof outline</summary>

### Conjecture

For every integer $n \ge 3$, the maximum probability of earning a treat is $2/(n-1)$, achievable by the list of steps $(s_1, s_2, \dots, s_n)$ where $s_1 = (2-n, 0)$, $s_2 = (0, 2-n)$, and $s_i = (1, 1)$ for all $3 \le i \le n$.

---

**Solved.** Lean proves that the maximum treat probability is $2/(n-1)$
for every $n \ge 3$ and characterizes every list attaining it. Download the
[latest verified PDF](https://github.com/yescallop/rwd/releases/latest/download/rwd.pdf),
or see [Formalization Status](#formalization-status)
for the theorems and proof outline.

## Repository Structure

The Lean library contains nine files: the root module and eight submodules.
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
├── Rwd.lean                   # Publicly imports all eight submodules
├── Rwd/
│   ├── Basic.lean             # Step lists, walks, simplicity, and probability
│   ├── Conjecture.lean        # Statement and explicit sharp example
│   ├── Equivalences.lean      # Equivalent descriptions of simplicity
│   ├── FiveRays.lean          # Crossing tests and the five-ray obstruction
│   ├── MainLie/
│   │   ├── Dissection.lean    # Positive dissection of simple polygons
│   │   ├── Main.lean          # Rooted counts, equality, and the main theorem
│   │   └── Tree.lean          # Positive bracketings and the parity count
│   └── Symmetries.lean        # Relabeling, linear maps, rotations and reversal
├── paper/
│   └── rwd.tex                # Companion paper with Lean references
├── audits/
│   └── README.md              # Index of independent problem-statement audits
├── notes/
│   ├── README.md              # Research notes and dated log index
│   ├── FRONTIER.md            # Maximizer characterization and historical links
│   └── YYYY-MM-DD/            # Dated research notes
└── scripts/
    ├── Reference.lean         # Comparison with the original statements
    ├── check.py               # Full verification gate
    ├── publish_snapshot.sh
    └── restore_lean_cache.sh
```

## Formalization Status

The original proposition `Rwd.MainConjecture` is proved as
[`Rwd.mainConjecture`](Rwd/MainLie/Main.lean).
[`Rwd.StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry`](Rwd/MainLie/Main.lean)
classifies the maximizing lists. Both results apply to every admissible planar
list, including repeated vectors, without assumptions on directions, depth,
or general position.

```lean
import Rwd

#check Rwd.mainConjecture -- Rwd.MainConjecture
#check Rwd.StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry
```

The classification uses the bilinear determinant $\det(a,b)=a_1b_2-a_2b_1$.

1. **Transverse open half-plane (separating step).** A line through the origin puts the tip
   of $s_r$ strictly on one side and all other tips strictly on the other.
   The vector sum $u$ of every nonempty proper subset of the remaining
   labels satisfies $\det(s_r,u) \ne 0$.
2. **Strict pentagon.** There are five steps, which can be relabeled so that,
   for every $i$ modulo five, $\det(s_i,s_{i+1})>0$ and
   $0<\det(s_i,s_{i+2})<\det(s_{i+2},s_{i+3})$.

The original conjectured list passes the first test. The integer list
$(2,0),(1,2),(-2,1),(-2,-1),(1,-2)$ passes the second.
The paper numbers steps from $1$; Lean numbers them from $0$.

For a strict pentagon in ring order, mark each jump between non-neighbors,
including the jump from the last label back to the first. The order wins
exactly when the number of marks is even. Doubling the labels modulo five
flips all five marks, so precisely half of the orderings win.

The proof fixes a root label. For a simple walk, the remaining order or its
reverse can be built by joining adjacent blocks whose vector sums make a
strict left turn. Dissecting the polygon gives these joins. Give each
candidate tail an on/off bit. Fix one tail label as the anchor. For
each order of the rest, start at the anchor and try both ends for
each insertion. The parity of the on bits is one answer. The score
that sums determinants over ordered pairs shows that these $(n-2)!$
answers distinguish all settings. Counting both directions gives at most $2(n-2)!$ simple
orders among the $(n-1)!$ rooted orders. The explicit list attains the bound.

The count can include one chosen order with flat joins. At equality this
order is simple too. In fact, any weakly readable block of distinct labels
must start some simple walk. A block that forces a repeated point can
therefore rule out a list. These obstructions leave exactly the two cases above.

| Module | Key Declarations (under `Rwd`) | Scope | Status |
| :--- | :--- | :--- | :--- |
| `Rwd.Basic` | `Plane`, `StepList`, `StepList.waypoint`, `StepList.walk`, `StepList.preimageInWalk`, `StepList.IsSimpleWalk`, `StepList.treatProb`, `maxTreatProb`, `det2`, `det2_plucker` | Step lists, walks, simplicity and probability | Verified |
| `Rwd.Equivalences` | `StepList.isSimpleWalk_iff_injOn_Ico`, `StepList.simple_iff_unique`, `StepList.isSimpleWalk_iff_pairwise_disjoint_halfOpen` | Equivalent simplicity criteria | Verified |
| `Rwd.Symmetries` | `StepList.treatProb_relabel`, `StepList.treatProb_mapLinear`, `StepList.isSimpleWalk_comp_finCycle`, `StepList.isSimpleWalk_comp_reversePerm` | Relabeling, linear maps, rotations and reversal | Verified |
| `Rwd.Conjecture` | `MainConjecture`, `conjecturedList` | Original statement and sharp example | Verified |
| `Rwd.MainLie.Tree` | `MainLie.vector`, `MainLie.Reading`, `MainLie.Weak`, `MainLie.score`, `MainLie.score_append`, `MainLie.card_mixed_le` | Positive and weak readings, score and parity bound | Verified |
| `Rwd.MainLie.Dissection` | `Dissection.goodTail_of_simpleWalk` | Positive dissection of simple polygons | Verified |
| `Rwd.MainLie.Main` | `isGreatest_maxTreatProb`, `treatProb_conjecturedList`, `mainConjecture`, `MainLie.RootedSimple`, `MainLie.treatProb_eq_rootedSimple`, `MainLie.quota`, `StepList.HasTransverseOpenHalfPlane`, `StepList.IsAlternatingFive`, `StepList.IsStrictAlternatingFive`, `StepList.HasStrictPentagon`, `StepList.HasMaximizingGeometry`, `StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry`, `integerPentagon`, `integerPentagon_isStrictAlternatingFive`, `StepList.read`, `StepList.realize_block`, `StepList.treatProb_eq_target_of_separator`, `StepList.Pentagon.color`, `StepList.Pentagon.sign`, `StepList.Pentagon.classify`, `StepList.treatProb_eq_half_of_strictPentagon`, `StepList.escape`, `StepList.ray` | Rooted counts, strictness and the complete theorem | Verified |
| `Rwd.FiveRays` | `FiveRays.rulers`, `FiveRays.not_simple`, `FiveRays.Tri`, `FiveRays.Mark`, `FiveRays.contact`, `FiveRays.joint`, `FiveRays.Rays`, `FiveRays.Rays.center`, `FiveRays.Rays.cover`, `FiveRays.panel` | Crossing tests and the five-ray obstruction | Verified |

### Lean–LaTeX Cross-Referencing

`paper/rwd.tex` uses the Lean blueprint conventions `\lean{...}` for declarations,
`\uses{...}` for dependencies, and `\leanok` for verified results. The
manuscript's Lean tags, Table 1, and the declaration table above are checked
for agreement by `scripts/check.py`.

</details>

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

For follow-up variants and dated research notes, see
[`notes/FRONTIER.md`](notes/FRONTIER.md) and [`AGENTS.md`](AGENTS.md).

---

## Credits

The Lean 4 formalization, mathematical proofs, problem-statement audits, and companion LaTeX paper in this repository were developed with the assistance of **Claude Opus 5.5**, **Gemini 4 Carbon**, **Gemini 4 Neon**, **GPT-6.1 Sol**, **GPT-6.2 Astra**, **GPT-6.2 Sol**, and **GPT-6.3 Astra**.
