FORMALIZED | GPT-6.2 Astra, GPT-6.3 Astra

# Complete Maximizer Classification and Compact Book Proof

## Result

The Lean 4 library now proves both the sharp optimal treat probability and the
complete, unconditional characterization of all maximizing step lists for every
$n \ge 3$, without general-position, distinct-vector, or non-collinearity
assumptions:

- **`Rwd.mainConjecture : Rwd.MainConjecture`** (`Rwd/MainLie/Main.lean`):
  $p^*(n) = 2 / (n - 1)$ for all $n \ge 3$, attained by `Rwd.conjecturedList`.
- **`Rwd.StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry`**
  (`Rwd/MainLie/Main.lean`): for every admissible `s : StepList n` ($n \ge 3$),
  `s.treatProb = 2 / ((n : ℝ) - 1) ↔ s.HasMaximizingGeometry`, where
  `HasMaximizingGeometry s` is the disjunction of two geometric families:
  1. **`HasTransverseOpenHalfPlane`**: there exist a step $s_a$ and a linear
     functional $\ell : \mathbb{R}^2 \to \mathbb{R}$ with $\ell(s_a) > 0$,
     $\ell(s_j) < 0$ for all $j \ne a$, and
     $\det(s_a, \sum_{j \in S} s_j) \ne 0$ for every nonempty proper subset
     $S \subsetneq [n] \setminus \{a\}$. (This is the unique maximizing family
     for all $n \ne 5$.)
  2. **`HasStrictPentagon`**: $n = 5$ and $s$ relabels to an
     `IsStrictAlternatingFive` list satisfying $\det(s_i, s_{i+1}) > 0$ and
     $0 < \det(s_i, s_{i+2}) < \det(s_{i+2}, s_{i+3})$ for all $i \pmod 5$.
     Moreover, `StepList.Pentagon.classify` characterizes every winning ordering
     of a strict pentagon individually: a permutation is simple if and only if
     its cyclic order has an even number of diagonal ($\pm 2$) jumps.

## Compact Architecture (9 Lean files, 1,573 lines)

Across the maximizer discovery and Book-proof compaction campaign (from `v1.0.0`
at 17 files / 8,510 lines for the upper bound alone, through the initial 45-file
/ 15,110-line Lean classification, to the final 9-file / 1,573-line unified
library), every heavy auxiliary layer was replaced by elementary planar algebra:

1. **Core definitions and symmetries (281 lines across 4 files)**:
   `Rwd/Basic.lean` (108L), `Rwd/Conjecture.lean` (34L),
   `Rwd/Equivalences.lean` (58L), and `Rwd/Symmetries.lean` (81L). The
   standalone consumer `scripts/Reference.lean` proves definitional (`rfl` /
   `Iff.rfl`) equality of `walk`, `IsSimpleWalk`, `treatProb`, `maxTreatProb`,
   `MainConjecture`, and `HasMaximizingGeometry` against the audited statements.
2. **Parity / $\mathbb{F}_2$ Lie count (`Rwd/MainLie/Tree.lean`, 135 lines)**:
   Uses `LieRing.ofAssociativeRing` on `AddMonoid.End (List α → ZMod 2)` and
   lexicographic tie-breaking on `(score, isWeak)` to prove `card_mixed_le`:
   at most $(m - 1)!$ permutations admit a strict positive bracketing, even
   when one designated permutation is allowed to use flat (`det ≥ 0`) joins.
3. **Winding-free single-support dissection (`Rwd/MainLie/Dissection.lean`,
   352 lines)**: Replaces turning angles, signed ray-crossing parity, and
   triangulation graphs with a single linear barrier swept from a farthest
   vertex (`blade` + `readPolygon`), folding directly into an abstract `Test B`
   eliminator parameterized by `Orient B`.
4. **Pure-determinant five-ray obstruction (`Rwd/FiveRays.lean`, 215 lines)**:
   Eliminates general-position perturbation, ray sorting, 6-block compression,
   and finite computer certificates. Every deep maximizing list satisfies a
   local `Panel` contract built on the Plücker "two-of-three" rule (`neighbor`):
   the least-marked-determinant triangle directly extends to a five-pointed star
   (`panel`), all five of its triples are center-marked (`Rays.center`), and no
   sixth label can coexist with the star (`Rays.cover`).
5. **Unified assembly and pentagon parity (`Rwd/MainLie/Main.lean`, 567 lines)**:
   Combines `quota`, zero-spare-step weak prefix realization (`realize_block`),
   extremal-area rotations (`treatProb_eq_target_of_separator`), double-escape
   tilt (`shallow`), even-diagonal-jump pentagon parity (`Pentagon.classify`),
   all invariance corollaries, and the explicit witnesses `conjecturedList` and
   `integerPentagon`.

## Verification Summary

- `python3 scripts/check.py` passes all four gates cleanly (static sync across
  all 9 Lean modules, pure-ASCII `paper/rwd.tex`, Table 1, and
  `README.md`; warning-fatal project-only cold Lean build with default
  heartbeats and no `decide +kernel` or chained `fin_cases`; exhaustive kernel
  axiom audit across all production constants plus `scripts/Reference.lean`,
  using only `[propext, Classical.choice, Quot.sound]`; and cold `pdflatex`
  compilation).
- Alternative non-dissection / contact-sweep routes were also explored during
  the campaign and confirmed independently, but remained longer than the
  retained 1,573-line proof and were kept out of the verified trunk.
