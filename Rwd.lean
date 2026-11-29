/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic
public import Rwd.Equivalences
public import Rwd.Symmetries
public import Rwd.Conjecture
public import Rwd.HalfPlane
public import Rwd.DepthTwo
public import Rwd.SmallCases

/-!
# The Problem of the Randomly Walked Dog

Root library module importing the full Lean 4 formalization of the *Problem of the Randomly
Walked Dog*:
* `Rwd.Basic`: admissible step lists, continuous polygonal walks, simplicity, and treat probability.
* `Rwd.Equivalences`: equivalent characterizations of simplicity (Proposition 2.5) and backtracking.
* `Rwd.Symmetries`: relabeling, `GL₂(ℝ)`, and dihedral `D_n` invariances (Proposition 3.1).
* `Rwd.Conjecture`: attainment of `maxTreatProb`, Conjecture 4.1, and the `2/(n-1)` lower bound.
* `Rwd.HalfPlane`: general upper bounds for collinear lists, opposite pairs, and the closed
  half-plane (Tukey depth `1`) regime, exact equality on the generic open half-plane cone, and the
  monotone two-chain crossing lemma.
* `Rwd.DepthTwo`: openness of walk simplicity, lower semicontinuity of `treatProb`, the closed
  Tukey-depth-2 upper bound (`treatProb ≤ 2/(n-1)` for all `n ≥ 3`), and reduction of
  `MainConjecture` to Tukey depth `≥ 3`.
* `Rwd.SmallCases`: confirmation of the conjecture for `n = 3, 4, 5, 6`, reductions of
  `MainConjecture` to `n ≥ 6` (depth `≥ 2`) and `n ≥ 7` (depth `≥ 3`), and the explicit depth-2
  maximizer `depthTwoPentagon`.
-/
