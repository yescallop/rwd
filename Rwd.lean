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
public import Rwd.SmallCases

/-!
# The Problem of the Randomly Walked Dog

Root library module importing the full Lean 4 formalization of the *Problem of the Randomly
Walked Dog*:
* `Rwd.Basic`: admissible step lists, continuous polygonal walks, simplicity, and treat probability.
* `Rwd.Equivalences`: equivalent characterizations of simplicity (Proposition 2.5) and backtracking.
* `Rwd.Symmetries`: relabeling, `GL₂(ℝ)`, and dihedral `D_n` invariances (Proposition 3.1).
* `Rwd.Conjecture`: attainment of `maxTreatProb`, Conjecture 4.1, and the `2/(n-1)` lower bound.
* `Rwd.SmallCases`: confirmation of the conjecture for `n = 3` and `n = 4` (Proposition 4.4).
-/
