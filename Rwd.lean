/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic
public import Rwd.Conjecture
public import Rwd.Equivalences
public import Rwd.FiveRays
public import Rwd.MainLie.Dissection
public import Rwd.MainLie.Main
public import Rwd.MainLie.Tree
public import Rwd.Symmetries

/-!
# The Problem of the Randomly Walked Dog

The planar maximum is `2 / (n - 1)` for every `n ≥ 3` (`Rwd.mainConjecture`).
The maximizing lists are characterized by
`Rwd.StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry`.
-/
