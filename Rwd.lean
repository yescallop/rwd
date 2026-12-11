/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic
public import Rwd.Conjecture
public import Rwd.DepthTwo
public import Rwd.Equivalences
public import Rwd.HalfPlane
public import Rwd.HighDepth
public import Rwd.LowDepth
public import Rwd.MainLie.Cycle
public import Rwd.MainLie.Dissection
public import Rwd.MainLie.DissectionSupport
public import Rwd.MainLie.Main
public import Rwd.MainLie.Polygon
public import Rwd.MainLie.Ray
public import Rwd.MainLie.Tree
public import Rwd.SmallCases
public import Rwd.Symmetries

/-!
# The Problem of the Randomly Walked Dog

The planar maximum is `2 / (n - 1)` for every `n ≥ 3` (`Rwd.mainConjecture`).
Positive cyclic dissections and maximal area in multilinear brackets prove
the upper bound. The core contains the original audited formal statement and
the sharp example. The separate maximizer-support modules supply half-plane,
small-case, depth, and perturbation tools for studying equality.
-/
