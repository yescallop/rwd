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
public import Rwd.HighDepth
public import Rwd.SpitzerBarrier
public import Rwd.LowDepth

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
* `Rwd.HighDepth`: general closed Tukey depth `HasClosedDepth`, universal 3-step self-intersection
  lemma, sharp origin-enclosing triple lower bound, stopping-time 3-block factorization, linear-
  depth exponential decay, full confirmation of `MainConjecture` for `d ≥ 30 √(n log n)`, and
  intermediate-depth band reduction `3 ≤ d ≤ ⌊30 √(n log n)⌋`.
* `Rwd.SpitzerBarrier`: zero-sum cyclic root uniqueness, finite Bohnenblust–Spitzer bijection
  (`prefixMax` vs `cyclePosSum`), elementary binomial atom bound, Beta-Binomial cycle-sum exposure
  recursion, and the uniform `O(1/(1 + r))` prefix-maximum barrier (`prefixMax_barrier_le`).
* `Rwd.LowDepth`: harmonic sum bound, general-position perturbation, universal extremum-orientation
  obstruction, supporting chord with marked ends (`exists_supporting_chord_marked_ends`), quadratic
  and barrier-weighted low-Tukey-depth bounds (`treatProb_le_quad_of_closedDepth`,
  `treatProb_le_of_closedDepth`), and unconditional uniform vanishing
  (`treatProb_le_uniform`, `maxTreatProb_le_uniform`, `tendsto_maxTreatProb_zero`).
-/
