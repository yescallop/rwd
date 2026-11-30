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
public import Rwd.Certificates
public import Rwd.CyclicMaxima
public import Rwd.PermutationMaxima
public import Rwd.LowDepth
public import Rwd.CountingCertificates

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
* `Rwd.LowDepth`: harmonic sum bound, general-position perturbation, universal extremum-orientation
  obstruction, Jarvis-march upper-hull edge lemma, universal cyclic-shift argmax bound, and all-`d`
  low-Tukey-depth upper bounds
  `p(s) ≤ d(d - 1)/(n - 1) + 2 d(d - 1)(2d - 1) H_n / (n - 1) ≤ 4 d³ (1 + log n) / (n - 1)`.
* `Rwd.Certificates`: angular and determinant obstructions for both nine-step witnesses,
  and deterministic cycle-sum confinement.
* `Rwd.CyclicMaxima`: strict peaks on translated integer windows and their spacing bound.
* `Rwd.PermutationMaxima`: lifted prefix heights and the sharper cyclic-root and permutation counts.
* `Rwd.CountingCertificates`: weighted forbidden-pattern and inverse-multiplicity certificates.
-/
