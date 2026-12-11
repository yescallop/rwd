/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.Geometry
public import Rwd.MainLie.Rooted
public import Rwd.MainLie.Score
public import Rwd.MainLie.Shuffle

/-!
# The sharp simplicity probability for arbitrary planar step lists

Positive cyclic dissections provide a positive parenthesization for a counterclockwise
simple walk rooted at a fixed labeled edge. Each such parenthesization leads its flip support
in signed area. Over characteristic two the support rows cancel on complementary shuffles;
their rank is bounded by the number of words with one fixed first letter. Reversal and
cyclic rooting then give the upper bound, and the known extremal list attains it.
-/

@[expose] public section

namespace Rwd

/-- Among the orders of `m` labeled vectors, at most `(m-1)!` have a positive
parenthesization. The vectors need not sum to zero or even be distinct. -/
theorem MainLie.card_goodPerms_le_factorial {m : ℕ} (v : Fin m → Plane) (hm : 0 < m) :
    (MainLie.goodPerms v).card ≤ (m - 1).factorial :=
  MainLie.card_goodPerms_le_of_rankCap v fun t hnodup hli =>
    MainLie.card_le_factorial_of_linearIndependent_supportRow ⟨0, hm⟩ t hnodup hli

/-- The maximum treat probability is `2 / (n - 1)` for every `n ≥ 3`. -/
theorem mainConjecture : MainConjecture :=
  MainLie.mainConjecture_of_cyclicGood_of_card
    (fun P hP => P.cyclicGood_edges_of_turningSum hP)
    MainLie.card_goodPerms_le_factorial

end Rwd
