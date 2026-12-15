/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic

/-! # The Main Conjecture and the Conjectured List -/

@[expose] public section

namespace Rwd

/-- The explicit sharp step list:
`s_0 = (2 - n, 0)`, `s_1 = (0, 2 - n)`, and `s_i = (1, 1)` for `2 ≤ i < n`. -/
def conjecturedList (n : ℕ) (hn : 3 ≤ n) : StepList n where
  steps i :=
    if i.val = 0 then (2 - (n : ℝ), 0)
    else if i.val = 1 then (0, 2 - (n : ℝ))
    else (1, 1)
  nonzero i := by
    split_ifs <;> simp [Prod.ext_iff, sub_eq_zero] <;> norm_cast <;> omega
  sum_eq_zero := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    ext <;> simp [Finset.sum_const, Nat.cast_add]

/-- The largest treat probability for each size at least three is 2 / (n - 1). -/
def MainConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → maxTreatProb n = 2 / ((n : ℝ) - 1)

end Rwd
