/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Fin

/-! # The Problem of the Randomly Walked Dog: basic definitions -/

@[expose] public section

namespace Rwd

/-- Plane points and arrows are pairs of real coordinates. -/
abbrev Plane := ℝ × ℝ

/-! ### 2D determinant and linear algebra on `Plane` -/

/-- The determinant is a linear functional in each arrow. -/
def det2 : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  .smulRight (.fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ) - .smulRight (.snd ℝ ℝ ℝ) (.fst ℝ ℝ ℝ)

lemma det2_apply (x y : Plane) : det2 x y = x.1 * y.2 - x.2 * y.1 := rfl

@[simp] lemma det2_self (x : Plane) : det2 x x = 0 := sub_eq_zero.mpr (mul_comm ..)

lemma det2_swap (x y : Plane) : det2 y x = -det2 x y := by simp [det2_apply, neg_sub, mul_comm]

/-- Plücker / Cramer identity in `ℝ²`: `(b ∧ d) a + (d ∧ a) b + (a ∧ b) d = 0`. -/
lemma det2_plucker (a b d : Plane) : det2 b d • a + det2 d a • b + det2 a b • d = 0 := by
  ext <;> simp [det2_apply] <;> ring

/-- The clockwise quarter-turn has positive determinant against its source. -/
lemma det2_rot_pos {x : Plane} (hx : x ≠ 0) : 0 < det2 (x.2, -x.1) x := by
  simp only [det2_apply, neg_mul, sub_neg_eq_add, ← sq, add_comm]
  exact lt_of_le_of_ne (by positivity) fun e ↦ hx (Prod.ext_iff.mpr (sq_add_sq_eq_zero.mp e.symm))

/-- When one coefficient vanishes, the three-vector identity has only two terms. -/
lemma exists_smul_of_det2_eq_zero {x y : Plane} (hx : x ≠ 0) (h : det2 x y = 0) :
    ∃ r : ℝ, y = r • x := by
  let w := (x.2, -x.1)
  refine ⟨det2 w y / det2 w x, ?_⟩
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (det2_rot_pos hx).ne', eq_comm]
  simpa [h, det2_swap w y, neg_add_eq_zero] using det2_plucker w x y

/-- An admissible list of n labeled, nonzero steps that add to zero. -/
structure StepList (n : ℕ) where
  steps : Fin n → Plane
  nonzero : ∀ i, steps i ≠ 0
  sum_eq_zero : ∑ i, steps i = 0

/-! ### Waypoints, continuous walks, simplicity, and treat probability -/

namespace StepList

variable {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))

/-- The `k`-th waypoint (partial sum) along the walk ordered by `π`. -/
def waypoint (k : ℕ) : Plane :=
  ∑ i : Fin n with i.val < k, s.steps (π i)

@[simp] lemma waypoint_ends : s.waypoint π 0 = 0 ∧ s.waypoint π n = 0 := by
  simp [waypoint, Equiv.sum_comp π s.steps, s.sum_eq_zero]

/-- One step advances the waypoint, including across the join. -/
lemma waypoint_succ [NeZero n] (i : Fin n) :
    s.waypoint π (i + 1).val = s.waypoint π (i.val + 1) ∧
    s.waypoint π (i.val + 1) = s.waypoint π i.val + s.steps (π i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  refine ⟨by rw [Fin.val_add_one]; split <;> simp_all, ?_⟩
  simp [waypoint, Finset.filter_ge_eq_Iic, Finset.filter_gt_eq_Iio, Finset.sum_Iio_add_eq_sum_Iic]

/-- The walk takes unit time per step and is zero outside the walking interval. -/
noncomputable def walk (t : ℝ) : Plane :=
  if h : 0 ≤ t ∧ t < (n : ℝ) then
    s.waypoint π ⌊t⌋₊ + (t - ⌊t⌋₊) • s.steps (π ⟨⌊t⌋₊, (Nat.floor_lt h.1).mpr h.2⟩)
  else 0

/-- The `k`-th half-open step segment `h_k = [v_k, v_{k+1})`. -/
def halfOpenStepSeg (k : Fin n) : Set Plane :=
  (fun t : ℝ ↦ s.waypoint π k.val + t • s.steps (π k)) '' Set.Ico 0 1

/-- The set of times in `[0, n]` at which the walk visits `x`. -/
def preimageInWalk (x : Plane) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) n | s.walk π t = x}

/-- Home occurs twice; every other visited point occurs once. -/
def IsSimpleWalk : Prop :=
  (s.preimageInWalk π 0).encard = 2 ∧
  ∀ x ∈ s.walk π '' Set.Icc (0 : ℝ) n, x ≠ 0 → (s.preimageInWalk π x).encard = 1

/-- The treat probability `p(s)`: the fraction of permutations `π ∈ S_n` whose walk is simple. -/
noncomputable def treatProb : ℝ :=
  (Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} : ℝ) / (Nat.factorial n : ℝ)

end StepList

/-- Supremum treat probability over admissible lists of length n. -/
noncomputable def maxTreatProb (n : ℕ) : ℝ :=
  sSup (Set.range (StepList.treatProb (n := n)))

end Rwd
