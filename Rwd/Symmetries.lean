/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Equivalences

/-! # Relabeling, linear maps and reading the same loop from a new start -/

@[expose] public section

namespace Rwd.StepList

variable {n : ℕ} (s : StepList n) (σ : Equiv.Perm (Fin n)) (A : Plane ≃ₗ[ℝ] Plane)

/-- Relabel the steps without changing their arrows. -/
def relabel : StepList n where
  steps i := s.steps (σ i)
  nonzero i := s.nonzero (σ i)
  sum_eq_zero := by rw [Equiv.sum_comp σ s.steps, s.sum_eq_zero]

/-- Relabeling preserves the chance of a simple loop. -/
theorem treatProb_relabel : (s.relabel σ).treatProb = s.treatProb := by
  unfold treatProb
  congr 2
  exact Nat.card_congr ((Equiv.mulLeft σ).subtypeEquiv fun _ ↦ Iff.rfl)

/-- Apply an invertible linear map to every arrow. -/
def mapLinear : StepList n where
  steps i := A (s.steps i)
  nonzero i h := s.nonzero i (A.injective (h.trans (map_zero A).symm))
  sum_eq_zero := by rw [← map_sum, s.sum_eq_zero, map_zero]

/-- An invertible linear map preserves the chance of a simple loop. -/
theorem treatProb_mapLinear : (s.mapLinear A).treatProb = s.treatProb := by
  simp only [treatProb, simple_iff_unique, waypoint, mapLinear, ← map_smul, ← map_sum, ← map_add,
    A.injective.eq_iff]

/-- Move a prescribed position to the start: translate every point by the same amount. -/
theorem isSimpleWalk_comp_finCycle (π : Equiv.Perm (Fin n)) (j : Fin n) :
    s.IsSimpleWalk (π * finCycle j) ↔ s.IsSimpleWalk π := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  have pos (i : Fin (m + 1)) : s.waypoint (π * finCycle j) i.val =
      s.waypoint π (i + j).val - s.waypoint π j.val := by
    refine Fin.inductionOn i (by simp) ?_
    intro k ih
    rw [← Fin.coeSucc_eq_succ, add_right_comm]
    simp only [waypoint_succ, ih, Equiv.Perm.mul_apply, finCycle_apply, sub_add_eq_add_sub]
  rw [s.simple_iff_unique, s.simple_iff_unique]
  apply and_congr_right' (Equiv.forall₂_congr (finCycle j) (finCycle j) ?_)
  simp [pos, sub_add_eq_add_sub]

/-- A reversed prefix complements a forward one. Reflect each fraction
inside its step and move a vertex to the start of the next step. -/
theorem isSimpleWalk_comp_reversePerm (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk (π * Fin.revPerm) ↔ s.IsSimpleWalk π := by
  suffices ∀ σ, s.IsSimpleWalk σ → s.IsSimpleWalk (σ * Fin.revPerm) from
    ⟨fun h ↦ by simpa using this (π * Fin.revPerm⁻¹) h, this π⟩
  intro π h
  rw [s.simple_iff_unique] at h ⊢
  have : NeZero n := ⟨h.1.ne'⟩
  have start (i : Fin n) : s.waypoint (π * Fin.revPerm) i.val =
      -s.waypoint π (i.rev.val + 1) := by
    rw [eq_neg_iff_add_eq_zero, waypoint, Finset.sum_filter, ← Equiv.sum_comp Fin.revPerm]
    simpa [waypoint, Fin.rev_lt_iff, -Fin.val_rev, Finset.sum_filter, relabel] using
      (Finset.sum_filter_add_sum_filter_not _ (i.rev < ·) _).trans (s.relabel π).sum_eq_zero
  let k (i : Fin n) (t : ℝ) := if t = 0 then i.rev + 1 else i.rev
  let r (t : ℝ) := if t = 0 then 0 else 1 - t
  have back (i : Fin n) (t : ℝ) :
      s.waypoint π (k i t).val + r t • s.steps (π (k i t)) =
        -(s.waypoint (π * Fin.revPerm) i.val + t • s.steps (π i.rev)) := by
    by_cases h : t = 0 <;> simp [k, r, h, waypoint_succ, -Fin.val_rev, start, sub_smul]
    abel
  refine ⟨h.1, fun i j t ht u hu e ↦ ?_⟩
  have same := h.2 (k i t) (k j u) (r t) (by grind) (r u) (by grind)
    (by simp only [back, neg_inj]; exact e)
  grind only [Fin.rev_inj, Set.mem_Ico, add_left_inj]

end Rwd.StepList
