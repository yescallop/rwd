/-
Semantic regression test. The declarations in the Reference namespace are copied
from the pre-compaction formalization (matching the v1.0.0 problem definitions
and the original maximizer definitions). Only the enclosing namespace differs.
This file is a separate consumer of Rwd, not a dependency or part of either proof.
-/
import Rwd

namespace Reference

abbrev Plane := ℝ × ℝ

def det2 (x y : Plane) : ℝ :=
  x.1 * y.2 - x.2 * y.1

structure StepList (n : ℕ) where
  /-- The `n` displacement vectors. -/
  steps : Fin n → Plane
  /-- Every step has positive distance (is nonzero). -/
  nonzero : ∀ i, steps i ≠ 0
  /-- Walking all steps returns to the origin. -/
  sum_eq_zero : ∑ i, steps i = 0

namespace StepList

variable {n : ℕ} (s : StepList n)

def waypoint (π : Equiv.Perm (Fin n)) (k : ℕ) : Plane :=
  ∑ i : Fin n with i.val < k, s.steps (π i)

noncomputable def walk (π : Equiv.Perm (Fin n)) (t : ℝ) : Plane :=
  if h : 0 ≤ t ∧ t < (n : ℝ) then
    have hk : Nat.floor t < n := by exact_mod_cast (Nat.floor_lt h.1).mpr h.2
    s.waypoint π (Nat.floor t) + (t - (Nat.floor t : ℝ)) • s.steps (π ⟨Nat.floor t, hk⟩)
  else
    0

def preimageInWalk (π : Equiv.Perm (Fin n)) (x : Plane) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) n | s.walk π t = x}

def IsSimpleWalk (π : Equiv.Perm (Fin n)) : Prop :=
  (s.preimageInWalk π 0).encard = 2 ∧
  ∀ x ∈ s.walk π '' Set.Icc (0 : ℝ) n, x ≠ 0 → (s.preimageInWalk π x).encard = 1

noncomputable def treatProb : ℝ :=
  (Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} : ℝ) / (Nat.factorial n : ℝ)

def relabel (σ : Equiv.Perm (Fin n)) : StepList n where
  steps i := s.steps (σ i)
  nonzero i := s.nonzero (σ i)
  sum_eq_zero := by rw [Equiv.sum_comp σ s.steps, s.sum_eq_zero]

end StepList

noncomputable def maxTreatProb (n : ℕ) : ℝ :=
  sSup (Set.range (StepList.treatProb (n := n)))

def MainConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → maxTreatProb n = 2 / ((n : ℝ) - 1)

namespace StepList

def IsAlternatingFive (s : StepList 5) : Prop :=
  ∀ i : Fin 5, 0 < det2 (s.steps i) (s.steps (i + 1)) ∧ 0 < det2 (s.steps i) (s.steps (i + 2))

def HasTransverseOpenHalfPlane {n : ℕ} (s : StepList n) : Prop :=
  ∃ (a : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ), 0 < ℓ (s.steps a) ∧
    (∀ j, j ≠ a → ℓ (s.steps j) < 0) ∧
    ∀ S : Finset (Fin n), a ∉ S → S.Nonempty → S ≠ Finset.univ.erase a →
      det2 (s.steps a) (∑ j ∈ S, s.steps j) ≠ 0

def IsStrictAlternatingFive (s : StepList 5) : Prop :=
  s.IsAlternatingFive ∧ ∀ i : Fin 5,
    det2 (s.steps i) (s.steps (i + 2)) <
      det2 (s.steps (i + 2)) (s.steps (i + 3))

def HasStrictPentagon : {n : ℕ} → StepList n → Prop
  | 5, s => ∃ σ : Equiv.Perm (Fin 5), (s.relabel σ).IsStrictAlternatingFive
  | _, _ => False

def HasMaximizingGeometry {n : ℕ} (s : StepList n) : Prop :=
  s.HasTransverseOpenHalfPlane ∨ s.HasStrictPentagon

end StepList

/- These comparisons do not use either headline theorem. -/
def lists (n : ℕ) : StepList n ≃ Rwd.StepList n where
  toFun s := ⟨s.steps, s.nonzero, s.sum_eq_zero⟩
  invFun s := ⟨s.steps, s.nonzero, s.sum_eq_zero⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {n : ℕ}

theorem sameWalk (s : StepList n) (π : Equiv.Perm (Fin n)) :
    s.walk π = (lists n s).walk π := rfl

theorem sameEvent (s : StepList n) (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔ (lists n s).IsSimpleWalk π := Iff.rfl

theorem sameProbability (s : StepList n) : s.treatProb = (lists n s).treatProb := rfl

theorem sameShape (s : StepList n) :
    s.HasMaximizingGeometry ↔ (lists n s).HasMaximizingGeometry := by
  refine or_congr Iff.rfl ?_
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact Iff.rfl

theorem sameBest (n : ℕ) : maxTreatProb n = Rwd.maxTreatProb n := by
  unfold maxTreatProb Rwd.maxTreatProb
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨s,h⟩ => ⟨lists n s,h⟩, fun ⟨s,h⟩ => ⟨(lists n).symm s,h⟩⟩

theorem sameBound : MainConjecture ↔ Rwd.MainConjecture := by
  simp only [MainConjecture, Rwd.MainConjecture, sameBest]

theorem sameClassification (s : StepList n) :
    (s.treatProb = 2 / ((n : ℝ) - 1) ↔ s.HasMaximizingGeometry) ↔
      ((lists n s).treatProb = 2 / ((n : ℝ) - 1) ↔ (lists n s).HasMaximizingGeometry) := by
  rw [sameProbability, sameShape]

-- Recover the old statements using only the new library and these equivalences.
theorem mainConjecture : MainConjecture := sameBound.mpr Rwd.mainConjecture

theorem treatProb_eq_maximum_iff_hasMaximizingGeometry (s : StepList n) (hn : 3 ≤ n) :
    s.treatProb = 2 / ((n : ℝ) - 1) ↔ s.HasMaximizingGeometry :=
  (sameClassification s).mpr ((lists n s).treatProb_eq_maximum_iff_hasMaximizingGeometry hn)

#print axioms Reference.sameBound
#print axioms Reference.sameClassification
#print axioms Reference.mainConjecture
#print axioms Reference.treatProb_eq_maximum_iff_hasMaximizingGeometry

end Reference
