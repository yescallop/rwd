/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic

/-! # Simplicity means that the half-open step segments are pairwise disjoint. -/

@[expose] public section

namespace Rwd.StepList

variable {n : ℕ} (s : StepList n)

/-- A simple walk visits no point twice on the half-open time interval. -/
theorem isSimpleWalk_iff_injOn_Ico (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔ Set.InjOn (s.walk π) (Set.Ico (0 : ℝ) n) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have ends : s.walk π 0 = 0 ∧ s.walk π n = 0 := by simp [walk]
  simp only [IsSimpleWalk, preimageInWalk, Set.encard_eq_two, Set.encard_eq_one,
    Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    Set.forall_mem_image, Set.mem_Icc, Set.InjOn, Set.mem_Ico]
  refine ⟨by grind, fun inj ↦ ?_⟩
  refine ⟨⟨0,n,h.ne,?_⟩, fun a _ _ ↦ ⟨a, ?_⟩⟩ <;> grind

/-- Each point on a simple walk has one address: step and fraction in [0,1). -/
lemma simple_iff_unique (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔ 0 < n ∧ ∀ i j : Fin n, ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ u ∈ Set.Ico (0 : ℝ) 1,
      s.waypoint π i.val + t • s.steps (π i) = s.waypoint π j.val + u • s.steps (π j) →
      i = j ∧ t = u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [IsSimpleWalk, preimageInWalk, Set.ofPred_and, walk]
  rw [and_iff_right hn, s.isSimpleWalk_iff_injOn_Ico hn]
  let addr : Set.Ico (0 : ℝ) n ≃ Fin n × Set.Ico (0 : ℝ) 1 := {
    toFun t := (⟨⌊t.val⌋₊, (Nat.floor_lt t.prop.1).mpr t.prop.2⟩,
      ⟨t.val - ⌊t.val⌋₊, Nat.zero_le_self_sub_floor t.prop.1, Nat.self_sub_floor_lt_one _⟩)
    invFun p := ⟨p.2.val + p.1.val, add_nonneg p.2.prop.1 (Nat.cast_nonneg _),
      (add_lt_add_left p.2.prop.2 _).trans_le (by rw [add_comm]; exact_mod_cast p.1.isLt)⟩
    left_inv p := by ext; simp
    right_inv p := by
      ext <;> simp [Nat.floor_add_natCast p.2.prop.1, Nat.floor_eq_zero.mpr p.2.prop.2] }
  rw [Set.injOn_iff_injective, ← addr.symm.injective_comp]
  simp only [Function.Injective, Function.comp_apply, Set.domRestrict_apply, walk,
    ← Set.mem_Ico, Subtype.coe_prop, ↓reduceDIte]
  simp +contextual [addr, Nat.floor_add_natCast, Nat.floor_eq_zero.mpr, Set.mem_Ico]
  grind only

/-- Two different steps of a simple walk cannot meet on their half-open segments. -/
theorem isSimpleWalk_iff_pairwise_disjoint_halfOpen (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔ Pairwise (Function.onFun Disjoint (s.halfOpenStepSeg π)) := by
  simp only [s.simple_iff_unique, and_iff_right hn, Pairwise, Function.onFun,
    halfOpenStepSeg, Set.disjoint_iff_forall_ne, Set.forall_mem_image]
  grind only [smul_left_inj, s.nonzero, add_right_inj]

end Rwd.StepList
