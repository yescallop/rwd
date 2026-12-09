/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyFinite

/-!
# The Problem of the Randomly Walked Dog: Core Definitions

This file contains the core mathematical definitions for the *Problem of the Randomly Walked Dog*:
* `Rwd.Plane` and `Rwd.det2`: the Euclidean plane `ℝ × ℝ`, the 2D determinant (signed area), and
  their links to `LinearIndependent` and `GL₂(ℝ)` (`Plane ≃ₗ[ℝ] Plane`),
* `Rwd.StepList`: admissible `n`-tuples of nonzero steps in `ℝ²` summing to `0`,
* `Rwd.closedSeg` and `Rwd.halfOpenSeg`: closed (`= segment ℝ`) and half-open line segments,
* `Rwd.StepList.waypoint` and `Rwd.StepList.walk`: partial sums and the continuous piecewise-affine
  walk associated with a permutation `π : Equiv.Perm (Fin n)`,
* `Rwd.StepList.IsSimpleWalk` and `Rwd.StepList.treatProb`: the simplicity ("treat") condition and
  its probability under a uniformly random permutation,
* `Rwd.maxTreatProb`: the supremum (maximum) treat probability over all admissible `n`-step lists.
-/

@[expose] public section

namespace Rwd

/-- The ambient plane `ℝ²`, represented by coordinate pairs.

Note: as a product `ℝ × ℝ`, Mathlib equips `Plane` with the `ℓ∞` product norm
`‖(x, y)‖ = max |x| |y|` rather than the Euclidean `ℓ₂` norm. All core definitions (`StepList`,
`walk`, `IsSimpleWalk`, `treatProb`, `maxTreatProb`) are norm-free and `GL₂(ℝ)`-invariant, and the
product topology coincides with the Euclidean topology. -/
abbrev Plane := ℝ × ℝ

/-! ### 2D determinant and linear algebra on `Plane` -/

/-- The two-dimensional determinant (signed area / wedge product) `x ∧ y = x₁ y₂ - x₂ y₁`. -/
def det2 (x y : Plane) : ℝ :=
  x.1 * y.2 - x.2 * y.1

@[simp] lemma det2_self (x : Plane) : det2 x x = 0 := by unfold det2; ring

@[simp] lemma det2_zero_right (x : Plane) : det2 x 0 = 0 := by simp [det2]

lemma det2_swap (x y : Plane) : det2 y x = -det2 x y := by unfold det2; ring

@[simp] lemma det2_neg_left (x y : Plane) : det2 (-x) y = -det2 x y := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] lemma det2_neg_right (x y : Plane) : det2 x (-y) = -det2 x y := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] lemma det2_add_left (x y z : Plane) : det2 (x + y) z = det2 x z + det2 y z := by
  simp only [det2, Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma det2_add_right (x y z : Plane) : det2 x (y + z) = det2 x y + det2 x z := by
  simp only [det2, Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma det2_sub_right (x y z : Plane) : det2 x (y - z) = det2 x y - det2 x z := by
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

@[simp] lemma det2_smul_left (c : ℝ) (x y : Plane) : det2 (c • x) y = c * det2 x y := by
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp] lemma det2_smul_right (c : ℝ) (x y : Plane) : det2 x (c • y) = c * det2 x y := by
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Plücker / Cramer identity in `ℝ²`: `(b ∧ d) a + (d ∧ a) b + (a ∧ b) d = 0`. -/
lemma det2_plucker (a b d : Plane) :
    det2 b d • a + det2 d a • b + det2 a b • d = 0 := by
  ext <;> simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

/-- Four-vector Grassmann–Plücker identity in `ℝ²`:
`(a ∧ b)(c ∧ d) - (a ∧ c)(b ∧ d) + (a ∧ d)(b ∧ c) = 0`. -/
lemma det2_grassmann (a b c d : Plane) :
    det2 a b * det2 c d - det2 a c * det2 b d + det2 a d * det2 b c = 0 := by
  unfold det2; ring

/-- The linear functional `x ↦ w ∧ x` on `ℝ²`. -/
def det2Linear (w : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun x := det2 w x
  map_add' x y := det2_add_right w x y
  map_smul' c x := det2_smul_right c w x

@[simp] lemma det2Linear_apply (w x : Plane) : det2Linear w x = det2 w x := rfl

/-- If `x ≠ 0` and `x ∧ y = 0`, then `y` is a scalar multiple of `x` (via orthogonal projection). -/
lemma exists_smul_of_det2_eq_zero {x y : Plane} (hx : x ≠ 0) (h : det2 x y = 0) :
    ∃ r : ℝ, y = r • x := by
  have hsq : x.1 ^ 2 + x.2 ^ 2 ≠ 0 := fun h0 =>
    hx (Prod.ext (by simp; nlinarith) (by simp; nlinarith))
  refine ⟨(x.1 * y.1 + x.2 * y.2) / (x.1 ^ 2 + x.2 ^ 2), ?_⟩
  unfold det2 at h
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    field_simp [hsq]
    calc
      y.1 * (x.1 ^ 2 + x.2 ^ 2)
          = x.1 * (y.1 * x.1 + x.2 * y.2) - x.2 * (x.1 * y.2 - x.2 * y.1) := by ring
      _ = x.1 * (y.1 * x.1 + x.2 * y.2) := by rw [h]; ring
  · simp only [Prod.smul_snd, smul_eq_mul]
    field_simp [hsq]
    calc
      y.2 * (x.1 ^ 2 + x.2 ^ 2)
          = x.2 * (x.1 * y.1 + y.2 * x.2) + x.1 * (x.1 * y.2 - x.2 * y.1) := by ring
      _ = x.2 * (x.1 * y.1 + y.2 * x.2) := by rw [h]; ring

/-- Two vectors in `ℝ²` are linearly independent if and only if their 2D determinant is nonzero. -/
lemma det2_ne_zero_iff_linearIndependent (w₁ w₂ : Plane) :
    det2 w₁ w₂ ≠ 0 ↔ LinearIndependent ℝ ![w₁, w₂] := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · intro hdet
    refine ⟨fun h0 => hdet (by simp [det2, h0]), fun a ha => hdet ?_⟩
    rw [← ha, det2_smul_left, det2_self, mul_zero]
  · rintro ⟨hw₂, hnot⟩ hdet
    rw [det2_swap, neg_eq_zero] at hdet
    obtain ⟨r, hr⟩ := exists_smul_of_det2_eq_zero hw₂ hdet
    exact hnot r hr.symm

/-- The invertible linear map `A ∈ GL₂(ℝ)` sending `(1, 0) ↦ w₁` and `(0, 1) ↦ w₂`, constructed
via Cramer's rule when `det2 w₁ w₂ ≠ 0`. -/
noncomputable def linearEquivOfDet2 (w₁ w₂ : Plane) (hdet : det2 w₁ w₂ ≠ 0) :
    Plane ≃ₗ[ℝ] Plane where
  toFun p := p.1 • w₁ + p.2 • w₂
  invFun p := (det2 p w₂ / det2 w₁ w₂, det2 w₁ p / det2 w₁ w₂)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  left_inv p := by
    ext <;> simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right,
      det2_self, mul_zero, zero_add, add_zero, mul_div_cancel_right₀ _ hdet]
  right_inv p := by
    have hp : det2 w₁ w₂ • p = det2 p w₂ • w₁ + det2 w₁ p • w₂ := by
      have h := det2_plucker w₁ w₂ p
      rw [det2_swap p w₂, det2_swap w₁ p, neg_smul, neg_smul] at h
      exact eq_of_sub_eq_zero (by rw [← h]; abel)
    calc
      (det2 p w₂ / det2 w₁ w₂) • w₁ + (det2 w₁ p / det2 w₁ w₂) • w₂
          = (det2 w₁ w₂)⁻¹ • (det2 p w₂ • w₁ + det2 w₁ p • w₂) := by
        simp only [div_eq_inv_mul, mul_smul, smul_add]
      _ = (det2 w₁ w₂)⁻¹ • (det2 w₁ w₂ • p) := by rw [← hp]
      _ = p := inv_smul_smul₀ hdet p

@[simp] lemma linearEquivOfDet2_apply (w₁ w₂ : Plane) (hdet : det2 w₁ w₂ ≠ 0) (p : Plane) :
    linearEquivOfDet2 w₁ w₂ hdet p = p.1 • w₁ + p.2 • w₂ := rfl

/-! ### Admissible step lists and line segments -/

/-- An admissible list of `n` steps: an `n`-tuple of nonzero vectors in `ℝ²` summing to `0`. -/
structure StepList (n : ℕ) where
  /-- The `n` displacement vectors. -/
  steps : Fin n → Plane
  /-- Every step has positive distance (is nonzero). -/
  nonzero : ∀ i, steps i ≠ 0
  /-- Walking all steps returns to the origin. -/
  sum_eq_zero : ∑ i, steps i = 0

/-- The closed line segment `[a, b]` from `a` to `b` in `ℝ²`. -/
def closedSeg (a b : Plane) : Set Plane :=
  (fun t : ℝ => a + t • (b - a)) '' Set.Icc 0 1

/-- The half-open line segment `[a, b)` from `a` to `b` in `ℝ²`. -/
def halfOpenSeg (a b : Plane) : Set Plane :=
  (fun t : ℝ => a + t • (b - a)) '' Set.Ico 0 1

lemma closedSeg_eq_segment (a b : Plane) : closedSeg a b = segment ℝ a b :=
  (segment_eq_image' ℝ a b).symm

lemma halfOpenSeg_subset_closedSeg (a b : Plane) : halfOpenSeg a b ⊆ closedSeg a b :=
  Set.image_mono Set.Ico_subset_Icc_self

lemma left_mem_halfOpenSeg (a b : Plane) : a ∈ halfOpenSeg a b :=
  ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩

lemma left_mem_closedSeg (a b : Plane) : a ∈ closedSeg a b :=
  halfOpenSeg_subset_closedSeg a b (left_mem_halfOpenSeg a b)

lemma right_mem_closedSeg (a b : Plane) : b ∈ closedSeg a b :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

lemma right_notMem_halfOpenSeg {a b : Plane} (hab : a ≠ b) : b ∉ halfOpenSeg a b := by
  rintro ⟨t, ⟨_, ht1⟩, h⟩
  have h1 : (1 - t) • (b - a) = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.mpr (eq_sub_of_add_eq' h).symm
  rcases smul_eq_zero.mp h1 with h1t | hba
  · linarith
  · exact hab (sub_eq_zero.mp hba).symm

/-! ### Waypoints, continuous walks, simplicity, and treat probability -/

namespace StepList

variable {n : ℕ} (s : StepList n)

/-- The `k`-th waypoint (partial sum) along the walk ordered by `π`. -/
def waypoint (π : Equiv.Perm (Fin n)) (k : ℕ) : Plane :=
  ∑ i : Fin n with i.val < k, s.steps (π i)

@[simp]
lemma waypoint_zero (π : Equiv.Perm (Fin n)) : s.waypoint π 0 = 0 := by
  simp [waypoint]

lemma waypoint_succ (π : Equiv.Perm (Fin n)) (k : Fin n) :
    s.waypoint π (k.val + 1) = s.waypoint π k.val + s.steps (π k) := by
  unfold waypoint
  have hfilter :
      (Finset.univ.filter fun i : Fin n => i.val < k.val + 1) =
        insert k (Finset.univ.filter fun i : Fin n => i.val < k.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

@[simp]
lemma waypoint_succ_sub (π : Equiv.Perm (Fin n)) (k : Fin n) :
    s.waypoint π (k.val + 1) - s.waypoint π k.val = s.steps (π k) := by
  rw [s.waypoint_succ π k, add_sub_cancel_left]

@[simp]
lemma waypoint_self (π : Equiv.Perm (Fin n)) : s.waypoint π n = 0 := by
  unfold waypoint
  have hfilter : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [hfilter, Equiv.sum_comp π s.steps, s.sum_eq_zero]

/-- The continuous piecewise-affine walk `γ_{s,π} : ℝ → ℝ²`, parametrized over `[0, n]` with unit
time per step and equal to `0` outside `[0, n]`. -/
noncomputable def walk (π : Equiv.Perm (Fin n)) (t : ℝ) : Plane :=
  if h : 0 ≤ t ∧ t < (n : ℝ) then
    have hk : Nat.floor t < n := by exact_mod_cast (Nat.floor_lt h.1).mpr h.2
    s.waypoint π (Nat.floor t) + (t - (Nat.floor t : ℝ)) • s.steps (π ⟨Nat.floor t, hk⟩)
  else
    0

lemma walk_of_lt_zero (π : Equiv.Perm (Fin n)) {t : ℝ} (ht : t < 0) :
    s.walk π t = 0 := by
  simp [walk, not_le.mpr ht]

lemma walk_of_ge_n (π : Equiv.Perm (Fin n)) {t : ℝ} (ht : (n : ℝ) ≤ t) :
    s.walk π t = 0 := by
  simp [walk, not_lt.mpr ht]

@[simp]
lemma walk_zero (π : Equiv.Perm (Fin n)) : s.walk π 0 = 0 := by
  unfold walk
  split_ifs <;> simp

@[simp]
lemma walk_n (π : Equiv.Perm (Fin n)) : s.walk π n = 0 :=
  s.walk_of_ge_n π le_rfl

lemma walk_eq_on_Ico (π : Equiv.Perm (Fin n)) (k : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ico (k.val : ℝ) (k.val + 1)) :
    s.walk π t = s.waypoint π k.val + (t - k.val) • s.steps (π k) := by
  have h0 : 0 ≤ t := le_trans (Nat.cast_nonneg k.val) ht.1
  have hlt : t < (n : ℝ) := lt_of_lt_of_le ht.2 (by exact_mod_cast k.isLt)
  have hfl : Nat.floor t = k.val := (Nat.floor_eq_iff h0).mpr ht
  unfold walk
  rw [dite_eq_left_of_eq_true (eq_true ⟨h0, hlt⟩)]
  simp [hfl]

lemma walk_nat (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    s.walk π k = s.waypoint π k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · simpa using s.walk_eq_on_Ico π ⟨k, hlt⟩ ⟨le_rfl, by linarith⟩

lemma walk_eq_on_Icc (π : Equiv.Perm (Fin n)) (k : Fin n) {t : ℝ}
    (ht : t ∈ Set.Icc (k.val : ℝ) (k.val + 1)) :
    s.walk π t = s.waypoint π k.val + (t - k.val) • s.steps (π k) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have h1 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
    rw [← h1, s.walk_nat π (Nat.succ_le_of_lt k.isLt), s.waypoint_succ π k]
    simp [h1]
  · exact s.walk_eq_on_Ico π k ⟨ht.1, hlt⟩

lemma continuousOn_walk_Icc_step (π : Equiv.Perm (Fin n)) (k : Fin n) :
    ContinuousOn (s.walk π) (Set.Icc (k.val : ℝ) (k.val + 1)) :=
  (Continuous.continuousOn (by fun_prop)).congr fun _ ht => s.walk_eq_on_Icc π k ht

/-- The continuous walk `γ_{s,π}` is continuous on all of `ℝ` (by gluing along the finite closed
cover `(-∞, 0]`, `[k, k + 1]`, `[n, ∞)`). -/
lemma continuous_walk (π : Equiv.Perm (Fin n)) : Continuous (s.walk π) := by
  let cover : Fin n ⊕ Bool → Set ℝ
    | .inl k => Set.Icc (k.val : ℝ) (k.val + 1)
    | .inr false => Set.Iic 0
    | .inr true => Set.Ici (n : ℝ)
  refine (locallyFinite_of_finite cover).continuous ?_ ?_ ?_
  · ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_total t 0 with h0 | h0
    · exact ⟨.inr false, h0⟩
    · rcases lt_or_ge t (n : ℝ) with hlt | hge
      · have hk : Nat.floor t < n := by exact_mod_cast (Nat.floor_lt h0).mpr hlt
        exact ⟨.inl ⟨Nat.floor t, hk⟩, Nat.floor_le h0, le_of_lt (Nat.lt_floor_add_one t)⟩
      · exact ⟨.inr true, hge⟩
  · rintro (k | (_ | _))
    · exact isClosed_Icc
    · exact isClosed_Iic
    · exact isClosed_Ici
  · rintro (k | (_ | _))
    · exact s.continuousOn_walk_Icc_step π k
    · exact continuousOn_const.congr fun t ht =>
        (eq_or_lt_of_le ht).elim (fun h => h ▸ s.walk_zero π) (s.walk_of_lt_zero π)
    · exact continuousOn_const.congr fun t ht => s.walk_of_ge_n π ht

/-- The `k`-th closed step segment `e_k = [v_k, v_{k+1}]`. -/
def closedStepSeg (π : Equiv.Perm (Fin n)) (k : Fin n) : Set Plane :=
  closedSeg (s.waypoint π k.val) (s.waypoint π (k.val + 1))

/-- The `k`-th half-open step segment `h_k = [v_k, v_{k+1})`. -/
def halfOpenStepSeg (π : Equiv.Perm (Fin n)) (k : Fin n) : Set Plane :=
  halfOpenSeg (s.waypoint π k.val) (s.waypoint π (k.val + 1))

lemma walk_image_Ico_step (π : Equiv.Perm (Fin n)) (k : Fin n) :
    s.walk π '' Set.Ico (k.val : ℝ) (k.val + 1) = s.halfOpenStepSeg π k := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - k.val, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [s.walk_eq_on_Ico π k ht, s.waypoint_succ_sub π k]
  · rintro ⟨u, hu, rfl⟩
    have hmem : (k.val : ℝ) + u ∈ Set.Ico (k.val : ℝ) (k.val + 1) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨(k.val : ℝ) + u, hmem, ?_⟩
    rw [s.walk_eq_on_Ico π k hmem, s.waypoint_succ_sub π k, add_sub_cancel_left]

lemma walk_image_Icc_step (π : Equiv.Perm (Fin n)) (k : Fin n) :
    s.walk π '' Set.Icc (k.val : ℝ) (k.val + 1) = s.closedStepSeg π k := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - k.val, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [s.walk_eq_on_Icc π k ht, s.waypoint_succ_sub π k]
  · rintro ⟨u, hu, rfl⟩
    have hmem : (k.val : ℝ) + u ∈ Set.Icc (k.val : ℝ) (k.val + 1) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨(k.val : ℝ) + u, hmem, ?_⟩
    rw [s.walk_eq_on_Icc π k hmem, s.waypoint_succ_sub π k, add_sub_cancel_left]

lemma walk_injOn_Icc_step (π : Equiv.Perm (Fin n)) (k : Fin n) :
    Set.InjOn (s.walk π) (Set.Icc (k.val : ℝ) (k.val + 1)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [s.walk_eq_on_Icc π k ht₁, s.walk_eq_on_Icc π k ht₂] at heq
  have h1 : (t₁ - t₂) • s.steps (π k) = 0 := by
    have : ((t₁ - k.val) - (t₂ - k.val)) • s.steps (π k) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (add_left_cancel heq)
    rwa [sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (s.nonzero (π k)))

/-- The set of times in `[0, n]` at which the walk visits `x`. -/
def preimageInWalk (π : Equiv.Perm (Fin n)) (x : Plane) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) n | s.walk π t = x}

/-- The walk `γ_{s,π}` is *simple* (the dog earns a treat) if home `0` is visited exactly twice
and every other point on the continuous path `γ_{s,π}([0, n])` is visited exactly once. -/
def IsSimpleWalk (π : Equiv.Perm (Fin n)) : Prop :=
  (s.preimageInWalk π 0).encard = 2 ∧
  ∀ x ∈ s.walk π '' Set.Icc (0 : ℝ) n, x ≠ 0 → (s.preimageInWalk π x).encard = 1

/-- Reparametrization invariance: composing `γ_{s,π}` with any bijection `φ : [0, T] → [0, n]`
preserves the preimage cardinality of every point, and hence preserves simplicity. -/
lemma isSimpleWalk_iff_reparam (π : Equiv.Perm (Fin n)) {T : ℝ} {φ : ℝ → ℝ}
    (hφ : Set.BijOn φ (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) n)) :
    s.IsSimpleWalk π ↔
      ({u ∈ Set.Icc (0 : ℝ) T | s.walk π (φ u) = 0}).encard = 2 ∧
      ∀ x ∈ (s.walk π ∘ φ) '' Set.Icc (0 : ℝ) T, x ≠ 0 →
        ({u ∈ Set.Icc (0 : ℝ) T | s.walk π (φ u) = x}).encard = 1 := by
  have hcard : ∀ x : Plane,
      ({u ∈ Set.Icc (0 : ℝ) T | s.walk π (φ u) = x}).encard =
        (s.preimageInWalk π x).encard := by
    intro x
    have hbij : Set.BijOn φ
        {u ∈ Set.Icc (0 : ℝ) T | s.walk π (φ u) = x} (s.preimageInWalk π x) :=
      ⟨fun _ hu => ⟨hφ.mapsTo hu.1, hu.2⟩, hφ.injOn.mono fun _ hu => hu.1, fun t ht => by
        obtain ⟨u, hu, rfl⟩ := hφ.surjOn ht.1
        exact ⟨u, ⟨hu, ht.2⟩, rfl⟩⟩
    rw [← hbij.image_eq, hbij.injOn.encard_image]
  simp only [IsSimpleWalk, Set.image_comp, hφ.image_eq, hcard]

/-- The treat probability `p(s)`: the fraction of permutations `π ∈ S_n` whose walk is simple. -/
noncomputable def treatProb : ℝ :=
  (Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} : ℝ) / (Nat.factorial n : ℝ)

lemma treatProb_nonneg : 0 ≤ s.treatProb := by
  unfold treatProb; positivity

lemma treatProb_le_one : s.treatProb ≤ 1 := by
  unfold treatProb
  rw [div_le_one (by positivity)]
  have hle : Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} ≤
      Nat.card (Equiv.Perm (Fin n)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
    Fintype.card_perm, Fintype.card_fin] at hle
  exact_mod_cast hle

end StepList

/-- The supremum treat probability `p*(n)` over admissible `n`-step lists. For `n ≥ 3` this is an
attained maximum (`Rwd.isGreatest_maxTreatProb`); at `n = 1`, `StepList 1` is empty so `sSup ∅ = 0`
by Mathlib convention. -/
noncomputable def maxTreatProb (n : ℕ) : ℝ :=
  sSup (Set.range (StepList.treatProb (n := n)))

end Rwd
