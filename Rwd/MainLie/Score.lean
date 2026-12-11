/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.Tree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The leading word of a positive tree

An order of the labels has score given by the sum of determinants of its ordered
pairs. Flipping the children of any nonempty collection of forks of a positive
tree strictly decreases its score. Thus the rows indexed by all its possible
distinct leading words are linearly independent.
-/

@[expose] public section

open scoped BigOperators

namespace Rwd.MainLie

/-- The directed pair sum of the vectors in the order given by a word. -/
noncomputable def score {α : Type*} (v : α → Plane) : List α → ℝ
  | [] => 0
  | a :: w => det2 (v a) (vector v w) + score v w

/-- Concatenation adds the two scores and the determinant of their block sums. -/
lemma score_append {α : Type*} (v : α → Plane) (w u : List α) :
    score v (w ++ u) = score v w + score v u + det2 (vector v w) (vector v u) := by
  induction w with
  | nil => simp [score, det2]
  | cons a w ih =>
    simp only [List.cons_append, score, vector_append, vector_cons, det2_add_right,
      det2_add_left, ih]
    ring

/-- A positive tree's original word is the only word of maximal score in its flip support. -/
lemma score_le_of_mem_support {α : Type*} [DecidableEq α] (v : α → Plane)
    {t : Tree α} (hp : Positive v t) {w : List α} (hw : w ∈ t.support) :
    score v w ≤ score v t.word ∧ (score v w = score v t.word → w = t.word) := by
  induction t generalizing w with
  | leaf a =>
    have he := Tree.mem_support_leaf.mp hw
    subst w
    exact ⟨le_refl _, fun _ => rfl⟩
  | fork l r ihl ihr =>
    cases hp
    rename_i hpl hpr hd
    obtain ⟨x, hx, y, hy, hxy⟩ := Tree.mem_support_fork.mp hw
    obtain ⟨hxl, hx_eq⟩ := ihl hpl hx
    obtain ⟨hyr, hy_eq⟩ := ihr hpr hy
    have hvl := vector_eq_of_perm v (Tree.perm_word_of_mem_support hx)
    have hvr := vector_eq_of_perm v (Tree.perm_word_of_mem_support hy)
    rw [Tree.word_fork, score_append]
    rcases hxy with rfl | rfl
    · rw [score_append, hvl, hvr]
      refine ⟨by linarith, fun h => ?_⟩
      rw [hx_eq (by linarith), hy_eq (by linarith)]
    · rw [score_append, hvl, hvr, det2_swap]
      exact ⟨by linarith, fun h => by linarith⟩

/-- Every distinct order in the flip support is strictly below the head of a positive tree. -/
lemma score_lt_of_mem_support {α : Type*} [DecidableEq α] (v : α → Plane)
    {t : Tree α} (hp : Positive v t) {w : List α} (hw : w ∈ t.support)
    (hne : w ≠ t.word) : score v w < score v t.word := by
  obtain ⟨hle, heq⟩ := score_le_of_mem_support v hp hw
  exact lt_of_le_of_ne hle fun h => hne (heq h)

/-- A selected positive tree for each positively bracketable permutation. -/
noncomputable def goodPermTree {m : ℕ} (v : Fin m → Plane) (π : goodPerms v) :
    Tree (Fin m) := ((mem_goodPerms v π.val).mp π.property).choose

@[simp] lemma goodPermTree_word {m : ℕ} (v : Fin m → Plane) (π : goodPerms v) :
    (goodPermTree v π).word = List.ofFn π.val :=
  ((mem_goodPerms v π.val).mp π.property).choose_spec.1

lemma positive_goodPermTree {m : ℕ} (v : Fin m → Plane) (π : goodPerms v) :
    Positive v (goodPermTree v π) :=
  ((mem_goodPerms v π.val).mp π.property).choose_spec.2

lemma nodup_goodPermTree_word {m : ℕ} (v : Fin m → Plane) (π : goodPerms v) :
    (goodPermTree v π).word.Nodup := by
  rw [goodPermTree_word]
  exact List.nodup_ofFn_ofInjective π.val.injective

/-- The flip-support rows of the chosen positive trees are linearly independent over
\(\mathbb F_2\): evaluate a relation at a maximal-score word with nonzero coefficient. -/
theorem linearIndependent_supportRows_goodPerms {m : ℕ} (v : Fin m → Plane) :
    LinearIndependent (ZMod 2) (fun (π : goodPerms v) (ρ : Equiv.Perm (Fin m)) =>
      if List.ofFn ρ ∈ (goodPermTree v π).support then (1 : ZMod 2) else 0) := by
  classical
  let row (π : goodPerms v) (ρ : Equiv.Perm (Fin m)) : ZMod 2 :=
    if List.ofFn ρ ∈ (goodPermTree v π).support then 1 else 0
  change LinearIndependent (ZMod 2) row
  rw [linearIndependent_iff']
  intro s g h j hj
  by_contra hj0
  let A := s.filter (fun i => g i ≠ 0)
  let key (i : goodPerms v) := score v (List.ofFn i.val)
  have hA : A.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hj0⟩⟩
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image key hA
  have ⟨his, hi0⟩ := Finset.mem_filter.mp hi
  have hself : row i i.val = 1 := by
    unfold row
    rw [ite_eq_left ((goodPermTree_word v i) ▸ Tree.word_mem_support (goodPermTree v i))]
  have hval : (∑ k ∈ s, (g k • row k) i.val) = 0 := by
    have hh := congrFun h i.val
    simpa only [Finset.sum_apply, Pi.zero_apply] using hh
  have hone : (∑ k ∈ s, (g k • row k) i.val) = (g i • row i) i.val := by
    apply Finset.sum_eq_single_of_mem i his
    intro k hks hki
    by_cases hk0 : g k = 0
    · simp [hk0]
    have hnot : List.ofFn i.val ∉ (goodPermTree v k).support := by
      intro hmem
      have hne : List.ofFn i.val ≠ (goodPermTree v k).word := by
        rw [goodPermTree_word]
        intro he
        apply hki
        apply Subtype.ext
        symm
        exact Equiv.ext (congrFun (List.ofFn_injective he))
      have hlt := score_lt_of_mem_support v (positive_goodPermTree v k) hmem hne
      rw [goodPermTree_word] at hlt
      have hle := hmax k (Finset.mem_filter.mpr ⟨hks, hk0⟩)
      exact (not_lt_of_ge hle) hlt
    simp [row, hnot]
  rw [hone, Pi.smul_apply, hself, smul_eq_mul, mul_one] at hval
  exact hi0 hval

/-- The number of positive orders is at most the factorial rank bound for independent
flip-support rows. The algebraic rank bound is kept separate from the score argument. -/
theorem card_goodPerms_le_of_rankCap {m : ℕ} (v : Fin m → Plane)
    (rankCap : ∀ (t : goodPerms v → Tree (Fin m)),
      (∀ i, (t i).word.Nodup) →
      LinearIndependent (ZMod 2) (fun (i : goodPerms v) (ρ : Equiv.Perm (Fin m)) =>
        if List.ofFn ρ ∈ (t i).support then (1 : ZMod 2) else 0) →
      Fintype.card (goodPerms v) ≤ (m - 1).factorial) :
    (goodPerms v).card ≤ (m - 1).factorial := by
  simpa using rankCap (goodPermTree v) (nodup_goodPermTree_word v)
    (linearIndependent_supportRows_goodPerms v)

end Rwd.MainLie
