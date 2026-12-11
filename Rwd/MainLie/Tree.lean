/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic

/-!
# Positive binary words in the plane

A binary word is positive when each fork orders its two block sums with positive determinant.
The flip support records every word obtained by independently exchanging the children of forks.
-/

@[expose] public section

namespace Rwd.MainLie

/-- An ordered binary tree with a labeled leaf at each end. -/
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α

namespace Tree

/-- The labels read from left to right. -/
def word {α : Type*} : Tree α → List α
  | leaf a => [a]
  | fork t u => t.word ++ u.word

@[simp] lemma word_leaf {α : Type*} (a : α) : (leaf a).word = [a] := rfl

@[simp] lemma word_fork {α : Type*} (t u : Tree α) :
    (fork t u).word = t.word ++ u.word := rfl

@[simp] lemma word_ne_nil {α : Type*} (t : Tree α) : t.word ≠ [] := by
  induction t with
  | leaf a => simp
  | fork t u iht ihu => simp [iht]

/-- Words obtainable by independently flipping the children of binary forks. -/
def support {α : Type*} [DecidableEq α] : Tree α → Finset (List α)
  | leaf a => {[a]}
  | fork t u =>
      ((t.support ×ˢ u.support).image fun z => z.1 ++ z.2) ∪
        ((u.support ×ˢ t.support).image fun z => z.1 ++ z.2)

@[simp] lemma mem_support_leaf {α : Type*} [DecidableEq α] {a : α} {w : List α} :
    w ∈ (leaf a).support ↔ w = [a] := by simp [support]

lemma mem_support_fork {α : Type*} [DecidableEq α] {t u : Tree α} {w : List α} :
    w ∈ (fork t u).support ↔
      ∃ x ∈ t.support, ∃ y ∈ u.support, w = x ++ y ∨ w = y ++ x := by
  simp only [support, Finset.mem_union, Finset.mem_image, Prod.exists, Finset.mem_product]
  constructor
  · rintro (⟨x, y, ⟨hx, hy⟩, rfl⟩ | ⟨y, x, ⟨hy, hx⟩, rfl⟩)
    · exact ⟨x, hx, y, hy, Or.inl rfl⟩
    · exact ⟨x, hx, y, hy, Or.inr rfl⟩
  · rintro ⟨x, hx, y, hy, hw | hw⟩
    · exact Or.inl ⟨x, y, ⟨hx, hy⟩, hw.symm⟩
    · exact Or.inr ⟨y, x, ⟨hy, hx⟩, hw.symm⟩

@[simp] lemma word_mem_support {α : Type*} [DecidableEq α] (t : Tree α) :
    t.word ∈ t.support := by
  induction t with
  | leaf a => simp
  | fork t u iht ihu =>
    exact mem_support_fork.mpr ⟨t.word, iht, u.word, ihu, Or.inl rfl⟩

lemma perm_word_of_mem_support {α : Type*} [DecidableEq α] {t : Tree α} {w : List α}
    (h : w ∈ t.support) : w.Perm t.word := by
  induction t generalizing w with
  | leaf a => simpa using h
  | fork t u iht ihu =>
    obtain ⟨x, hx, y, hy, rfl | rfl⟩ := mem_support_fork.mp h
    · exact (iht hx).append (ihu hy)
    · exact ((ihu hy).append (iht hx)).trans List.perm_append_comm

/-- Relabel all leaves of a tree. -/
def map {α β : Type*} (f : α → β) : Tree α → Tree β
  | leaf a => leaf (f a)
  | fork t u => fork (t.map f) (u.map f)

@[simp] lemma word_map {α β : Type*} (f : α → β) (t : Tree α) :
    (t.map f).word = t.word.map f := by
  induction t with
  | leaf a => rfl
  | fork t u iht ihu => simp [map, iht, ihu]

end Tree

/-- The vector sum of a block of labels. -/
def vector {α : Type*} (v : α → Plane) (w : List α) : Plane := (w.map v).sum

@[simp] lemma vector_nil {α : Type*} (v : α → Plane) : vector v [] = 0 := rfl

@[simp] lemma vector_cons {α : Type*} (v : α → Plane) (a : α) (w : List α) :
    vector v (a :: w) = v a + vector v w := rfl

@[simp] lemma vector_single {α : Type*} (v : α → Plane) (a : α) :
    vector v [a] = v a := by simp

@[simp] lemma vector_append {α : Type*} (v : α → Plane) (w u : List α) :
    vector v (w ++ u) = vector v w + vector v u := by
  simp [vector, List.sum_append]

lemma vector_eq_of_perm {α : Type*} (v : α → Plane) {w u : List α} (h : w.Perm u) :
    vector v w = vector v u := (h.map v).sum_eq

@[simp] lemma vector_map {α β : Type*} (v : β → Plane) (f : α → β) (w : List α) :
    vector v (w.map f) = vector (v ∘ f) w := by simp [vector, List.map_map]

/-- A tree is positive if every pair of ordered child sums has positive determinant. -/
inductive Positive {α : Type*} (v : α → Plane) : Tree α → Prop where
  | leaf (a : α) : Positive v (.leaf a)
  | fork {t u : Tree α} :
      Positive v t → Positive v u → 0 < det2 (vector v t.word) (vector v u.word) →
        Positive v (.fork t u)

/-- The word has a positive parenthesization. -/
def Good {α : Type*} (v : α → Plane) (w : List α) : Prop :=
  ∃ t : Tree α, t.word = w ∧ Positive v t

namespace Good

lemma single {α : Type*} (v : α → Plane) (a : α) : Good v [a] :=
  ⟨.leaf a, rfl, .leaf a⟩

lemma append {α : Type*} {v : α → Plane} {w u : List α}
    (hw : Good v w) (hu : Good v u) (h : 0 < det2 (vector v w) (vector v u)) :
    Good v (w ++ u) := by
  obtain ⟨t, rfl, ht⟩ := hw
  obtain ⟨q, rfl, hq⟩ := hu
  exact ⟨.fork t q, rfl, .fork ht hq h⟩

lemma ne_nil {α : Type*} {v : α → Plane} {w : List α} (h : Good v w) : w ≠ [] := by
  obtain ⟨t, rfl, _⟩ := h
  exact t.word_ne_nil

end Good


lemma Positive.map {α β : Type*} {v : β → Plane} {f : α → β} {t : Tree α}
    (h : Positive (v ∘ f) t) : Positive v (t.map f) := by
  induction h with
  | leaf a => exact .leaf (f a)
  | fork ht hu hd it iu =>
    apply Positive.fork it iu
    simpa using hd

private lemma vector_neg {α : Type*} {v : α → Plane} (w : List α) :
    vector (fun a => -v a) w = -vector v w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, add_comm]

lemma Positive.neg {α : Type*} {v : α → Plane} {t : Tree α}
    (h : Positive v t) : Positive (fun a => -v a) t := by
  induction h with
  | leaf a => exact .leaf a
  | fork ht hu hd it iu => exact .fork it iu (by simpa only [vector_neg, det2_neg_left,
    det2_neg_right, neg_neg] using hd)

namespace Good

lemma map {α β : Type*} {v : β → Plane} {f : α → β} {w : List α}
    (h : Good (v ∘ f) w) : Good v (w.map f) := by
  obtain ⟨t, rfl, ht⟩ := h
  exact ⟨t.map f, Tree.word_map f t, ht.map⟩

lemma neg {α : Type*} {v : α → Plane} {w : List α}
    (h : Good v w) : Good (fun a => -v a) w := by
  obtain ⟨t, rfl, ht⟩ := h
  exact ⟨t, rfl, ht.neg⟩

/-- A map need not be injective: lift a parenthesization using the lengths of its subwords. -/
lemma of_map_comp {α β : Type*} {v : β → Plane} {f : α → β} {w : List α}
    (h : Good v (w.map f)) : Good (v ∘ f) w := by
  obtain ⟨t, ht, hp⟩ := h
  induction hp generalizing w with
  | leaf a =>
    cases w with
    | nil => simp at ht
    | cons b w =>
      cases w with
      | nil => exact single _ b
      | cons c w => simp at ht
  | @fork t u hp hq hd ihp ihq =>
    let k := t.word.length
    have ht₁ : t.word = (w.take k).map f := by
      have hh := congrArg (List.take k) ht
      simpa [k, ← List.map_take] using hh
    have ht₂ : u.word = (w.drop k).map f := by
      have hh := congrArg (List.drop k) ht
      simpa [k, ← List.map_drop] using hh
    rw [← List.take_append_drop k w]
    refine (ihp ht₁).append (ihq ht₂) ?_
    rwa [ht₁, ht₂, vector_map, vector_map] at hd

lemma of_map {α : Type*} {v : α → Plane} {w : List α}
    (h : Good id (w.map v)) : Good v w := by
  simpa only [Function.id_comp] using of_map_comp h

lemma neg_map {w : List Plane} (h : Good id w) : Good id (w.map fun a => -a) :=
  @map Plane Plane id (fun a => -a) w h.neg

end Good

/-- Positive orders of the entire distinct alphabet `Fin m`. -/
noncomputable def goodPerms {m : ℕ} (v : Fin m → Plane) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact Finset.univ.filter fun π => Good v (List.ofFn π)

@[simp] lemma mem_goodPerms {m : ℕ} (v : Fin m → Plane) (π : Equiv.Perm (Fin m)) :
    π ∈ goodPerms v ↔ Good v (List.ofFn π) := by
  classical
  simp [goodPerms]

end Rwd.MainLie
