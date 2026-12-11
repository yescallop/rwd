/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Factorial bound for positive bracketings

Tree evaluations are Lie brackets in the algebra of words. A positive
bracketing has its original word as its strict score leader. Expanding
Jacobi shows that all evaluations lie in the span of combs starting with
one fixed label, giving the factorial bound.
-/

@[expose] public section

open scoped BigOperators MonoidAlgebra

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

namespace WordAlgebra

variable {α : Type*}

abbrev Words (α : Type*) := MonoidAlgebra (ZMod 2) (FreeMonoid α)

noncomputable def letter (a : α) : Words α := MonoidAlgebra.single (FreeMonoid.of a) 1

noncomputable def br (x y : Words α) : Words α := x * y - y * x

lemma br_add (x y z : Words α) : br (x + y) z = br x z + br y z := by
  simp only [br, add_mul, mul_add]
  abel

lemma br_smul (c : ZMod 2) (x z : Words α) : br (c • x) z = c • br x z := by
  simp only [br, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

lemma br_swap (x y : Words α) : br x y = -br y x := by simp [br]

lemma br_jacobi (x y z : Words α) : br x (br y z) = br (br x y) z - br (br x z) y := by
  simp only [br, mul_sub, sub_mul, mul_assoc]
  abel

noncomputable def eval : Tree α → Words α
  | .leaf a => letter a
  | .fork t u => br (eval t) (eval u)

noncomputable def comb (x : Words α) (xs : List α) : Words α :=
  xs.foldl (fun r a => br r (letter a)) x

lemma comb_snoc (x : Words α) (xs : List α) (a : α) :
    comb x (xs ++ [a]) = br (comb x xs) (letter a) := by simp [comb]

def combs (a : α) (w : List α) : Set (Words α) :=
  {x | ∃ xs : List α, (a :: xs).Perm w ∧ comb (letter a) xs = x}

noncomputable def anchored (a : α) (w : List α) : Submodule (ZMod 2) (Words α) :=
  Submodule.span (ZMod 2) (combs a w)

lemma anchored_of_perm {a : α} {w u : List α} (hp : w.Perm u) :
    anchored a w = anchored a u := by
  unfold anchored
  congr 1
  ext x
  change (∃ xs : List α, (a :: xs).Perm w ∧ comb (letter a) xs = x) ↔
    (∃ xs : List α, (a :: xs).Perm u ∧ comb (letter a) xs = x)
  exact ⟨fun ⟨xs, h, he⟩ => ⟨xs, h.trans hp, he⟩,
    fun ⟨xs, h, he⟩ => ⟨xs, h.trans hp.symm, he⟩⟩

lemma br_mem_anchored {a : α} (t : Tree α) {w : List α} {x : Words α}
    (hx : x ∈ anchored a w) : br x (eval t) ∈ anchored a (w ++ t.word) := by
  induction t generalizing w x with
  | leaf b =>
    change x ∈ Submodule.span _ (combs a w) at hx
    change br x (letter b) ∈ anchored a (w ++ [b])
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ys, hp, rfl⟩ := hy
      refine Submodule.subset_span ⟨ys ++ [b], ?_, comb_snoc ..⟩
      exact hp.append_right [b]
    | zero => simp [br, (anchored a (w ++ [b])).zero_mem]
    | add y z _ _ ihy ihz =>
      simpa only [br_add] using (anchored a (w ++ [b])).add_mem ihy ihz
    | smul s y _ ih =>
      simpa only [br_smul] using (anchored a (w ++ [b])).smul_mem s ih
  | fork t u it iu =>
    obtain h₁ := iu (it hx)
    obtain h₂ := it (iu hx)
    have hperm : ((w ++ u.word) ++ t.word).Perm (w ++ (t.word ++ u.word)) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := u.word)
        (l₂ := t.word)).append_left w
    rw [anchored_of_perm hperm] at h₂
    rw [List.append_assoc] at h₁
    simpa only [eval, Tree.word_fork, br_jacobi] using
      (anchored a (w ++ (t.word ++ u.word))).sub_mem h₁ h₂

/-- Every evaluated bracket tree lies in the span of the fixed-first left combs of
the same multidegree, with no nodup assumption and no free Lie library. -/
lemma eval_mem_anchored {a : α} (t : Tree α) (ha : a ∈ t.word) :
    eval t ∈ anchored a t.word := by
  induction t with
  | leaf b =>
    have hab : a = b := by simpa using ha
    subst b
    exact Submodule.subset_span ⟨[], List.Perm.refl _, rfl⟩
  | fork t u it iu =>
    rw [Tree.word_fork, List.mem_append] at ha
    rcases ha with ht | hu
    · exact br_mem_anchored u (it ht)
    · have hr := br_mem_anchored t (iu hu)
      rw [anchored_of_perm List.perm_append_comm] at hr
      simpa only [eval, Tree.word_fork, br_swap (eval t) (eval u)] using
        (anchored a (t.word ++ u.word)).neg_mem hr

end WordAlgebra

namespace Tree

/-- One independent Boolean choice at each fork. These index terms of the
expansion, not distinct words; repeated terms do not threaten the leading term. -/
def Flips {α : Type*} : Tree α → Type
  | .leaf _ => Unit
  | .fork t u => Bool × (t.Flips × u.Flips)

noncomputable instance {α : Type*} (t : Tree α) : Fintype t.Flips := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | fork t u _ _ => exact inferInstanceAs (Fintype (Bool × (t.Flips × u.Flips)))

def unflipped {α : Type*} : (t : Tree α) → t.Flips
  | .leaf _ => ()
  | .fork t u => (false, t.unflipped, u.unflipped)

def flipped {α : Type*} : (t : Tree α) → t.Flips → List α
  | .leaf a, _ => [a]
  | .fork t u, ⟨b, i, j⟩ =>
    if b then u.flipped j ++ t.flipped i else t.flipped i ++ u.flipped j

@[simp] lemma flipped_unflipped {α : Type*} (t : Tree α) :
    t.flipped t.unflipped = t.word := by
  induction t with
  | leaf => rfl
  | fork t u it iu => simp [flipped, unflipped, it, iu]

lemma perm_flipped {α : Type*} (t : Tree α) (f : t.Flips) : (t.flipped f).Perm t.word := by
  induction t with
  | leaf => rfl
  | fork t u it iu =>
    rcases f with ⟨b, i, j⟩
    cases b
    · exact (it i).append (iu j)
    · exact ((iu j).append (it i)).trans List.perm_append_comm

end Tree

/-- The directed pair sum of the vectors in the order given by a word. -/
noncomputable def score {α : Type*} (v : α → Plane) : List α → ℝ
  | [] => 0
  | a :: w => det2 (v a) (vector v w) + score v w

lemma score_append {α : Type*} (v : α → Plane) (w u : List α) :
    score v (w ++ u) = score v w + score v u + det2 (vector v w) (vector v u) := by
  induction w with
  | nil => simp [score, det2]
  | cons a w ih =>
    simp only [List.cons_append, score, vector_append, vector_cons, det2_add_right,
      det2_add_left, ih]
    ring

/-- Reversing an ordered word negates its directed pair score. -/
lemma score_reverse {α : Type*} (v : α → Plane) (w : List α) :
    score v w.reverse = -score v w := by
  induction w with
  | nil => simp [score]
  | cons a w ih =>
    rw [List.reverse_cons, score_append, ih, vector_single, score,
      vector_eq_of_perm v w.reverse_perm, det2_swap (v a) (vector v w)]
    simp [score, det2]

lemma Positive.score_nonneg {α : Type*} {v : α → Plane} {t : Tree α}
    (hp : Positive v t) : 0 ≤ score v t.word := by
  induction hp with
  | leaf a => simp [score, det2]
  | fork ht hu hd it iu => rw [Tree.word_fork, score_append]; linarith

/-- A positive word with at least two letters cannot have a positive reversal. -/
lemma Good.score_pos {α : Type*} {v : α → Plane} {w : List α}
    (h : Good v w) (hl : 1 < w.length) : 0 < score v w := by
  obtain ⟨t, rfl, ht⟩ := h
  cases ht with
  | leaf a => simp at hl
  | fork ht hu hd =>
    rw [Tree.word_fork, score_append]
    linarith [ht.score_nonneg, hu.score_nonneg]

/-- The unflipped term is the unique maximal-score term in a positive expansion. -/
lemma Positive.leading {α : Type*} {v : α → Plane} {t : Tree α}
    (hp : Positive v t) (k : t.Flips) :
    score v (t.flipped k) ≤ score v t.word ∧
      (score v (t.flipped k) = score v t.word → k = t.unflipped) := by
  induction hp with
  | leaf a => cases k; exact ⟨le_rfl, fun _ => rfl⟩
  | @fork t u ht hu hd it iu =>
    rcases k with ⟨b, i, j⟩
    obtain ⟨hi, hie⟩ := it i
    obtain ⟨hj, hje⟩ := iu j
    have hv₁ := vector_eq_of_perm v (t.perm_flipped i)
    have hv₂ := vector_eq_of_perm v (u.perm_flipped j)
    cases b
    · change score v (t.flipped i ++ u.flipped j) ≤ score v (t.word ++ u.word) ∧
        (score v (t.flipped i ++ u.flipped j) = score v (t.word ++ u.word) → _)
      simp only [score_append, hv₁, hv₂]
      refine ⟨by linarith, fun h => ?_⟩
      obtain rfl : i = t.unflipped := hie (by linarith)
      obtain rfl : j = u.unflipped := hje (by linarith)
      rfl
    · change score v (u.flipped j ++ t.flipped i) ≤ score v (t.word ++ u.word) ∧
        (score v (u.flipped j ++ t.flipped i) = score v (t.word ++ u.word) → _)
      simp only [score_append, hv₁, hv₂, det2_swap (vector v t.word) (vector v u.word)]
      exact ⟨by linarith, fun h => by linarith⟩

namespace WordAlgebra

noncomputable def atom {α : Type*} (w : List α) : Words α :=
  MonoidAlgebra.single (FreeMonoid.ofList w) 1

lemma atom_append {α : Type*} (w u : List α) : atom (w ++ u) = atom w * atom u := by
  simp [atom, MonoidAlgebra.single_mul_single]

/-- Expand a bracket tree over its finite type of flips. -/
lemma eval_eq_sum_flips {α : Type*} (t : Tree α) :
    eval t = ∑ k : t.Flips, atom (t.flipped k) := by
  classical
  induction t with
  | leaf a =>
    change letter a = ∑ k : Unit, atom [a]
    simp [letter, atom]
  | fork t u it iu =>
    change br (eval t) (eval u) = ∑ k : Bool × (t.Flips × u.Flips),
      atom (if k.1 then u.flipped k.2.2 ++ t.flipped k.2.1 else t.flipped k.2.1 ++ u.flipped k.2.2)
    rw [br, ZModModule.sub_eq_add, it, iu, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, atom_append,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset u.Flips))
      (f := fun j i => atom (t.flipped i) * atom (u.flipped j))]
    exact add_comm _ _

lemma coeff_eq_sum {α : Type*} [DecidableEq α] (t : Tree α) (w : List α) :
    (eval t).coeff (FreeMonoid.ofList w) =
      ∑ k : t.Flips, if t.flipped k = w then 1 else 0 := by
  classical
  rw [eval_eq_sum_flips, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro k _
  rw [atom, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp

lemma coeff_word {α : Type*} {v : α → Plane} {t : Tree α}
    (hp : Positive v t) : (eval t).coeff (FreeMonoid.ofList t.word) = 1 := by
  classical
  rw [coeff_eq_sum, Finset.sum_eq_single t.unflipped]
  · simp
  · intro k _ hne
    have h : t.flipped k ≠ t.word := by
      intro he
      exact hne ((hp.leading k).2 (congrArg (score v) he))
    simp [h]
  · simp

lemma coeff_eq_zero_of_ge {α : Type*} {v : α → Plane} {t : Tree α} {w : List α}
    (hp : Positive v t) (hle : score v t.word ≤ score v w) (hne : w ≠ t.word) :
    (eval t).coeff (FreeMonoid.ofList w) = 0 := by
  classical
  rw [coeff_eq_sum]
  apply Finset.sum_eq_zero
  intro k _
  have h : t.flipped k ≠ w := by
    intro he
    have hl := hp.leading k
    have hk := hl.2 (le_antisymm hl.1 (he ▸ hle))
    exact hne (he.symm.trans (hk ▸ t.flipped_unflipped))
  simp [h]

end WordAlgebra

open WordAlgebra

private theorem linearIndependent_eval_of_head {m : ℕ} (v : Fin m → Plane)
    (t : goodPerms v → Tree (Fin m)) (hword : ∀ i, (t i).word = List.ofFn i.val)
    (hpos : ∀ i, Positive v (t i)) :
    LinearIndependent (ZMod 2) (fun i => eval (t i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hn
  obtain ⟨j, hj⟩ := hn
  let A : Finset (goodPerms v) := Finset.univ.filter fun i => c i ≠ 0
  let key (i : goodPerms v) := score v (List.ofFn i.val)
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image key ⟨j, by simp [A, hj]⟩
  have hi0 := (Finset.mem_filter.mp hi).2
  let q (x : Words (Fin m)) := x.coeff (FreeMonoid.ofList (List.ofFn i.val))
  have hc' := congrArg q hc
  have hval : (∑ k, c k * q (eval (t k))) = 0 := by
    simpa [q, MonoidAlgebra.coeff_sum, Finset.sum_apply'] using hc'
  rw [Finset.sum_eq_single i] at hval
  · have hq : q (eval (t i)) = 1 := by simpa [q, hword] using coeff_word (hpos i)
    exact hi0 (by simpa [hq] using hval)
  · intro k _ hki
    by_cases hk : c k = 0
    · simp [hk]
    have hle := hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    have hne : List.ofFn i.val ≠ (t k).word := by
      rw [hword]
      intro he
      exact hki (Subtype.ext (Equiv.ext (congrFun (List.ofFn_inj.mp he).symm)))
    have hq := coeff_eq_zero_of_ge (hpos k) (by simpa only [hword] using hle) hne
    simp [q, hq]
  · simp

private lemma exists_word_perm {m : ℕ} {w : List (Fin m)}
    (hd : w.Nodup) (hl : w.length = m) : ∃ π : Equiv.Perm (Fin m), List.ofFn π = w := by
  let f (i : Fin m) := w.get (Fin.cast hl.symm i)
  have hf : Function.Injective f := fun i j h =>
    (Fin.cast_inj _).mp (hd.injective_get h)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  apply List.ext_getElem (by simpa using hl.symm)
  intro k hA hB
  simp only [List.getElem_ofFn]
  rfl

/-- Among the orders of m labeled vectors, at most (m − 1)! have a
positive parenthesization. The vectors need not sum to zero or be distinct. -/
theorem card_goodPerms_le_factorial {m : ℕ} (v : Fin m → Plane) (hm : 0 < m) :
    (goodPerms v).card ≤ (m - 1).factorial := by
  classical
  cases m with
  | zero => omega
  | succ n =>
    choose t hword hpos using fun i : goodPerms v => (mem_goodPerms _ _).mp i.property
    let F (π : Equiv.Perm (Fin n)) : Words (Fin (n + 1)) :=
      comb (letter 0) (List.ofFn (fun j : Fin n => Equiv.Perm.decomposeFin.symm (0, π) j.succ))
    let V := Submodule.span (ZMod 2) (Set.range F)
    have hV (i : goodPerms v) : eval (t i) ∈ V := by
      have hfull : (0 : Fin (n + 1)) ∈ (t i).word := by
        rw [hword]
        exact List.mem_ofFn.mpr ⟨i.val.symm 0, i.val.apply_symm_apply 0⟩
      refine (Submodule.span_mono ?_) (eval_mem_anchored (t i) hfull)
      rintro _ ⟨ys, hys, rfl⟩
      rw [hword] at hys
      obtain ⟨π, hπ⟩ := exists_word_perm
        (hys.nodup_iff.mpr (List.nodup_ofFn_ofInjective i.val.injective))
        (hys.length_eq.trans (List.length_ofFn ..))
      have hc : π 0 = 0 ∧ List.ofFn (fun j : Fin n => π j.succ) = ys := by
        simpa only [List.ofFn_succ, List.cons.injEq] using hπ
      let E : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
        Equiv.Perm.decomposeFin
      have hf := Equiv.Perm.decomposeFin_symm_apply_zero (E π).1 (E π).2
      change E.symm ((E π).1, (E π).2) 0 = (E π).1 at hf
      rw [Prod.eta, E.symm_apply_apply, hc.1] at hf
      refine ⟨(E π).2, ?_⟩
      change comb (letter 0)
        (List.ofFn (fun j : Fin n => E.symm (0, (E π).2) j.succ)) = comb (letter 0) ys
      rw [hf, Prod.eta, E.symm_apply_apply, hc.2]
    let x (i : goodPerms v) : V := ⟨eval (t i), hV i⟩
    have hx : LinearIndependent (ZMod 2) x :=
      LinearIndependent.of_comp V.subtype (linearIndependent_eval_of_head v t hword hpos)
    let _ : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite _ (Set.finite_range F)
    rw [← Fintype.card_coe, Nat.succ_sub_one]
    simpa only [Fintype.card_perm, Fintype.card_fin] using
      hx.fintype_card_le_finrank.trans (finrank_range_le_card (R := ZMod 2) F)

end Rwd.MainLie
