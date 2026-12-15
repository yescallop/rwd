/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-! # Detecting the least-scoring changed row by single-label extensions -/

@[expose] public section

namespace Rwd.MainLie

variable {α : Type*} (v : α → Plane)

/-- The vector sum of a block of labels. -/
def vector (w : List α) : Plane := (w.map v).sum

@[simp] lemma vector_nil : vector v [] = 0 := rfl

@[simp] lemma vector_cons (a : α) (w : List α) : vector v (a :: w) = v a + vector v w := rfl

@[simp] lemma vector_append (w u : List α) : vector v (w ++ u) = vector v w + vector v u := by
  simp [vector, List.sum_append]

lemma vector_eq_of_perm {w u : List α} (h : w.Perm u) : vector v w = vector v u :=
  (h.map v).sum_eq

/-- Strict and weak bracketings share the same labeled joins. -/
inductive Reading (weak : Bool) (v : α → Plane) : List α → Prop where
  | one (a : α) : Reading weak v [a]
  | append {u w : List α} : Reading weak v u → Reading weak v w →
      (if weak then 0 ≤ det2 (vector v u) (vector v w) else
        0 < det2 (vector v u) (vector v w)) → Reading weak v (u ++ w)

abbrev Weak (v : α → Plane) := Reading true v

/-- The directed pair sum of the vectors in the order given by a word. -/
noncomputable def score : List α → ℝ
  | [] => 0
  | a :: w => det2 (v a) (vector v w) + score w

lemma score_append (w u : List α) :
    score v (w ++ u) = score v w + score v u + det2 (vector v w) (vector v u) := by
  induction w <;> simp_all [score, add_assoc, add_left_comm, add_comm]

private abbrev Act (α : Type*) := AddMonoid.End (List α → ZMod 2)

/-- Prepend a label to the row tested by a lamp setting. -/
private def put (a : α) : Act α := ⟨⟨fun f r ↦ f (a :: r), rfl⟩, fun _ _ ↦ rfl⟩

attribute [local instance] LieRing.ofAssociativeRing

private def query (w : List α) : AddMonoid.End (Act α) :=
  w.foldr (fun b y ↦ y.comp (LieRingModule.toEnd _ _ (put b))) 1

/-- Every way to add the remaining labels one by one gives a dark answer. -/
private def Dark (s : Multiset α) (lit : List α → ZMod 2) (u : Multiset α) (x : Act α) : Prop :=
  ∀ p : List α, u + ↑p = s → query p x lit [] = 0

/-- A reading detects an isolated favorite and preserves darkness under attachment. -/
private theorem certificate [DecidableEq α] {t : Bool} {v : α → Plane} {w : List α}
    (g : Reading t v w) (nd : w.Nodup) (s : Multiset α) (lit : List α → ZMod 2) :
    ∃ x : Act α, (∀ (f : List α → ZMod 2) r c,
        (∀ i u, (i :: u).Perm w → (i :: u = w ∨
          if t then score v (i :: u) ≤ score v w else score v (i :: u) < score v w) →
          f ((i :: u) ++ r) = if i :: u = w then c else 0) → x f r = c) ∧
      (∀ a ∈ w, Dark s lit [a] (put a) → Dark s lit w x) ∧
      ∀ {u y}, Dark s lit u y → Dark s lit (u + ↑w) ⁅x, y⁆ := by
  induction g with
  | one b =>
    exact ⟨put b, fun _ _ _ h ↦ by simpa using! h b [] (.refl _) (.inl rfl), by simp,
      fun {_ _} h p e ↦ h (b :: p) (by rwa [add_assoc] at e)⟩
  | @append a b _ _ d l r =>
    obtain ⟨x, hx, ix, ex⟩ := l nd.of_append_left
    obtain ⟨y, hy, iy, ey⟩ := r nd.of_append_right
    refine ⟨⁅y, x⁆, fun f r c h ↦ ?_, ?_, ?_⟩
    · change y (x f) r - x (y f) r = c
      rw [hy _ _ c, hx _ _ 0, sub_zero] <;> intro j w pw lw
      all_goals
        first | apply hx | apply hy
        intro i u pu lu
        rw [← List.append_assoc, List.cons_append, h i (u ++ j :: w) (by
          first | exact pu.append pw | exact (pu.append pw).trans List.perm_append_comm)] <;>
          simp only [← List.cons_append, List.append_eq_append_iff_of_size_eq_left pu.length_eq,
            ite_self, score_append, vector_eq_of_perm v pu, vector_eq_of_perm v pw,
            det2_swap (vector v a) (vector v b)] <;> try grind only
      exact ite_eq_right fun e ↦ nd.disjoint (by cases a <;> simp_all)
        (pu.mem_iff.mp List.mem_cons_self)
    · intro i hi h p e
      rcases List.mem_append.mp hi with left | right
      · exact ey (ix i left h) p e
      rw [← lie_skew, map_neg]
      exact neg_eq_zero.mpr (ex (iy i right h) p (by simpa [add_comm] using e))
    · intro u z h p e
      rw [lie_lie, map_sub]
      refine sub_eq_zero.mpr ((ey (ex h) p ?_).trans (ex (ey h) p ?_).symm) <;>
        simpa [add_assoc, add_left_comm, add_comm] using e

/-- Break least-score ties against the one designated weak row. -/
theorem card_mixed_le {n : ℕ} (v : α → Plane) (f : Fin (n + 1) → α) (hf : Function.Injective f)
    (G : Finset (Equiv.Perm (Fin (n + 1)))) (e₀ : Equiv.Perm (Fin (n + 1)))
    (hg : ∀ i ∈ G, Reading (decide (i = e₀)) v (List.ofFn (f ∘ i))) :
    G.card ≤ n.factorial := by
  classical
  let w (i : G) := List.ofFn (f ∘ i.val)
  let labels := List.ofFn (f ∘ Fin.succ)
  let lit (c : G → ZMod 2) := Function.extend w c 0
  let record (c : G → ZMod 2) (k : Fin labels.permutations.length) :=
    query (labels.permutations.get k) (put (f 0)) (lit c) []
  by_contra! gt
  obtain ⟨c, d, h, e⟩ := Fintype.exists_ne_map_eq_of_card_lt record (by
    simpa [labels, List.length_permutations, ZMod.card,
      Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] using gt)
  obtain ⟨i, hi, lo⟩ := Set.exists_min_image {j | c j ≠ d j}
    (fun j ↦ toLex (score v (w j), decide (j.val = e₀))) (Set.toFinite _) (Function.ne_iff.mp h)
  have degree : (w i).Perm (f 0 :: labels) := by
    simpa [w, labels, Function.comp_def] using i.val.ofFn_comp_perm f
  obtain ⟨x, lead, inside, _⟩ := certificate (w := w i) (hg i i.prop)
    (List.nodup_ofFn.mpr (hf.comp i.val.injective)) (f 0 :: labels) (lit c - lit d)
  apply hi ∘ sub_eq_zero.mp
  rw [← lead (lit c - lit d) [] (c i - d i)]
  · refine inside _ (degree.mem_iff.mpr List.mem_cons_self) (fun p h ↦ ?_) [] (by simp [degree])
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (show p ∈ labels.permutations by simpa using h)
    simpa [record] using sub_eq_zero.mpr (congrFun e k)
  intro a u _ le
  have key : Function.Injective w := fun p q e ↦ by
    simpa [-List.ofFn_succ, w, hf.comp_left.eq_iff] using e
  simp only [List.append_nil, Pi.sub_apply, lit, Function.extend_def]
  split <;> grind [key.eq_iff, Prod.Lex.toLex_le_toLex', Bool.le_iff_imp, sub_eq_zero]

end Rwd.MainLie
