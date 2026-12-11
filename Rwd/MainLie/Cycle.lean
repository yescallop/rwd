/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.Tree

/-!
# Positive cyclic words

We glue positively bracketable boundaries along opposite copies of a diagonal.
The bracketability property is maintained with respect to every choice of root edge.
-/

@[expose] public section

namespace Rwd.MainLie

variable {α : Type*} {v : α → Plane}

private lemma split_append_root {A B pre post : List α} {a : α}
    (h : A ++ B = pre ++ a :: post) :
    (∃ l r, A = l ++ a :: r ∧ pre = l ∧ post = r ++ B) ∨
      (∃ l r, B = l ++ a :: r ∧ pre = A ++ l ∧ post = r) := by
  induction A generalizing pre with
  | nil =>
    exact Or.inr ⟨pre, post, h, rfl, rfl⟩
  | cons x A ih =>
    cases pre with
    | nil =>
      have e : x = a ∧ A ++ B = post := List.cons.inj h
      exact Or.inl ⟨[], A, by simp [e.1], rfl, e.2.symm⟩
    | cons y pre =>
      obtain ⟨rfl, h'⟩ : x = y ∧ A ++ B = pre ++ a :: post := List.cons.inj h
      rcases ih h' with ⟨l, r, hA, hp, hq⟩ | ⟨l, r, hB, hp, hq⟩
      · exact Or.inl ⟨x :: l, r, congrArg (x :: ·) hA, congrArg (x :: ·) hp, hq⟩
      · exact Or.inr ⟨l, r, hB, congrArg (x :: ·) hp, hq⟩

/-- Knowing the vectors and their sum, a positive leaf block may replace its chord. -/
lemma good_replace {l r w : List α} {a : α} (h : Good v (l ++ a :: r))
    (hw : Good v w) (hs : v a = vector v w) : Good v (l ++ w ++ r) := by
  obtain ⟨t, ht, hp⟩ := h
  induction t generalizing l r with
  | leaf b =>
    cases l with
    | nil =>
      have e : b = a ∧ [] = r := List.cons.inj ht
      simpa [← e.2] using hw
    | cons c l =>
      simp [List.cons_append] at ht
  | fork L R ihL ihR =>
    change L.word ++ R.word = l ++ a :: r at ht
    cases hp with
    | fork hpL hpR hdet =>
      rcases split_append_root ht with ⟨p, q, hL, hl, hr⟩ | ⟨p, q, hR, hl, hr⟩
      · obtain ⟨T, hT, hP⟩ := ihL hL hpL
        have hv : vector v T.word = vector v L.word := by
          simp [hT, hL, hs]
        refine ⟨.fork T R, ?_, .fork hP hpR ?_⟩
        · simp [Tree.word, hT, hl, hr, List.append_assoc]
        · simpa only [hv] using hdet
      · obtain ⟨T, hT, hP⟩ := ihR hR hpR
        have hv : vector v T.word = vector v R.word := by
          simp [hT, hR, hs]
        refine ⟨.fork L T, ?_, .fork hpL hP ?_⟩
        · simp [Tree.word, hT, hl, hr, List.append_assoc]
        · simpa only [hv] using hdet

/-- Deleting any chosen root edge and reading cyclically thereafter gives a positive word. -/
def CyclicGood (v : α → Plane) (w : List α) : Prop :=
  ∀ (pre post : List α) (a : α), w = pre ++ a :: post → Good v (post ++ pre)

/-- Changing the base point of the boundary does not change its positive bracketing property. -/
lemma cyclicGood_rotate {A B : List α} (h : CyclicGood v (A ++ B)) :
    CyclicGood v (B ++ A) := by
  intro pre post a hroot
  rcases split_append_root hroot with ⟨l, r, hb, hp, hq⟩ | ⟨l, r, ha, hp, hq⟩
  · have h' := h (A ++ l) r a (by simp [hb, List.append_assoc])
    simpa [hp, hq, List.append_assoc] using h'
  · have h' := h l (r ++ B) a (by simp [ha, List.append_assoc])
    simpa [hp, hq, List.append_assoc] using h'

/-- Glue two positively bracketable cyclic boundaries along opposite copies of a chord. -/
lemma cyclicGood_append_of_cuts {A B : List α} {d e : α}
    (hA : CyclicGood v (A ++ [d])) (hB : CyclicGood v (e :: B))
    (hd : v d = vector v B) (he : v e = vector v A) :
    CyclicGood v (A ++ B) := by
  intro pre post a hroot
  rcases split_append_root hroot with ⟨l, r, ha, hp, hq⟩ | ⟨l, r, hb, hp, hq⟩
  · have hgB : Good v B := by simpa using hB [] B e rfl
    have hg := hA l (r ++ [d]) a (by simp [ha, List.append_assoc])
    have hh : Good v (r ++ d :: l) := by simpa [List.append_assoc] using hg
    simpa [hp, hq, List.append_assoc] using good_replace hh hgB hd
  · have hgA : Good v A := by simpa using hA A [] d rfl
    have hg := hB (e :: l) r a (by simp [hb])
    simpa [hp, hq, List.append_assoc] using good_replace hg hgA he

private lemma good_pair {a b : α} (h : 0 < det2 (v a) (v b)) : Good v [a, b] := by
  exact (Good.single v a).append (Good.single v b) (by simpa using h)

/-- A positively oriented triangle has a positive bracketing from each of its three sides. -/
lemma cyclicGood_triangle {a b c : α} (hv : v a + v b + v c = 0)
    (h : 0 < det2 (v a) (v b)) : CyclicGood v [a, b, c] := by
  have hc : v c = -(v a + v b) := by
    calc
      v c = -(v a + v b) + (v a + v b + v c) := by abel
      _ = -(v a + v b) := by rw [hv, add_zero]
  have hbc : 0 < det2 (v b) (v c) := by
    rw [hc, det2_neg_right, det2_add_right, det2_self, add_zero, det2_swap, neg_neg]
    exact h
  have hca : 0 < det2 (v c) (v a) := by
    rw [hc, det2_neg_left, det2_add_left, det2_self, zero_add, det2_swap, neg_neg]
    exact h
  intro pre post x hroot
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hroot
    simpa [← hroot.2] using good_pair hbc
  | cons y pre =>
    simp only [List.cons_append, List.cons.injEq] at hroot
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hroot
      simpa [← hroot.1, ← hroot.2.2] using good_pair hca
    | cons z pre =>
      simp only [List.cons_append, List.cons.injEq] at hroot
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hroot
        simpa [← hroot.1, ← hroot.2.1, ← hroot.2.2.2] using good_pair h
      | cons w pre =>
        simp at hroot

end Rwd.MainLie
