/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.Tree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.NodupEquivFin

/-!
# A shuffle-parity bound on the number of independent tree rows

Project the space of unsigned tree-support rows in characteristic two onto the
coordinates whose word begins with a fixed label. The projection is injective:
tree rows annihilate two-color shuffles, and those shuffles can isolate a
nonzero coordinate whose distinguished label appears as early as possible.
-/

@[expose] public section

open scoped BigOperators

namespace Rwd.MainLie

private lemma Tree.sum_support_fork {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    {t u : Tree α} (hn : (Tree.fork t u).word.Nodup) (F : List α → R) :
    ∑ w ∈ (Tree.fork t u).support, F w =
      ∑ x ∈ t.support, ∑ y ∈ u.support, (F (x ++ y) + F (y ++ x)) := by
  have hdis := (List.nodup_append.mp (show (t.word ++ u.word).Nodup from hn)).2.2
  have hinj {a b : Tree α} :
      Set.InjOn (fun z : List α × List α => z.1 ++ z.2) ↑(a.support ×ˢ b.support) := by
    rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' he
    simp only [Finset.mem_coe, Finset.mem_product] at hx hx'
    obtain ⟨hx1, hy1⟩ := List.append_inj he
      ((Tree.perm_word_of_mem_support hx.1).length_eq.trans
        (Tree.perm_word_of_mem_support hx'.1).length_eq.symm)
    exact Prod.ext hx1 hy1
  have hd :
      Disjoint ((t.support ×ˢ u.support).image fun z => z.1 ++ z.2)
        ((u.support ×ˢ t.support).image fun z => z.1 ++ z.2) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    simp only [Finset.mem_image, Prod.exists, Finset.mem_product] at hw hw'
    obtain ⟨x, y, ⟨hx, _⟩, rfl⟩ := hw
    obtain ⟨y', x', ⟨hy', _⟩, he⟩ := hw'
    have hne {a : Tree α} {l : List α} (hm : l ∈ a.support) : l ≠ [] := by
      intro hl
      exact a.word_ne_nil (List.length_eq_zero_iff.mp (by
        simpa [hl] using (Tree.perm_word_of_mem_support hm).length_eq.symm))
    cases x with
    | nil => exact hne hx rfl
    | cons a xs =>
      cases y' with
      | nil => exact hne hy' rfl
      | cons b ys =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact hdis a ((Tree.perm_word_of_mem_support hx).mem_iff.mp (by simp))
          b ((Tree.perm_word_of_mem_support hy').mem_iff.mp (by simp)) he.1.symm
  rw [Tree.support, Finset.sum_union hd, Finset.sum_image hinj, Finset.sum_image hinj,
    Finset.sum_product, Finset.sum_product, Finset.sum_comm (s := u.support),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_add_distrib]

private def Mixed {α : Type*} (q : α → Bool) (w : List α) : Prop :=
  (∃ a ∈ w, q a = true) ∧ (∃ a ∈ w, q a = false)

private lemma pure_of_not_mixed {α : Type*} {q : α → Bool} {w : List α}
    (h : ¬ Mixed q w) : ∃ b : Bool, ∀ a ∈ w, q a = b := by
  classical
  by_cases hb : ∃ a ∈ w, q a = true
  · refine ⟨true, fun a ha => ?_⟩
    cases he : q a
    · exact (h ⟨hb, a, ha, he⟩).elim
    · rfl
  · refine ⟨false, fun a ha => ?_⟩
    cases he : q a
    · rfl
    · exact (hb ⟨a, ha, he⟩).elim

private lemma two_times_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul]
  exact mul_eq_zero.mpr (Or.inl (by decide))

/-- Summing any function of the two color subsequences over a mixed tree
gives zero mod two. A mixed proper child cancels by induction; otherwise
flipping the root preserves both subsequences and cancels the two terms. -/
private lemma Tree.sum_filter_support {α : Type*} [DecidableEq α] (t : Tree α)
    (hn : t.word.Nodup) (q : α → Bool) (hm : Mixed q t.word)
    (F : List α → List α → ZMod 2) :
    ∑ w ∈ t.support, F (w.filter q) (w.filter fun a => !q a) = 0 := by
  classical
  induction t generalizing F with
  | leaf a =>
    obtain ⟨⟨b, hb, hbt⟩, ⟨c, hc, hcf⟩⟩ := hm
    simp only [Tree.word_leaf, List.mem_singleton] at hb hc
    subst b
    subst c
    simp [hbt] at hcf
  | fork t u it iu =>
    have hsub := List.nodup_append.mp (show (t.word ++ u.word).Nodup from hn)
    rw [Tree.sum_support_fork hn]
    by_cases ht : Mixed q t.word
    · rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro y _
      rw [Finset.sum_add_distrib]
      simp only [List.filter_append]
      rw [it hsub.1 ht (fun a b =>
          F (a ++ y.filter q) (b ++ y.filter (fun s => !q s))),
        it hsub.1 ht (fun a b =>
          F (y.filter q ++ a) (y.filter (fun s => !q s) ++ b)), add_zero]
    · by_cases hu : Mixed q u.word
      · apply Finset.sum_eq_zero
        intro x _
        rw [Finset.sum_add_distrib]
        simp only [List.filter_append]
        rw [iu hsub.2.1 hu (fun a b =>
            F (x.filter q ++ a) (x.filter (fun s => !q s) ++ b)),
          iu hsub.2.1 hu (fun a b =>
            F (a ++ x.filter q) (b ++ x.filter (fun s => !q s))), add_zero]
      · obtain ⟨b, hb⟩ := pure_of_not_mixed ht
        obtain ⟨c, hc⟩ := pure_of_not_mixed hu
        have hne : b ≠ c := by
          intro he
          subst c
          have all : ∀ a ∈ (Tree.fork t u).word, q a = b := by
            intro a ha
            rcases List.mem_append.mp ha with h | h
            · exact hb a h
            · exact hc a h
          obtain ⟨⟨a, ha, hta⟩, ⟨a', ha', hfa⟩⟩ := hm
          have h₁ := all a ha
          have h₂ := all a' ha'
          simp_all
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        have hx' : ∀ a ∈ x, q a = b :=
          fun a ha => hb a ((Tree.perm_word_of_mem_support hx).mem_iff.mp ha)
        have hy' : ∀ a ∈ y, q a = c :=
          fun a ha => hc a ((Tree.perm_word_of_mem_support hy).mem_iff.mp ha)
        have pureT {l : List α} (h : ∀ a ∈ l, q a = true) :
            l.filter q = l ∧ l.filter (fun a => !q a) = [] :=
          ⟨List.filter_eq_self.mpr h, List.filter_eq_nil_iff.mpr (by
              intro a ha
              simp [h a ha])⟩
        have pureF {l : List α} (h : ∀ a ∈ l, q a = false) :
            l.filter q = [] ∧ l.filter (fun a => !q a) = l :=
          ⟨List.filter_eq_nil_iff.mpr (by intro a ha; simp [h a ha]),
            List.filter_eq_self.mpr (by intro a ha; simp [h a ha])⟩
        cases b <;> cases c
        · exact (hne rfl).elim
        · obtain ⟨hxt, hxf⟩ := pureF hx'
          obtain ⟨hyt, hyf⟩ := pureT hy'
          simp only [List.filter_append, hxt, hxf, hyt, hyf, List.nil_append,
            List.append_nil, two_times_zero]
        · obtain ⟨hxt, hxf⟩ := pureT hx'
          obtain ⟨hyt, hyf⟩ := pureF hy'
          simp only [List.filter_append, hxt, hxf, hyt, hyf, List.nil_append,
            List.append_nil, two_times_zero]
        · exact (hne rfl).elim

/-- Indicator row of the flip support, with permutation coordinates. -/
def supportRow {m : ℕ} (t : Tree (Fin m)) (π : Equiv.Perm (Fin m)) : ZMod 2 :=
  if List.ofFn π ∈ t.support then 1 else 0

private lemma ofFn_injective_perm {m : ℕ} :
    Function.Injective (fun π : Equiv.Perm (Fin m) => List.ofFn π) := by
  intro π σ h
  exact Equiv.ext (congrFun (List.ofFn_inj.mp h))

private lemma exists_perm_of_nodup_length {m : ℕ} {w : List (Fin m)}
    (hd : w.Nodup) (hl : w.length = m) : ∃ π : Equiv.Perm (Fin m), List.ofFn π = w := by
  let f (i : Fin m) := w.get (Fin.cast hl.symm i)
  have hf : Function.Injective f := fun i j h =>
    (Fin.cast_inj _).mp (hd.injective_get h)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  have hcast {n k : ℕ} (h : n = k) (g : Fin k → Fin m) :
      List.ofFn (fun i => g (Fin.cast h i)) = List.ofFn g := by
    subst k
    rfl
  change List.ofFn (fun i => w.get (Fin.cast hl.symm i)) = w
  exact (hcast hl.symm w.get).trans (List.ofFn_get w)

/-- A tree row sums to zero on the shuffles of two complementary nonempty subsequences. -/
private lemma sum_supportRow_filter {m : ℕ} (t : Tree (Fin m)) (hd : t.word.Nodup)
    (q : Fin m → Bool) (u v : List (Fin m)) (hu : u ≠ []) (hv : v ≠ []) :
    ∑ π : Equiv.Perm (Fin m),
      (if (List.ofFn π).filter q = u ∧ (List.ofFn π).filter (fun a => !q a) = v
       then supportRow t π else 0) = 0 := by
  classical
  let F (w : List (Fin m)) : ZMod 2 :=
    if w.filter q = u ∧ w.filter (fun a => !q a) = v then 1 else 0
  let s : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter fun π => List.ofFn π ∈ t.support
  have he :
      ∑ π : Equiv.Perm (Fin m),
        (if (List.ofFn π).filter q = u ∧ (List.ofFn π).filter (fun a => !q a) = v
         then supportRow t π else 0) = ∑ π ∈ s, F (List.ofFn π) := by
    unfold s
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro π _
    unfold supportRow F
    split <;> split <;> simp_all
  rw [he]
  by_cases hs : s.Nonempty
  · obtain ⟨σ, hσ⟩ := hs
    have hl : t.word.length = m := by
      simpa using (Tree.perm_word_of_mem_support ((Finset.mem_filter.mp hσ).2)).length_eq.symm
    have hsum : ∑ π ∈ s, F (List.ofFn π) = ∑ w ∈ t.support, F w := by
      apply Finset.sum_bij (fun (π : Equiv.Perm (Fin m)) _ => List.ofFn π)
      · exact fun _ h => (Finset.mem_filter.mp h).2
      · exact fun _ _ _ _ h => ofFn_injective_perm h
      · intro w hw
        have hp := Tree.perm_word_of_mem_support hw
        obtain ⟨π, heq⟩ := exists_perm_of_nodup_length
          (hp.nodup_iff.mpr hd) (hp.length_eq.trans hl)
        exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hw⟩, heq⟩
      · exact fun _ _ => rfl
    rw [hsum]
    by_cases hm : Mixed q t.word
    · exact Tree.sum_filter_support t hd q hm (fun a b => if a = u ∧ b = v then 1 else 0)
    · obtain ⟨b, hb⟩ := pure_of_not_mixed hm
      apply Finset.sum_eq_zero
      intro w hw
      have hbw : ∀ a ∈ w, q a = b :=
        fun a ha => hb a ((Tree.perm_word_of_mem_support hw).mem_iff.mp ha)
      cases b
      · have hnil : w.filter q = [] :=
          List.filter_eq_nil_iff.mpr (by intro a ha; simp [hbw a ha])
        simp [F, hnil, Ne.symm hu]
      · have hnil : w.filter (fun a => !q a) = [] :=
          List.filter_eq_nil_iff.mpr (by intro a ha; simp [hbw a ha])
        simp [F, hnil, Ne.symm hv]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]

private lemma split_at_filter_not_head {α : Type*} (q : α → Bool) {w v : List α} {p : α}
    (h : w.filter (fun a => !q a) = p :: v) :
    ∃ a b, w = a ++ p :: b ∧ a.filter q = a ∧ b.filter (fun a => !q a) = v := by
  induction w with
  | nil => simp at h
  | cons x xs ih =>
    cases he : q x
    · simp only [List.filter, he, Bool.not_false, List.cons.injEq] at h
      exact ⟨[], xs, by simp [h.1], by simp, h.2⟩
    · simp only [List.filter, he, Bool.not_true] at h
      obtain ⟨a, b, rfl, ha, hb⟩ := ih h
      exact ⟨x :: a, b, rfl, by simp [List.filter, he, ha], hb⟩

private lemma apply_zero_of_shuffles {n : ℕ} (p : Fin (n + 1))
    (f : Equiv.Perm (Fin (n + 1)) → ZMod 2)
    (hs : ∀ (q : Fin (n + 1) → Bool) (u v : List (Fin (n + 1))), u ≠ [] → v ≠ [] →
      ∑ π : Equiv.Perm (Fin (n + 1)),
        (if (List.ofFn π).filter q = u ∧ (List.ofFn π).filter (fun a => !q a) = v
         then f π else 0) = 0)
    (hfirst : ∀ π : Equiv.Perm (Fin (n + 1)), π 0 = p → f π = 0) : f = 0 := by
  classical
  by_contra h
  have hex : ∃ π, f π ≠ 0 := by simpa [funext_iff] using h
  let P (k : ℕ) : Prop := ∃ (π : Equiv.Perm (Fin (n + 1))) (u v : List (Fin (n + 1))),
    f π ≠ 0 ∧ List.ofFn π = u ++ p :: v ∧ u.length = k
  have hP : ∃ k, P k := by
    obtain ⟨π, hπ⟩ := hex
    obtain ⟨u, v, he⟩ := List.append_of_mem
      (List.mem_ofFn.mpr ⟨π.symm p, π.apply_symm_apply p⟩)
    exact ⟨u.length, π, u, v, hπ, he, rfl⟩
  obtain ⟨π, u, v, hπ, he, hk⟩ := Nat.find_spec hP
  have hune : u ≠ [] := by
    rintro rfl
    apply hπ
    apply hfirst
    simpa [List.ofFn_succ] using congrArg List.head? he
  let q (a : Fin (n + 1)) : Bool := decide (a ∈ u)
  have hleft : u.filter q = u :=
    List.filter_eq_self.mpr (by intro a ha; simp [q, ha])
  have hleft' : u.filter (fun a => !q a) = [] :=
    List.filter_eq_nil_iff.mpr (by intro a ha; simp [q, ha])
  have hnd : (u ++ p :: v).Nodup := he ▸ List.nodup_ofFn_ofInjective π.injective
  have hdis := (List.nodup_append.mp hnd).2.2
  have hright : ∀ a ∈ p :: v, q a = false := by
    intro a ha
    simp only [q, decide_eq_false_iff_not]
    intro hau
    exact hdis a hau a ha rfl
  have hright' : (p :: v).filter (fun a => !q a) = p :: v :=
    List.filter_eq_self.mpr (by intro a ha; simp [hright a ha])
  have hnil : (p :: v).filter q = [] :=
    List.filter_eq_nil_iff.mpr (by intro a ha; simp [hright a ha])
  have hπfilter : (List.ofFn π).filter q = u ∧
      (List.ofFn π).filter (fun a => !q a) = p :: v := by
    simp only [he, List.filter_append, hleft, hleft', hright', hnil, List.append_nil,
      List.nil_append, and_self]
  have hzero_other (σ : Equiv.Perm (Fin (n + 1))) (hne : σ ≠ π)
      (hσ : (List.ofFn σ).filter q = u ∧
        (List.ofFn σ).filter (fun a => !q a) = p :: v) : f σ = 0 := by
    by_contra hf
    obtain ⟨a, b, hσ', ha, hb⟩ := split_at_filter_not_head q hσ.2
    have hpq : q p = false := hright p (by simp)
    have hab : a ++ b.filter q = u := by
      have hh := hσ.1
      rw [hσ', List.filter_append, ha, List.filter_cons_of_neg (by simp [hpq])] at hh
      exact hh
    have hmin : Nat.find hP ≤ a.length := Nat.find_min' hP ⟨σ, a, b, hf, hσ', rfl⟩
    have hlen := congrArg List.length hab
    simp only [List.length_append] at hlen
    have hnil' : b.filter q = [] := List.length_eq_zero_iff.mp (by omega)
    have hab' : a = u := by simpa [hnil'] using hab
    have hb' : b.filter (fun a => !q a) = b := by
      apply List.filter_eq_self.mpr
      intro x hx
      have hx' := List.filter_eq_nil_iff.mp hnil' x hx
      cases hqx : q x <;> simp_all
    rw [hb'] at hb
    apply hne
    apply ofFn_injective_perm
    change List.ofFn σ = List.ofFn π
    rw [hσ', he, hab', hb]
  have hz := hs q u (p :: v) hune (by simp)
  rw [Finset.sum_eq_single π] at hz
  · simp only [hπfilter] at hz
    exact hπ hz
  · intro σ _ hne
    split
    · rename_i hh
      exact hzero_other σ hne hh
    · rfl
  · simp

/-- An independent family of characteristic-two tree rows has at most
the factorial of one less than the alphabet size elements. No hypothesis
asserting that the tree spans the full alphabet is needed: otherwise its row is zero. -/
theorem card_le_factorial_of_linearIndependent_supportRow {m : ℕ} {ι : Type*}
    [Fintype ι] (p : Fin m) (ts : ι → Tree (Fin m)) (hnd : ∀ i, (ts i).word.Nodup)
    (hind : LinearIndependent (ZMod 2) (fun i => supportRow (ts i))) :
    Fintype.card ι ≤ (m - 1).factorial := by
  classical
  cases m with
  | zero => exact p.elim0
  | succ n =>
    let P := {π : Equiv.Perm (Fin (n + 1)) // π 0 = p}
    let r (i : ι) (π : P) := supportRow (ts i) π
    have hr : LinearIndependent (ZMod 2) r := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      let f (π : Equiv.Perm (Fin (n + 1))) : ZMod 2 := ∑ i, c i * supportRow (ts i) π
      have hf : f = 0 := by
        apply apply_zero_of_shuffles p f
        · intro q u v hu hv
          calc
            _ = ∑ π : Equiv.Perm (Fin (n + 1)), ∑ i,
                c i * (if (List.ofFn π).filter q = u ∧
                  (List.ofFn π).filter (fun a => !q a) = v then supportRow (ts i) π else 0) := by
              apply Finset.sum_congr rfl
              intro π _
              split <;> simp [f, *]
            _ = 0 := by
              rw [Finset.sum_comm]
              apply Finset.sum_eq_zero
              intro i _
              rw [← Finset.mul_sum, sum_supportRow_filter (ts i) (hnd i) q u v hu hv, mul_zero]
        · intro π hp
          simpa [r, f, Finset.sum_apply] using congrFun hc (⟨π, hp⟩ : P)
      apply Fintype.linearIndependent_iff.mp hind c
      ext π
      simpa [f, Finset.sum_apply] using congrFun hf π
    have hcard := hr.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hcard
    have hP : Fintype.card P ≤ n.factorial := by
      let E : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
        Equiv.Perm.decomposeFin
      have hfst (π : P) : (E π).1 = p := by
        have h := Equiv.Perm.decomposeFin_symm_apply_zero (E π).1 (E π).2
        change E.symm ((E π).1, (E π).2) 0 = (E π).1 at h
        rw [Prod.eta, E.symm_apply_apply] at h
        exact h.symm.trans π.property
      have hj : Function.Injective (fun π : P => (E π).2) := by
        intro π σ h
        apply Subtype.ext
        exact E.injective (Prod.ext ((hfst π).trans (hfst σ).symm) h)
      simpa [Fintype.card_perm] using Fintype.card_le_of_injective _ hj
    simpa using hcard.trans hP

end Rwd.MainLie
