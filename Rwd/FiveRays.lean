/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.Tree
public import Rwd.Equivalences

/-! # Crossings, angles and the five-ray panel -/

@[expose] public section

namespace Rwd.FiveRays

open MainLie

/-- Both inner rulers lie strictly between zero and [c,a]: the two outer steps cross. -/
def Hit (a b c : Plane) : Prop :=
  0 < det2 a b ∧ 0 < det2 b c ∧ det2 a b < det2 c a ∧ det2 b c < det2 c a

/-- A contiguous piece whose two outside steps meet in their interiors. -/
def Crossed {α : Type*} (v : α → Plane) (w : List α) : Prop :=
  ∃ L a M c R, w = L ++ a :: (M ++ c :: R) ∧ Hit (v a) (vector v M) (v c)

/-- The cut test includes adjacent and collinear half-open edges. -/
theorem simple_iff_cuts {n : ℕ} {s : StepList n} {π : Equiv.Perm (Fin n)} (hn : 0 < n) :
    s.IsSimpleWalk π ↔ ∀ {L M R a c}, List.ofFn π = L ++ a :: (M ++ c :: R) →
    ∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ Set.Ico (0 : ℝ) 1,
      u • s.steps a ≠ s.steps a + (vector s.steps M + v • s.steps c) := by
  let seg := s.halfOpenStepSeg π ∘ π.symm
  have edge {L R a} (e : List.ofFn π = L ++ a :: R) :
      seg a = (fun t : ℝ ↦ vector s.steps L + t • s.steps a) '' Set.Ico 0 1 := by
    have hi : (π.symm a).val = L.length := by
      simpa using congrArg (fun b ↦ (π.symm b).val) (List.getElem_of_append e rfl).symm
    simp only [seg, Function.comp_apply, StepList.halfOpenStepSeg, Equiv.apply_symm_apply, hi,
      StepList.waypoint, ← List.sum_take_ofFn]
    erw [← List.map_ofFn (f := π) (g := s.steps), ← List.map_take, e, List.take_append_length]
    rfl
  have split (w : List (Fin n)) : w.Pairwise (Function.onFun Disjoint seg) ↔
      ∀ {L M R a c}, w = L ++ a :: (M ++ c :: R) → Disjoint (seg a) (seg c) := by
    induction w <;> simp [*, List.mem_iff_append, List.cons_eq_append_iff, or_imp, forall_and]
    grind only
  rw [s.isSimpleWalk_iff_pairwise_disjoint_halfOpen hn, pairwise_iff_lt]
  refine Iff.trans ?_ ((split (List.ofFn π)).trans ?_)
  · simp [List.pairwise_ofFn, seg, Function.onFun]
  congr! 6 with L M R a c e
  rw [edge e, edge (L := L ++ a :: M) (a := c) (R := R) (by simp [e])]
  simp only [vector_append, vector_cons, Set.disjoint_iff_forall_ne, Set.forall_mem_image,
    add_assoc, ne_eq, add_right_inj]

/-- At a meeting, both turns are fractions of the outer turn, even for parallel steps. -/
theorem rulers {a b c : Plane} {u v : ℝ} (h : u • a = a + (b + v • c)) :
    u * det2 c a = det2 c a - det2 b c ∧ v * det2 c a = det2 a b := by
  have eq := congrArg (fun p ↦ (det2 c p, det2 a p)) h
  grind [det2_swap, map_smul, smul_eq_mul, det2_self]

theorem not_simple {n : ℕ} (hn : 0 < n) (s : StepList n) (π : Equiv.Perm (Fin n)) :
    Crossed s.steps (List.ofFn π) → ¬s.IsSimpleWalk π := by
  rintro ⟨L, a, M, c, R, hw, x,y,z,w⟩ hs
  have d := x.trans z
  refine (simple_iff_cuts hn).mp hs hw (1 - _ / _)
    ⟨sub_nonneg.mpr ((div_lt_one d).mpr w).le, sub_lt_self _ (div_pos y d)⟩ _
    ⟨(div_pos x d).le, (div_lt_one d).mpr z⟩ ?_
  ext <;> simp [det2_apply] at d ⊢ <;> field_simp <;> ring

/-! ## A marked hinge orders its two outsiders -/

variable {n : ℕ} (v : Fin n → Plane)

local notation3:75 i:76 " ◇ " j:76 => det2 (v i) (v j)

/-- Three cyclically positive steps. -/
abbrev Tri (x p q : Fin n) : Prop := 0 < x ◇ p ∧ 0 < p ◇ q ∧ 0 < q ◇ x

/-- The middle label p is marked. -/
def Mark (x p q : Fin n) : Prop := x ◇ p < q ◇ x ∧ p ◇ q < q ◇ x

/-- Every arrow retains a successor when any one label is forbidden. -/
abbrev Deep := ∀ i x, ∃ j, j ≠ x ∧ 0 < i ◇ j

/-- The local tests obeyed by a maximizing list with no separating step. -/
structure Panel : Prop where
  deep : Deep v
  apart : ∀ {k i j}, 0 < k ◇ i → ¬0 < k ◇ j → i ◇ j ≠ 0
  marked : ∀ x p q, Tri v x p q → Mark v x p q ∨ Mark v p q x ∨ Mark v q x p
  blocked : ∀ {A B}, Weak v A → Weak v B → (A ++ B).Nodup → Crossed v (A ++ B) →
    det2 (vector v A) (vector v B) < 0

variable {v} {x p q y a b c d e : Fin n}

theorem Tri.spin (h : Tri v x p q) : Tri v p q x := ⟨h.2.1, h.2.2, h.1⟩

theorem pair (h : 0 ≤ p ◇ q) : Weak v [p, q] :=
  (Reading.one (weak := true) (v := v) p).append (.one q) (by simpa using h)

/-- A cyclic triple is readable unless its middle step gives an interior hit. -/
theorem good (h : Tri v x p q) (m : ¬Mark v x p q) : Weak v [x, p, q] := by
  rcases not_and_or.mp m with k | k
  · exact (Reading.one x).append (pair h.2.1.le) (by simp; grind [det2_swap])
  exact (pair h.1.le).append (.one q) (by simp; grind [det2_swap])

private theorem front (L R : List (Fin n)) (h : Tri v y p q) (m : Mark v y p q) :
    Crossed v (L ++ y :: p :: q :: R) :=
  ⟨L, y, [p], q, R, rfl, by rw [vector_cons, vector_nil, add_zero]; exact ⟨h.1, h.2.1, m⟩⟩

/-- If two rays of a triangle lie to one side of a line, the third lies opposite. -/
theorem neighbor {a b c u : Plane} (ab : 0 < det2 a b) (bc : 0 < det2 b c)
    (ca : 0 < det2 c a) (hi : 0 < det2 u a) (hj : 0 < det2 u b) : 0 < det2 c u := by
  have h := congrArg (det2 u) (det2_plucker a b c)
  simp only [map_add, map_smul, smul_eq_mul, map_zero, det2_swap c u] at h
  exact (mul_pos_iff_of_pos_left ab).mp (by linarith only [h, mul_pos bc hi, mul_pos ca hj])

/-- If the shared edge is largest in neither triangle, the window crosses. -/
theorem contact (hw : Panel v) (L R : List (Fin n)) (hu : Tri v y p q) (ht : Tri v p q x)
    (a : ¬Mark v q y p) (b : ¬Mark v q x p) : Crossed v (L ++ y :: p :: q :: x :: R) := by
  rcases (hw.marked _ _ _ hu.spin.spin).resolve_left a with a | mu
  · exact front L (x :: R) hu a
  rcases ((hw.marked _ _ _ ht.spin).resolve_left b).symm with b | mt
  · simpa using front (L ++ [y]) R ht b
  refine ⟨L, y, [p, q], x, R, rfl, ?_⟩
  -- With h = p + q, test h + x against h,q,y and y + h against p,h,x.
  have R : 0 < det2 (v y) (v p + v q) := by grind [Mark, det2_swap]
  have S : 0 < det2 (v p + v q) (v x) := by grind [Mark, LinearMap.add_apply, det2_swap]
  have left := neighbor (u := -(v p + v q + v x)) (b := v q)
    (by simpa [LinearMap.add_apply] using ht.1) hu.2.2 R
  have right := neighbor (u := v y + (v p + v q)) (a := v p)
    (by simpa using ht.1) S ht.2.2
  grind [Hit, Mark, vector_cons, vector_nil, det2_swap, det2_self, LinearMap.add_apply,
    LinearMap.neg_apply]

/-- The two positive rotations at a mark expose both outside letters. -/
theorem joint (hw : Panel v) (t : Tri v a b c) (u : Tri v d b c) (w : Tri v a b e)
    (ad : a ≠ d) (ce : c ≠ e) (mu : ¬Mark v c d b) (mv : ¬Mark v b e a)
    (m : Mark v a b c) : 0 < d ◇ e := by
  have ⟨fa,lc⟩ : ¬Mark v c a b ∧ ¬Mark v b c a := by grind [Mark]
  rw [det2_swap (v e) (v d), neg_pos]
  by_contra! ed
  have nd : [c,a,b,e,d].Nodup := by grind [List.nodup_cons, det2_self, det2_swap]
  have h := hw.blocked (good t.spin.spin fa) (pair ed) nd (contact hw [] [d] t.spin.spin w lc mv)
  have k := hw.blocked (pair ed) (good t.spin lc) (by grind) (contact hw [e] [] u t.spin mu fa)
  grind only [vector_cons, vector_nil, LinearMap.add_apply, det2_swap, map_add, add_zero]

/-! ## A five-ray star excludes even one additional ray -/

/-- Two overlapping triangles and a closing turn determine the whole star. -/
structure Rays (v : Fin n → Plane) (a b c d e : Fin n) : Prop where
  A : Tri v a b c
  C : Tri v c d e
  ea : 0 < det2 (v e) (v a)

theorem Rays.rot (f : Rays v a b c d e) : Rays v b c d e a := by
  constructor <;> grind only [→ Rays.A, → Rays.C, → Rays.ea, → neighbor]

theorem Rays.nd (f : Rays v a b c d e) : [a,b,c,d,e].Nodup := by
  grind [→ Rays.A, → Rays.rot, List.nodup_cons, det2_self]

/-- Any open triple would force a strict cycle among the five diagonals. -/
theorem Rays.center (f : Rays v a b c d e) (hw : Panel v) : Mark v a b c := by
  have step {a b c d e} (g : Rays v a b c d e) (o : ¬Mark v a b c)
      (start : d ◇ b ≤ a ◇ d ∨ Mark v e a b) : ¬Mark v b c d ∧ e ◇ c < b ◇ e := by
    have w := good g.A o
    have r := pair g.C.2.1.le
    have back (m) := hw.blocked (.one e) w g.rot.rot.rot.nd.tail (front [] [c] g.rot.rot.C m)
    have next (m) := hw.blocked w (.one d) g.rot.rot.rot.rot.nd.tail (front [a] [] g.rot.A m)
    have after (m) := hw.blocked w r g.nd (front [a] [e] g.rot.A m)
    have before (m) := hw.blocked r w g.rot.rot.rot.nd (front [d] [c] g.rot.rot.C m)
    -- A mark at a forces d → a + b. A mark at c forces b + c → e.
    have left := neighbor (u := v a + v b) g.rot.A.1 g.rot.A.2.1 g.rot.A.2.2
    have right := neighbor (u := -(v b + v c)) g.A.1 g.rot.rot.C.2.2 g.ea
    grind [Mark, vector_cons, vector_nil, det2_swap, det2_self, LinearMap.add_apply,
      LinearMap.neg_apply, hw.marked _ _ _ g.A, g.C.1, g.ea, g.A.1, g.A.2.1]
  grind only [→ Rays.rot]

/-- An extra label would replace a middle mark or see the star on just one side. -/
theorem Rays.cover (f : Rays v a b c d e) (hw : Panel v) : ∀ i, i ∈ [a,b,c,d,e] := by
  intro i
  have unique {a b c d e} (g : Rays v a b c d e) (t : Tri v a i c) : b = i := by
    have s : Rays v a i c d e := ⟨t, g.C, g.ea⟩
    have order := joint hw g.rot.A s.rot.A g.A.spin
    grind only [Mark, det2_swap, g.center hw, g.rot.center hw, s.rot.center hw,
      g.rot.C.2.2, det2_self]
  have side {u} := neighbor (u := u) f.A.2.1 f.A.2.2 f.A.1
  grind [→ Rays.A, → Rays.rot, det2_swap, side (u := v i), side (u := -v i),
    LinearMap.neg_apply, hw.apart (i := i), hw.apart (j := i)]

/-- Choose a successor of p with a maximal set of predecessors among successors. -/
theorem sweep (hw : Panel v) (p x : Fin n) : ∃ i j, Tri v p i j ∧ j ≠ x := by
  obtain ⟨i, h, last⟩ := (Set.toFinite {i | 0 < p ◇ i}).exists_maximalFor
    (fun i ↦ {k | 0 < p ◇ k ∧ 0 < k ◇ i}) _ ((hw.deep p x).imp fun _ h ↦ h.2)
  obtain ⟨j, hj, e⟩ := hw.deep i x
  have stop (pj : 0 < p ◇ j) : False := by
    refine (det2_self (v i)).not_gt (last pj ?_ (a := i) ⟨h,e⟩).2
    exact fun k a ↦ ⟨a.1, by grind [→ neighbor, det2_swap, hw.apart (j := k) e]⟩
  exact ⟨i,j,⟨h,e,by grind [det2_swap, hw.apart (j := p) e]⟩,hj⟩

/-- A triangle of least marked determinant extends to a star at its two unmarked corners. -/
theorem panel (hn : 0 < n) (hw : Panel v) : ∃ a b c d e, Rays v a b c d e := by
  have sub {x p q} (t : Tri v x p q) (o : ¬Mark v q x p) : ∃ y, y ≠ x ∧ Tri v y p q := by
    obtain ⟨i, j, u, hj⟩ := sweep hw p x
    have stop (jq : 0 < j ◇ q) := o (Rays.center ⟨t.spin.spin,u,jq⟩ hw)
    exact ⟨j,hj,u.2.2,t.2.1,by grind [det2_swap, hw.apart (j := j) t.2.1]⟩
  let S := {s : Fin n × Fin n | ∃ p, Tri v s.2 p s.1 ∧ Mark v s.2 p s.1}
  obtain ⟨i, j, t, _⟩ := sweep hw ⟨0, hn⟩ ⟨0, hn⟩
  obtain ⟨⟨q,x⟩, ⟨p,t,m⟩, least⟩ := Set.exists_min_image S (fun s ↦ s.1 ◇ s.2)
    (Set.toFinite _) (by
      rcases hw.marked _ _ _ t with m | m | m <;> exact ⟨(_,_),_,by grind,m⟩)
  obtain ⟨y, hy, u⟩ := sub t (fun h ↦ m.2.not_gt h.1)
  obtain ⟨z, hz, w⟩ := sub t.spin.spin (fun h ↦ m.1.not_gt h.2)
  exact ⟨z,x,p,q,y,w,u.spin, joint hw t u w.spin hy.symm hz.symm
    (fun h ↦ m.2.not_ge (least (p,q) ⟨y,u.spin.spin,h⟩))
    (fun h ↦ m.1.not_ge (least (x,p) ⟨z,w.spin.spin,h⟩)) m⟩

end Rwd.FiveRays
