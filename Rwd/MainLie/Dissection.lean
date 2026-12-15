/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.Tree
public import Rwd.Equivalences

/-! # Dissection at a single support by the first occupied level -/

@[expose] public section

namespace Rwd.Dissection

open MainLie
open scoped Convex

abbrev Edge := Plane × Plane

abbrev Form := Plane →ₗ[ℝ] ℝ

variable {B : Plane →ₗ[ℝ] Form}

def Pos (B : Plane →ₗ[ℝ] Form) (a b c : Plane) := 0 < B (b - a) (c - a)

def Orient (B : Plane →ₗ[ℝ] Form) := B = det2 ∨ B = -det2

lemma Orient.self (dir : Orient B) (a) : B a a = 0 := by rcases dir with rfl | rfl <;> simp

lemma turn (dir : Orient B) {x y z : Plane} (t : Pos B x y z) : Pos B y z x := by
  rcases dir with rfl | rfl <;> simp [Pos, det2_apply] at * <;> linarith

/-- A test can be propagated through any positive triangle. -/
structure Test (B : Plane →ₗ[ℝ] Form) where
  holds : Plane → Plane → List Edge → Prop
  edge (a b : Plane) : holds a b [(a, b)]
  join {a b c l r} : holds a b l → holds b c r → Pos B a b c → holds a c (l ++ r)

/-- Strengthen the test to allow a cut at any specified leaf. -/
def Test.cut (T : Test B) (dir : Orient B) : Test B where
  holds a b w := T.holds a b w ∧ ∀ {x y pre post t}, w = pre ++ (x,y) :: post →
    T.holds b a t → T.holds y x (post ++ t ++ pre)
  edge a b := ⟨T.edge _ _, by intro x y pre post t eq r; cases pre <;> simp_all⟩
  join := by
    rintro i j k L R ⟨l,il⟩ ⟨r,ir⟩ hp
    refine ⟨T.join l r hp, fun {x y pre post t} eq g ↦ ?_⟩
    have right := T.join g l (turn dir (turn dir hp))
    have left := T.join r g (turn dir hp)
    rw [List.append_eq_append_iff] at eq
    grind only [List.cons_eq_append_iff, List.append_assoc, List.append_nil]

private lemma mix (f : Form) (x y h : Plane) {s t : ℝ} (e : s + t = 1) :
    f (s • x + t • y - h) = s * f (x - h) + t * f (y - h) := by
  grind only [map_sub, map_add, map_smul, smul_eq_mul]

private lemma sameRay (dir : Orient B) {x y : Plane} {L : Form} (hx : 0 < L x) (hy : 0 < L y)
    (zero : B x y = 0) : ∃ t : ℝ, 0 < t ∧ y = t • x := by
  obtain ⟨t, rfl⟩ := exists_smul_of_det2_eq_zero (y := y) (ne_zero_of_map hx.ne')
    (by rcases dir with rfl | rfl <;> simpa using zero)
  exact ⟨t, by simpa [mul_pos_iff_of_pos_right hx] using hy, rfl⟩

abbrev stick (e : Edge) := openSegment ℝ e.1 e.2

/-- Open sticks avoid all joints and are disjoint even by occurrence, not just by value. -/
def Simple (l : List Plane) (w : List Edge) :=
  (∀ e ∈ w, ∀ x ∈ l, x ∉ stick e) ∧
    w.Pairwise (fun e f ↦ Disjoint (stick e) (stick f))

def Guard (h u : Plane) (e : Edge) :=
  Disjoint (openSegment ℝ h u) (segment ℝ e.1 e.2)

theorem blade (dir : Orient B) (h u v : Plane) (l : List Plane) (w : List Edge)
    (L : Form) (sup : ∀ x ∈ l, 0 < L (x - h))
    (hu : u ∈ l) (hv : v ∈ l) (pos : Pos B h u v)
    (clean : Simple l w) (bounds : ∀ e ∈ w, e.1 ∈ l ∧ e.2 ∈ l)
    (guard : ∀ e ∈ w, Guard h u e ∧ Guard h v e)
    (inner : ∀ e ∈ w, (e.1 ≠ u ∧ e.1 ≠ v) ∨ (e.2 ≠ u ∧ e.2 ≠ v)) :
    (∃ m ∈ l, Pos B h u m ∧ Pos B h m v ∧ ∀ e ∈ w, Guard h m e) ∨
    (Simple l ((v,u) :: w) ∧ ∃ T : Test (-B), ¬ T.holds u v w) := by
  have swap (x y) : B y x = -B x y := by
    rcases dir with rfl | rfl <;> simp [det2_swap x y]
  let a := u - h
  let b := v - h
  let f := B a
  let g := -B b
  let R := f + g
  let d := B a b
  have dt : 0 < d := pos
  have ru : R a = d := by simp [R, f, g, d, dir.self, swap a b]
  have rv : R b = d := by simp [R, f, g, d, dir.self]
  let mark (z : Plane) := 0 < f (z - h) ∧ 0 < g (z - h) ∧ R (z - h) ≤ d
  -- One crossing identity works for the two sides and the middle ray.
  have cross (r : Plane) (hr : 0 < L r) (Q : Form) (eq : ∀ z, Q z = 0 ↔ B r z = 0)
      {i k : Plane} (hi : 0 < L (i - h)) (hk : 0 < L (k - h))
      (hx : Q (i - h) ≤ 0) (hy : 0 < Q (k - h))
      (low : 0 ≤ Q (i - h) * (R (k - h) - d) - Q (k - h) * (R (i - h) - d)) :
      ∃ c : ℝ, 0 < c ∧ h + c • r ∈ segment ℝ i k ∧ c * R r ≤ d := by
    obtain ⟨s,t,hs,ht,E,joint⟩ := (Convex.mem_Ico (hx.trans_lt hy)).mp ⟨hx,hy⟩
    obtain ⟨c,hc,ray⟩ := sameRay dir hr (by rw [mix _ _ _ _ E]; positivity)
      ((eq _).mp ((mix _ _ _ _ E).trans joint))
    refine ⟨c,hc,⟨s,t,hs.le,ht,E,by simp [← ray]⟩,?_⟩
    rw [← smul_eq_mul, ← map_smul, ← ray, mix _ _ _ _ E]
    apply le_of_mul_le_mul_right _ hy
    linear_combination s * low + joint * (R (k - h) - d) + E * (Q (k - h) * d)
  have contact (e) (he : e ∈ w) (z) (hz : z ∈ segment ℝ e.1 e.2)
      (hit : mark z) : ∃ i ∈ l, mark i ∧ R (i - h) ≤ R (z - h) := by
    obtain ⟨ha, hb⟩ := bounds _ he
    by_cases tip : z ∈ l
    · exact ⟨z, tip, hit, le_rfl⟩
    replace hz := mem_openSegment_of_ne_left_right (by grind only) (by grind only) hz
    obtain ⟨x,y,le⟩ := hit
    obtain ⟨i, hi, k, hk, op, seg, ge, nu, nv⟩ : ∃ i ∈ l, ∃ k ∈ l,
        openSegment ℝ i k = stick e ∧ segment ℝ i k = segment ℝ e.1 e.2 ∧
        R (i - h) ≤ R (z - h) ∧ i ≠ u ∧ i ≠ v := by
      have avg : R (z - h) ∈ openSegment ℝ (R (e.1 - h)) (R (e.2 - h)) := by
        obtain ⟨s,t,hs,ht,E,rfl⟩ := hz
        exact ⟨s,t,hs,ht,E,(mix _ _ _ _ E).symm⟩
      have rev := And.intro (openSegment_symm ℝ e.2 e.1) (segment_symm ℝ e.2 e.1)
      by_cases eq : R (e.1 - h) = R (e.2 - h) <;>
        grind -ring [inner e he, openSegment_same, openSegment_eq_Ioo', min_lt_iff]
    obtain ⟨a,b,ha,hb,ab,rfl⟩ := show z ∈ openSegment ℝ i k by rwa [op]
    have test (r) (hr : r ∈ l) (ne : i ≠ r) (height : R (r - h) = d) (safe : Guard h r e)
        (F : Form) (sign : 0 < F (a • i + b • k - h))
        (eq : ∀ q, F q = 0 ↔ B (r - h) q = 0) : 0 < F (i - h) := by
      by_contra! neg
      rw [mix _ _ _ _ ab] at sign ge le
      have pos : 0 < F (k - h) := by nlinarith only [neg, sign, ha, hb]
      obtain ⟨c,hc,mem,low⟩ := cross _ (sup _ hr) F eq (sup _ hi) (sup _ hk) neg pos (by
        apply (mul_nonneg_iff_of_pos_left hb).mp
        linear_combination (mul_nonneg_of_nonpos_of_nonpos neg (sub_nonpos.mpr le)) +
          mul_nonneg sign.le (sub_nonneg.mpr (ge.trans le)) + (F (i - h) * d) * ab)
      rw [height, mul_le_iff_le_one_left dt] at low
      rcases low.eq_or_lt with rfl | lt
      · have nr : r ≠ k := fun e ↦ pos.ne' (e ▸ (eq _).mpr (dir.self _))
        simp [← insert_endpoints_openSegment, op, ne.symm, nr, clean.1 _ he _ hr] at mem
      rw [Guard, openSegment_eq_image'] at safe
      exact Set.disjoint_right.mp safe (seg ▸ mem) ⟨c,⟨hc,lt⟩,rfl⟩
    exact ⟨i,hi,⟨test u hu nu ru (guard _ he).1 f x (fun _ ↦ Iff.rfl),
      test v hv nv rv (guard _ he).2 g y (fun _ ↦ neg_eq_zero),ge.trans le⟩,ge⟩
  by_cases cut : ∃ i ∈ l, mark i
  · obtain ⟨m,⟨hm,x,y,cap⟩,least⟩ := Set.exists_min_image {i | i ∈ l ∧ mark i}
      (fun i ↦ R (i - h)) (l.finite_toSet.subset fun _ hi ↦ hi.1) cut
    refine Or.inl ⟨m, hm, x, (swap b (m - h)).trans_gt y, ?_⟩
    intro e he
    rw [Guard, Set.disjoint_left, openSegment_eq_image']
    rintro _ ⟨t, ht, rfl⟩ hz
    have test := contact e he _ hz
    simp only [mark, add_sub_cancel_left, map_smul, smul_eq_mul] at test
    have lt := mul_lt_of_lt_one_left (add_pos x y) ht.2
    obtain ⟨j,hj,o,le⟩ := test ⟨mul_pos ht.1 x, mul_pos ht.1 y, lt.le.trans cap⟩
    exact lt.not_ge ((least j ⟨hj,o⟩).trans le)
  have base {z} (hz : z ∈ stick (v,u)) : mark z := by
    obtain ⟨s,t,hs,ht,E,rfl⟩ := hz
    simp only [mark, mix _ _ _ _ E, show v - h = b from rfl, show u - h = a from rfl,
      rv, ru, ← add_mul, E, one_mul]
    simpa [f, g, d, dir.self, swap a b] using And.intro (mul_pos hs dt) (mul_pos ht dt)
  have miss {e} (he : e ∈ w) {z} (hz : z ∈ segment ℝ e.1 e.2) (m : mark z) : False :=
    cut <| (contact _ he _ hz m).imp fun _ ⟨h,o,_⟩ ↦ ⟨h,o⟩
  refine Or.inr ⟨?_,?_⟩
  · rw [Simple, List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨fun i hi h ↦ cut ⟨i,hi,base h⟩, clean.1⟩, ?_, clean.2⟩
    exact fun e he ↦ Set.disjoint_left.mpr fun z hz h ↦
      miss he (openSegment_subset_segment _ _ _ h) (base hz)
  let q (i : Plane) := B (a + b) (i - h)
  let r (i : Plane) := R (i - h) - d
  let c (i j) := q i * r j - q j * r i
  -- A crossing at or below the base must already occur on an actual edge.
  let low (i k : Plane) := q i ≤ 0 ∧ 0 < q k ∧ 0 ≤ c i k
  refine ⟨⟨fun i k l ↦ low i k → ∃ e ∈ l, low e.1 e.2,
    fun _ _ bad ↦ ⟨_,List.mem_cons_self,bad⟩, ?_⟩, fun witness ↦ ?_⟩
  · intro i j k l rr left right pos bad
    obtain ⟨hx,hy,cap⟩ := bad
    have rise : 0 < c i j + c j k - c i k := by
      convert! mul_pos (mul_pos zero_lt_two dt) pos using 1
      rcases dir with rfl | rfl <;> simp [c, q, r, R, f, g, d, det2_apply] <;> ring
    have E : q k * c i j + q i * c j k = q j * c i k := by unfold c; ring
    simp only [List.mem_append, or_and_right, exists_or]
    rcases le_or_gt (q j) 0 with hj | hj
    · exact .inr (right ⟨hj,hy,by nlinarith only [E, hx, hj, hy, cap, rise]⟩)
    exact .inl (left ⟨hx,hj,by nlinarith only [E, hx, hj, hy, cap, rise]⟩)
  obtain ⟨⟨i,j⟩,mem,hx,hy,cap⟩ := witness (by
    simp [-map_sub, low, c, q, r, show u - h = a from rfl, show v - h = b from rfl, ru, rv,
      dir.self, swap a b, show 0 < B a b from dt, show 0 ≤ B a b from dt.le])
  have up := (map_add L a b).trans_gt (add_pos (sup _ hu) (sup _ hv))
  obtain ⟨hi,hj⟩ := bounds _ mem
  obtain ⟨c,hc,m,le⟩ := cross _ up _ (fun _ ↦ Iff.rfl) (sup _ hi) (sup _ hj) hx hy cap
  refine miss mem m ⟨?_,?_,by simpa [mul_add] using le⟩ <;>
    simpa [f, g, d, dir.self, swap a b] using mul_pos hc dt

variable {h u : Plane} {l : List Plane} {s : List Edge}

/-- A farthest point from h supports the polygon. Search only the remaining list. -/
lemma support (h : Plane) (hl : l ≠ []) :
    ∃ a ∈ l, ∃ L : Form, ∀ x ∈ h :: l, x ≠ a → 0 < L (x - a) := by
  let r (x : Plane) := (x.1 - h.1)^2 + (x.2 - h.2)^2
  obtain ⟨a, ha, max⟩ := Set.exists_max_image _ r l.finite_toSet ⟨l.head hl, List.head_mem hl⟩
  refine ⟨a, ha, det2 ((h - a).2, -(h - a).1), fun x hx n ↦ ?_⟩
  have d := det2_rot_pos (sub_ne_zero.mpr n)
  obtain rfl | m := List.mem_cons.mp hx
  · exact d
  simp only [r, det2_apply, Prod.fst_sub, Prod.snd_sub] at max d ⊢
  linarith only [d, max x m]

def path (a : Plane) (l : List Plane) (b : Plane) := (a :: l).zip (l ++ [b])

lemma split (a m b : Plane) (l r : List Plane) :
    path a (l ++ m :: r) b = path a l m ++ path m r b := by
  simp [path, ← List.zip_append (show (a :: l).length = (l ++ [m]).length by simp)]

lemma bound (a b : Plane) (l : List Plane) :
    ∀ e ∈ path a l b, e.1 ∈ a :: (l ++ [b]) ∧ e.2 ∈ a :: (l ++ [b]) :=
  fun _ h ↦ ⟨List.subset_append_left _ [b] (List.of_mem_zip h).1, .tail _ (List.of_mem_zip h).2⟩

/-- Read a polygon at its prescribed edge; smaller polygons handle all exposed bases. -/
theorem readPolygon (dir : Orient B) (T : Test B) (S : Test (-B)) (len : 2 ≤ l.length)
    (nd : (h :: l).Nodup) (simple : Simple (h :: l) (path h l h))
    (eq : path h l h = (h, u) :: s) : T.holds u h s ∨ S.holds u h s := by
  induction l using (measure (@List.length Plane)).wf.induction generalizing h u s B with
  | h row polygon =>
  have prepend {C} (d : Orient C) (P : Test C) (p x y : Plane) (a : List Plane)
      (small : a.length + 1 < row.length) (nd : (x :: (a ++ [y])).Nodup) (L : Form)
      (above : ∀ z ∈ x :: (a ++ [y]), 0 < L (z - p))
      (simple : Simple (x :: (a ++ [y])) (path x a y))
      (guards : ∀ e ∈ path x a y, Guard p x e ∧ Guard p y e)
      (hp : Pos C p x y) (t : List Edge) (tail : P.holds y p t) :
      P.holds x p (path x a y ++ t) := by
    induction a using (measure (@List.length Plane)).wf.induction generalizing x y t with
    | h l ih =>
    by_cases empty : l = []
    · exact empty.symm ▸ P.join (P.edge x y) tail (turn d hp)
    have inner (e) (he : e ∈ path x l y) :
        (e.1 ≠ x ∧ e.1 ≠ y) ∨ (e.2 ≠ x ∧ e.2 ≠ y) := by
      obtain ⟨z,l,rfl⟩ := List.exists_cons_of_ne_nil empty
      have hedge := (List.mem_cons.mp he).imp_right fun m ↦ (List.of_mem_zip m).1
      grind [List.nodup_cons, List.nodup_append]
    rcases blade d p x y _ _ L above List.mem_cons_self (by simp) hp simple
        (bound x y l) guards inner with ⟨m, hm, xm, my, clean⟩ | ⟨child, Q, resolve⟩
    · obtain ⟨a, b, rfl, _⟩ := List.eq_append_cons_of_mem (show m ∈ l by grind [Pos, d.self])
      simp only [split, List.append_assoc] at simple guards clean ⊢
      have cut (i : List Plane) (lt : i.length < (a ++ m :: b).length) := ih i lt
      refine cut a (by simp) x m ?_ ?_ ?_ ?_ ?_ xm _
        (cut b (by simp; omega) m y ?_ ?_ ?_ ?_ ?_ my _ tail)
      all_goals simp only [Simple, List.pairwise_append, List.length_append, List.length_cons,
        List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append]
        at nd small above simple guards clean ⊢; grind only
    apply P.join _ tail (turn d hp)
    have perm := List.perm_append_comm (l₁ := x :: l) (l₂ := [y])
    have len := Nat.succ_le_succ (List.length_pos_of_ne_nil empty)
    exact (polygon (x :: l) small d P Q len (perm.nodup_iff.mp nd)
      ⟨fun _ e _ i ↦ child.1 _ e _ (perm.symm.subset i),child.2⟩ rfl).resolve_right resolve
  obtain ⟨q, hq, L, hs⟩ := support h (l := row) (by rintro rfl; simp at len)
  obtain ⟨a, b, rfl, _⟩ := List.eq_append_cons_of_mem hq
  have perm : (h :: (a ++ q :: b)).Perm (q :: (b ++ h :: a)) :=
    List.perm_append_comm (l₁ := h :: a) (l₂ := q :: b)
  rw [split] at simple eq
  have nd' := perm.nodup_iff.mp nd
  obtain ⟨t, ht, rfl⟩ := (List.cons_eq_append_iff.mp eq.symm).resolve_left (by
    intro h; cases a <;> simp [path] at h)
  have sup : ∀ x ∈ b ++ h :: a, 0 < L (x - q) := fun _ hx ↦
    hs _ (perm.symm.subset (.tail _ hx)) (fun e ↦ (List.nodup_cons.mp nd').1 (e ▸ hx))
  have clean : Simple (q :: (b ++ h :: a)) (path q (b ++ h :: a) q) := by
    rw [split]
    exact ⟨fun _ e _ i ↦ simple.1 _ (List.perm_append_comm.subset e) _ (perm.symm.subset i),
      simple.2.perm List.perm_append_comm fun h ↦ h.symm⟩
  have cut : path q (b ++ h :: a) q = path q b h ++ (h,u) :: t := by rw [split, ht]
  have size := (Nat.succ.inj perm.length_eq).symm
  generalize b ++ h :: a = k at sup clean cut size nd'
  induction k using List.bidirectionalRec with
  | nil | singleton _ => rw [← size] at len; simp at len
  | cons_append x l y _ =>
    have around : path q (x :: (l ++ [y])) q = (q,x) :: (path x l y ++ [(y,q)]) :=
      congrArg (List.cons (q,x)) (split x y q l [])
    rw [around] at cut
    obtain ⟨s,step,eq⟩ := (List.cons_eq_append_iff.mp cut).resolve_left (by
      intro hz; cases b <;> simp [path] at hz)
    rw [step]
    rw [around, Simple, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_singleton,
      List.pairwise_cons, List.pairwise_append] at clean
    obtain ⟨⟨safe,no,clear⟩,left,chain,_,right⟩ := clean
    have start {C} (d : Orient C) (P : Test C) (pos : Pos C q x y) :
        P.holds u h (t ++ (q,x) :: s) := by
      have g := prepend d (P.cut d) q x y l (by rw [← size]; simp) nd'.tail L sup
        ⟨fun _ e _ i ↦ no _ e _ (.tail _ i), chain⟩ (by
          intro e he
          obtain ⟨ha,hb⟩ := bound x y l e he
          simp only [Guard, ← insert_endpoints_openSegment, Set.disjoint_insert_right]
          rw [openSegment_symm ℝ q y]
          exact ⟨⟨safe _ (.tail _ ha), safe _ (.tail _ hb), left _ (List.mem_append_left _ he)⟩,
            clear _ (.tail _ ha), clear _ (.tail _ hb), (right _ he _ List.mem_cons_self).symm⟩)
        pos _ ((P.cut d).edge y q)
      simpa using g.2 eq (P.edge q x)
    rcases lt_trichotomy 0 (B (x - q) (y - q)) with pos | zero | neg
    · exact Or.inl (start dir T pos)
    · obtain ⟨c,hc,e⟩ := sameRay dir (sup x List.mem_cons_self) (sup y (by simp)) zero.symm
      have neg := neg_lt_zero.mpr hc
      obtain ⟨s,t,hs,ht,E,m⟩ := (Convex.mem_Ioo (neg.trans zero_lt_one)).mp ⟨neg, zero_lt_one⟩
      refine (Set.disjoint_left.mp (left (y,q) (by simp)) ⟨s,t,hs,ht,E,rfl⟩ ⟨s,t,hs,ht,E,?_⟩).elim
      linear_combination (norm := module) s • e - m • (x - q)
    exact Or.inr (start (by grind [Orient, neg_neg]) S (by simpa [Pos] using neg))

/-- Read every list of labels spelling the chain's displacements, in the chosen direction. -/
def labels {α : Type*} (v : α → Plane) (x y : Bool) (B : Plane →ₗ[ℝ] Form) : Test B where
  holds a b w := ∀ u : List α, u.map v = w.map (fun e ↦ e.2 - e.1) → vector v u = b - a ∧
    (B = det2 → Reading x v u) ∧ (B = -det2 → Reading y v u.reverse)
  edge i j := by simp +contextual [Reading.one]
  join := by
    intro a b c l w il ir hp u e
    obtain ⟨s,t,rfl,sl,tr⟩ := List.map_eq_append_iff.mp (e.trans List.map_append)
    obtain ⟨hl, ul, vl⟩ := il s sl
    obtain ⟨hr, ur, vr⟩ := ir t tr
    rw [List.reverse_append, vector_append, hl, hr, add_comm, sub_add_sub_cancel]
    refine ⟨rfl, fun E ↦ (ul E).append (ur E) ?_, fun E ↦ (vr E).append (vl E) ?_⟩
    all_goals split <;> simp [Pos, E, vector_eq_of_perm v (List.reverse_perm _), hl, hr,
      det2_apply] at hp ⊢ <;> linarith

/-! ## Direct transfer to an arbitrary labeled walk -/

theorem goodTail_of_simpleWalk {m : ℕ} (x y : Bool) (hn : 3 ≤ m + 1)
    {s : StepList (m + 1)} (π : Equiv.Perm (Fin (m + 1)))
    (hs : s.IsSimpleWalk π) :
    Reading x s.steps (List.ofFn fun i : Fin m ↦ π i.succ) ∨
    Reading y s.steps (List.ofFn fun i : Fin m ↦ π i.rev.succ) := by
  let p (i : Fin (m + 1)) := s.waypoint π i.val
  let l := List.ofFn (fun i : Fin m ↦ p i.succ)
  have head : p 0 :: l = List.ofFn p := List.ofFn_succ.symm
  have edges : path (p 0) l (p 0) = List.ofFn (fun i ↦ (p i, p (i + 1))) := by
    have ends : l ++ [p 0] = List.ofFn (fun i ↦ p (i + 1)) := by
      simp only [l, List.ofFn_succ_last, Fin.last_add_one, Fin.coeSucc_eq_succ]
    simp only [path, head, ends, List.ofFn_eq_map, List.zip_map']
  have step (i) : p (i + 1) - p i = s.steps (π i) := by simp [p, s.waypoint_succ]
  let w := List.ofFn (fun i : Fin m ↦ (p i.succ, p (i.succ + 1)))
  have regular : (p 0 :: l).Nodup ∧ Simple (p 0 :: l) (path (p 0) l (p 0)) := by
    rw [edges, head, List.nodup_ofFn]
    have unique := ((s.simple_iff_unique π).mp hs).2
    have z : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
    simp only [Simple, List.forall_mem_ofFn_iff, List.pairwise_ofFn, stick, openSegment_eq_image',
      step, Set.disjoint_iff_forall_ne, Set.forall_mem_image]
    refine ⟨fun i j e ↦ (unique i j 0 z 0 z (by simpa [p] using e)).1, ?_,
      fun i j lt t ht u hu e ↦ lt.ne (unique i j t ⟨ht.1.le,ht.2⟩ u ⟨hu.1.le,hu.2⟩ e).1⟩
    rintro i j ⟨t,ht,h⟩
    exact ht.1.ne' (unique i j t ⟨ht.1.le,ht.2⟩ 0 z (by simpa [p] using h)).2
  have g := readPolygon (.inl rfl) (labels s.steps x y _) (labels s.steps x y _)
    (l := l) (by simp [l]; omega) regular.1 regular.2
    (u := p (0 + 1)) (s := w) (by rw [edges, List.ofFn_succ])
  have valid : (List.ofFn fun i : Fin m ↦ π i.succ).map s.steps =
      w.map fun e ↦ e.2 - e.1 := by simp [w, List.map_ofFn, step, Function.comp_def]
  simpa [List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, Function.comp_def] using
    g.imp (fun t ↦ (t _ valid).2.1 rfl) (fun t ↦ (t _ valid).2.2 rfl)

end Rwd.Dissection
