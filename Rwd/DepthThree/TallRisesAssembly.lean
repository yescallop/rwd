/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.TallRisesWalk

/-!
# Run-Reversal Assembly for Normalized Tall-Rise Depth-3 Lists

This module builds the forward run-reversal reconstruction `reconstructList σ pl g j`, proves
surjectivity onto all rooted permutations `π` (`π 0 = 0`), derives the exact per-placement
fiber bounds via `TallRisesGeom` and `TallRisesWalk`, and assembles
`treatProb_le_of_normTallRise : T.s.treatProb ≤ 2 / ((m + 3 : ℕ) - 1)`.
-/

@[expose] public section

namespace Rwd

namespace TallRisesAssembly

open Finset TallRisesComb TallRisesGeom TallRisesWalk

/-! ### Section 0: Small List Helpers -/

private lemma perm_finRange_map {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((List.finRange n).map π).Perm (List.finRange n) := by
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map π.injective) (List.nodup_finRange n)]
  intro x
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨π.symm x, Equiv.apply_symm_apply π x⟩

private lemma length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.dropWhile_cons]
    split_ifs <;> simp only [List.length_cons] <;> omega

private lemma mem_takeWhile_true {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hx
    split_ifs at hx with ha
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact ha
      · exact ih ht
    · simp at hx

private lemma takeWhile_eq_self_of_all {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.takeWhile_cons, h a (by simp), ↓reduceIte]
    rw [ih (fun x hx => h x (by simp [hx]))]

private lemma dropWhile_eq_nil_of_all {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) : l.dropWhile p = [] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.dropWhile_cons, h a (by simp), ↓reduceIte]
    exact ih (fun x hx => h x (by simp [hx]))

private lemma finRange_cons_tail (n : ℕ) :
    List.finRange (n + 1) = ⟨0, by omega⟩ :: (List.finRange (n + 1)).tail := by
  cases h : List.finRange (n + 1) with
  | nil => have := congrArg List.length h; simp at this
  | cons a t =>
    have ha : a = ⟨0, by omega⟩ := by
      have := congrArg (fun x => x[0]?) h; simp at this; exact this.symm
    rw [ha]; rfl

/-! ### Section 1: Reconstruction Lists & Residual Cycle -/

/-- The full residual cycle of length `m + 2` for `(σ, pl)`. -/
def resCycle {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) : List (Fin (m + 3)) :=
  (List.finRange m).flatMap fun g => ⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g

/-- The middle block `M` starting at rise `σ (g + 1)` and ending at rise `σ g`,
containing every rise and every gap run `gapRun pl g'` for `g' ≠ g`. -/
def middleList {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (g : Fin m) :
    List (Fin (m + 3)) :=
  ((List.finRange (m - 1)).flatMap fun k =>
    let g' : Fin m := g + 1 + ⟨k.val, by
      have hk := k.isLt; have hm := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩
    ⟨3 + (σ.val g').val, by omega⟩ :: gapRun pl g') ++
  [⟨3 + (σ.val g).val, by omega⟩]

/-- Forward reconstruction of the full permutation list `0 :: P ++ M ++ S` from
`(σ, pl, g, j)` where `W = gapRun pl g`, `S = (W.take j).reverse`, `P = (W.drop j).reverse`. -/
def reconstructList {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m)
    (g : Fin m) (j : ℕ) : List (Fin (m + 3)) :=
  let W := gapRun pl g
  let S := (W.take j).reverse
  let P := (W.drop j).reverse
  ⟨0, by omega⟩ :: (P ++ middleList σ pl g ++ S)

/-- Prefix of the residual cycle `resCycle σ pl` up to cut `(g, j)`. -/
def resPrefix {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m)
    (g : Fin m) (j : ℕ) : List (Fin (m + 3)) :=
  ((List.finRange g.val).flatMap fun k =>
    let g' : Fin m := ⟨k.val, by have := k.isLt; have := g.isLt; omega⟩
    ⟨3 + (σ.val g').val, by omega⟩ :: gapRun pl g') ++
  (⟨3 + (σ.val g).val, by omega⟩ :: (gapRun pl g).take j)

/-- Vertex of the residual cycle at cut `(g, j)`. -/
noncomputable def resVertex {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g : Fin m) (j : ℕ) : Plane :=
  ((resPrefix σ pl g j).map T.s.steps).sum

/-- Full permutation list `(π 0, π 1, ..., π (m + 2))`. -/
def permList {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) : List (Fin (m + 3)) :=
  (List.finRange (m + 3)).map π

lemma permList_injective {m : ℕ} : Function.Injective (@permList m) := by
  intro π₁ π₂ h
  apply Equiv.ext
  intro i
  have hi : some (π₁ i) = some (π₂ i) := by
    have h0 := congrArg (fun l => l[i.val]?) h
    simpa [permList] using h0
  exact Option.some.inj hi

lemma permList_length {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) :
    (permList π).length = m + 3 := by
  simp [permList]

lemma permList_getElem {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (k : ℕ) (hk : k < m + 3) :
    (permList π)[k]'(by rw [permList_length]; exact hk) = π ⟨k, hk⟩ := by
  simp [permList]

/-- Sum of `T.s.steps` over a prefix of `permList π` equals `T.s.waypoint π k`. -/
lemma sum_map_take_permList {m : ℕ} (T : NormTallRise m)
    (π : Equiv.Perm (Fin (m + 3))) {k : ℕ} (hk : k ≤ m + 3) :
    (((permList π).take k).map T.s.steps).sum = T.s.waypoint π k := by
  unfold permList StepList.waypoint
  rw [← List.map_take, List.map_map]
  have htake : (List.finRange (m + 3)).take k =
      (List.finRange k).map (fun j : Fin k => (⟨j.val, by omega⟩ : Fin (m + 3))) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2; simp
  rw [htake, List.map_map]
  have hfin : (Finset.univ.filter fun j : Fin (m + 3) => j.val < k) =
      (Finset.univ : Finset (Fin k)).map
        ⟨fun j : Fin k => (⟨j.val, by omega⟩ : Fin (m + 3)),
         fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩; exact a.isLt
  rw [hfin, Finset.sum_map]
  change (List.map (fun j : Fin k => T.s.steps (π ⟨j.val, by omega⟩)) (List.finRange k)).sum =
    ∑ j : Fin k, T.s.steps (π ⟨j.val, by omega⟩)
  rw [← Fin.sum_univ_def]

lemma sum_fst_map_eq {α : Type*} (l : List α) (f : α → Plane) :
    ((l.map f).sum).1 = (l.map fun a => (f a).1).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Total `x`-sum of any permutation of `{1, ..., m + 2}` is `0` (since `u.1 = 0`). -/
lemma sum_x_of_perm_nonZero {m : ℕ} (T : NormTallRise m)
    (l : List (Fin (m + 3))) (hperm : l.Perm ((List.finRange (m + 3)).tail)) :
    (l.map fun i => (T.s.steps i).1).sum = 0 := by
  rw [(hperm.map _).sum_eq]
  have hfull : ((List.finRange (m + 3)).map fun i => (T.s.steps i).1).sum = 0 := by
    have h1 : ((List.finRange (m + 3)).map fun i => (T.s.steps i).1).sum =
        ∑ i : Fin (m + 3), (T.s.steps i).1 := by
      rw [← Fin.sum_univ_def]
    rw [h1, ← Prod.fst_sum, T.s.sum_eq_zero]; rfl
  rw [finRange_cons_tail (m + 2), List.map_cons, List.sum_cons, T.hu_x, zero_add] at hfull
  exact hfull

lemma finRange_tail_eq {m : ℕ} :
    (List.finRange (m + 3)).tail =
      (⟨1, by omega⟩ : Fin (m + 3)) :: ⟨2, by omega⟩ ::
        (List.finRange m).map (fun i : Fin m => ⟨3 + i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_tail, List.getElem_finRange]
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
        apply Fin.ext; simp; omega

lemma gapRun_flatMap_perm {m : ℕ} [NeZero m] (pl : Placement m) :
    ((List.finRange m).flatMap (gapRun pl)).Perm
      [(⟨1, by omega⟩ : Fin (m + 3)), ⟨2, by omega⟩] := by
  have hsingle : ∀ (g₀ : Fin m) (w : List (Fin (m + 3))),
      ((List.finRange m).flatMap fun g => if g = g₀ then w else []) = w := by
    intro g₀ w
    have h1 : ∀ (l : List (Fin m)), l.Nodup → g₀ ∈ l →
        (l.flatMap fun g => if g = g₀ then w else []) = w := by
      intro l hnd hmem
      induction l with
      | nil => simp at hmem
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        by_cases ha : a = g₀
        · subst ha
          have hnil : (t.flatMap fun g => if g = a then w else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro g hg
            have hne : g ≠ a := fun h => hnd.1 (h ▸ hg)
            simp [hne]
          simp [hnil]
        · have ht : g₀ ∈ t := by
            simp only [List.mem_cons] at hmem
            exact hmem.resolve_left (Ne.symm ha)
          simp [ha, ih hnd.2 ht]
    exact h1 (List.finRange m) (List.nodup_finRange m) (List.mem_finRange g₀)
  cases pl with
  | tog12 g₀ =>
    have h : (List.finRange m).flatMap (gapRun (.tog12 g₀)) =
        [(⟨1, by omega⟩ : Fin (m + 3)), ⟨2, by omega⟩] := hsingle g₀ _
    rw [h]
  | tog21 g₀ =>
    have h : (List.finRange m).flatMap (gapRun (.tog21 g₀)) =
        [(⟨2, by omega⟩ : Fin (m + 3)), ⟨1, by omega⟩] := hsingle g₀ _
    rw [h]
    exact List.Perm.swap _ _ []
  | dist g₁ g₂ hne =>
    let e1 : Fin (m + 3) := ⟨1, by omega⟩
    let e2 : Fin (m + 3) := ⟨2, by omega⟩
    have hsep : ((List.finRange m).flatMap (gapRun (.dist g₁ g₂ hne))).Perm
        (((List.finRange m).flatMap fun g => if g = g₁ then [e1] else []) ++
         ((List.finRange m).flatMap fun g => if g = g₂ then [e2] else [])) := by
      have hgen : ∀ (l : List (Fin m)),
          (l.flatMap fun g =>
            (if g = g₁ then [e1] else []) ++ (if g = g₂ then [e2] else [])).Perm
          ((l.flatMap fun g => if g = g₁ then [e1] else []) ++
           (l.flatMap fun g => if g = g₂ then [e2] else [])) := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.flatMap_cons, List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.append_left _ ih).trans
              (by simpa [List.append_assoc] using (List.perm_append_comm_assoc _ _ _)))
      exact hgen (List.finRange m)
    rw [hsingle g₁ [e1], hsingle g₂ [e2]] at hsep
    exact hsep

lemma resCycle_perm {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) :
    (resCycle σ pl).Perm (List.finRange (m + 3)).tail := by
  have hsplit : ∀ (l : List (Fin m)),
      (l.flatMap fun g => (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3)) :: gapRun pl g).Perm
        ((l.map fun g => (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3))) ++
          l.flatMap (gapRun pl)) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append]
      exact List.Perm.cons _ ((List.Perm.append_left _ ih).trans
        (by simpa [List.append_assoc] using List.perm_append_comm_assoc _ _ _))
  have h1 := hsplit (List.finRange m)
  have hrises : ((List.finRange m).map fun g => (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3))).Perm
      ((List.finRange m).map fun i : Fin m => ⟨3 + i.val, by omega⟩) := by
    have hmap : ((List.finRange m).map fun g => (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3))) =
        ((List.finRange m).map σ.val).map (fun i : Fin m => ⟨3 + i.val, by omega⟩) := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact (perm_finRange_map σ.val).map _
  have h2 := h1.trans (hrises.append (gapRun_flatMap_perm pl))
  rw [finRange_tail_eq]
  exact h2.trans List.perm_append_comm

lemma resCycle_length {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) :
    (resCycle σ pl).length = m + 2 := by
  have h := (resCycle_perm σ pl).length_eq
  simpa using h

/-! ### Section 2: Surjectivity of Run-Reversal Reconstruction onto `{π | π 0 = 0}` -/

private def splitRuns {m : ℕ} :
    List (Fin (m + 3)) → List (Fin (m + 3) × List (Fin (m + 3)))
  | [] => []
  | x :: xs =>
    if 3 ≤ x.val then
      (x, xs.takeWhile (fun y => decide (y.val < 3))) ::
        splitRuns (xs.dropWhile (fun y => decide (y.val < 3)))
    else
      splitRuns xs
termination_by l => l.length
decreasing_by
  · have := length_dropWhile_le (fun y : Fin (m + 3) => decide (y.val < 3)) xs
    simp only [List.length_cons]; omega
  · simp

private lemma head_dropWhile_ge_three {m : ℕ} (l : List (Fin (m + 3))) :
    ∀ x ∈ (l.dropWhile (fun y => decide (y.val < 3))).head?, 3 ≤ x.val := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a.val < 3
    · simp only [List.dropWhile_cons, decide_eq_true_eq, ha, ↓reduceIte]
      exact ih
    · simp only [List.dropWhile_cons, decide_eq_true_eq, ha, ↓reduceIte, List.head?_cons,
        Option.mem_some_iff]
      intro x hx; subst hx; omega

private lemma splitRuns_map_fst {m : ℕ} (l : List (Fin (m + 3))) :
    (splitRuns l).map Prod.fst = l.filter (fun x => decide (3 ≤ x.val)) := by
  match l with
  | [] => simp [splitRuns]
  | x :: xs =>
    by_cases hx : 3 ≤ x.val
    · rw [splitRuns]
      simp only [hx, ↓reduceIte, List.map_cons]
      rw [List.filter_cons_of_pos (by simp [hx])]
      congr 1
      have htw : (xs.takeWhile (fun y => decide (y.val < 3))).filter
          (fun y => decide (3 ≤ y.val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have hlt := mem_takeWhile_true (p := fun y : Fin (m + 3) => decide (y.val < 3)) hy
        simp at hlt ⊢; omega
      have hsplit : xs = xs.takeWhile (fun y => decide (y.val < 3)) ++
          xs.dropWhile (fun y => decide (y.val < 3)) := (List.takeWhile_append_dropWhile).symm
      rw [splitRuns_map_fst (xs.dropWhile (fun y => decide (y.val < 3)))]
      conv_rhs => rw [hsplit, List.filter_append, htw, List.nil_append]
    · rw [splitRuns]
      simp only [hx, ↓reduceIte]
      rw [List.filter_cons_of_neg (by simp [hx])]
      exact splitRuns_map_fst xs
termination_by l.length
decreasing_by
  · have := length_dropWhile_le (fun y : Fin (m + 3) => decide (y.val < 3)) xs
    simp only [List.length_cons]; omega
  · simp

private lemma splitRuns_flatMap_snd {m : ℕ} (l : List (Fin (m + 3)))
    (hhead : ∀ x ∈ l.head?, 3 ≤ x.val) :
    (splitRuns l).flatMap Prod.snd = l.filter (fun x => decide (x.val < 3)) := by
  match l with
  | [] => simp [splitRuns]
  | x :: xs =>
    have hx : 3 ≤ x.val := hhead x (by simp)
    rw [splitRuns]
    simp only [hx, ↓reduceIte, List.flatMap_cons]
    rw [List.filter_cons_of_neg (by simp; omega)]
    have htw : (xs.takeWhile (fun y => decide (y.val < 3))).filter
        (fun y => decide (y.val < 3)) = xs.takeWhile (fun y => decide (y.val < 3)) := by
      rw [List.filter_eq_self]
      intro y hy
      exact mem_takeWhile_true (p := fun y : Fin (m + 3) => decide (y.val < 3)) hy
    have hsplit : xs = xs.takeWhile (fun y => decide (y.val < 3)) ++
        xs.dropWhile (fun y => decide (y.val < 3)) := (List.takeWhile_append_dropWhile).symm
    rw [splitRuns_flatMap_snd (xs.dropWhile (fun y => decide (y.val < 3)))
      (head_dropWhile_ge_three xs)]
    conv_rhs => rw [hsplit, List.filter_append, htw]
termination_by l.length
decreasing_by
  have := length_dropWhile_le (fun y : Fin (m + 3) => decide (y.val < 3)) xs
  simp only [List.length_cons]; omega

private lemma takeWhile_append_of_not_all {α : Type*} (p : α → Bool) (l₁ l₂ : List α)
    (hex : ∃ x ∈ l₁, p x = false) :
    (l₁ ++ l₂).takeWhile p = l₁.takeWhile p := by
  induction l₁ with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons a t ih =>
    by_cases ha : p a = true
    · simp only [List.cons_append, List.takeWhile_cons, ha, ↓reduceIte]
      have hex' : ∃ x ∈ t, p x = false := by
        rcases hex with ⟨x, hx, hpx⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | ht
        · rw [ha] at hpx; simp at hpx
        · exact ⟨x, ht, hpx⟩
      rw [ih hex']
    · have haf : p a = false := Bool.eq_false_iff.mpr ha
      simp [List.cons_append, haf]

private lemma dropWhile_append_of_not_all {α : Type*} (p : α → Bool) (l₁ l₂ : List α)
    (hex : ∃ x ∈ l₁, p x = false) :
    (l₁ ++ l₂).dropWhile p = l₁.dropWhile p ++ l₂ := by
  induction l₁ with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons a t ih =>
    by_cases ha : p a = true
    · simp only [List.cons_append, List.dropWhile_cons, ha, ↓reduceIte]
      have hex' : ∃ x ∈ t, p x = false := by
        rcases hex with ⟨x, hx, hpx⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | ht
        · rw [ha] at hpx; simp at hpx
        · exact ⟨x, ht, hpx⟩
      exact ih hex'
    · have haf : p a = false := Bool.eq_false_iff.mpr ha
      simp [List.cons_append, haf]

private lemma splitRuns_append_desc {m : ℕ} (M ds : List (Fin (m + 3)))
    (hne : M ≠ []) (hhead : ∀ x ∈ M.head?, 3 ≤ x.val)
    (hlast : ∀ x ∈ M.getLast?, 3 ≤ x.val) (hds : ∀ y ∈ ds, y.val < 3) :
    ∃ B₀ : List (Fin (m + 3) × List (Fin (m + 3))), ∃ r : Fin (m + 3),
      splitRuns (M ++ ds) = B₀ ++ [(r, ds)] ∧
      B₀.flatMap (fun p => p.1 :: p.2) ++ [r] = M := by
  match M with
  | [] => exact absurd rfl hne
  | x :: xs =>
    have hx : 3 ≤ x.val := hhead x (by simp)
    by_cases hxs : xs = []
    · subst hxs
      refine ⟨[], x, ?_, by simp⟩
      simp only [List.cons_append, List.nil_append]
      rw [splitRuns]
      simp only [hx, ↓reduceIte]
      have htw : ds.takeWhile (fun y => decide (y.val < 3)) = ds :=
        takeWhile_eq_self_of_all _ ds (fun y hy => by simp [hds y hy])
      have hdw : ds.dropWhile (fun y => decide (y.val < 3)) = [] :=
        dropWhile_eq_nil_of_all _ ds (fun y hy => by simp [hds y hy])
      rw [htw, hdw, splitRuns]
    · have hxs_last : ∀ y ∈ xs.getLast?, 3 ≤ y.val := by
        intro y hy
        apply hlast y
        have hgl : (x :: xs).getLast? = xs.getLast? := by
          cases xs with
          | nil => exact absurd rfl hxs
          | cons b bs => rfl
        rwa [hgl]
      have hex_rise : ∃ y ∈ xs, decide (y.val < 3) = false := by
        obtain ⟨y, hy⟩ : ∃ y, xs.getLast? = some y := Option.ne_none_iff_exists'.mp
          (by simp [List.getLast?_eq_none_iff, hxs])
        exact ⟨y, List.mem_of_getLast? hy, by simp; have := hxs_last y (by rw [hy]; rfl); omega⟩
      have htw := takeWhile_append_of_not_all (fun y : Fin (m + 3) => decide (y.val < 3))
        xs ds hex_rise
      have hdw := dropWhile_append_of_not_all (fun y : Fin (m + 3) => decide (y.val < 3))
        xs ds hex_rise
      set rest := xs.dropWhile (fun y => decide (y.val < 3))
      have hrest_ne : rest ≠ [] := by
        intro hnil
        have h1 : xs = xs.takeWhile (fun y => decide (y.val < 3)) := by
          have h2 : xs.takeWhile (fun y => decide (y.val < 3)) ++ rest = xs :=
            List.takeWhile_append_dropWhile
          rw [hnil, List.append_nil] at h2; exact h2.symm
        rcases hex_rise with ⟨y, hy, hpy⟩
        rw [h1] at hy
        have := mem_takeWhile_true (p := fun y : Fin (m + 3) => decide (y.val < 3)) hy
        rw [hpy] at this; simp at this
      have hrest_last : ∀ y ∈ rest.getLast?, 3 ≤ y.val := by
        intro y hy
        apply hxs_last y
        have h1 : xs = xs.takeWhile (fun y => decide (y.val < 3)) ++ rest :=
          (List.takeWhile_append_dropWhile).symm
        rw [h1, List.getLast?_append_of_ne_nil _ hrest_ne]
        exact hy
      obtain ⟨B₀, r, hsp, hflat⟩ := splitRuns_append_desc rest ds hrest_ne
        (head_dropWhile_ge_three xs) hrest_last hds
      refine ⟨(x, xs.takeWhile (fun y => decide (y.val < 3))) :: B₀, r, ?_, ?_⟩
      · simp only [List.cons_append]
        rw [splitRuns]
        simp only [hx, ↓reduceIte, htw, hdw, hsp]
      · simp only [List.flatMap_cons, List.cons_append, List.append_assoc, hflat]
        congr 1
        exact List.takeWhile_append_dropWhile
termination_by M.length
decreasing_by
  have := length_dropWhile_le (fun y : Fin (m + 3) => decide (y.val < 3)) xs
  simp only [List.length_cons]; omega

private lemma exists_placement_of_flatMap_perm {m : ℕ} [NeZero m]
    (f : Fin m → List (Fin (m + 3)))
    (hperm : ((List.finRange m).flatMap f).Perm [(⟨1, by omega⟩ : Fin (m + 3)), ⟨2, by omega⟩]) :
    ∃ pl : Placement m, ∀ i : Fin m, f i = gapRun pl i := by
  have hsum : ∑ i : Fin m, (f i).length = 2 := by
    have h1 := hperm.length_eq
    rw [List.length_flatMap, List.length_cons, List.length_singleton] at h1
    change (List.map (fun a => (f a).length) (List.finRange m)).sum = 2 at h1
    rwa [← Fin.sum_univ_def] at h1
  have hmem1 : (⟨1, by omega⟩ : Fin (m + 3)) ∈ (List.finRange m).flatMap f :=
    hperm.mem_iff.mpr (by simp)
  have hmem2 : (⟨2, by omega⟩ : Fin (m + 3)) ∈ (List.finRange m).flatMap f :=
    hperm.mem_iff.mpr (by simp)
  rw [List.mem_flatMap] at hmem1 hmem2
  obtain ⟨g₁, _, hg₁⟩ := hmem1
  obtain ⟨g₂, _, hg₂⟩ := hmem2
  have hmem_sub : ∀ (g : Fin m) (x : Fin (m + 3)), x ∈ f g →
      x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ := fun g x hx => by
    have h1 : x ∈ (List.finRange m).flatMap f :=
      List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hx⟩
    have h2 := hperm.mem_iff.mp h1
    simpa using h2
  by_cases heq : g₁ = g₂
  · subst heq
    have hne12 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hlen_ge : 2 ≤ (f g₁).length := by
      cases h : f g₁ with
      | nil => rw [h] at hg₁; simp at hg₁
      | cons a t =>
        cases t with
        | nil =>
          rw [h] at hg₁ hg₂
          simp only [List.mem_singleton] at hg₁ hg₂
          exact absurd (hg₁.trans hg₂.symm) hne12
        | cons b u => simp
    have hlen_le : (f g₁).length ≤ 2 := by
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (f i).length) (Finset.mem_univ g₁)
      omega
    have hlen_eq : (f g₁).length = 2 := le_antisymm hlen_le hlen_ge
    have hrest : ∀ i : Fin m, i ≠ g₁ → f i = [] := fun i hi => by
      have h0 : (f i).length = 0 := by
        have hpair : (f g₁).length + (f i).length ≤ ∑ j : Fin m, (f j).length := by
          have h1 := Finset.sum_le_univ_sum_of_nonneg (s := ({g₁, i} : Finset (Fin m)))
            (f := fun j => (f j).length) (fun _ => Nat.zero_le _)
          rwa [Finset.sum_pair hi.symm] at h1
        omega
      exact List.eq_nil_of_length_eq_zero h0
    rcases List.length_eq_two.mp hlen_eq with ⟨a, b, hab⟩
    have ha := hmem_sub g₁ a (by rw [hab]; simp)
    have h1_in : (⟨1, by omega⟩ : Fin (m + 3)) = a ∨ ⟨1, by omega⟩ = b := by
      rw [hab] at hg₁; simpa using hg₁
    have h2_in : (⟨2, by omega⟩ : Fin (m + 3)) = a ∨ ⟨2, by omega⟩ = b := by
      rw [hab] at hg₂; simpa using hg₂
    rcases ha with rfl | rfl
    · rcases h2_in with h12 | rfl
      · exact absurd h12.symm hne12
      · refine ⟨.tog12 g₁, fun i => ?_⟩
        by_cases hi : i = g₁
        · subst hi; simp [gapRun, hab]
        · simp [gapRun, hi, hrest i hi]
    · rcases h1_in with h12 | rfl
      · exact absurd h12 hne12
      · refine ⟨.tog21 g₁, fun i => ?_⟩
        by_cases hi : i = g₁
        · subst hi; simp [gapRun, hab]
        · simp [gapRun, hi, hrest i hi]
  · have hlen1 : 1 ≤ (f g₁).length := List.length_pos_of_mem hg₁
    have hlen2 : 1 ≤ (f g₂).length := List.length_pos_of_mem hg₂
    have hpair : (f g₁).length + (f g₂).length ≤ 2 := by
      have h1 := Finset.sum_le_univ_sum_of_nonneg (s := ({g₁, g₂} : Finset (Fin m)))
        (f := fun j => (f j).length) (fun _ => Nat.zero_le _)
      rw [Finset.sum_pair heq, hsum] at h1; exact h1
    have h1eq : (f g₁).length = 1 := by omega
    have h2eq : (f g₂).length = 1 := by omega
    have hf1 : f g₁ = [⟨1, by omega⟩] := by
      rcases List.length_eq_one_iff.mp h1eq with ⟨a, ha⟩
      rw [ha] at hg₁; simp only [List.mem_singleton] at hg₁; rw [ha, hg₁]
    have hf2 : f g₂ = [⟨2, by omega⟩] := by
      rcases List.length_eq_one_iff.mp h2eq with ⟨a, ha⟩
      rw [ha] at hg₂; simp only [List.mem_singleton] at hg₂; rw [ha, hg₂]
    have hrest : ∀ i : Fin m, i ≠ g₁ → i ≠ g₂ → f i = [] := fun i hi1 hi2 => by
      have h0 : (f i).length = 0 := by
        have htri : (f g₁).length + (f g₂).length + (f i).length ≤ ∑ j : Fin m, (f j).length := by
          have hsub : ({g₁, g₂, i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (f j).length) hsub
            (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_insert (by simp [heq, hi1.symm]), Finset.sum_pair hi2.symm] at hsum3
          omega
        omega
      exact List.eq_nil_of_length_eq_zero h0
    refine ⟨.dist g₁ g₂ heq, fun i => ?_⟩
    by_cases hi1 : i = g₁
    · subst hi1; simp [gapRun, heq, hf1]
    · by_cases hi2 : i = g₂
      · subst hi2; simp [gapRun, Ne.symm heq, hf2]
      · simp [gapRun, hi1, hi2, hrest i hi1 hi2]

/-- Every permutation `π : Equiv.Perm (Fin (m + 3))` with `π 0 = 0` is realized as
`reconstructList σ pl g j` for some `(σ, pl, g, j)` with `j ≤ (gapRun pl g).length`. -/
lemma exists_reconstruct_eq_permList {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin (m + 3))) (h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    ∃ (σ : ResOrder m) (pl : Placement m) (g : Fin m) (j : ℕ),
      j ≤ (gapRun pl g).length ∧ reconstructList σ pl g j = permList π := by
  classical
  let rem : List (Fin (m + 3)) := (permList π).tail
  have hcons_perm : permList π = ⟨0, by omega⟩ :: rem := by
    have h1 : permList π = ⟨0, by omega⟩ :: ((List.finRange (m + 3)).tail.map π) := by
      unfold permList
      conv_lhs => rw [finRange_cons_tail (m + 2)]
      rw [List.map_cons, h0]
    have h2 : rem = (List.finRange (m + 3)).tail.map π := by
      dsimp [rem]; rw [h1]; rfl
    rw [h2]; exact h1
  have hperm_rem : rem.Perm (List.finRange (m + 3)).tail := by
    have h1 : (permList π).Perm (List.finRange (m + 3)) := perm_finRange_map π
    rw [hcons_perm, finRange_cons_tail (m + 2)] at h1
    exact (List.perm_cons _).mp h1
  let isDesc : Fin (m + 3) → Bool := fun x => decide (x.val < 3)
  let P : List (Fin (m + 3)) := rem.takeWhile isDesc
  let rem1 : List (Fin (m + 3)) := rem.dropWhile isDesc
  let S : List (Fin (m + 3)) := (rem1.reverse.takeWhile isDesc).reverse
  let M : List (Fin (m + 3)) := (rem1.reverse.dropWhile isDesc).reverse
  have hrem_split : P ++ M ++ S = rem := by
    have h1 : P ++ rem1 = rem := List.takeWhile_append_dropWhile
    have h2 : M ++ S = rem1 := by
      dsimp [M, S]
      rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
    rw [List.append_assoc, h2, h1]
  have hP_desc : ∀ y ∈ P, y.val < 3 := fun y hy => by
    have := mem_takeWhile_true (p := isDesc) hy; simpa [isDesc] using this
  have hS_desc : ∀ y ∈ S, y.val < 3 := fun y hy => by
    rw [List.mem_reverse] at hy
    have := mem_takeWhile_true (p := isDesc) hy; simpa [isDesc] using this
  have hM_ne : M ≠ [] := by
    intro hnil
    have h3 : (⟨3, by omega⟩ : Fin (m + 3)) ∈ rem := by
      rw [hperm_rem.mem_iff, finRange_tail_eq]
      simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and]
      right; right; exact ⟨⟨0, by omega⟩, by simp⟩
    rw [← hrem_split, hnil, List.append_nil, List.mem_append] at h3
    rcases h3 with h3P | h3S
    · have := hP_desc _ h3P; simp at this
    · have := hS_desc _ h3S; simp at this
  have hM_head : ∀ x ∈ M.head?, 3 ≤ x.val := by
    intro x hx
    have hrem1_head : ∀ y ∈ rem1.head?, 3 ≤ y.val := head_dropWhile_ge_three rem
    have h1 : M ++ S = rem1 := by
      dsimp [M, S]
      rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
    apply hrem1_head x
    rw [← h1, List.head?_append_of_ne_nil _ hM_ne]
    exact hx
  have hM_last : ∀ x ∈ M.getLast?, 3 ≤ x.val := by
    intro x hx
    have hrev : M.reverse.head? = M.getLast? := List.head?_reverse
    rw [← hrev] at hx
    have hMeq : M.reverse = rem1.reverse.dropWhile (fun y => decide (y.val < 3)) := by
      simp [M, isDesc]
    rw [hMeq] at hx
    exact head_dropWhile_ge_three rem1.reverse x hx
  let ds : List (Fin (m + 3)) := S.reverse ++ P.reverse
  have hds_desc : ∀ y ∈ ds, y.val < 3 := fun y hy => by
    simp only [ds, List.mem_append, List.mem_reverse] at hy
    rcases hy with h | h
    · exact hS_desc y h
    · exact hP_desc y h
  let R : List (Fin (m + 3)) := M ++ ds
  have hR_perm : R.Perm (List.finRange (m + 3)).tail := by
    have h1 : R.Perm (P ++ M ++ S) := by
      have ha : (M ++ S.reverse ++ P.reverse).Perm (M ++ S ++ P.reverse) :=
        (List.Perm.append_left M (List.reverse_perm (l := S))).append_right P.reverse
      have hb : (M ++ S ++ P.reverse).Perm (M ++ S ++ P) :=
        List.Perm.append_left (M ++ S) (List.reverse_perm (l := P))
      have hc : (M ++ S ++ P).Perm (P ++ (M ++ S)) := List.perm_append_comm
      have hd : R = M ++ S.reverse ++ P.reverse := by simp [R, ds, List.append_assoc]
      rw [hd, List.append_assoc P M S]
      exact (ha.trans hb).trans hc
    exact (h1.trans (by rw [hrem_split])).trans hperm_rem
  have hR_head : ∀ x ∈ R.head?, 3 ≤ x.val := by
    intro x hx
    rw [List.head?_append_of_ne_nil _ hM_ne] at hx
    exact hM_head x hx
  obtain ⟨B₀, rLast, hB_eq, hB₀_flat⟩ := splitRuns_append_desc M ds hM_ne hM_head hM_last hds_desc
  let B := splitRuns R
  have hB_fst_perm : (B.map Prod.fst).Perm
      ((List.finRange m).map fun i : Fin m => ⟨3 + i.val, by omega⟩) := by
    have h1 : B.map Prod.fst = R.filter (fun x => decide (3 ≤ x.val)) := splitRuns_map_fst R
    rw [h1]
    have h2 := hR_perm.filter (fun x : Fin (m + 3) => decide (3 ≤ x.val))
    refine h2.trans ?_
    rw [finRange_tail_eq]
    have hfilt : ((⟨1, by omega⟩ : Fin (m + 3)) :: ⟨2, by omega⟩ ::
        (List.finRange m).map (fun i : Fin m => ⟨3 + i.val, by omega⟩)).filter
        (fun x => decide (3 ≤ x.val)) =
        (List.finRange m).map (fun i : Fin m => ⟨3 + i.val, by omega⟩) := by
      rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp)]
      rw [List.filter_eq_self]
      intro y hy
      rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
      simp
    rw [hfilt]
  have hB_len : B.length = m := by
    have h1 := hB_fst_perm.length_eq
    simpa using h1
  have hB₀_len : B₀.length = m - 1 := by
    have h1 : B.length = B₀.length + 1 := by
      change (splitRuns (M ++ ds)).length = _; rw [hB_eq]; simp
    omega
  have hB_snd_perm : (B.flatMap Prod.snd).Perm
      [(⟨1, by omega⟩ : Fin (m + 3)), ⟨2, by omega⟩] := by
    rw [splitRuns_flatMap_snd R hR_head]
    have h1 := hR_perm.filter (fun x : Fin (m + 3) => decide (x.val < 3))
    refine h1.trans ?_
    rw [finRange_tail_eq]
    have hfilt : ((⟨1, by omega⟩ : Fin (m + 3)) :: ⟨2, by omega⟩ ::
        (List.finRange m).map (fun i : Fin m => ⟨3 + i.val, by omega⟩)).filter
        (fun x => decide (x.val < 3)) = [⟨1, by omega⟩, ⟨2, by omega⟩] := by
      rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp)]
      congr 2
      rw [List.filter_eq_nil_iff]
      intro y hy
      rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
      simp
    rw [hfilt]
  have h3_mem : (⟨3, by omega⟩ : Fin (m + 3)) ∈ B.map Prod.fst := by
    rw [hB_fst_perm.mem_iff]
    exact List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, by simp⟩
  obtain ⟨k₀_nat, hk₀_lt, hk₀_eq⟩ := List.getElem_of_mem h3_mem
  rw [List.length_map, hB_len] at hk₀_lt
  let k₀ : Fin m := ⟨k₀_nat, hk₀_lt⟩
  let B' := B.rotate k₀.val
  have hB'_len : B'.length = m := by simp [B', hB_len]
  have hB'_get : ∀ i : Fin m, B'[i.val]'(by rw [hB'_len]; exact i.isLt) =
      B[(i + k₀).val]'(by rw [hB_len]; exact (i + k₀).isLt) := by
    intro i
    simp only [B', List.getElem_rotate, hB_len]
    congr 1
  have hB'_fst_ge : ∀ i : Fin m, 3 ≤ (B'[i.val]'(by rw [hB'_len]; exact i.isLt)).1.val := by
    intro i
    have hmem : (B'[i.val]'(by rw [hB'_len]; exact i.isLt)).1 ∈ B.map Prod.fst := by
      rw [hB'_get i]
      exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
    rw [hB_fst_perm.mem_iff] at hmem
    rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
    rw [← hj]; simp
  let fσ : Fin m → Fin m := fun i =>
    ⟨(B'[i.val]'(by rw [hB'_len]; exact i.isLt)).1.val - 3, by
      have := (B'[i.val]'(by rw [hB'_len]; exact i.isLt)).1.isLt; omega⟩
  have hfσ_inj : Function.Injective fσ := by
    have hnd : (B.map Prod.fst).Nodup :=
      hB_fst_perm.nodup_iff.mpr
        ((List.nodup_finRange m).map (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)))
    have hnd' : (B'.map Prod.fst).Nodup := by
      have : (B'.map Prod.fst).Perm (B.map Prod.fst) := (List.rotate_perm B k₀.val).map _
      exact this.nodup_iff.mpr hnd
    intro i j hij
    have hval : (B'[i.val]'(by rw [hB'_len]; exact i.isLt)).1 =
        (B'[j.val]'(by rw [hB'_len]; exact j.isLt)).1 := by
      have h1 := congrArg Fin.val hij
      dsimp [fσ] at h1
      have hi := hB'_fst_ge i
      have hj := hB'_fst_ge j
      exact Fin.ext (by omega)
    have hget_eq : (B'.map Prod.fst)[i.val]'(by simp [hB'_len]) =
        (B'.map Prod.fst)[j.val]'(by simp [hB'_len]) := by
      simpa using hval
    have heq_idx := (List.nodup_iff_injective_getElem.mp hnd')
      (a₁ := ⟨i.val, by simp [hB'_len]⟩) (a₂ := ⟨j.val, by simp [hB'_len]⟩) hget_eq
    exact Fin.ext (by simpa using congrArg Fin.val heq_idx)
  let σPerm : Equiv.Perm (Fin m) := Equiv.ofBijective fσ
    ((Finite.injective_iff_bijective).mp hfσ_inj)
  have hσ0 : σPerm 0 = 0 := by
    apply Fin.ext
    change (B'[(0 : Fin m).val]'(by rw [hB'_len]; exact (0 : Fin m).isLt)).1.val - 3 = 0
    rw [hB'_get 0]
    have h0k : (0 + k₀).val = k₀_nat := by simp [k₀]
    rw [show B[(0 + k₀).val]'(by rw [hB_len]; exact (0 + k₀).isLt) =
      B[k₀_nat]'(by rw [hB_len]; exact hk₀_lt) from by congr 1]
    have : (B[k₀_nat]'(by rw [hB_len]; exact hk₀_lt)).1 = ⟨3, by omega⟩ := by
      simpa using hk₀_eq
    rw [this]; simp
  let σ : ResOrder m := ⟨σPerm, hσ0⟩
  have hσ_rise : ∀ i : Fin m,
      (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3)) =
        (B'[i.val]'(by rw [hB'_len]; exact i.isLt)).1 := by
    intro i
    apply Fin.ext
    change 3 + ((B'[i.val]'(by rw [hB'_len]; exact i.isLt)).1.val - 3) = _
    have := hB'_fst_ge i; omega
  let fgap : Fin m → List (Fin (m + 3)) := fun i =>
    (B'[i.val]'(by rw [hB'_len]; exact i.isLt)).2
  have hfgap_perm : ((List.finRange m).flatMap fgap).Perm
      [(⟨1, by omega⟩ : Fin (m + 3)), ⟨2, by omega⟩] := by
    have hflat_eq : (List.finRange m).flatMap fgap = B'.flatMap Prod.snd := by
      have hB'_eq : B' = (List.finRange m).map fun i =>
          B'[i.val]'(by rw [hB'_len]; exact i.isLt) := by
        apply List.ext_getElem
        · simp [hB'_len]
        · intro i h1 h2; simp
      conv_rhs => rw [hB'_eq, List.flatMap_map]
    rw [hflat_eq]
    exact ((List.rotate_perm B k₀.val).flatMap (fun _ _ => List.Perm.refl _)).trans hB_snd_perm
  obtain ⟨pl, hpl⟩ := exists_placement_of_flatMap_perm fgap hfgap_perm
  let g : Fin m := ⟨m - 1, by omega⟩ - k₀
  have hgk : g + k₀ = ⟨m - 1, by omega⟩ := sub_add_cancel _ _
  have hB'_g : B'[g.val]'(by rw [hB'_len]; exact g.isLt) = (rLast, ds) := by
    rw [hB'_get g]
    have hidx : (g + k₀).val = m - 1 := congrArg Fin.val hgk
    have hlast_eq : B[m - 1]'(by rw [hB_len]; omega) = (rLast, ds) := by
      change (splitRuns (M ++ ds))[m - 1]'_ = _
      simp only [hB_eq]
      rw [List.getElem_append_right (by omega)]
      simp [hB₀_len]
    simpa [hidx] using hlast_eq
  have hgap_g : gapRun pl g = ds := by
    rw [← hpl g]; exact congrArg Prod.snd hB'_g
  have hmiddle_eq : middleList σ pl g = M := by
    unfold middleList
    have hB₀_eq : (List.finRange (m - 1)).flatMap (fun k =>
        let g' : Fin m := g + 1 + ⟨k.val, by have := k.isLt; omega⟩
        ⟨3 + (σ.val g').val, by omega⟩ :: gapRun pl g') =
        B₀.flatMap (fun p => p.1 :: p.2) := by
      have hB₀_map : B₀ = (List.finRange (m - 1)).map fun k =>
          let g' : Fin m := g + 1 + ⟨k.val, by have := k.isLt; omega⟩
          B'[g'.val]'(by rw [hB'_len]; exact g'.isLt) := by
        apply List.ext_getElem
        · simp [hB₀_len]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          rw [hB'_get]
          have hadd : (g + 1 + ⟨i, by omega⟩ + k₀).val = i := by
            have h1' : g + 1 + ⟨i, by omega⟩ + k₀ = (g + k₀) + 1 + ⟨i, by omega⟩ := by abel
            rw [h1', hgk]
            have hwrap : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
              apply Fin.ext
              simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
                Nat.mod_eq_of_lt (by omega : 1 < m)]
              rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            rw [hwrap, zero_add]
          have hB_i : B[i]'(by rw [hB_len]; omega) = B₀[i]'h1 := by
            change (splitRuns (M ++ ds))[i]'_ = _
            simp only [hB_eq]
            rw [List.getElem_append_left (by omega)]
          simpa [hadd, Fin.val_cast] using hB_i.symm
      conv_rhs => rw [hB₀_map, List.flatMap_map]
      congr 1; funext k
      dsimp only [Function.comp_apply]
      rw [hσ_rise, ← hpl]
    rw [hB₀_eq, hσ_rise g, hB'_g]
    exact hB₀_flat
  refine ⟨σ, pl, g, S.length, ?_, ?_⟩
  · rw [hgap_g]; simp [ds]
  · dsimp only [reconstructList]
    rw [hgap_g, hmiddle_eq]
    have htake : (S.reverse ++ P.reverse).take S.length = S.reverse := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop : (S.reverse ++ P.reverse).drop S.length = P.reverse := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.nil_append]
    rw [show ds = S.reverse ++ P.reverse from rfl, htake, hdrop,
      List.reverse_reverse, List.reverse_reverse, hrem_split, ← hcons_perm]

/-! ### Section 3: Length, Indexing, Residual-Vertex `x`-Identity & Unique-Gap-Per-Sense -/

lemma middleList_length {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (g : Fin m) :
    (middleList σ pl g).length + (gapRun pl g).length = m + 2 := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hcyc : ((List.finRange m).rotate (g.val + 1)).Perm (List.finRange m) :=
    List.rotate_perm _ _
  have hrot_eq : (List.finRange m).rotate (g.val + 1) =
      (List.finRange (m - 1)).map (fun k =>
        g + 1 + ⟨k.val, by have := k.isLt; omega⟩) ++ [g] := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi : i < m - 1
      · rw [List.getElem_rotate, List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_finRange, List.getElem_map]
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_add, Fin.val_one', List.length_finRange]
        have h1' : (g.val + 1 % m) % m = (g.val + 1) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1']
        have h2' : ((g.val + 1) % m + i) % m = (g.val + 1 + i) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h2', Nat.add_comm i (g.val + 1)]
      · have him : i = m - 1 := by simp at h1; omega
        subst him
        rw [List.getElem_rotate, List.getElem_append_right (by simp)]
        simp only [List.getElem_finRange, List.length_map, List.length_finRange, Nat.sub_self,
          List.getElem_singleton]
        apply Fin.ext
        simp only [Fin.val_cast]
        have : m - 1 + (g.val + 1) = g.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt g.isLt]
  have hflat : (((List.finRange m).rotate (g.val + 1)).flatMap
      fun g' => (⟨3 + (σ.val g').val, by omega⟩ : Fin (m + 3)) :: gapRun pl g').Perm
      (resCycle σ pl) := hcyc.flatMap (fun _ _ => List.Perm.refl _)
  rw [hrot_eq, List.flatMap_append, List.flatMap_map, List.flatMap_singleton] at hflat
  have hperm : (middleList σ pl g ++ gapRun pl g).Perm (resCycle σ pl) := by
    unfold middleList
    simpa [List.append_assoc] using hflat
  have hlen := hperm.length_eq
  rw [List.length_append, resCycle_length] at hlen
  exact hlen

/-- Every step of `P`, `M`, `S` sits at the expected position in `reconstructList σ pl g j`. -/
lemma reconstructList_boundaries {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (σ : ResOrder m) (pl : Placement m) (g : Fin m) {j : ℕ} (hj : j ≤ (gapRun pl g).length)
    (π : Equiv.Perm (Fin (m + 3))) (hπ : reconstructList σ pl g j = permList π) :
    π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
    ((gapRun pl g).length - j) + j ≤ 2 ∧
    3 ≤ (π ⟨1 + ((gapRun pl g).length - j), by have := gapRun_length_le_two pl g; omega⟩).val ∧
    3 ≤ (π ⟨m + 2 - j, by omega⟩).val ∧
    (π ⟨1 + ((gapRun pl g).length - j), by have := gapRun_length_le_two pl g; omega⟩ =
      ⟨3 + (σ.val (g + 1)).val, by omega⟩) ∧
    (π ⟨m + 2 - j, by omega⟩ = ⟨3 + (σ.val g).val, by omega⟩) ∧
    (∀ k : ℕ, 1 ≤ k → k < 1 + ((gapRun pl g).length - j) → (hk : k < m + 3) →
      (π ⟨k, hk⟩).val = 1 ∨ (π ⟨k, hk⟩).val = 2) ∧
    (∀ k : ℕ, m + 3 - j ≤ k → (hk : k < m + 3) →
      (π ⟨k, hk⟩).val = 1 ∨ (π ⟨k, hk⟩).val = 2) := by
  have hWlen : (gapRun pl g).length ≤ 2 := gapRun_length_le_two pl g
  have hpq : ((gapRun pl g).length - j) + j ≤ 2 := by omega
  have hP_len : ((gapRun pl g).drop j).reverse.length = (gapRun pl g).length - j := by simp
  have hS_len : ((gapRun pl g).take j).reverse.length = j := by simp; omega
  have hM_len : (middleList σ pl g).length = m + 2 - (gapRun pl g).length := by
    have := middleList_length σ pl g; omega
  have hget : ∀ k : ℕ, (hk : k < m + 3) →
      π ⟨k, hk⟩ = (reconstructList σ pl g j)[k]'(by rw [hπ, permList_length]; exact hk) := by
    intro k hk
    rw [← permList_getElem π k hk]
    congr 1; exact hπ.symm
  have h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    rw [hget 0 (by omega)]; simp [reconstructList]
  have hc_eq : π ⟨1 + ((gapRun pl g).length - j), by omega⟩ =
      ⟨3 + (σ.val (g + 1)).val, by omega⟩ := by
    rw [hget (1 + ((gapRun pl g).length - j)) (by omega)]
    have hidx : 1 + ((gapRun pl g).length - j) = ((gapRun pl g).length - j) + 1 := by omega
    have h1 : (reconstructList σ pl g j)[1 + ((gapRun pl g).length - j)]'(by
        rw [hπ, permList_length]; omega) =
        (((gapRun pl g).drop j).reverse ++ (middleList σ pl g ++ ((gapRun pl g).take j).reverse))[
          (gapRun pl g).length - j]'(by
            rw [List.length_append, List.length_append, hP_len, hM_len, hS_len]; omega) := by
      dsimp only [reconstructList]
      simp only [hidx, List.getElem_cons_succ, List.append_assoc]
    rw [h1, List.getElem_append_right (by omega),
      List.getElem_append_left (by simp [hP_len, hM_len]; omega)]
    have hzero : (gapRun pl g).length - j - ((gapRun pl g).drop j).reverse.length = 0 := by omega
    have hM0 : (middleList σ pl g)[
        (gapRun pl g).length - j - ((gapRun pl g).drop j).reverse.length]'(by
        rw [hP_len, hM_len]; omega) = (middleList σ pl g)[0]'(by rw [hM_len]; omega) := by
      congr 1
    rw [hM0]
    have hfr0 : List.finRange (m - 1) = ⟨0, by omega⟩ :: (List.finRange (m - 1)).tail := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      cases h : List.finRange (m - 1) with
      | nil => have := congrArg List.length h; simp at this; omega
      | cons a t =>
        have ha : a = ⟨0, by omega⟩ := by
          have h0' := congrArg (fun x => x[0]?) h
          have hlt : 0 < (List.finRange (m - 1)).length := by simp; omega
          rw [List.getElem?_eq_getElem hlt] at h0'
          simp only [List.getElem_finRange, List.getElem?_cons_zero, Option.some.injEq] at h0'
          exact h0'.symm
        rw [ha]; rfl
    have hM_cons : ∃ tl, middleList σ pl g = ⟨3 + (σ.val (g + 1)).val, by omega⟩ :: tl := by
      refine ⟨gapRun pl (g + 1) ++
          (((List.finRange (m - 1)).tail.flatMap fun k =>
            let g' : Fin m := g + 1 + ⟨k.val, by have := k.isLt; omega⟩
            ⟨3 + (σ.val g').val, by omega⟩ :: gapRun pl g') ++
          [⟨3 + (σ.val g).val, by omega⟩]), ?_⟩
      unfold middleList
      conv_lhs => rw [hfr0]
      simp [List.flatMap_cons, List.append_assoc]
    obtain ⟨tl, htl⟩ := hM_cons
    simp [htl]
  have hb_eq : π ⟨m + 2 - j, by omega⟩ = ⟨3 + (σ.val g).val, by omega⟩ := by
    rw [hget (m + 2 - j) (by omega)]
    have hidx : m + 2 - j = (m + 1 - j) + 1 := by omega
    have h1 : (reconstructList σ pl g j)[m + 2 - j]'(by rw [hπ, permList_length]; omega) =
        (((gapRun pl g).drop j).reverse ++ middleList σ pl g ++ ((gapRun pl g).take j).reverse)[
          m + 1 - j]'(by
            rw [List.length_append, List.length_append, hP_len, hM_len, hS_len]; omega) := by
      dsimp only [reconstructList]
      simp only [hidx, List.getElem_cons_succ]
    rw [h1, List.getElem_append_left (by rw [List.length_append, hP_len, hM_len]; omega),
      List.getElem_append_right (by omega)]
    set fm := (List.finRange (m - 1)).flatMap fun k =>
      let g' : Fin m := g + 1 + ⟨k.val, by have := k.isLt; omega⟩
      (⟨3 + (σ.val g').val, by omega⟩ : Fin (m + 3)) :: gapRun pl g'
    have hM_eq : middleList σ pl g = fm ++ [⟨3 + (σ.val g).val, by omega⟩] := rfl
    have hfm_len : fm.length = (middleList σ pl g).length - 1 := by
      have : (middleList σ pl g).length = fm.length + 1 := by rw [hM_eq]; simp
      omega
    have heq_idx : m + 1 - j - ((gapRun pl g).drop j).reverse.length = fm.length := by
      rw [hfm_len, hP_len, hM_len]; omega
    have h2 : (middleList σ pl g)[m + 1 - j - ((gapRun pl g).drop j).reverse.length]'(by
        rw [hP_len, hM_len]; omega) =
        (fm ++ [⟨3 + (σ.val g).val, by omega⟩])[fm.length]'(by simp) := by
      congr 1
    rw [h2, List.getElem_append_right le_rfl]; simp
  refine ⟨h0, hpq, by rw [hc_eq]; simp, by rw [hb_eq]; simp, hc_eq, hb_eq, ?_, ?_⟩
  · intro k hk1 hk2 hk
    rw [hget k hk]
    have h1 : (reconstructList σ pl g j)[k]'(by rw [hπ, permList_length]; exact hk) =
        (((gapRun pl g).drop j).reverse ++ (middleList σ pl g ++ ((gapRun pl g).take j).reverse))[
          k - 1]'(by
            rw [List.length_append, List.length_append, hP_len, hM_len, hS_len]; omega) := by
      cases k with
      | zero => omega
      | succ r =>
        dsimp only [reconstructList]
        simp only [Nat.add_sub_cancel, List.getElem_cons_succ, List.append_assoc]
    rw [h1, List.getElem_append_left (by omega)]
    have hmem : (((gapRun pl g).drop j).reverse)[k - 1]'(by omega) ∈ gapRun pl g := by
      have hm1 := List.getElem_mem (l := ((gapRun pl g).drop j).reverse) (n := k - 1) (by omega)
      rw [List.mem_reverse] at hm1
      exact List.mem_of_mem_drop hm1
    exact mem_gapRun_lt_three pl g hmem
  · intro k hk1 hk
    rw [hget k hk]
    have h1 : (reconstructList σ pl g j)[k]'(by rw [hπ, permList_length]; exact hk) =
        (((gapRun pl g).drop j).reverse ++ middleList σ pl g ++ ((gapRun pl g).take j).reverse)[
          k - 1]'(by
            rw [List.length_append, List.length_append, hP_len, hM_len, hS_len]; omega) := by
      cases k with
      | zero => omega
      | succ r =>
        dsimp only [reconstructList]
        simp only [Nat.add_sub_cancel]
        rfl
    rw [h1, List.getElem_append_right (by rw [List.length_append, hP_len, hM_len]; omega)]
    have hmem : (((gapRun pl g).take j).reverse)[
        k - 1 - (((gapRun pl g).drop j).reverse ++ middleList σ pl g).length]'(
        by rw [List.length_append, hP_len, hM_len, hS_len]; omega) ∈
        gapRun pl g := by
      have hm1 := List.getElem_mem
        (l := ((gapRun pl g).take j).reverse)
        (n := k - 1 - (((gapRun pl g).drop j).reverse ++ middleList σ pl g).length)
        (by rw [List.length_append, hP_len, hM_len, hS_len]; omega)
      rw [List.mem_reverse] at hm1
      exact List.mem_of_mem_take hm1
    exact mem_gapRun_lt_three pl g hmem

/-- Helper: splitting `List.finRange n` at `r < n`. -/
private lemma finRange_split_at (n r : ℕ) (hr : r < n) :
    List.finRange n =
      (List.finRange r).map (fun i => (⟨i.val, by omega⟩ : Fin n)) ++
      ⟨r, hr⟩ :: (List.finRange (n - 1 - r)).map
        (fun i => (⟨r + 1 + i.val, by omega⟩ : Fin n)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi_lt : i < n := by simpa using h1
    by_cases hi : i < r
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_finRange, List.getElem_map]
      apply Fin.ext; simp
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen : ((List.finRange r).map (fun i => (⟨i.val, by omega⟩ : Fin n))).length = r := by
        simp
      by_cases hir : i = r
      · subst hir
        simp only [List.getElem_finRange, hlen, Nat.sub_self, List.getElem_cons_zero]
        apply Fin.ext; simp
      · have hpos : i - ((List.finRange r).map (fun i => (⟨i.val, by omega⟩ : Fin n))).length =
            (i - r - 1) + 1 := by omega
        rw [show (⟨r, hr⟩ :: (List.finRange (n - 1 - r)).map
            (fun i => (⟨r + 1 + i.val, by omega⟩ : Fin n)))[i - ((List.finRange r).map
              (fun i => (⟨i.val, by omega⟩ : Fin n))).length]'_ =
            (⟨r, hr⟩ :: (List.finRange (n - 1 - r)).map
              (fun i => (⟨r + 1 + i.val, by omega⟩ : Fin n)))[(i - r - 1) + 1]'(by simp; omega)
            from by congr 1]
        simp only [List.getElem_finRange, List.getElem_cons_succ, List.getElem_map]
        apply Fin.ext; simp; omega

/-- Helper: for `m ≥ 2` and `g' ≠ g`, `(g' - (g + 1)).val < m - 1`. -/
private lemma sub_add_one_lt_pred {m : ℕ} [NeZero m] (hm : 2 ≤ m) {g g' : Fin m} (hne : g' ≠ g) :
    (g' - (g + 1)).val < m - 1 := by
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have hne' : g' - (g + 1) ≠ ⟨m - 1, by omega⟩ := by
    intro heq
    have h1 : g' = ⟨m - 1, by omega⟩ + (g + 1) := eq_add_of_sub_eq heq
    have h2 : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
      apply Fin.ext; simp only [Fin.val_add, Fin.val_one', Fin.val_zero, h1m]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h3 : g' = g := by
      calc g' = ⟨m - 1, by omega⟩ + (g + 1) := h1
        _ = (⟨m - 1, by omega⟩ + 1) + g := by abel
        _ = g := by rw [h2, zero_add]
    exact hne h3
  have hlt := (g' - (g + 1)).isLt
  have : (g' - (g + 1)).val ≠ m - 1 := fun h => hne' (Fin.ext h)
  omega

/-- **Residual-Vertex `x`-Identity**: For any `g' ≠ g` and `j' ≤ (gapRun pl g').length`,
there exists an interior index `k ∈ [2 + p, m + 2 - q]` whose waypoint `x`-coordinate equals
`(resVertex T σ pl g' j').1 - (resVertex T σ pl g j).1`. -/
lemma exists_interior_waypoint_x_eq_sub {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g g' : Fin m) (hne : g' ≠ g)
    {j j' : ℕ} (hj : j ≤ (gapRun pl g).length) (_hj' : j' ≤ (gapRun pl g').length)
    (π : Equiv.Perm (Fin (m + 3))) (hπ : reconstructList σ pl g j = permList π) :
    let p := (gapRun pl g).length - j
    let q := j
    ∃ k : ℕ, 2 + p ≤ k ∧ k ≤ m + 2 - q ∧
      (T.s.waypoint π k).1 = (resVertex T σ pl g' j').1 - (resVertex T σ pl g j).1 := by
  have hm := T.hm
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  set W := gapRun pl g
  set p := W.length - j
  set q := j
  have hWlen : W.length ≤ 2 := gapRun_length_le_two pl g
  have hP_len : (W.drop j).reverse.length = p := by simp [p]
  have hM_len : (middleList σ pl g).length = m + 2 - W.length := by
    have := middleList_length σ pl g
    change (middleList σ pl g).length + W.length = m + 2 at this
    omega
  let blk : Fin m → List (Fin (m + 3)) := fun i =>
    ⟨3 + (σ.val i).val, by omega⟩ :: gapRun pl i
  let d : ℕ := (g' - (g + 1)).val
  have hd_lt : d < m - 1 := sub_add_one_lt_pred hm hne
  have hg'_eq : g + 1 + ⟨d, by omega⟩ = g' := by
    have : (⟨d, by omega⟩ : Fin m) = g' - (g + 1) := Fin.ext rfl
    rw [this, add_sub_cancel]
  have hfr_split : List.finRange (m - 1) =
      (List.finRange (m - 1)).take d ++
      ⟨d, hd_lt⟩ :: (List.finRange (m - 1)).drop (d + 1) := by
    have h1 := List.take_append_drop d (List.finRange (m - 1))
    have h2 : (List.finRange (m - 1)).drop d =
        ⟨d, hd_lt⟩ :: (List.finRange (m - 1)).drop (d + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [← h2, h1]
  let prefM : List (Fin (m + 3)) :=
    ((List.finRange (m - 1)).take d).flatMap (fun k =>
      blk (g + 1 + ⟨k.val, by have := k.isLt; omega⟩)) ++
    (⟨3 + (σ.val g').val, by omega⟩ :: (gapRun pl g').take j')
  let suffM : List (Fin (m + 3)) :=
    (gapRun pl g').drop j' ++
    (((List.finRange (m - 1)).drop (d + 1)).flatMap (fun k =>
      blk (g + 1 + ⟨k.val, by have := k.isLt; omega⟩)) ++
    [⟨3 + (σ.val g).val, by omega⟩])
  have hM_split : middleList σ pl g = prefM ++ suffM := by
    unfold middleList
    conv_lhs => rw [hfr_split]
    simp only [List.flatMap_append, List.flatMap_cons, blk, hg'_eq, prefM, suffM,
      List.append_assoc, List.cons_append]
    congr 2
    rw [← List.append_assoc ((gapRun pl g').take j'), List.take_append_drop]
  have hprefM_pos : 1 ≤ prefM.length := by
    simp only [prefM, List.length_append, List.length_cons]; omega
  have hsuffM_pos : 1 ≤ suffM.length := by
    simp only [suffM, List.length_append, List.length_singleton]; omega
  let k : ℕ := 1 + p + prefM.length
  have hk1 : 2 + p ≤ k := by omega
  have hk2 : k ≤ m + 2 - q := by
    have hlen : prefM.length + suffM.length = m + 2 - W.length := by
      rw [← List.length_append, ← hM_split, hM_len]
    omega
  refine ⟨k, hk1, hk2, ?_⟩
  have htake_k : (permList π).take k =
      ⟨0, by omega⟩ :: ((W.drop j).reverse ++ prefM) := by
    rw [← hπ, reconstructList, hM_split]
    have hk_eq : k = (p + prefM.length) + 1 := by omega
    rw [hk_eq, List.take_succ_cons]
    congr 1
    rw [List.append_assoc, List.append_assoc]
    have hlen_p : ((W.drop j).reverse ++ prefM).length = p + prefM.length := by
      rw [List.length_append, hP_len]
    rw [← List.append_assoc (W.drop j).reverse prefM,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hwp_x : (T.s.waypoint π k).1 =
      (((W.drop j) ++ prefM).map fun i => (T.s.steps i).1).sum := by
    rw [← sum_map_take_permList T π (by omega), sum_fst_map_eq, htake_k]
    simp only [List.map_cons, List.sum_cons, T.hu_x, zero_add, List.map_append, List.sum_append]
    rw [((List.reverse_perm (l := W.drop j)).map _).sum_eq]
  rw [hwp_x]
  have hres_sum_zero : ((resCycle σ pl).map fun i => (T.s.steps i).1).sum = 0 :=
    sum_x_of_perm_nonZero T (resCycle σ pl) (resCycle_perm σ pl)
  have hblk_prefix : ∀ (a : Fin m) (ja : ℕ),
      resPrefix σ pl a ja =
        ((List.finRange a.val).flatMap fun i =>
          blk ⟨i.val, by have := i.isLt; have := a.isLt; omega⟩) ++
        (⟨3 + (σ.val a).val, by omega⟩ :: (gapRun pl a).take ja) := fun _ _ => rfl
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hd_eq : d = (m - 1 - g.val) + g'.val := by
      dsimp [d]
      simp only [Fin.val_sub, Fin.val_add, Fin.val_one', h1m]
      by_cases hg1 : g.val + 1 < m
      · rw [Nat.mod_eq_of_lt hg1]
        have : m - (g.val + 1) + g'.val < m := by omega
        rw [Nat.mod_eq_of_lt this]; omega
      · have hgm : g.val = m - 1 := by omega
        rw [hgm, Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.sub_zero,
          Nat.add_comm m g'.val, Nat.add_mod_right, Nat.mod_eq_of_lt g'.isLt]; omega
    have htake_d : ((List.finRange (m - 1)).take d).map (fun k =>
        g + 1 + ⟨k.val, by have := k.isLt; omega⟩) =
        (List.finRange (m - 1 - g.val)).map (fun i => (⟨g.val + 1 + i.val, by omega⟩ : Fin m)) ++
        (List.finRange g'.val).map (fun i => (⟨i.val, by omega⟩ : Fin m)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        have hi_lt : i < d := by simp at h1; omega
        simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
        by_cases hi : i < m - 1 - g.val
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_finRange]
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_one', Fin.val_cast, h1m]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_one', Fin.val_cast, h1m]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2' : g.val + 1 + i = (i - (m - 1 - g.val)) + m := by omega
          rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hconcat : resPrefix σ pl g j ++ (W.drop j ++ prefM) =
        resCycle σ pl ++ resPrefix σ pl g' j' := by
      have hcyc_eq : resCycle σ pl =
          ((List.finRange g.val).flatMap fun i => blk ⟨i.val, by have := i.isLt; omega⟩) ++
          blk g ++
          ((List.finRange (m - 1 - g.val)).flatMap fun i =>
            blk ⟨g.val + 1 + i.val, by have := i.isLt; omega⟩) := by
        unfold resCycle
        conv_lhs => rw [finRange_split_at m g.val g.isLt]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_map, blk,
          List.append_assoc]
      have hprefM_eq : prefM =
          ((List.finRange (m - 1 - g.val)).flatMap fun i =>
            blk ⟨g.val + 1 + i.val, by have := i.isLt; omega⟩) ++
          resPrefix σ pl g' j' := by
        have h1 : ((List.finRange (m - 1)).take d).flatMap (fun k =>
            blk (g + 1 + ⟨k.val, by have := k.isLt; omega⟩)) =
            (((List.finRange (m - 1)).take d).map (fun k =>
              g + 1 + ⟨k.val, by have := k.isLt; omega⟩)).flatMap blk := by
          rw [List.flatMap_map]
        rw [show prefM = _ ++ _ from rfl, h1, htake_d, List.flatMap_append,
          List.flatMap_map, List.flatMap_map, List.append_assoc]
        rfl
      rw [hprefM_eq, hcyc_eq, hblk_prefix g j]
      simp only [List.append_assoc, blk, List.cons_append]
      congr 2
      rw [← List.append_assoc (W.take j), List.take_append_drop]
    have hsum := congrArg (fun l => (l.map fun i => (T.s.steps i).1).sum) hconcat
    simp only [List.map_append, List.sum_append, hres_sum_zero, zero_add] at hsum
    simp only [resVertex, sum_fst_map_eq, List.map_append, List.sum_append]
    change (List.map (fun i => (T.s.steps i).1) (W.drop j)).sum +
        (List.map (fun i => (T.s.steps i).1) prefM).sum =
      (List.map (fun i => (T.s.steps i).1) (resPrefix σ pl g' j')).sum -
        (List.map (fun i => (T.s.steps i).1) (resPrefix σ pl g j)).sum
    linarith
  · have hd_eq : d = g'.val - (g.val + 1) := by
      dsimp [d]
      simp only [Fin.val_sub, Fin.val_add, Fin.val_one', h1m]
      rw [Nat.mod_eq_of_lt (by omega : g.val + 1 < m)]
      have h2' : m - (g.val + 1) + g'.val = (g'.val - (g.val + 1)) + m := by omega
      rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have htake_d : ((List.finRange (m - 1)).take d).map (fun k =>
        g + 1 + ⟨k.val, by have := k.isLt; omega⟩) =
        (List.finRange (g'.val - 1 - g.val)).map
          (fun i => (⟨g.val + 1 + i.val, by omega⟩ : Fin m)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        have hi_lt : i < d := by simp at h1; omega
        simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one', Fin.val_cast, h1m]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
    have hconcat : resPrefix σ pl g j ++ (W.drop j ++ prefM) = resPrefix σ pl g' j' := by
      have h1 : ((List.finRange (m - 1)).take d).flatMap (fun k =>
          blk (g + 1 + ⟨k.val, by have := k.isLt; omega⟩)) =
          (List.finRange (g'.val - 1 - g.val)).flatMap fun i =>
            blk ⟨g.val + 1 + i.val, by have := i.isLt; omega⟩ := by
        calc ((List.finRange (m - 1)).take d).flatMap (fun k =>
                blk (g + 1 + ⟨k.val, by have := k.isLt; omega⟩))
            = (((List.finRange (m - 1)).take d).map (fun k =>
                g + 1 + ⟨k.val, by have := k.isLt; omega⟩)).flatMap blk := by
                rw [List.flatMap_map]
          _ = ((List.finRange (g'.val - 1 - g.val)).map
                (fun i => (⟨g.val + 1 + i.val, by omega⟩ : Fin m))).flatMap blk := by
                rw [htake_d]
          _ = _ := by rw [List.flatMap_map]
      rw [hblk_prefix g j, hblk_prefix g' j']
      conv_rhs => rw [finRange_split_at g'.val g.val hgt]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_map,
        show prefM = _ ++ _ from rfl, h1, blk, List.append_assoc, List.cons_append]
      congr 2
      rw [← List.append_assoc (W.take j), List.take_append_drop]
    have hsum := congrArg (fun l => (l.map fun i => (T.s.steps i).1).sum) hconcat
    simp only [List.map_append, List.sum_append] at hsum
    simp only [resVertex, sum_fst_map_eq, List.map_append, List.sum_append]
    change (List.map (fun i => (T.s.steps i).1) (W.drop j)).sum +
        (List.map (fun i => (T.s.steps i).1) prefM).sum =
      (List.map (fun i => (T.s.steps i).1) (resPrefix σ pl g' j')).sum -
        (List.map (fun i => (T.s.steps i).1) (resPrefix σ pl g j)).sum
    linarith

/-- **Unique-Gap-Per-Sense**: Two simple walks in the same `(σ, pl)` fiber and the same
central-arc sign sense must cut the same gap `g₁ = g₂`. -/
lemma unique_gap_of_same_sense {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g₁ g₂ : Fin m)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ (gapRun pl g₁).length) (hj₂ : j₂ ≤ (gapRun pl g₂).length)
    (π₁ π₂ : Equiv.Perm (Fin (m + 3)))
    (hπ₁ : reconstructList σ pl g₁ j₁ = permList π₁)
    (hπ₂ : reconstructList σ pl g₂ j₂ = permList π₂)
    (hsense :
      ((∀ k, 2 + ((gapRun pl g₁).length - j₁) ≤ k → k ≤ m + 2 - j₁ → 0 < (T.s.waypoint π₁ k).1) ∧
       (∀ k, 2 + ((gapRun pl g₂).length - j₂) ≤ k → k ≤ m + 2 - j₂ → 0 < (T.s.waypoint π₂ k).1)) ∨
      ((∀ k, 2 + ((gapRun pl g₁).length - j₁) ≤ k → k ≤ m + 2 - j₁ → (T.s.waypoint π₁ k).1 < 0) ∧
       (∀ k, 2 + ((gapRun pl g₂).length - j₂) ≤ k → k ≤ m + 2 - j₂ → (T.s.waypoint π₂ k).1 < 0))) :
    g₁ = g₂ := by
  by_contra hne
  obtain ⟨k₁, hk₁a, hk₁b, hx₁⟩ :=
    exists_interior_waypoint_x_eq_sub T σ pl g₁ g₂ (Ne.symm hne) hj₁ hj₂ π₁ hπ₁
  obtain ⟨k₂, hk₂a, hk₂b, hx₂⟩ :=
    exists_interior_waypoint_x_eq_sub T σ pl g₂ g₁ hne hj₂ hj₁ π₂ hπ₂
  rcases hsense with ⟨hL1, hL2⟩ | ⟨hR1, hR2⟩
  · have := hL1 k₁ hk₁a hk₁b
    have := hL2 k₂ hk₂a hk₂b
    linarith
  · have := hR1 k₁ hk₁a hk₁b
    have := hR2 k₂ hk₂a hk₂b
    linarith

/-! ### Section 4: Uncut Defective Runs Must Cross -/

/-- Any uncut gap `g' ≠ g` appears as a contiguous sublist
`rise (σ g') :: gapRun pl g' ++ [rise (σ (g' + 1))]` inside `permList π`, starting at
an index `idx ≥ 1`. -/
lemma exists_uncut_gap_sublist {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (σ : ResOrder m) (pl : Placement m) (g g' : Fin m) (hne : g' ≠ g)
    {j : ℕ} (hj : j ≤ (gapRun pl g).length)
    (π : Equiv.Perm (Fin (m + 3))) (hπ : reconstructList σ pl g j = permList π) :
    ∃ (idx : ℕ) (_h1 : 1 ≤ idx) (hlt : idx + (gapRun pl g').length + 1 < m + 3),
      π ⟨idx, by omega⟩ = ⟨3 + (σ.val g').val, by omega⟩ ∧
      π ⟨idx + (gapRun pl g').length + 1, hlt⟩ = ⟨3 + (σ.val (g' + 1)).val, by omega⟩ ∧
      ∀ r : ℕ, (hr : r < (gapRun pl g').length) →
        π ⟨idx + 1 + r, by omega⟩ = (gapRun pl g')[r]'hr := by
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  let blk : Fin m → List (Fin (m + 3)) := fun i =>
    ⟨3 + (σ.val i).val, by omega⟩ :: gapRun pl i
  let d : ℕ := (g' - (g + 1)).val
  have hd_lt : d < m - 1 := sub_add_one_lt_pred hm hne
  have hg'_eq : g + 1 + ⟨d, by omega⟩ = g' := by
    have : (⟨d, by omega⟩ : Fin m) = g' - (g + 1) := Fin.ext rfl
    rw [this, add_sub_cancel]
  have hfr_split : List.finRange (m - 1) =
      (List.finRange (m - 1)).take d ++
      ⟨d, hd_lt⟩ :: (List.finRange (m - 1)).drop (d + 1) := by
    have h1 := List.take_append_drop d (List.finRange (m - 1))
    have h2 : (List.finRange (m - 1)).drop d =
        ⟨d, hd_lt⟩ :: (List.finRange (m - 1)).drop (d + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [← h2, h1]
  let pre := ((List.finRange (m - 1)).take d).flatMap (fun k =>
    blk (g + 1 + ⟨k.val, by have := k.isLt; omega⟩))
  let post := ((List.finRange (m - 1)).drop (d + 1)).flatMap (fun k =>
    blk (g + 1 + ⟨k.val, by have := k.isLt; omega⟩)) ++ [⟨3 + (σ.val g).val, by omega⟩]
  have hpost_head : ∃ rest, post = ⟨3 + (σ.val (g' + 1)).val, by omega⟩ :: rest := by
    by_cases hd1 : d + 1 < m - 1
    · have hdrop : (List.finRange (m - 1)).drop (d + 1) =
          ⟨d + 1, hd1⟩ :: (List.finRange (m - 1)).drop (d + 2) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
      have hg'1 : g + 1 + ⟨d + 1, by omega⟩ = g' + 1 := by
        have hstep : (⟨d + 1, by omega⟩ : Fin m) = ⟨d, by omega⟩ + 1 := by
          apply Fin.ext; simp [Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega : d + 1 < m)]
        rw [hstep, ← add_assoc, hg'_eq]
      refine ⟨gapRun pl (g' + 1) ++
          (((List.finRange (m - 1)).drop (d + 2)).flatMap (fun k =>
            blk (g + 1 + ⟨k.val, by have := k.isLt; omega⟩)) ++
          [⟨3 + (σ.val g).val, by omega⟩]), ?_⟩
      simp only [post, hdrop, List.flatMap_cons, blk, hg'1, List.cons_append, List.append_assoc]
    · have hdeq : d + 1 = m - 1 := by omega
      have hdrop : (List.finRange (m - 1)).drop (d + 1) = [] := by
        rw [List.drop_eq_nil_iff]; simp; omega
      have hg'1 : g' + 1 = g := by
        have hsum : (1 : Fin m) + ⟨d, by omega⟩ + 1 = 0 := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_one', Fin.val_zero, h1m]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : 1 + d + 1 = m := by omega
          rw [this, Nat.mod_self]
        calc g' + 1 = (g + 1 + ⟨d, by omega⟩) + 1 := by rw [hg'_eq]
          _ = g + (1 + ⟨d, by omega⟩ + 1) := by abel
          _ = g := by rw [hsum, add_zero]
      refine ⟨[], ?_⟩
      simp [post, hdrop, hg'1]
  obtain ⟨rest, hpost_eq⟩ := hpost_head
  set pref := ⟨0, by omega⟩ :: (((gapRun pl g).drop j).reverse ++ pre)
  have hdecomp : permList π =
      pref ++
      (⟨3 + (σ.val g').val, by omega⟩ :: (gapRun pl g' ++
        ⟨3 + (σ.val (g' + 1)).val, by omega⟩ :: (rest ++ ((gapRun pl g).take j).reverse))) := by
    rw [← hπ, reconstructList]
    have hM_eq : middleList σ pl g =
        pre ++ (⟨3 + (σ.val g').val, by omega⟩ :: (gapRun pl g' ++ post)) := by
      unfold middleList
      conv_lhs => rw [hfr_split]
      simp only [List.flatMap_append, List.flatMap_cons, blk, hg'_eq, pre, post,
        List.cons_append, List.append_assoc]
    rw [hM_eq, hpost_eq]
    simp only [pref, List.cons_append, List.append_assoc]
  let idx := pref.length
  have hidx1 : 1 ≤ idx := by simp [idx, pref]
  have hlen_tot : (permList π).length = m + 3 := permList_length π
  have hidx_lt : idx + (gapRun pl g').length + 1 < m + 3 := by
    have h1 := congrArg List.length hdecomp
    rw [hlen_tot] at h1
    simp only [List.length_append, List.length_cons] at h1
    omega
  have hget_at : ∀ t : ℕ, (ht : t < (gapRun pl g').length + 2) →
      π ⟨idx + t, by omega⟩ =
        (⟨3 + (σ.val g').val, by omega⟩ :: (gapRun pl g' ++
          ⟨3 + (σ.val (g' + 1)).val, by omega⟩ ::
            (rest ++ ((gapRun pl g).take j).reverse)))[t]'(by simp; omega) := by
    intro t ht
    rw [← permList_getElem π (idx + t) (by omega)]
    have h1 : (permList π)[idx + t]'(by rw [hlen_tot]; omega) =
        (pref ++ (⟨3 + (σ.val g').val, by omega⟩ :: (gapRun pl g' ++
          ⟨3 + (σ.val (g' + 1)).val, by omega⟩ ::
            (rest ++ ((gapRun pl g).take j).reverse))))[idx + t]'(by
            rw [← hdecomp, hlen_tot]; omega) := by
      congr 1
    rw [h1, List.getElem_append_right (by omega)]
    simp [idx]
  refine ⟨idx, hidx1, hidx_lt, ?_, ?_, ?_⟩
  · have h := hget_at 0 (by omega)
    simpa only [Nat.add_zero, List.getElem_cons_zero] using h
  · have h := hget_at ((gapRun pl g').length + 1) (by omega)
    rw [List.getElem_cons_succ, List.getElem_append_right le_rfl] at h
    simpa only [Nat.sub_self, List.getElem_cons_zero, Nat.add_assoc] using h
  · intro r hr
    have h := hget_at (1 + r) (by omega)
    rw [show (⟨3 + (σ.val g').val, by omega⟩ :: (gapRun pl g' ++
          ⟨3 + (σ.val (g' + 1)).val, by omega⟩ ::
            (rest ++ ((gapRun pl g).take j).reverse)))[1 + r]'_ =
        (⟨3 + (σ.val g').val, by omega⟩ :: (gapRun pl g' ++
          ⟨3 + (σ.val (g' + 1)).val, by omega⟩ ::
            (rest ++ ((gapRun pl g).take j).reverse)))[r + 1]'(by simp; omega)
        from by congr 1; omega, List.getElem_cons_succ, List.getElem_append_left hr] at h
    simpa only [Nat.add_assoc] using h

/-- An uncut defective singleton gap contradicts `T.s.IsSimpleWalk π`. -/
lemma not_simple_of_uncut_defective_singleton {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g g' : Fin m) (hne : g' ≠ g)
    {t : Fin (m + 3)} (ht_run : gapRun pl g' = [t]) (ht_y : (T.s.steps t).2 < 0)
    (ht_y_b : -(T.s.steps t).2 < (T.s.steps ⟨3 + (σ.val g').val, by omega⟩).2)
    (ht_y_c : -(T.s.steps t).2 < (T.s.steps ⟨3 + (σ.val (g' + 1)).val, by omega⟩).2)
    (hbrk : (slope (T.s.steps t) - slope (T.s.steps ⟨3 + (σ.val g').val, by omega⟩)) *
            (slope (T.s.steps t) - slope (T.s.steps ⟨3 + (σ.val (g' + 1)).val, by omega⟩)) < 0)
    {j : ℕ} (hj : j ≤ (gapRun pl g).length)
    (π : Equiv.Perm (Fin (m + 3))) (hπ : reconstructList σ pl g j = permList π)
    (hsimp : T.s.IsSimpleWalk π) : False := by
  have hm := T.hm
  obtain ⟨idx, hidx1, hidx_lt, hπ0, hπ2, hπ1⟩ :=
    exists_uncut_gap_sublist hm σ pl g g' hne hj π hπ
  have hlen1 : (gapRun pl g').length = 1 := by rw [ht_run]; rfl
  have hidx_lt' : idx + 2 < m + 3 := by omega
  have hπ_mid : π ⟨idx + 1, by omega⟩ = t := by
    have := hπ1 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this]; simp [ht_run]
  have hπ2' : π ⟨idx + 2, hidx_lt'⟩ = ⟨3 + (σ.val (g' + 1)).val, by omega⟩ := by
    have : (⟨idx + 2, hidx_lt'⟩ : Fin (m + 3)) = ⟨idx + (gapRun pl g').length + 1, hidx_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [this]; exact hπ2
  set Q₀ := T.s.waypoint π (idx + 1)
  set b := T.s.steps ⟨3 + (σ.val g').val, by omega⟩
  set c := T.s.steps ⟨3 + (σ.val (g' + 1)).val, by omega⟩
  have hQ0 : T.s.waypoint π idx = Q₀ - b := by
    have h1 := T.s.waypoint_succ π ⟨idx, by omega⟩
    dsimp only at h1; rw [hπ0] at h1
    exact eq_sub_of_add_eq h1.symm
  have hQ2 : T.s.waypoint π (idx + 2) = Q₀ + T.s.steps t := by
    have h1 := T.s.waypoint_succ π ⟨idx + 1, by omega⟩
    dsimp only at h1; rw [hπ_mid] at h1; exact h1
  have hQ3 : T.s.waypoint π (idx + 3) = Q₀ + T.s.steps t + c := by
    have h1 := T.s.waypoint_succ π ⟨idx + 2, hidx_lt'⟩
    dsimp only at h1; rw [hπ2', hQ2] at h1; exact h1
  obtain ⟨z, hz1, hz2⟩ := singleton_defective_cross ht_y ht_y_b ht_y_c hbrk (Q₀ := Q₀)
  have hseg := (T.s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp
  have hz_b : z ∈ T.s.closedStepSeg π ⟨idx, by omega⟩ := by
    rw [T.closedStepSeg_eq_segment]; simpa [hQ0] using hz1
  have hz_c : z ∈ T.s.closedStepSeg π ⟨idx + 2, hidx_lt'⟩ := by
    rw [T.closedStepSeg_eq_segment]; simpa [hQ2, hQ3] using hz2
  have hinter := hseg ⟨idx, by omega⟩ ⟨idx + 2, hidx_lt'⟩ (by simp [Fin.lt_def])
  have hmem : z ∈ T.s.closedStepSeg π ⟨idx, by omega⟩ ∩
      T.s.closedStepSeg π ⟨idx + 2, hidx_lt'⟩ := ⟨hz_b, hz_c⟩
  rw [hinter] at hmem
  have h1 : idx + 2 ≠ idx + 1 := by omega
  have h2 : idx ≠ 0 := by omega
  simp only [h1, h2, false_and, ↓reduceIte, Set.mem_empty_iff_false] at hmem

/-- An uncut non-embedded length-2 gap contradicts `T.s.IsSimpleWalk π`. -/
lemma not_simple_of_uncut_nonEmbedded_len2 {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g g' : Fin m) (hne : g' ≠ g)
    {t₁ t₂ : Fin (m + 3)} (ht_run : gapRun pl g' = [t₁, t₂])
    (ht12 : (t₁ = T.t1Idx ∧ t₂ = T.t2Idx) ∨ (t₁ = T.t2Idx ∧ t₂ = T.t1Idx))
    (hnot : ¬ isEmbedded
      (slope (T.s.steps ⟨3 + (σ.val g').val, by omega⟩))
      (slope (T.s.steps ⟨3 + (σ.val (g' + 1)).val, by omega⟩))
      (slope (T.s.steps t₁)) (slope (T.s.steps t₂))
      (slope (T.s.steps t₁ + T.s.steps t₂)))
    {j : ℕ} (hj : j ≤ (gapRun pl g).length)
    (π : Equiv.Perm (Fin (m + 3))) (hπ : reconstructList σ pl g j = permList π)
    (hsimp : T.s.IsSimpleWalk π) : False := by
  have hm := T.hm
  obtain ⟨idx, hidx1, hidx_lt, hπ0, hπ3, hπmid⟩ :=
    exists_uncut_gap_sublist hm σ pl g g' hne hj π hπ
  have hlen2 : (gapRun pl g').length = 2 := by rw [ht_run]; rfl
  have hidx_lt' : idx + 3 < m + 3 := by omega
  have hπ1 : π ⟨idx + 1, by omega⟩ = t₁ := by
    have := hπmid 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; simp [ht_run]
  have hπ2 : π ⟨idx + 2, by omega⟩ = t₂ := by
    have := hπmid 1 (by omega); rw [this]; simp [ht_run]
  have hπ3' : π ⟨idx + 3, hidx_lt'⟩ = ⟨3 + (σ.val (g' + 1)).val, by omega⟩ := by
    have : (⟨idx + 3, hidx_lt'⟩ : Fin (m + 3)) = ⟨idx + (gapRun pl g').length + 1, hidx_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [this]; exact hπ3
  set Q₀ := T.s.waypoint π (idx + 1)
  set b := T.s.steps ⟨3 + (σ.val g').val, by omega⟩
  set c := T.s.steps ⟨3 + (σ.val (g' + 1)).val, by omega⟩
  have hQ0 : T.s.waypoint π idx = Q₀ - b := by
    have h1 := T.s.waypoint_succ π ⟨idx, by omega⟩
    dsimp only at h1; rw [hπ0] at h1; exact eq_sub_of_add_eq h1.symm
  have hQ2 : T.s.waypoint π (idx + 2) = Q₀ + T.s.steps t₁ := by
    have h1 := T.s.waypoint_succ π ⟨idx + 1, by omega⟩
    dsimp only at h1; rw [hπ1] at h1; exact h1
  have hQ3 : T.s.waypoint π (idx + 3) = Q₀ + T.s.steps t₁ + T.s.steps t₂ := by
    have h1 := T.s.waypoint_succ π ⟨idx + 2, by omega⟩
    dsimp only at h1; rw [hπ2, hQ2] at h1; exact h1
  have hQ4 : T.s.waypoint π (idx + 4) = Q₀ + T.s.steps t₁ + T.s.steps t₂ + c := by
    have h1 := T.s.waypoint_succ π ⟨idx + 3, hidx_lt'⟩
    dsimp only at h1; rw [hπ3', hQ3] at h1; exact h1
  have ht1_y : (T.s.steps t₁).2 < 0 := by
    rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.ht1_y
    · exact T.ht2_y
  have ht2_y : (T.s.steps t₂).2 < 0 := by
    rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.ht2_y
    · exact T.ht1_y
  have hsum_eq : T.s.steps t₁ + T.s.steps t₂ = T.s.steps T.t1Idx + T.s.steps T.t2Idx := by
    rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have hb_y : -((T.s.steps t₁).2 + (T.s.steps t₂).2) < b.2 := by
    have h := T.hrise ⟨3 + (σ.val g').val, by omega⟩ (by simp)
    rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · simpa only [NormTallRise.t1Idx, NormTallRise.t2Idx, add_comm] using h
  have hc_y : -((T.s.steps t₁).2 + (T.s.steps t₂).2) < c.2 := by
    have h := T.hrise ⟨3 + (σ.val (g' + 1)).val, by omega⟩ (by simp)
    rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · simpa only [NormTallRise.t1Idx, NormTallRise.t2Idx, add_comm] using h
  have hB1 : slope b ≠ slope (T.s.steps t₁) :=
    T.hdist _ _ (fun h => by
      have hv := congrArg Fin.val h
      rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [NormTallRise.t1Idx, NormTallRise.t2Idx] at hv; omega))
  have hC2 : slope c ≠ slope (T.s.steps t₂) :=
    T.hdist _ _ (fun h => by
      have hv := congrArg Fin.val h
      rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [NormTallRise.t1Idx, NormTallRise.t2Idx] at hv; omega))
  have hBv : slope b ≠ slope (T.s.steps t₁ + T.s.steps t₂) := by
    rw [hsum_eq]; exact T.hsum_ne _ (by simp)
  have hCv : slope c ≠ slope (T.s.steps t₁ + T.s.steps t₂) := by
    rw [hsum_eq]; exact T.hsum_ne _ (by simp)
  have hcross := length2_not_isEmbedded_cross ht1_y ht2_y hb_y hc_y hB1 hBv hC2 hCv hnot (Q₀ := Q₀)
  have hseg := (T.s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp
  rcases hcross with ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩
  · have hinter := hseg ⟨idx, by omega⟩ ⟨idx + 2, by omega⟩ (by simp [Fin.lt_def])
    have hmem : z ∈ T.s.closedStepSeg π ⟨idx, by omega⟩ ∩
        T.s.closedStepSeg π ⟨idx + 2, by omega⟩ :=
      ⟨by rw [T.closedStepSeg_eq_segment]; simpa [hQ0] using hz1,
       by rw [T.closedStepSeg_eq_segment]; simpa [hQ2, hQ3] using hz2⟩
    rw [hinter] at hmem
    have h1 : idx + 2 ≠ idx + 1 := by omega
    have h2 : idx ≠ 0 := by omega
    simp only [h1, h2, false_and, ↓reduceIte, Set.mem_empty_iff_false] at hmem
  · have hinter := hseg ⟨idx + 1, by omega⟩ ⟨idx + 3, hidx_lt'⟩ (by simp [Fin.lt_def])
    have hmem : z ∈ T.s.closedStepSeg π ⟨idx + 1, by omega⟩ ∩
        T.s.closedStepSeg π ⟨idx + 3, hidx_lt'⟩ :=
      ⟨by rw [T.closedStepSeg_eq_segment]; simpa [hQ2] using hz1,
       by rw [T.closedStepSeg_eq_segment]; simpa [hQ3, hQ4] using hz2⟩
    rw [hinter] at hmem
    have h1 : idx + 3 ≠ idx + 2 := by omega
    have h2 : idx + 1 ≠ 0 := by omega
    simp only [h1, h2, false_and, ↓reduceIte, Set.mem_empty_iff_false] at hmem
  · have hinter := hseg ⟨idx, by omega⟩ ⟨idx + 3, hidx_lt'⟩ (by simp [Fin.lt_def])
    have hmem : z ∈ T.s.closedStepSeg π ⟨idx, by omega⟩ ∩
        T.s.closedStepSeg π ⟨idx + 3, hidx_lt'⟩ :=
      ⟨by rw [T.closedStepSeg_eq_segment]; simpa [hQ0] using hz1,
       by rw [T.closedStepSeg_eq_segment]; simpa [hQ3, hQ4] using hz2⟩
    rw [hinter] at hmem
    have h1 : idx + 3 ≠ idx + 1 := by omega
    have h2 : idx ≠ 0 := by omega
    simp only [h1, h2, false_and, ↓reduceIte, Set.mem_empty_iff_false] at hmem

/-! ### Section 5: `L_b`/`L_c` Cut-Slot Sign Conditions & Per-Placement Fiber Bounds -/

/-- The rooted simple walks realized by `(σ, pl)`. -/
noncomputable def fiber {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) : Finset (Equiv.Perm (Fin (m + 3))) :=
  open Classical in
  Finset.univ.filter fun π =>
    T.s.IsSimpleWalk π ∧
    ∃ (g : Fin m) (j : ℕ), j ≤ (gapRun pl g).length ∧ reconstructList σ pl g j = permList π

/-- Sense predicate: `π` is in left sense for `(σ, pl, g, j)`. -/
def isLeftSense {m : ℕ} [NeZero m] (T : NormTallRise m) (pl : Placement m)
    (g : Fin m) (j : ℕ) (π : Equiv.Perm (Fin (m + 3))) : Prop :=
  ∀ k : ℕ, 2 + ((gapRun pl g).length - j) ≤ k → k ≤ m + 2 - j → 0 < (T.s.waypoint π k).1

/-- Sense predicate: `π` is in right sense for `(σ, pl, g, j)`. -/
def isRightSense {m : ℕ} [NeZero m] (T : NormTallRise m) (pl : Placement m)
    (g : Fin m) (j : ℕ) (π : Equiv.Perm (Fin (m + 3))) : Prop :=
  ∀ k : ℕ, 2 + ((gapRun pl g).length - j) ≤ k → k ≤ m + 2 - j → (T.s.waypoint π k).1 < 0

/-- Singleton cut-slot sign conditions at gap `g` with `gapRun pl g = [t]`. -/
lemma singleton_cut_signs {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g : Fin m)
    {t : Fin (m + 3)} (ht_run : gapRun pl g = [t]) (ht_y : (T.s.steps t).2 < 0)
    {j : ℕ} (hj : j ≤ 1)
    (π : Equiv.Perm (Fin (m + 3))) (hπ : reconstructList σ pl g j = permList π)
    (hsimp : T.s.IsSimpleWalk π) :
    let B := slope (T.s.steps ⟨3 + (σ.val g).val, by omega⟩)
    let C := slope (T.s.steps ⟨3 + (σ.val (g + 1)).val, by omega⟩)
    let τ := slope (T.s.steps t)
    (isLeftSense T pl g j π →
      (j = 0 → τ < C) ∧ (j = 1 → B < τ)) ∧
    (isRightSense T pl g j π →
      (j = 0 → C < τ) ∧ (j = 1 → τ < B)) := by
  have hm := T.hm
  have hbd := reconstructList_boundaries hm σ pl g (by rw [ht_run]; exact hj) π hπ
  rcases hbd with ⟨h0, hpq, hc, hb, hc_eq, hb_eq, hP, hS⟩
  have hW1 : (gapRun pl g).length = 1 := by rw [ht_run]; rfl
  have hget : ∀ k : ℕ, (hk : k < m + 3) →
      π ⟨k, hk⟩ = (reconstructList σ pl g j)[k]'(by rw [hπ, permList_length]; exact hk) := by
    intro k hk; rw [← permList_getElem π k hk]; congr 1; exact hπ.symm
  have hsuf := T.suffix_lb_ineq π h0 hsimp hpq hc hb hS
  have hpre := T.prefix_lc_ineq π h0 hsimp hpq hc hb hP
  have hsub_t : ∀ (r : ℕ) (hr : r < m + 3), π ⟨r, hr⟩ = t →
      T.s.waypoint π (r + 1) = T.s.waypoint π r + T.s.steps t := fun r hr hrt => by
    have := T.s.waypoint_succ π ⟨r, hr⟩; rwa [hrt] at this
  have h_j0_step : j = 0 → π ⟨1, by omega⟩ = t := fun hj0 => by
    rw [hget 1 (by omega)]; simp [reconstructList, ht_run, hj0]
  have h_j1_step : j = 1 → π ⟨m + 2, by omega⟩ = t := fun hj1 => by
    rw [hget (m + 2) (by omega)]
    have hM_len : (middleList σ pl g).length = m + 1 := by
      have := middleList_length σ pl g; rw [ht_run] at this; simp at this; omega
    have h1 : (reconstructList σ pl g j)[m + 2]'(by rw [hπ, permList_length]; omega) =
        (middleList σ pl g ++ [t])[m + 1]'(by rw [List.length_append, hM_len]; simp) := by
      simp only [reconstructList, ht_run, hj1, List.drop_one, List.tail_cons, List.reverse_nil,
        List.nil_append, List.take_one, List.head?_cons, Option.toList_some, List.reverse_singleton,
        show m + 2 = (m + 1) + 1 by omega, List.getElem_cons_succ]
    rw [h1, List.getElem_append_right (by omega)]
    simp [hM_len]
  constructor
  · intro hL
    constructor
    · intro hj0
      have hpos : 0 < (T.s.waypoint π (2 + ((gapRun pl g).length - j))).1 :=
        hL _ le_rfl (by omega)
      have hlt := hpre.1 hpos 1 le_rfl (by omega)
      have h1p : 1 + ((gapRun pl g).length - j) = 2 := by omega
      rw [hc_eq, h1p] at hlt
      have hw := hsub_t 1 (by omega) (h_j0_step hj0)
      rw [hw, lineVal_add, lineVal_eq_mul_sub_slope ht_y.ne] at hlt
      nlinarith
    · intro hj1
      have hpos : 0 < (T.s.waypoint π (m + 2 - j)).1 := hL _ (by omega) le_rfl
      have hlt := hsuf.1 hpos (m + 3) (by omega) le_rfl
      have hmq : m + 3 - j = m + 2 := by omega
      rw [hb_eq, hmq] at hlt
      have hw := hsub_t (m + 2) (by omega) (h_j1_step hj1)
      rw [hw, lineVal_add, lineVal_eq_mul_sub_slope ht_y.ne] at hlt
      nlinarith
  · intro hR
    constructor
    · intro hj0
      have hneg : (T.s.waypoint π (2 + ((gapRun pl g).length - j))).1 < 0 :=
        hR _ le_rfl (by omega)
      have hlt := hpre.2 hneg 1 le_rfl (by omega)
      have h1p : 1 + ((gapRun pl g).length - j) = 2 := by omega
      rw [hc_eq, h1p] at hlt
      have hw := hsub_t 1 (by omega) (h_j0_step hj0)
      rw [hw, lineVal_add, lineVal_eq_mul_sub_slope ht_y.ne] at hlt
      nlinarith
    · intro hj1
      have hneg : (T.s.waypoint π (m + 2 - j)).1 < 0 := hR _ (by omega) le_rfl
      have hlt := hsuf.2 hneg (m + 3) (by omega) le_rfl
      have hmq : m + 3 - j = m + 2 := by omega
      rw [hb_eq, hmq] at hlt
      have hw := hsub_t (m + 2) (by omega) (h_j1_step hj1)
      rw [hw, lineVal_add, lineVal_eq_mul_sub_slope ht_y.ne] at hlt
      nlinarith

/-- Length-2 cut-slot sign conditions at gap `g` with `gapRun pl g = [t₁, t₂]`. -/
lemma len2_cut_signs {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g : Fin m)
    {t₁ t₂ : Fin (m + 3)} (ht_run : gapRun pl g = [t₁, t₂])
    (ht1_y : (T.s.steps t₁).2 < 0) (ht2_y : (T.s.steps t₂).2 < 0)
    {j : ℕ} (hj : j ≤ 2)
    (π : Equiv.Perm (Fin (m + 3))) (hπ : reconstructList σ pl g j = permList π)
    (hsimp : T.s.IsSimpleWalk π) :
    let B := slope (T.s.steps ⟨3 + (σ.val g).val, by omega⟩)
    let C := slope (T.s.steps ⟨3 + (σ.val (g + 1)).val, by omega⟩)
    let x := slope (T.s.steps t₁)
    let y := slope (T.s.steps t₂)
    let v := slope (T.s.steps t₁ + T.s.steps t₂)
    (isLeftSense T pl g j π →
      (j = 0 → x < C ∧ v < C) ∧
      (j = 1 → B < x ∧ y < C) ∧
      (j = 2 → B < y ∧ B < v)) ∧
    (isRightSense T pl g j π →
      (j = 0 → C < x ∧ C < v) ∧
      (j = 1 → x < B ∧ C < y) ∧
      (j = 2 → y < B ∧ v < B)) := by
  have hm := T.hm
  have hbd := reconstructList_boundaries hm σ pl g (by rw [ht_run]; exact hj) π hπ
  rcases hbd with ⟨h0, hpq, hc, hb, hc_eq, hb_eq, hP, hS⟩
  have hW2 : (gapRun pl g).length = 2 := by rw [ht_run]; rfl
  have hM_len : (middleList σ pl g).length = m := by
    have := middleList_length σ pl g; rw [ht_run] at this; simp at this; omega
  have ht12_y : (T.s.steps t₁ + T.s.steps t₂).2 < 0 := by simp; linarith
  have hget : ∀ k : ℕ, (hk : k < m + 3) →
      π ⟨k, hk⟩ = (reconstructList σ pl g j)[k]'(by rw [hπ, permList_length]; exact hk) := by
    intro k hk; rw [← permList_getElem π k hk]; congr 1; exact hπ.symm
  have hsuf := T.suffix_lb_ineq π h0 hsimp hpq hc hb hS
  have hpre := T.prefix_lc_ineq π h0 hsimp hpq hc hb hP
  have hstep : ∀ (r : ℕ) (hr : r < m + 3),
      T.s.waypoint π (r + 1) = T.s.waypoint π r + T.s.steps (π ⟨r, hr⟩) := fun r hr =>
    T.s.waypoint_succ π ⟨r, hr⟩
  have h0_steps : j = 0 → π ⟨1, by omega⟩ = t₂ ∧ π ⟨2, by omega⟩ = t₁ := fun hj0 => by
    constructor
    · rw [hget 1 (by omega)]; simp [reconstructList, ht_run, hj0]
    · rw [hget 2 (by omega)]; simp [reconstructList, ht_run, hj0]
  have h1_steps : j = 1 → π ⟨1, by omega⟩ = t₂ ∧ π ⟨m + 2, by omega⟩ = t₁ := fun hj1 => by
    constructor
    · rw [hget 1 (by omega)]; simp [reconstructList, ht_run, hj1]
    · rw [hget (m + 2) (by omega)]
      have h1 : (reconstructList σ pl g j)[m + 2]'(by rw [hπ, permList_length]; omega) =
          (([t₂] ++ middleList σ pl g) ++ [t₁])[m + 1]'(by simp [hM_len]) := by
        simp only [reconstructList, ht_run, hj1, show m + 2 = (m + 1) + 1 by omega,
          List.getElem_cons_succ]; rfl
      rw [h1, List.getElem_append_right (by simp [hM_len])]
      simp [hM_len]
  have h2_steps : j = 2 → π ⟨m + 1, by omega⟩ = t₂ ∧ π ⟨m + 2, by omega⟩ = t₁ := fun hj2 => by
    constructor
    · rw [hget (m + 1) (by omega)]
      have h1 : (reconstructList σ pl g j)[m + 1]'(by rw [hπ, permList_length]; omega) =
          (middleList σ pl g ++ [t₂, t₁])[m]'(by simp [hM_len]) := by
        simp only [reconstructList, ht_run, hj2, List.getElem_cons_succ]; rfl
      rw [h1, List.getElem_append_right (by simp [hM_len])]
      simp [hM_len]
    · rw [hget (m + 2) (by omega)]
      have h1 : (reconstructList σ pl g j)[m + 2]'(by rw [hπ, permList_length]; omega) =
          (middleList σ pl g ++ [t₂, t₁])[m + 1]'(by simp [hM_len]) := by
        simp only [reconstructList, ht_run, hj2, show m + 2 = (m + 1) + 1 by omega,
          List.getElem_cons_succ]; rfl
      rw [h1, List.getElem_append_right (by simp [hM_len])]
      simp [hM_len]
  constructor
  · intro hL
    refine ⟨?_, ?_, ?_⟩
    · intro hj0
      have hpos : 0 < (T.s.waypoint π (2 + ((gapRun pl g).length - j))).1 :=
        hL _ le_rfl (by omega)
      have hlt1 := hpre.1 hpos 1 le_rfl (by omega)
      have hlt2 := hpre.1 hpos 2 (by omega) (by omega)
      have h1p : 1 + ((gapRun pl g).length - j) = 3 := by omega
      rw [hc_eq, h1p] at hlt1 hlt2
      obtain ⟨hs1, hs2⟩ := h0_steps hj0
      have hw2 : T.s.waypoint π 2 = T.s.waypoint π 1 + T.s.steps t₂ := by
        have h := hstep 1 (by omega); rwa [hs1] at h
      have hw3 : T.s.waypoint π 3 = T.s.waypoint π 2 + T.s.steps t₁ := by
        have h := hstep 2 (by omega); rwa [hs2] at h
      have hw3' : T.s.waypoint π 3 = T.s.waypoint π 1 + (T.s.steps t₁ + T.s.steps t₂) := by
        rw [hw3, hw2, add_assoc, add_comm (T.s.steps t₂)]
      rw [hw3, lineVal_add, lineVal_eq_mul_sub_slope ht1_y.ne] at hlt2
      rw [hw3', lineVal_add, lineVal_eq_mul_sub_slope ht12_y.ne] at hlt1
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hj1
      have hpos1 : 0 < (T.s.waypoint π (2 + ((gapRun pl g).length - j))).1 :=
        hL _ le_rfl (by omega)
      have hpos2 : 0 < (T.s.waypoint π (m + 2 - j)).1 := hL _ (by omega) le_rfl
      have hlt1 := hpre.1 hpos1 1 le_rfl (by omega)
      have hlt2 := hsuf.1 hpos2 (m + 3) (by omega) le_rfl
      have h1p : 1 + ((gapRun pl g).length - j) = 2 := by omega
      have hmq : m + 3 - j = m + 2 := by omega
      rw [hc_eq, h1p] at hlt1
      rw [hb_eq, hmq] at hlt2
      obtain ⟨hs1, hs2⟩ := h1_steps hj1
      have hw2 : T.s.waypoint π 2 = T.s.waypoint π 1 + T.s.steps t₂ := by
        have h := hstep 1 (by omega); rwa [hs1] at h
      have hw3 : T.s.waypoint π (m + 3) = T.s.waypoint π (m + 2) + T.s.steps t₁ := by
        have h := hstep (m + 2) (by omega); rwa [hs2] at h
      rw [hw2, lineVal_add, lineVal_eq_mul_sub_slope ht2_y.ne] at hlt1
      rw [hw3, lineVal_add, lineVal_eq_mul_sub_slope ht1_y.ne] at hlt2
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hj2
      have hpos : 0 < (T.s.waypoint π (m + 2 - j)).1 := hL _ (by omega) le_rfl
      have hlt1 := hsuf.1 hpos (m + 2) (by omega) (by omega)
      have hlt2 := hsuf.1 hpos (m + 3) (by omega) le_rfl
      have hmq : m + 3 - j = m + 1 := by omega
      rw [hb_eq, hmq] at hlt1 hlt2
      obtain ⟨hs1, hs2⟩ := h2_steps hj2
      have hw2 : T.s.waypoint π (m + 2) = T.s.waypoint π (m + 1) + T.s.steps t₂ := by
        have h := hstep (m + 1) (by omega); rwa [hs1] at h
      have hw3 : T.s.waypoint π (m + 3) =
          T.s.waypoint π (m + 1) + (T.s.steps t₁ + T.s.steps t₂) := by
        have h1' : T.s.waypoint π (m + 3) = T.s.waypoint π (m + 2) + T.s.steps t₁ := by
          have h := hstep (m + 2) (by omega); rwa [hs2] at h
        rw [h1', hw2, add_assoc, add_comm (T.s.steps t₂)]
      rw [hw2, lineVal_add, lineVal_eq_mul_sub_slope ht2_y.ne] at hlt1
      rw [hw3, lineVal_add, lineVal_eq_mul_sub_slope ht12_y.ne] at hlt2
      exact ⟨by nlinarith, by nlinarith⟩
  · intro hR
    refine ⟨?_, ?_, ?_⟩
    · intro hj0
      have hneg : (T.s.waypoint π (2 + ((gapRun pl g).length - j))).1 < 0 :=
        hR _ le_rfl (by omega)
      have hlt1 := hpre.2 hneg 1 le_rfl (by omega)
      have hlt2 := hpre.2 hneg 2 (by omega) (by omega)
      have h1p : 1 + ((gapRun pl g).length - j) = 3 := by omega
      rw [hc_eq, h1p] at hlt1 hlt2
      obtain ⟨hs1, hs2⟩ := h0_steps hj0
      have hw2 : T.s.waypoint π 2 = T.s.waypoint π 1 + T.s.steps t₂ := by
        have h := hstep 1 (by omega); rwa [hs1] at h
      have hw3 : T.s.waypoint π 3 = T.s.waypoint π 2 + T.s.steps t₁ := by
        have h := hstep 2 (by omega); rwa [hs2] at h
      have hw3' : T.s.waypoint π 3 = T.s.waypoint π 1 + (T.s.steps t₁ + T.s.steps t₂) := by
        rw [hw3, hw2, add_assoc, add_comm (T.s.steps t₂)]
      rw [hw3, lineVal_add, lineVal_eq_mul_sub_slope ht1_y.ne] at hlt2
      rw [hw3', lineVal_add, lineVal_eq_mul_sub_slope ht12_y.ne] at hlt1
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hj1
      have hneg1 : (T.s.waypoint π (2 + ((gapRun pl g).length - j))).1 < 0 :=
        hR _ le_rfl (by omega)
      have hneg2 : (T.s.waypoint π (m + 2 - j)).1 < 0 := hR _ (by omega) le_rfl
      have hlt1 := hpre.2 hneg1 1 le_rfl (by omega)
      have hlt2 := hsuf.2 hneg2 (m + 3) (by omega) le_rfl
      have h1p : 1 + ((gapRun pl g).length - j) = 2 := by omega
      have hmq : m + 3 - j = m + 2 := by omega
      rw [hc_eq, h1p] at hlt1
      rw [hb_eq, hmq] at hlt2
      obtain ⟨hs1, hs2⟩ := h1_steps hj1
      have hw2 : T.s.waypoint π 2 = T.s.waypoint π 1 + T.s.steps t₂ := by
        have h := hstep 1 (by omega); rwa [hs1] at h
      have hw3 : T.s.waypoint π (m + 3) = T.s.waypoint π (m + 2) + T.s.steps t₁ := by
        have h := hstep (m + 2) (by omega); rwa [hs2] at h
      rw [hw2, lineVal_add, lineVal_eq_mul_sub_slope ht2_y.ne] at hlt1
      rw [hw3, lineVal_add, lineVal_eq_mul_sub_slope ht1_y.ne] at hlt2
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hj2
      have hneg : (T.s.waypoint π (m + 2 - j)).1 < 0 := hR _ (by omega) le_rfl
      have hlt1 := hsuf.2 hneg (m + 2) (by omega) (by omega)
      have hlt2 := hsuf.2 hneg (m + 3) (by omega) le_rfl
      have hmq : m + 3 - j = m + 1 := by omega
      rw [hb_eq, hmq] at hlt1 hlt2
      obtain ⟨hs1, hs2⟩ := h2_steps hj2
      have hw2 : T.s.waypoint π (m + 2) = T.s.waypoint π (m + 1) + T.s.steps t₂ := by
        have h := hstep (m + 1) (by omega); rwa [hs1] at h
      have hw3 : T.s.waypoint π (m + 3) =
          T.s.waypoint π (m + 1) + (T.s.steps t₁ + T.s.steps t₂) := by
        have h1' : T.s.waypoint π (m + 3) = T.s.waypoint π (m + 2) + T.s.steps t₁ := by
          have h := hstep (m + 2) (by omega); rwa [hs2] at h
        rw [h1', hw2, add_assoc, add_comm (T.s.steps t₂)]
      rw [hw2, lineVal_add, lineVal_eq_mul_sub_slope ht2_y.ne] at hlt1
      rw [hw3, lineVal_add, lineVal_eq_mul_sub_slope ht12_y.ne] at hlt2
      exact ⟨by nlinarith, by nlinarith⟩

/-- Helper: every `π ∈ fiber T σ pl` is either left-sense or right-sense at its `(g, j)`. -/
private lemma fiber_sense_dichotomy {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g : Fin m) {j : ℕ}
    (hj : j ≤ (gapRun pl g).length)
    (π : Equiv.Perm (Fin (m + 3))) (hπ : reconstructList σ pl g j = permList π)
    (hsimp : T.s.IsSimpleWalk π) :
    isLeftSense T pl g j π ∨ isRightSense T pl g j π := by
  obtain ⟨h0, hpq, hc, hb, _, _, _, _⟩ := reconstructList_boundaries T.hm σ pl g hj π hπ
  exact T.centralArc_sign_dichotomy π h0 hsimp hpq hc hb

/-- Per-placement fiber bound for distinct placements `.dist g₁ g₂ hne`. -/
lemma fiber_card_dist_le {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) :
    let r : Fin m → ℝ := fun g => slope (T.s.steps ⟨3 + (σ.val g).val, by omega⟩)
    let τ₁ := slope (T.s.steps T.t1Idx)
    let τ₂ := slope (T.s.steps T.t2Idx)
    (fiber T σ (.dist g₁ g₂ hne)).card ≤
      if (τ₁ - r g₁) * (τ₁ - r (g₁ + 1)) < 0 ∧ (τ₂ - r g₂) * (τ₂ - r (g₂ + 1)) < 0
      then 0 else 2 := by
  classical
  set pl := Placement.dist g₁ g₂ hne
  set r : Fin m → ℝ := fun g => slope (T.s.steps ⟨3 + (σ.val g).val, by omega⟩)
  set τ₁ := slope (T.s.steps T.t1Idx)
  set τ₂ := slope (T.s.steps T.t2Idx)
  have hrun1 : gapRun pl g₁ = [T.t1Idx] := by simp [pl, gapRun, hne, NormTallRise.t1Idx]
  have hrun2 : gapRun pl g₂ = [T.t2Idx] := by simp [pl, gapRun, hne.symm, NormTallRise.t2Idx]
  have hrun_other : ∀ g : Fin m, g ≠ g₁ → g ≠ g₂ → gapRun pl g = [] := fun g h1 h2 => by
    simp [pl, gapRun, h1, h2]
  have hdef1 : (τ₁ - r g₁) * (τ₁ - r (g₁ + 1)) < 0 →
      ∀ π ∈ fiber T σ pl, ∀ g j, j ≤ (gapRun pl g).length →
        reconstructList σ pl g j = permList π → g = g₁ := by
    intro hbrk π hmem g j hj hπ
    by_contra hng
    have hsimp := (Finset.mem_filter.mp hmem).2.1
    have hb := T.hrise ⟨3 + (σ.val g₁).val, by omega⟩ (by simp)
    have hc := T.hrise ⟨3 + (σ.val (g₁ + 1)).val, by omega⟩ (by simp)
    exact not_simple_of_uncut_defective_singleton T σ pl g g₁ (Ne.symm hng) hrun1 T.ht1_y
      (by simp only [NormTallRise.t1Idx]; linarith [T.ht2_y])
      (by simp only [NormTallRise.t1Idx]; linarith [T.ht2_y]) hbrk hj π hπ hsimp
  have hdef2 : (τ₂ - r g₂) * (τ₂ - r (g₂ + 1)) < 0 →
      ∀ π ∈ fiber T σ pl, ∀ g j, j ≤ (gapRun pl g).length →
        reconstructList σ pl g j = permList π → g = g₂ := by
    intro hbrk π hmem g j hj hπ
    by_contra hng
    have hsimp := (Finset.mem_filter.mp hmem).2.1
    have hb := T.hrise ⟨3 + (σ.val g₂).val, by omega⟩ (by simp)
    have hc := T.hrise ⟨3 + (σ.val (g₂ + 1)).val, by omega⟩ (by simp)
    exact not_simple_of_uncut_defective_singleton T σ pl g g₂ (Ne.symm hng) hrun2 T.ht2_y
      (by simp only [NormTallRise.t2Idx]; linarith [T.ht1_y])
      (by simp only [NormTallRise.t2Idx]; linarith [T.ht1_y]) hbrk hj π hπ hsimp
  by_cases hboth : (τ₁ - r g₁) * (τ₁ - r (g₁ + 1)) < 0 ∧ (τ₂ - r g₂) * (τ₂ - r (g₂ + 1)) < 0
  · simp only [hboth, and_self, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro π hmem
    obtain ⟨_, g, j, hj, hπ⟩ := (Finset.mem_filter.mp hmem).2
    have h1 := hdef1 hboth.1 π hmem g j hj hπ
    have h2 := hdef2 hboth.2 π hmem g j hj hπ
    exact hne (h1.symm.trans h2)
  · simp only [hboth, ↓reduceIte]
    have hsingle_gap_le : ∀ (g₀ : Fin m), (gapRun pl g₀).length = 1 →
        (∀ π ∈ fiber T σ pl, ∃ j ≤ 1, reconstructList σ pl g₀ j = permList π) →
        (fiber T σ pl).card ≤ 2 := fun g₀ _ hall => by
      let F0 := (fiber T σ pl).filter fun π => reconstructList σ pl g₀ 0 = permList π
      let F1 := (fiber T σ pl).filter fun π => reconstructList σ pl g₀ 1 = permList π
      have hcov : fiber T σ pl ⊆ F0 ∪ F1 := by
        intro π hmem
        obtain ⟨j, hj, hπ⟩ := hall π hmem
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hπ⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hπ⟩)
      have hF0 : F0.card ≤ 1 := Finset.card_le_one.mpr fun π₁ h1 π₂ h2 =>
        permList_injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hF1 : F1.card ≤ 1 := Finset.card_le_one.mpr fun π₁ h1 π₂ h2 =>
        permList_injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc (fiber T σ pl).card ≤ (F0 ∪ F1).card := Finset.card_le_card hcov
        _ ≤ F0.card + F1.card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    by_cases hd1 : (τ₁ - r g₁) * (τ₁ - r (g₁ + 1)) < 0
    · refine hsingle_gap_le g₁ (by rw [hrun1]; rfl) fun π hmem => ?_
      obtain ⟨_, g, j, hj, hπ⟩ := (Finset.mem_filter.mp hmem).2
      have hg := hdef1 hd1 π hmem g j hj hπ
      subst hg; rw [hrun1] at hj; exact ⟨j, by simpa using hj, hπ⟩
    · by_cases hd2 : (τ₂ - r g₂) * (τ₂ - r (g₂ + 1)) < 0
      · refine hsingle_gap_le g₂ (by rw [hrun2]; rfl) fun π hmem => ?_
        obtain ⟨_, g, j, hj, hπ⟩ := (Finset.mem_filter.mp hmem).2
        have hg := hdef2 hd2 π hmem g j hj hπ
        subst hg; rw [hrun2] at hj; exact ⟨j, by simpa using hj, hπ⟩
      · let FL := (fiber T σ pl).filter fun π =>
          ∃ g j, j ≤ (gapRun pl g).length ∧ reconstructList σ pl g j = permList π ∧
            isLeftSense T pl g j π
        let FR := (fiber T σ pl).filter fun π =>
          ∃ g j, j ≤ (gapRun pl g).length ∧ reconstructList σ pl g j = permList π ∧
            isRightSense T pl g j π
        have hcov : fiber T σ pl ⊆ FL ∪ FR := by
          intro π hmem
          obtain ⟨hsimp, g, j, hj, hπ⟩ := (Finset.mem_filter.mp hmem).2
          rcases fiber_sense_dichotomy T σ pl g hj π hπ hsimp with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, g, j, hj, hπ, hL⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, g, j, hj, hπ, hR⟩)
        have hFL : FL.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro π₁ h1 π₂ h2
          obtain ⟨h1f, ga, j₁, hj₁, hπ₁, hL1⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2f, gb, j₂, hj₂, hπ₂, hL2⟩ := Finset.mem_filter.mp h2
          have hsimp1 := (Finset.mem_filter.mp h1f).2.1
          have hsimp2 := (Finset.mem_filter.mp h2f).2.1
          have hgeq : ga = gb :=
            unique_gap_of_same_sense T σ pl ga gb hj₁ hj₂ π₁ π₂ hπ₁ hπ₂ (Or.inl ⟨hL1, hL2⟩)
          subst hgeq
          by_cases hg1 : ga = g₁
          · rw [hg1] at hj₁ hj₂ hπ₁ hπ₂ hL1 hL2
            rw [hrun1] at hj₁ hj₂; simp only [List.length_singleton] at hj₁ hj₂
            have hs1 := (singleton_cut_signs T σ pl g₁ hrun1 T.ht1_y hj₁ π₁ hπ₁ hsimp1).1 hL1
            have hs2 := (singleton_cut_signs T σ pl g₁ hrun1 T.ht1_y hj₂ π₂ hπ₂ hsimp2).1 hL2
            have hjeq : j₁ = j₂ := by
              by_contra hne_j
              by_cases h01 : j₁ = 0
              · have h02 : j₂ = 1 := by omega
                have ha := hs1.1 h01; have hb := hs2.2 h02
                exact hd1 (mul_neg_of_pos_of_neg (by linarith) (by linarith))
              · have h01' : j₁ = 1 := by omega
                have h02 : j₂ = 0 := by omega
                have ha := hs1.2 h01'; have hb := hs2.1 h02
                exact hd1 (mul_neg_of_pos_of_neg (by linarith) (by linarith))
            subst hjeq; exact permList_injective (hπ₁.symm.trans hπ₂)
          · by_cases hg2 : ga = g₂
            · rw [hg2] at hj₁ hj₂ hπ₁ hπ₂ hL1 hL2
              rw [hrun2] at hj₁ hj₂; simp only [List.length_singleton] at hj₁ hj₂
              have hs1 := (singleton_cut_signs T σ pl g₂ hrun2 T.ht2_y hj₁ π₁ hπ₁ hsimp1).1 hL1
              have hs2 := (singleton_cut_signs T σ pl g₂ hrun2 T.ht2_y hj₂ π₂ hπ₂ hsimp2).1 hL2
              have hjeq : j₁ = j₂ := by
                by_contra hne_j
                by_cases h01 : j₁ = 0
                · have h02 : j₂ = 1 := by omega
                  have ha := hs1.1 h01; have hb := hs2.2 h02
                  exact hd2 (mul_neg_of_pos_of_neg (by linarith) (by linarith))
                · have h01' : j₁ = 1 := by omega
                  have h02 : j₂ = 0 := by omega
                  have ha := hs1.2 h01'; have hb := hs2.1 h02
                  exact hd2 (mul_neg_of_pos_of_neg (by linarith) (by linarith))
              subst hjeq; exact permList_injective (hπ₁.symm.trans hπ₂)
            · rw [hrun_other ga hg1 hg2] at hj₁ hj₂
              simp only [List.length_nil, Nat.le_zero] at hj₁ hj₂
              subst hj₁; subst hj₂
              exact permList_injective (hπ₁.symm.trans hπ₂)
        have hFR : FR.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro π₁ h1 π₂ h2
          obtain ⟨h1f, ga, j₁, hj₁, hπ₁, hR1⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2f, gb, j₂, hj₂, hπ₂, hR2⟩ := Finset.mem_filter.mp h2
          have hsimp1 := (Finset.mem_filter.mp h1f).2.1
          have hsimp2 := (Finset.mem_filter.mp h2f).2.1
          have hgeq : ga = gb :=
            unique_gap_of_same_sense T σ pl ga gb hj₁ hj₂ π₁ π₂ hπ₁ hπ₂ (Or.inr ⟨hR1, hR2⟩)
          subst hgeq
          by_cases hg1 : ga = g₁
          · rw [hg1] at hj₁ hj₂ hπ₁ hπ₂ hR1 hR2
            rw [hrun1] at hj₁ hj₂; simp only [List.length_singleton] at hj₁ hj₂
            have hs1 := (singleton_cut_signs T σ pl g₁ hrun1 T.ht1_y hj₁ π₁ hπ₁ hsimp1).2 hR1
            have hs2 := (singleton_cut_signs T σ pl g₁ hrun1 T.ht1_y hj₂ π₂ hπ₂ hsimp2).2 hR2
            have hjeq : j₁ = j₂ := by
              by_contra hne_j
              by_cases h01 : j₁ = 0
              · have h02 : j₂ = 1 := by omega
                have ha := hs1.1 h01; have hb := hs2.2 h02
                exact hd1 (mul_neg_of_neg_of_pos (by linarith) (by linarith))
              · have h01' : j₁ = 1 := by omega
                have h02 : j₂ = 0 := by omega
                have ha := hs1.2 h01'; have hb := hs2.1 h02
                exact hd1 (mul_neg_of_neg_of_pos (by linarith) (by linarith))
            subst hjeq; exact permList_injective (hπ₁.symm.trans hπ₂)
          · by_cases hg2 : ga = g₂
            · rw [hg2] at hj₁ hj₂ hπ₁ hπ₂ hR1 hR2
              rw [hrun2] at hj₁ hj₂; simp only [List.length_singleton] at hj₁ hj₂
              have hs1 := (singleton_cut_signs T σ pl g₂ hrun2 T.ht2_y hj₁ π₁ hπ₁ hsimp1).2 hR1
              have hs2 := (singleton_cut_signs T σ pl g₂ hrun2 T.ht2_y hj₂ π₂ hπ₂ hsimp2).2 hR2
              have hjeq : j₁ = j₂ := by
                by_contra hne_j
                by_cases h01 : j₁ = 0
                · have h02 : j₂ = 1 := by omega
                  have ha := hs1.1 h01; have hb := hs2.2 h02
                  exact hd2 (mul_neg_of_neg_of_pos (by linarith) (by linarith))
                · have h01' : j₁ = 1 := by omega
                  have h02 : j₂ = 0 := by omega
                  have ha := hs1.2 h01'; have hb := hs2.1 h02
                  exact hd2 (mul_neg_of_neg_of_pos (by linarith) (by linarith))
              subst hjeq; exact permList_injective (hπ₁.symm.trans hπ₂)
            · rw [hrun_other ga hg1 hg2] at hj₁ hj₂
              simp only [List.length_nil, Nat.le_zero] at hj₁ hj₂
              subst hj₁; subst hj₂
              exact permList_injective (hπ₁.symm.trans hπ₂)
        calc (fiber T σ pl).card ≤ (FL ∪ FR).card := Finset.card_le_card hcov
          _ ≤ FL.card + FR.card := Finset.card_union_le _ _
          _ ≤ 2 := by omega

/-- Unified per-placement fiber bound for together placements (both `.tog12` and `.tog21`). -/
lemma fiber_card_tog_le {m : ℕ} [NeZero m] (T : NormTallRise m)
    (σ : ResOrder m) (pl : Placement m) (g₀ : Fin m)
    {t₁ t₂ : Fin (m + 3)} (ht_run : gapRun pl g₀ = [t₁, t₂])
    (ht_other : ∀ g : Fin m, g ≠ g₀ → gapRun pl g = [])
    (ht12 : (t₁ = T.t1Idx ∧ t₂ = T.t2Idx) ∨ (t₁ = T.t2Idx ∧ t₂ = T.t1Idx)) :
    (fiber T σ pl).card ≤
      runBound
        (slope (T.s.steps ⟨3 + (σ.val g₀).val, by omega⟩))
        (slope (T.s.steps ⟨3 + (σ.val (g₀ + 1)).val, by omega⟩))
        (slope (T.s.steps t₁)) (slope (T.s.steps t₂))
        (slope (T.s.steps t₁ + T.s.steps t₂)) := by
  classical
  set B := slope (T.s.steps ⟨3 + (σ.val g₀).val, by omega⟩)
  set C := slope (T.s.steps ⟨3 + (σ.val (g₀ + 1)).val, by omega⟩)
  set x := slope (T.s.steps t₁)
  set y := slope (T.s.steps t₂)
  set v := slope (T.s.steps t₁ + T.s.steps t₂)
  have ht1_y : (T.s.steps t₁).2 < 0 := by
    rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.ht1_y
    · exact T.ht2_y
  have ht2_y : (T.s.steps t₂).2 < 0 := by
    rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.ht2_y
    · exact T.ht1_y
  unfold runBound
  by_cases hemb : isEmbedded B C x y v
  · simp only [hemb, ↓reduceIte]
    let FL := (fiber T σ pl).filter fun π =>
      ∃ g j, j ≤ (gapRun pl g).length ∧ reconstructList σ pl g j = permList π ∧
        isLeftSense T pl g j π
    let FR := (fiber T σ pl).filter fun π =>
      ∃ g j, j ≤ (gapRun pl g).length ∧ reconstructList σ pl g j = permList π ∧
        isRightSense T pl g j π
    have hcov : fiber T σ pl ⊆ FL ∪ FR := by
      intro π hmem
      obtain ⟨hsimp, g, j, hj, hπ⟩ := (Finset.mem_filter.mp hmem).2
      rcases fiber_sense_dichotomy T σ pl g hj π hπ hsimp with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, g, j, hj, hπ, hL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, g, j, hj, hπ, hR⟩)
    have hFL : FL.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro π₁ h1 π₂ h2
      obtain ⟨h1f, ga, j₁, hj₁, hπ₁, hL1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2f, gb, j₂, hj₂, hπ₂, hL2⟩ := Finset.mem_filter.mp h2
      have hsimp1 := (Finset.mem_filter.mp h1f).2.1
      have hsimp2 := (Finset.mem_filter.mp h2f).2.1
      have hgeq : ga = gb :=
        unique_gap_of_same_sense T σ pl ga gb hj₁ hj₂ π₁ π₂ hπ₁ hπ₂ (Or.inl ⟨hL1, hL2⟩)
      subst hgeq
      by_cases hga : ga = g₀
      · rw [hga] at hj₁ hj₂ hπ₁ hπ₂ hL1 hL2
        rw [ht_run] at hj₁ hj₂; simp only [List.length_cons, List.length_nil] at hj₁ hj₂
        have hs1 := (len2_cut_signs T σ pl g₀ ht_run ht1_y ht2_y hj₁ π₁ hπ₁ hsimp1).1 hL1
        have hs2 := (len2_cut_signs T σ pl g₀ ht_run ht1_y ht2_y hj₂ π₂ hπ₂ hsimp2).1 hL2
        have hjeq : j₁ = j₂ := by
          rcases hemb with ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩
          · have hj1_eq : j₁ = 2 := by
              by_contra hne2
              by_cases h0 : j₁ = 0
              · linarith [(hs1.1 h0).2]
              · have h1'' : j₁ = 1 := by omega
                linarith [(hs1.2.1 h1'').2]
            have hj2_eq : j₂ = 2 := by
              by_contra hne2
              by_cases h0 : j₂ = 0
              · linarith [(hs2.1 h0).2]
              · have h1'' : j₂ = 1 := by omega
                linarith [(hs2.2.1 h1'').2]
            omega
          · have hj1_eq : j₁ = 0 := by
              by_contra hne0
              by_cases h1'' : j₁ = 1
              · linarith [(hs1.2.1 h1'').1]
              · have h2'' : j₁ = 2 := by omega
                linarith [(hs1.2.2 h2'').2]
            have hj2_eq : j₂ = 0 := by
              by_contra hne0
              by_cases h1'' : j₂ = 1
              · linarith [(hs2.2.1 h1'').1]
              · have h2'' : j₂ = 2 := by omega
                linarith [(hs2.2.2 h2'').2]
            omega
        subst hjeq; exact permList_injective (hπ₁.symm.trans hπ₂)
      · rw [ht_other ga hga] at hj₁ hj₂
        simp only [List.length_nil, Nat.le_zero] at hj₁ hj₂
        subst hj₁; subst hj₂; exact permList_injective (hπ₁.symm.trans hπ₂)
    have hFR : FR.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro π₁ h1 π₂ h2
      obtain ⟨h1f, ga, j₁, hj₁, hπ₁, hR1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2f, gb, j₂, hj₂, hπ₂, hR2⟩ := Finset.mem_filter.mp h2
      have hsimp1 := (Finset.mem_filter.mp h1f).2.1
      have hsimp2 := (Finset.mem_filter.mp h2f).2.1
      have hgeq : ga = gb :=
        unique_gap_of_same_sense T σ pl ga gb hj₁ hj₂ π₁ π₂ hπ₁ hπ₂ (Or.inr ⟨hR1, hR2⟩)
      subst hgeq
      by_cases hga : ga = g₀
      · rw [hga] at hj₁ hj₂ hπ₁ hπ₂ hR1 hR2
        rw [ht_run] at hj₁ hj₂; simp only [List.length_cons, List.length_nil] at hj₁ hj₂
        have hs1 := (len2_cut_signs T σ pl g₀ ht_run ht1_y ht2_y hj₁ π₁ hπ₁ hsimp1).2 hR1
        have hs2 := (len2_cut_signs T σ pl g₀ ht_run ht1_y ht2_y hj₂ π₂ hπ₂ hsimp2).2 hR2
        have hjeq : j₁ = j₂ := by
          rcases hemb with ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩
          · have hj1_eq : j₁ = 0 := by
              by_contra hne0
              by_cases h1'' : j₁ = 1
              · linarith [(hs1.2.1 h1'').1]
              · have h2'' : j₁ = 2 := by omega
                linarith [(hs1.2.2 h2'').2]
            have hj2_eq : j₂ = 0 := by
              by_contra hne0
              by_cases h1'' : j₂ = 1
              · linarith [(hs2.2.1 h1'').1]
              · have h2'' : j₂ = 2 := by omega
                linarith [(hs2.2.2 h2'').2]
            omega
          · have hj1_eq : j₁ = 2 := by
              by_contra hne2
              by_cases h0 : j₁ = 0
              · linarith [(hs1.1 h0).2]
              · have h1'' : j₁ = 1 := by omega
                linarith [(hs1.2.1 h1'').2]
            have hj2_eq : j₂ = 2 := by
              by_contra hne2
              by_cases h0 : j₂ = 0
              · linarith [(hs2.1 h0).2]
              · have h1'' : j₂ = 1 := by omega
                linarith [(hs2.2.1 h1'').2]
            omega
        subst hjeq; exact permList_injective (hπ₁.symm.trans hπ₂)
      · rw [ht_other ga hga] at hj₁ hj₂
        simp only [List.length_nil, Nat.le_zero] at hj₁ hj₂
        subst hj₁; subst hj₂; exact permList_injective (hπ₁.symm.trans hπ₂)
    calc (fiber T σ pl).card ≤ (FL ∪ FR).card := Finset.card_le_card hcov
      _ ≤ FL.card + FR.card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  · simp only [hemb, ↓reduceIte]
    let F0 := (fiber T σ pl).filter fun π => reconstructList σ pl g₀ 0 = permList π
    let F1 := (fiber T σ pl).filter fun π => reconstructList σ pl g₀ 1 = permList π
    let F2 := (fiber T σ pl).filter fun π => reconstructList σ pl g₀ 2 = permList π
    have hcov : fiber T σ pl ⊆ F0 ∪ (F1 ∪ F2) := by
      intro π hmem
      obtain ⟨hsimp, g, j, hj, hπ⟩ := (Finset.mem_filter.mp hmem).2
      have hgeq : g = g₀ := by
        by_contra hng
        exact not_simple_of_uncut_nonEmbedded_len2 T σ pl g g₀ (Ne.symm hng) ht_run ht12 hemb
          hj π hπ hsimp
      subst hgeq
      rw [ht_run] at hj; simp only [List.length_cons, List.length_nil] at hj
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hπ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hπ⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hπ⟩))
    have hF0 : F0.card ≤ if 0 < (x - C) * (v - C) then 1 else 0 := by
      split_ifs with hcond
      · rw [Finset.card_le_one]
        intro π₁ h1 π₂ h2
        exact permList_injective
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro π h1
        have hsimp := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        have hπ := (Finset.mem_filter.mp h1).2
        have hs := len2_cut_signs T σ pl g₀ ht_run ht1_y ht2_y (by omega) π hπ hsimp
        rcases fiber_sense_dichotomy T σ pl g₀ (by rw [ht_run]; simp) π hπ hsimp with hL | hR
        · obtain ⟨h1', h2'⟩ := (hs.1 hL).1 rfl
          exact hcond (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        · obtain ⟨h1', h2'⟩ := (hs.2 hR).1 rfl
          exact hcond (mul_pos (by linarith) (by linarith))
    have hF1 : F1.card ≤ if (x - B) * (y - C) < 0 then 1 else 0 := by
      split_ifs with hcond
      · rw [Finset.card_le_one]
        intro π₁ h1 π₂ h2
        exact permList_injective
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro π h1
        have hsimp := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        have hπ := (Finset.mem_filter.mp h1).2
        have hs := len2_cut_signs T σ pl g₀ ht_run ht1_y ht2_y (by omega) π hπ hsimp
        rcases fiber_sense_dichotomy T σ pl g₀ (by rw [ht_run]; simp) π hπ hsimp with hL | hR
        · obtain ⟨h1', h2'⟩ := (hs.1 hL).2.1 rfl
          exact hcond (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        · obtain ⟨h1', h2'⟩ := (hs.2 hR).2.1 rfl
          exact hcond (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    have hF2 : F2.card ≤ if 0 < (v - B) * (y - B) then 1 else 0 := by
      split_ifs with hcond
      · rw [Finset.card_le_one]
        intro π₁ h1 π₂ h2
        exact permList_injective
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro π h1
        have hsimp := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        have hπ := (Finset.mem_filter.mp h1).2
        have hs := len2_cut_signs T σ pl g₀ ht_run ht1_y ht2_y (by omega) π hπ hsimp
        rcases fiber_sense_dichotomy T σ pl g₀ (by rw [ht_run]; simp) π hπ hsimp with hL | hR
        · obtain ⟨h1', h2'⟩ := (hs.1 hL).2.2 rfl
          exact hcond (mul_pos (by linarith) (by linarith))
        · obtain ⟨h1', h2'⟩ := (hs.2 hR).2.2 rfl
          exact hcond (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    unfold kBound
    calc (fiber T σ pl).card ≤ (F0 ∪ (F1 ∪ F2)).card := Finset.card_le_card hcov
      _ ≤ F0.card + (F1 ∪ F2).card := Finset.card_union_le _ _
      _ ≤ F0.card + (F1.card + F2.card) := by gcongr; exact Finset.card_union_le _ _
      _ ≤ _ := by omega

/-! ### Section 6: Final Assembly (`treatProb_le_of_normTallRise`) -/

/-- For a fixed rising cyclic order `σ`, the total number of rooted simple walks across all
placements of `{t₁, t₂}` is at most `2 * m * (m + 1)`. -/
lemma sum_fiber_over_placements_le {m : ℕ} [NeZero m] (T : NormTallRise m) (σ : ResOrder m) :
    (∑ g : Fin m, ((fiber T σ (.tog12 g)).card + (fiber T σ (.tog21 g)).card)) +
      (∑ g₁ : Fin m, ∑ g₂ ∈ Finset.univ.erase g₁,
        if h : g₁ ≠ g₂ then (fiber T σ (.dist g₁ g₂ h)).card else 0) ≤
      2 * m * (m + 1) := by
  classical
  let r : Fin m → ℝ := fun g => slope (T.s.steps ⟨3 + (σ.val g).val, by omega⟩)
  let s₁ := slope (T.s.steps T.t1Idx)
  let s₂ := slope (T.s.steps T.t2Idx)
  let v := slope (T.s.steps T.t1Idx + T.s.steps T.t2Idx)
  let A₁ : Finset (Fin m) := Finset.univ.filter fun g => (s₁ - r g) * (s₁ - r (g + 1)) < 0
  let A₂ : Finset (Fin m) := Finset.univ.filter fun g => (s₂ - r g) * (s₂ - r (g + 1)) < 0
  have hne1 : ∀ g : Fin m, r g ≠ s₁ := fun g =>
    T.hdist _ _ (fun h => by
      have := congrArg Fin.val h; simp only [NormTallRise.t1Idx] at this; omega)
  have hne2 : ∀ g : Fin m, r g ≠ s₂ := fun g =>
    T.hdist _ _ (fun h => by
      have := congrArg Fin.val h; simp only [NormTallRise.t2Idx] at this; omega)
  have hrise_slope : ∀ j : Fin (m + 3), 3 ≤ j.val →
      r (σ.val.symm ⟨j.val - 3, by omega⟩) = slope (T.s.steps j) := fun j hj3 => by
    have hfin : (⟨3 + (σ.val (σ.val.symm ⟨j.val - 3, by omega⟩)).val, by omega⟩ : Fin (m + 3)) =
        j := by
      apply Fin.ext; simp only [Equiv.apply_symm_apply]; omega
    simp only [r, hfin]
  have hlo1 : ∃ g : Fin m, r g < s₁ := by
    obtain ⟨j, hj3, hlt⟩ := T.ht1_lo
    exact ⟨σ.val.symm ⟨j.val - 3, by omega⟩, by rw [hrise_slope j hj3]; exact hlt⟩
  have hhi1 : ∃ g : Fin m, s₁ < r g := by
    obtain ⟨j, hj3, hgt⟩ := T.ht1_hi
    exact ⟨σ.val.symm ⟨j.val - 3, by omega⟩, by rw [hrise_slope j hj3]; exact hgt⟩
  have hlo2 : ∃ g : Fin m, r g < s₂ := by
    obtain ⟨j, hj3, hlt⟩ := T.ht2_lo
    exact ⟨σ.val.symm ⟨j.val - 3, by omega⟩, by rw [hrise_slope j hj3]; exact hlt⟩
  have hhi2 : ∃ g : Fin m, s₂ < r g := by
    obtain ⟨j, hj3, hgt⟩ := T.ht2_hi
    exact ⟨σ.val.symm ⟨j.val - 3, by omega⟩, by rw [hrise_slope j hj3]; exact hgt⟩
  have hA1 : 2 ≤ A₁.card := card_bracketGaps_ge_two r s₁ hne1 hlo1 hhi1
  have hA2 : 2 ≤ A₂.card := card_bracketGaps_ge_two r s₂ hne2 hlo2 hhi2
  refine sum_placements_le_two_mul A₁ A₂ hA1 hA2
    (fun g => (fiber T σ (.tog12 g)).card)
    (fun g => (fiber T σ (.tog21 g)).card)
    (fun g₁ g₂ => if h : g₁ ≠ g₂ then (fiber T σ (.dist g₁ g₂ h)).card else 0) ?_ ?_
  · intro g
    have h1 : (fiber T σ (.tog12 g)).card ≤ runBound (r g) (r (g + 1)) s₁ s₂ v :=
      fiber_card_tog_le T σ (.tog12 g) g (t₁ := T.t1Idx) (t₂ := T.t2Idx)
        (by simp [gapRun, NormTallRise.t1Idx, NormTallRise.t2Idx])
        (fun g' h' => by simp [gapRun, h']) (Or.inl ⟨rfl, rfl⟩)
    have h2 : (fiber T σ (.tog21 g)).card ≤ runBound (r g) (r (g + 1)) s₂ s₁ v := by
      have h2' := fiber_card_tog_le T σ (.tog21 g) g (t₁ := T.t2Idx) (t₂ := T.t1Idx)
        (by simp [gapRun, NormTallRise.t1Idx, NormTallRise.t2Idx])
        (fun g' h' => by simp [gapRun, h']) (Or.inr ⟨rfl, rfl⟩)
      rw [add_comm (T.s.steps T.t2Idx)] at h2'
      exact h2'
    have hsurp : runBound (r g) (r (g + 1)) s₁ s₂ v + runBound (r g) (r (g + 1)) s₂ s₁ v ≤
        4 + bracketCount (r g) (r (g + 1)) s₁ s₂ :=
      length2_pair_surplus_le T.sum_slope_between
        (hne1 g) (T.hsum_ne _ (by simp)) (hne2 g)
        (hne1 (g + 1)) (T.hsum_ne _ (by simp)) (hne2 (g + 1))
    have hbrk : bracketCount (r g) (r (g + 1)) s₁ s₂ =
        (if g ∈ A₁ then 1 else 0) + (if g ∈ A₂ then 1 else 0) := by
      simp [bracketCount, A₁, A₂]
    omega
  · intro g₁ g₂ hne
    have h := fiber_card_dist_le T σ g₁ g₂ hne
    dsimp only at h
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    split_ifs at h ⊢ with hc₁ hc₂ hc₃
    · exact h
    · exact absurd (by simpa [A₁, A₂, r, s₁, s₂] using hc₁) hc₂
    · exact absurd (by simpa [A₁, A₂, r, s₁, s₂] using hc₃) hc₁
    · exact h

/-- **Main Normalized Theorem**: Every normalized generic tall-rise depth-3 step list of length
`m + 3` (`m ≥ 2`) satisfies `T.s.treatProb ≤ 2 / ((m + 3 : ℕ) - 1)`. -/
theorem treatProb_le_of_normTallRise {m : ℕ} [NeZero m] (T : NormTallRise m) :
    T.s.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
  classical
  have hm := T.hm
  let Sroot : Finset (Equiv.Perm (Fin (m + 3))) :=
    Finset.univ.filter fun π => T.s.IsSimpleWalk π ∧ π ⟨0, by omega⟩ = ⟨0, by omega⟩
  let allPl : ResOrder m → Finset (Equiv.Perm (Fin (m + 3))) := fun σ =>
    (Finset.univ.biUnion fun g : Fin m => fiber T σ (.tog12 g) ∪ fiber T σ (.tog21 g)) ∪
    (Finset.univ.biUnion fun g₁ : Fin m =>
      (Finset.univ.erase g₁).biUnion fun g₂ =>
        if h : g₁ ≠ g₂ then fiber T σ (.dist g₁ g₂ h) else ∅)
  have hSroot_sub : Sroot ⊆ Finset.univ.biUnion allPl := by
    intro π hmem
    obtain ⟨hsimp, h0⟩ := (Finset.mem_filter.mp hmem).2
    obtain ⟨σ, pl, g, j, hj, hπ⟩ := exists_reconstruct_eq_permList hm π h0
    have hfib : π ∈ fiber T σ pl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, g, j, hj, hπ⟩
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, ?_⟩
    cases pl with
    | tog12 g₀ =>
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨g₀, Finset.mem_univ _, Finset.mem_union_left _ hfib⟩)
    | tog21 g₀ =>
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨g₀, Finset.mem_univ _, Finset.mem_union_right _ hfib⟩)
    | dist g₁ g₂ hne =>
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g₁, Finset.mem_univ _, ?_⟩)
      refine Finset.mem_biUnion.mpr ⟨g₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, ?_⟩
      simpa [hne] using hfib
  have hallPl_le : ∀ σ : ResOrder m, (allPl σ).card ≤ 2 * m * (m + 1) := fun σ => by
    calc (allPl σ).card
        ≤ (Finset.univ.biUnion fun g : Fin m => fiber T σ (.tog12 g) ∪ fiber T σ (.tog21 g)).card +
          (Finset.univ.biUnion fun g₁ : Fin m =>
            (Finset.univ.erase g₁).biUnion fun g₂ =>
              if h : g₁ ≠ g₂ then fiber T σ (.dist g₁ g₂ h) else ∅).card :=
          Finset.card_union_le _ _
      _ ≤ (∑ g : Fin m, (fiber T σ (.tog12 g) ∪ fiber T σ (.tog21 g)).card) +
          (∑ g₁ : Fin m, ((Finset.univ.erase g₁).biUnion fun g₂ =>
            if h : g₁ ≠ g₂ then fiber T σ (.dist g₁ g₂ h) else ∅).card) := by
          gcongr <;> exact Finset.card_biUnion_le
      _ ≤ (∑ g : Fin m, ((fiber T σ (.tog12 g)).card + (fiber T σ (.tog21 g)).card)) +
          (∑ g₁ : Fin m, ∑ g₂ ∈ Finset.univ.erase g₁,
            (if h : g₁ ≠ g₂ then fiber T σ (.dist g₁ g₂ h) else ∅).card) := by
          gcongr
          · exact Finset.card_union_le _ _
          · exact Finset.card_biUnion_le
      _ = (∑ g : Fin m, ((fiber T σ (.tog12 g)).card + (fiber T σ (.tog21 g)).card)) +
          (∑ g₁ : Fin m, ∑ g₂ ∈ Finset.univ.erase g₁,
            if h : g₁ ≠ g₂ then (fiber T σ (.dist g₁ g₂ h)).card else 0) := by
          congr 1; refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
          split_ifs <;> simp
      _ ≤ 2 * m * (m + 1) := sum_fiber_over_placements_le T σ
  have hSroot_card : Sroot.card ≤ 2 * (m + 1).factorial := by
    calc Sroot.card
        ≤ (Finset.univ.biUnion allPl).card := Finset.card_le_card hSroot_sub
      _ ≤ ∑ σ : ResOrder m, (allPl σ).card := Finset.card_biUnion_le
      _ ≤ ∑ _σ : ResOrder m, (2 * m * (m + 1)) := Finset.sum_le_sum fun σ _ => hallPl_le σ
      _ = Fintype.card (ResOrder m) * (2 * m * (m + 1)) := by simp
      _ = (m - 1).factorial * (2 * m * (m + 1)) := by rw [card_resOrder]
      _ = 2 * (m + 1).factorial := by
          have hm1 : (m + 1).factorial = (m + 1) * (m * (m - 1).factorial) := by
            cases m with
            | zero => omega
            | succ k => simp [Nat.factorial_succ]
          rw [hm1]; ring
  let Sall : Finset (Equiv.Perm (Fin (m + 3))) :=
    Finset.univ.filter fun π => T.s.IsSimpleWalk π
  have hshift_simp : ∀ (π : Equiv.Perm (Fin (m + 3))) (k : ℕ),
      T.s.IsSimpleWalk (π * (cyclicShift (m + 3)) ^ k) ↔ T.s.IsSimpleWalk π := by
    intro π k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, T.s.isSimpleWalk_comp_cyclicShift, ih]
  have hshift_apply : ∀ (k : ℕ) (i : Fin (m + 3)),
      ((cyclicShift (m + 3)) ^ k) i = i + Fin.ofNat (m + 3) k := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ, Equiv.Perm.mul_apply, cyclicShift_apply, ih (i + 1)]
      rw [Fin.ofNat_eq_cast, Fin.ofNat_eq_cast, add_assoc]
      congr 1; apply Fin.ext
      simp [Fin.val_add, Fin.val_natCast, Nat.add_comm, Nat.add_mod]
  have hSall_eq : Sall.card = (m + 3) * Sroot.card := by
    have hbij : Sall.card = (Sroot ×ˢ (Finset.univ : Finset (Fin (m + 3)))).card := by
      refine Finset.card_bij (fun π _ =>
        let k : Fin (m + 3) := π.symm ⟨0, by omega⟩
        (π * (cyclicShift (m + 3)) ^ k.val, k)) ?_ ?_ ?_
      · intro π hπ
        have hsimp := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_univ _⟩
        · exact (hshift_simp π _).mpr hsimp
        · simp only [Equiv.Perm.mul_apply, hshift_apply]
          have hfin : Fin.ofNat (m + 3) (π.symm ⟨0, by omega⟩).val = π.symm ⟨0, by omega⟩ :=
            Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (π.symm _).isLt])
          rw [hfin, show (⟨0, by omega⟩ : Fin (m + 3)) = 0 from rfl, zero_add,
            Equiv.apply_symm_apply]
      · intro π₁ _ π₂ _ heq
        have hk : π₁.symm ⟨0, by omega⟩ = π₂.symm ⟨0, by omega⟩ := congrArg Prod.snd heq
        have hm' : π₁ * (cyclicShift (m + 3)) ^ (π₁.symm ⟨0, by omega⟩).val =
            π₂ * (cyclicShift (m + 3)) ^ (π₂.symm ⟨0, by omega⟩).val := congrArg Prod.fst heq
        rw [hk] at hm'
        exact mul_right_cancel hm'
      · intro ⟨π, k⟩ hpk
        have hmem := (Finset.mem_product.mp hpk).1
        obtain ⟨hsimp, h0⟩ := (Finset.mem_filter.mp hmem).2
        dsimp only at hsimp h0
        let k' : Fin (m + 3) := -k
        refine ⟨π * (cyclicShift (m + 3)) ^ k'.val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hshift_simp π k'.val).mpr hsimp⟩, ?_⟩
        have hsymm : (π * (cyclicShift (m + 3)) ^ k'.val).symm ⟨0, by omega⟩ = k := by
          apply (π * (cyclicShift (m + 3)) ^ k'.val).injective
          rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, hshift_apply]
          have hfin : Fin.ofNat (m + 3) k'.val = k' :=
            Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt k'.isLt])
          rw [hfin, show k + k' = 0 from add_neg_cancel k,
            show (0 : Fin (m + 3)) = ⟨0, by omega⟩ from rfl, h0]
        ext1
        · dsimp only
          rw [hsymm, mul_assoc, ← pow_add]
          have hpow : (cyclicShift (m + 3)) ^ (k'.val + k.val) = 1 := by
            ext i
            rw [hshift_apply, Equiv.Perm.one_apply]
            have hsum : Fin.ofNat (m + 3) (k'.val + k.val) = 0 := by
              have : Fin.ofNat (m + 3) (k'.val + k.val) = k' + k := by
                apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
              rw [this]; exact neg_add_cancel k
            rw [hsum, add_zero]
          rw [hpow, mul_one]
        · exact hsymm
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hcard_nat : Nat.card {π : Equiv.Perm (Fin (m + 3)) // T.s.IsSimpleWalk π} = Sall.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold StepList.treatProb
  rw [hcard_nat, hSall_eq]
  have hden_pos : (0 : ℝ) < ((m + 3).factorial : ℝ) := by positivity
  have hden2_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) - 1 := by
      have : (5 : ℕ) ≤ m + 3 := by omega
      have : (5 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    linarith
  rw [div_le_div_iff₀ hden_pos hden2_pos]
  have hfac_eq : (((m + 3).factorial : ℕ) : ℝ) =
      ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * ((m + 1).factorial : ℝ) := by
    have hnat : (m + 3).factorial = (m + 3) * (m + 2) * (m + 1).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    have hcast : (((m + 3).factorial : ℕ) : ℝ) =
        ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    have hsub : ((m + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [hsub]
  rw [hfac_eq]
  have hle_real : (Sroot.card : ℝ) ≤ 2 * ((m + 1).factorial : ℝ) := by exact_mod_cast hSroot_card
  have hprod_nonneg : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) :=
    mul_nonneg (by positivity) hden2_pos.le
  calc (((m + 3) * Sroot.card : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1)
      = ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * (Sroot.card : ℝ) := by push_cast; ring
    _ ≤ ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * (2 * ((m + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_real hprod_nonneg
    _ = 2 * (((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * ((m + 1).factorial : ℝ)) := by ring

end TallRisesAssembly

end Rwd
