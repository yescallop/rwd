/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Conjecture
public import Rwd.MainLie.Dissection
public import Rwd.Symmetries
public import Rwd.FiveRays

/-!
# The sharp bound and all maximizing lists

Cut into a tail and a shift for both the upper bound and the separating case.
-/

@[expose] public section

namespace Rwd

open Finset FiveRays

namespace MainLie

variable {m : ℕ}

/-- Insert a prescribed root, leaving all other labels distinct. -/
abbrev rootedOrder (a : Fin (m + 1)) (w : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (a, w)

/-- Encode a row by its tail at a cut and the shift back to the original start. -/
private def cut (a : Fin (m + 1)) :
    Equiv.Perm (Fin m) × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) := by
  refine Equiv.ofLeftInverseOfCardLE
    (by simp [Fintype.card_perm, Nat.factorial_succ, mul_comm])
    (fun p ↦ rootedOrder a p.1 * finCycle p.2)
    (fun π ↦ ((Equiv.Perm.decomposeFin (π * (finCycle (-π.symm a))⁻¹)).2, -π.symm a)) ?_
  rintro ⟨w,j⟩
  have zero : (rootedOrder a w).symm a = 0 := by simp [Equiv.symm_apply_eq, rootedOrder]
  simp [Equiv.Perm.mul_def, zero, rootedOrder, Equiv.Perm.inv_def, ← Equiv.trans_assoc]

/-- Keep just the tails that walk simply when rooted at a. -/
def RootedSimple (s : StepList (m + 1)) (a : Fin (m + 1)) : Set (Equiv.Perm (Fin m)) :=
  {w | s.IsSimpleWalk (rootedOrder a w)}

theorem treatProb_eq_rootedSimple (s : StepList (m + 1)) (a : Fin (m + 1)) :
    s.treatProb = (Nat.card (RootedSimple s a) : ℝ) / m.factorial := by
  let E : RootedSimple s a × Fin (m + 1) ≃ {π : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk π} :=
    Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans ((cut a).subtypeEquiv fun p ↦
      (s.isSimpleWalk_comp_finCycle (rootedOrder a p.1) p.2).symm)
  simp only [StepList.treatProb, ← Nat.card_congr E, Nat.card_prod, Nat.card_fin,
    Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- A single count bounds all walks and certifies equality at twice the factorial.
Equality leaves no room for even one extra weak reading. -/
theorem quota {m : ℕ} (hn : 3 ≤ m + 2) (s : StepList (m + 2)) (π : Equiv.Perm (Fin (m + 2))) :
    s.treatProb ≤ 2 / (↑(m + 2) - 1 : ℝ) ∧
    (s.treatProb = 2 / (↑(m + 2) - 1 : ℝ) → Weak s.steps (List.ofFn π).tail → s.IsSimpleWalk π) ∧
    (m.factorial * 2 ≤ Nat.card (RootedSimple s (π 0)) → s.treatProb = 2 / (↑(m + 2) - 1 : ℝ)) := by
  classical
  rw [Nat.cast_succ, add_sub_cancel_right, List.ofFn_succ, List.tail_cons]
  obtain ⟨⟨a, w⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective π
  let v := (Equiv.swap 0 a) ∘ Fin.succ
  let G := univ.filter fun p ↦ Reading (decide (p = w)) s.steps (List.ofFn (v ∘ p))
  let C := G ∪ G.image (· * Fin.revPerm⁻¹)
  have sub : RootedSimple s a ⊆ (C : Set _) := by
    intro p hp
    simpa [C, G, v, mul_inv_eq_iff_eq_mul, rootedOrder, Equiv.Perm.mul_apply, Function.comp_def]
      using! Dissection.goodTail_of_simpleWalk _ _ hn (rootedOrder a p) hp
  have bound := card_mixed_le s.steps v
    ((Equiv.swap 0 a).injective.comp (Fin.succ_injective _)) G w (fun p hp ↦ (mem_filter.mp hp).2)
  have cap : C.card ≤ _ := (card_union_le ..).trans (add_le_add bound (card_image_le.trans bound))
  rw [Equiv.Perm.decomposeFin_symm_apply_zero, treatProb_eq_rootedSimple s a,
    Nat.factorial_succ, Nat.cast_mul]
  field_simp
  norm_cast
  rw [← mul_two, ← Set.ncard_coe_finset] at cap
  have upper := (Set.ncard_le_ncard sub).trans cap
  refine ⟨upper, fun eq h ↦ ?_, le_antisymm upper⟩
  exact (Set.eq_of_subset_of_ncard_le sub (cap.trans eq.ge)).symm.subset
    (mem_union_left _ (by simpa [G, v, rootedOrder, Function.comp_def] using h))

end MainLie

namespace StepList

open MainLie

local notation3:75 s:76 "⟪" i "," j "⟫" => det2 (StepList.steps s i) (StepList.steps s j)

/-- In ring order, the next two steps lie strictly to the left of each step. -/
def IsAlternatingFive (s : StepList 5) : Prop :=
  ∀ i, 0 < s⟪i,i+1⟫ ∧ 0 < s⟪i,i+2⟫

variable {n : ℕ} {s : StepList n}

/-- One step is on one open side of a line and all the others are on the opposite side.
No nonempty proper subset of the other steps has sum parallel to the first step. -/
def HasTransverseOpenHalfPlane (s : StepList n) : Prop :=
  ∃ (a : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ), 0 < ℓ (s.steps a) ∧
    (∀ j, j ≠ a → ℓ (s.steps j) < 0) ∧
    ∀ S : Finset (Fin n), a ∉ S → S.Nonempty → S ≠ Finset.univ.erase a →
      det2 (s.steps a) (∑ j ∈ S, s.steps j) ≠ 0

/-- A ring satisfying the five strict comparisons for diagonal jumps. -/
def IsStrictAlternatingFive (s : StepList 5) : Prop :=
  s.IsAlternatingFive ∧ ∀ i, s⟪i,i+2⟫ < s⟪i+2,i+3⟫

/-- After relabeling, the list is a strict pentagon. -/
def HasStrictPentagon : {n : ℕ} → StepList n → Prop
  | 5, s => ∃ σ : Equiv.Perm (Fin 5), (s.relabel σ).IsStrictAlternatingFive
  | _, _ => False

/-- The two geometric alternatives in the equality characterization. -/
def HasMaximizingGeometry (s : StepList n) : Prop :=
  s.HasTransverseOpenHalfPlane ∨ s.HasStrictPentagon

/-- The exceptional alternative can occur only at size five. -/
theorem eq_five_of_hasStrictPentagon (h : s.HasStrictPentagon) : n = 5 := by
  fun_cases HasStrictPentagon s <;> simp_all [HasStrictPentagon]

variable {t : StepList n} {u w : List (Fin n)}

/-- Attach each missing label to whichever end gives a weak turn. -/
lemma read (t : StepList n) (A : Finset (Fin n)) :
    ∃ u, u.Nodup ∧ u.toFinset = A ∧ (u ≠ [] → Weak t.steps u) := by
  refine Finset.induction_on A ⟨[], by simp⟩ ?_
  rintro i B hi ⟨w,nw,rfl,hw⟩
  rcases eq_or_ne w [] with rfl | ne
  · exact ⟨[i], by simp, by simp, fun _ ↦ .one _⟩
  rcases le_total 0 (det2 (t.steps i) (vector t.steps w)) with d | d
  · exact ⟨i :: w, by simpa [nw] using hi, by simp,
      fun _ ↦ (Reading.one i).append (hw ne) (by simpa)⟩
  exact ⟨w ++ [i], by simpa [List.nodup_append', nw] using hi, by simp,
    fun _ ↦ (hw ne).append (.one i) (by simpa [det2_swap (t.steps i)])⟩

/-- Three consecutive blocks covering a full walk have the same cyclic turn. -/
private lemma turn (s : StepList n) {π : Equiv.Perm (Fin n)} {v : List (Fin n)}
    (e : List.ofFn π = u ++ (v ++ w)) :
    det2 (vector s.steps u) (vector s.steps v) = det2 (vector s.steps v) (vector s.steps w) := by
  simpa [← List.sum_ofFn, ← Function.comp_def s.steps π, ← List.map_ofFn, ← vector.eq_def,
    e, det2_swap (vector s.steps u) (vector s.steps v), neg_add_eq_zero] using
    congrArg (det2 (vector s.steps v)) ((Equiv.sum_comp π s.steps).trans s.sum_eq_zero)

/-- At equality every weak recipe is a literal prefix of a simple walk.
It need not leave a spare label. -/
theorem realize_block (hn : 3 ≤ n) (hm : s.treatProb = 2 / ((n : ℝ) - 1))
    (hu : u.Nodup) (g : Weak s.steps u) :
    ∃ π w, s.IsSimpleWalk π ∧ List.ofFn π = u ++ w ∧ w.toFinset = univ \ u.toFinset := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨w, nw, labels, hw⟩ := read s (univ \ u.toFinset)
  have nd : (u ++ w).Nodup ∧ ∀ i, i ∈ u ++ w := by
    simp [List.nodup_append', hu, nw, List.disjoint_left, ← List.mem_toFinset, labels]
  let e := List.Nodup.getEquivOfForallMemList _ nd.1 nd.2
  have len : (u ++ w).length = m + 2 := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  obtain ⟨π,hp⟩ : ∃ π : Equiv.Perm (Fin (m + 2)), List.ofFn π = u ++ w :=
    ⟨(finCongr len.symm).trans e, (List.ofFn_congr len _).symm.trans (u ++ w).ofFn_get⟩
  refine ⟨π, w, (quota hn s π).2.1 hm ?_, hp, labels⟩
  -- Expose the first label by rotating its siblings onto the return block.
  clear * - g hp hw
  induction g generalizing w with
  | one a => rw [hp]; exact hw (by rintro rfl; simpa using congrArg List.length hp)
  | @append b c _ hc d ih =>
    rw [List.append_assoc] at hp
    refine ih _ (fun _ ↦ ?_) hp
    by_cases emp : w = []
    · simpa [emp] using hc
    exact hc.append (hw emp) (turn s hp ▸ d)

/-! ## Extremal rotations and forbidden subset sums -/

/-- Every circular tail has a simple start on either side of the root line. -/
theorem treatProb_eq_target_of_separator (hn : 3 ≤ n) (h : s.HasTransverseOpenHalfPlane) :
    s.treatProb = 2 / ((n : ℝ) - 1) := by
  obtain ⟨a, f, _, hf, hg⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let m := k + 1
  let tail (w : Equiv.Perm (Fin m)) := List.ofFn fun i : Fin m ↦ rootedOrder a w i.succ
  let circleSide (x : RootedSimple s a) := (((cut (0 : Fin m)).symm x.val).1,
    decide (0 < det2 (s.steps a) (vector s.steps ((tail x).take 1))))
  apply (quota hn s (Equiv.swap 0 a)).2.2
  rw [Equiv.swap_apply_left]
  suffices Function.Surjective circleSide by
    simpa [Fintype.card_perm, mul_comm] using Nat.card_le_card_of_surjective circleSide this
  rintro ⟨z,b⟩
  -- Extremize the same score as in the lamp test among cuts of this circle.
  let row (i : Fin m) := tail (cut 0 (z,i))
  let d : ℝ := if b then 1 else -1
  let y := d • det2 (s.steps a)
  obtain ⟨j, -, best⟩ := univ.exists_max_image (fun i ↦ d * score s.steps (row i)) univ_nonempty
  let π := rootedOrder a (cut 0 (z,j))
  have word : List.ofFn π = a :: row j := by simp [π, row, tail, rootedOrder]
  have nd : (a :: row j).Nodup := word ▸ List.nodup_ofFn.mpr π.injective
  -- Moving a prefix to the end costs twice its height above the root.
  have height {u v} (e : row j = u ++ v) : 0 ≤ y (vector s.steps u) ∧
      (u ≠ [] → v ≠ [] → 0 < y (vector s.steps u)) := by
    have h := best (Fin.ofNat m u.length + j) (mem_univ _)
    have rot : row (Fin.ofNat m u.length + j) = v ++ u := by
      rw [← List.rotate_append_length_eq, ← e]
      apply List.ext_getElem <;>
        simp [-List.ofFn_succ, List.getElem_rotate, row, tail, cut, rootedOrder,
          Equiv.Perm.mul_apply, finCycle, m, Fin.add_def, add_assoc]
    have area := turn s (u := [a]) (v := u) (w := v) (by rw [word,e]; rfl)
    rw [rot, e, score_append, score_append, det2_swap (vector s.steps u), ← area] at h
    have side : 0 ≤ y (vector s.steps u) := by simp [y] at h ⊢; linarith only [h]
    refine ⟨side, fun hu hv ↦ side.lt_of_ne' ?_⟩
    rw [e, List.nodup_cons, List.mem_append, not_or] at nd
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil v hv
    have transverse := hg u.toFinset (by simpa using nd.1.1) (by simpa using hu) fun eq ↦
      nd.2.disjoint (by rw [← List.mem_toFinset, eq]; simp [ne_of_mem_of_not_mem hi nd.1.2]) hi
    cases b <;> simpa [y, d, vector, List.sum_toFinset _ nd.2.of_append_left] using! transverse
  have first := (height (List.take_append_drop 1 (row j)).symm).2 (by simp [row, tail])
    (by simp [row, tail]; omega)
  refine ⟨⟨cut 0 (z,j), (FiveRays.simple_iff_cuts (by omega)).mpr ?_⟩,
    by cases b <;> simp [circleSide, y, d, row] at first ⊢ <;> linarith⟩
  intro L M R x c e u hu t ht hit
  rw [word] at e
  cases L <;> obtain ⟨rfl, el⟩ := List.cons.inj e
  · -- Only the excluded endpoint of the root could meet the first tail edge.
    have yz := congrArg y hit
    have next := (height (u := M ++ [c]) (v := R) (by simp [el])).1
    simp [show y (s.steps a) = 0 by simp [y]] at yz next
    by_cases he : M = []
    · simp [he, el] at first yz hit
      exact hu.2.ne (smul_left_injective ℝ (s.nonzero a) (by grind [zero_smul, one_smul]))
    nlinarith only [yz, (height el).2 he (by simp), ht.1, ht.2, next]
  · -- The separating coordinate decreases along the entire tail.
    have fall := fun i hi ↦ hf i (ne_of_mem_of_not_mem hi (List.nodup_cons.mp nd).1)
    simp only [el, List.append_eq, List.forall_mem_append, List.forall_mem_cons] at fall
    have mid := List.sum_le_sum fun i hi ↦ (fall.2.2.1 i hi).le
    have eq := congrArg f hit
    simp [vector, map_list_sum, Function.comp_def] at eq mid
    nlinarith only [eq, mid, hu.2, ht.1, fall.2.1, fall.2.2.2.1]

variable (hn : 3 ≤ n) (hm : s.treatProb = 2 / ((n : ℝ) - 1))
include hn hm

/-- A nonempty proper bundle directed against one edge must pass the
whole edge. Otherwise putting the edge first lands back on it. -/
theorem escape {A : Finset (Fin n)} {a : Fin n} (ha : a ∉ A) (hne : A.Nonempty)
    (hp : A ≠ univ.erase a) {f : Plane →ₗ[ℝ] ℝ} (h : 0 < f (s.steps a))
    (hz : det2 (s.steps a) (∑ i ∈ A, s.steps i) = 0)
    (lo : f (∑ i ∈ A, s.steps i) < 0) :
    f (s.steps a) + f (∑ i ∈ A, s.steps i) < 0 := by
  obtain ⟨v, e⟩ := exists_smul_of_det2_eq_zero (s.nonzero a) hz
  rw [e, map_smul, smul_eq_mul] at lo ⊢
  by_contra! hi
  have hd : 1 + v ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> nlinarith
  obtain ⟨u, nd, rfl, hu⟩ := read s A
  rw [List.sum_toFinset _ nd] at e hz
  obtain ⟨π, _ | ⟨c,w⟩, hs, hπ, labels⟩ := realize_block hn hm
    (List.nodup_cons.mpr ⟨by simpa using ha, nd⟩)
    ((Reading.one a).append (hu (by simpa using hne)) (by simpa [vector] using hz.ge))
  · exact (hp (by ext i; grind [Finset.ext_iff.mp labels i, List.mem_toFinset])).elim
  exact (FiveRays.simple_iff_cuts (by omega)).mp hs (L := []) (M := u) hπ _ hd 0
    (by simp) (by simp [vector, e, add_smul])

/-- Opposite arrows would each have to overshoot the other. -/
lemma ray {a b : Fin n} {f : Plane →ₗ[ℝ] ℝ} (ha : 0 < f (s.steps a))
    (hz : det2 (s.steps a) (s.steps b) = 0) : 0 < f (s.steps b) := by
  by_contra! hb
  obtain ⟨t,e⟩ := exists_smul_of_det2_eq_zero (s.nonzero a) hz
  have neg := hb.lt_of_ne fun _ ↦ s.nonzero b (by simp_all [ha.ne'])
  have h (i j : Fin n) : ({j} : Finset _) ≠ univ.erase i := ne_of_apply_ne card (by simp; omega)
  have left := escape hn hm (by grind) (by simp) (h a b) ha (by simpa) (by simpa)
  have right := escape hn hm (by grind) (by simp) (h b a) (f := -f) (by simpa)
    (by simpa [det2_swap (s.steps a) (s.steps b)]) (by simpa)
  grind [Finset.sum_singleton, LinearMap.neg_apply]

/-- With no left turn except possibly a, tilt to put forward parallels on the right. -/
private lemma shallow (hd : ¬Deep s.steps) : s.HasTransverseOpenHalfPlane := by
  simp only [FiveRays.Deep, not_forall, not_exists, not_and, not_lt] at hd
  obtain ⟨i, a, hi⟩ := hd
  let ℓ := det2 (s.steps i)
  let y := det2 ((s.steps i).2, -(s.steps i).1)
  obtain ⟨c,hc⟩ := (Set.finite_range fun j ↦ y (s.steps j) / ℓ (s.steps j)).bddAbove
  let m := (c + 1) • ℓ - y
  have htail (j) (hj : j ≠ a) : m (s.steps j) < 0 := by
    apply sub_neg.mpr
    rcases (hi j hj).lt_or_eq with k | k
    · exact (div_lt_iff_of_neg k).mp ((hc (Set.mem_range_self j)).trans_lt (lt_add_one _))
    simpa [ℓ, k] using ray hn hm (a := i) (b := j) (det2_rot_pos (s.nonzero i)) k
  have neg {A : Finset _} (h : a ∉ A) (p : A.Nonempty) : m (∑ i ∈ A, s.steps i) < 0 :=
    (map_sum ..).trans_lt (sum_neg (fun i hi ↦ htail i (ne_of_mem_of_not_mem hi h)) p)
  have hb : 0 < m (s.steps a) := by
    simpa [sum_erase_eq_sub (mem_univ _), s.sum_eq_zero] using
      neg (notMem_erase a univ) (by rw [← card_pos]; simp; omega)
  refine ⟨a, m, hb, htail, fun A ha hA hp e ↦ ?_⟩
  apply (escape hn hm ha hA hp hb e (neg ha hA)).not_ge
  rw [← map_add, ← sum_insert ha, map_sum, ← m.map_zero, ← s.sum_eq_zero, map_sum]
  exact sum_le_sum_of_subset_of_nonpos (subset_univ _)
    fun i _ hi ↦ (htail i (by rintro rfl; simp at hi)).le

/-- Equality excludes both tied maxima in a triangle and nonnegative turns at a crossing. -/
private theorem panelOfMaximum (hd : Deep s.steps) : Panel s.steps := by
  refine ⟨hd, fun hi hj hz ↦ hj (ray hn hm hi hz), ?_, ?_⟩
  · intro a b c t
    have gap {a b c} (u : Tri s.steps a b c) (e : s⟪a,b⟫ = s⟪c,a⟫) : s⟪c,a⟫ < s⟪b,c⟫ := by
      obtain ⟨i, ib, hi⟩ := hd a b
      have k := escape hn hm (A := {c,b}) (by grind [det2_self]) (by simp)
        (fun z ↦ by have := Finset.ext_iff.mp z i; grind [det2_swap, det2_self]) u.2.2
      simpa [show c ≠ b by grind [det2_self], det2_swap (s.steps c) (s.steps a), e,
        det2_swap (s.steps b) (s.steps c), u.2.1, ← sub_eq_add_neg] using k
    grind [Mark, gap t, gap t.spin, gap t.spin.spin]
  rintro A B ga gb nd ⟨l, a, b, c, r, e, H⟩
  refine lt_of_not_ge fun d ↦ ?_
  obtain ⟨π, u, hs, he, _⟩ := realize_block hn hm nd (ga.append gb d)
  exact not_simple (by omega) s π ⟨l, a, b, c, r ++ u, by rw [he, e]; simp, H⟩ hs

/-- If each arrow has two successors, a maximizing list is a strict pentagon. -/
private theorem star (hd : Deep s.steps) : s.HasStrictPentagon := by
  have hw := panelOfMaximum hn hm hd
  obtain ⟨a,b,c,d,e,f⟩ := panel (by omega) hw
  let σ : Fin 5 ≃ Fin n := List.Nodup.getEquivOfForallMemList [a,d,b,e,c]
    (by grind [f.nd, List.nodup_cons]) fun i ↦ by grind [f.cover hw i]
  obtain rfl : n = 5 := by simpa only [Fintype.card_fin] using (Fintype.card_congr σ).symm
  refine ⟨σ, ?_⟩
  rw [IsStrictAlternatingFive, IsAlternatingFive, ← forall_and]
  have ring {x y z u w} (g : Rays s.steps x y z u w) :=
    And.intro (And.intro g.rot.C.2.2 g.A.1) (g.rot.rot.rot.rot.center hw).2
  intro i
  fin_cases i <;> solve_by_elim (maxDepth := 8) only [ring, f, Rays.rot]

omit hn hm

/-! ## Five steps: even diagonal parity -/

namespace Pentagon

/-- Neighbors in the ring contribute +1 and diagonals contribute -1. -/
def color (x y : Fin 5) : ℤ := if y = x + 1 ∨ x = y + 1 then 1 else -1

/-- The product is +1 exactly when the cyclic order has an even diagonal count. -/
def sign (π : Equiv.Perm (Fin 5)) : ℤ := ∏ i, color (π i) (π (i + 1))

private theorem distance (i j : Fin 5) (hne : i ≠ j) :
    (j = i + 1 ∨ j = i + 1 + 1) ∨ (i = j + 1 ∨ i = j + 1 + 1) := by
  have h : ∀ d : Fin 5, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by decide
  grind only [h (j - i)]

/-- Doubling permutes the labels and interchanges the two colors. -/
private def double : Equiv.Perm (Fin 5) := ⟨(2 * ·), (3 * ·), by decide, by decide⟩

private theorem flips (π : Equiv.Perm (Fin 5)) : sign (double * π) = -sign π := by
  have flip (i : Fin 5) : color (double (π i)) (double (π (i + 1))) =
      -1 * color (π i) (π (i + 1)) := by
    have h := distance (π i) (π (i + 1)) (by simp)
    simp only [color, double, Equiv.coe_fn_mk]
    grind
  simp only [sign, Equiv.Perm.mul_apply, flip, Finset.prod_mul_distrib]
  norm_num

/-- Reflection across the run's middle label pairs the two bridges. -/
private theorem odd_of_run (π : Equiv.Perm (Fin 5)) (i : Fin 5)
    (h : (π (i + 1) = π i + 2 ∧ π (i + 1 + 1) = π i + 4) ∨
      (π (i + 1) = π i + 3 ∧ π (i + 1 + 1) = π i + 1)) : sign π = -1 := by
  have run : color (π i) (π (i + 1)) = -1 ∧ color (π (i + 1)) (π (i + 2)) = -1 := by
    grind only [color]
  have spare : π (i + 3) + π (i + 4) = π i + π (i + 2) ∧ color (π (i + 3)) (π (i + 4)) = -1 := by
    grind only [color, π.injective.eq_iff]
  have bridge : color (π (i + 2)) (π (i + 3)) = color (π (i + 4)) (π i) := by grind only [color]
  unfold sign
  rw [← Equiv.prod_comp (finCycle i), Fin.prod_univ_five]
  norm_num [finCycle_apply, add_comm _ i, add_assoc, run.1, run.2, spare.2, bridge]
  unfold color
  split <;> norm_num

variable {s : StepList 5} (hs : s.IsStrictAlternatingFive)
include hs

private theorem forward (i j : Fin 5) (ne : i ≠ j) (h : 0 ≤ s⟪i,j⟫) :
    0 < s⟪i,j⟫ ∧ (j = i + 1 ∨ j = i + 2) := by
  grind only [hs.1 i, hs.1 j, distance i j ne, det2_swap]

/-- The largest of three positive cyclic determinants spans the unique short gap. -/
private theorem skip (x y z : Fin 5) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (u : 0 ≤ s⟪x,y⟫) (v : 0 ≤ s⟪y,z⟫) (p : s⟪x,y⟫ ≤ s⟪z,x⟫) (q : s⟪y,z⟫ ≤ s⟪z,x⟫) :
    y = x + 2 ∧ z = x + 4 := by
  have shorter : s⟪z,z+2⟫ < s⟪z+4,z⟫ := by
    have e := congrArg (det2 (s.steps z))
      ((Equiv.sum_comp (finCycle z) s.steps).trans s.sum_eq_zero)
    simp [Fin.sum_univ_five, add_comm _ z] at e
    grind only [det2_swap, hs.2 (z + 3)]
  have first := forward hs x y xy u
  have next := forward hs y z yz v
  grind only [hs.2 z, forward hs z x zx (u.trans p)]

/-- In either orientation, the contact interval forces two equal diagonal jumps. -/
private theorem clearance (x y z : Fin 5) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (good : ¬((y = x + 2 ∧ z = x + 4) ∨ (y = x + 3 ∧ z = x + 1))) :
    let seg := segment ℝ 0 (s⟪z,x⟫)
    s⟪x,y⟫ ≠ 0 ∧ ¬(s⟪x,y⟫ ∈ seg ∧ s⟪y,z⟫ ∈ seg) := by
  have t := forward hs x y xy
  have h := skip hs x y z xy yz zx
  have k := skip hs z y x yz.symm xy.symm zx.symm
  simp [segment_eq_Icc']
  grind [det2_swap]

/-- Any failure on five steps is witnessed at cyclic distance one or two. -/
private theorem failure (π : Equiv.Perm (Fin 5)) (fail : ¬s.IsSimpleWalk π) : sign π = -1 := by
  by_contra even
  apply fail
  apply (s.isSimpleWalk_iff_pairwise_disjoint_halfOpen (by decide) π).mpr
  let edge := s.halfOpenStepSeg π
  have miss (i : Fin 5) :
      Disjoint (edge i) (edge (i + 1)) ∧ Disjoint (edge i) (edge (i + 1 + 1)) := by
    have ⟨adj,sep⟩ := clearance hs (π i) (π (i + 1)) (π (i + 1 + 1))
      (by simp) (by simp) (by simp; grind) (mt (odd_of_run π i) even)
    simp only [edge, halfOpenStepSeg, Set.disjoint_iff_forall_ne, Set.forall_mem_image,
      waypoint_succ, add_assoc (G := Plane), ne_eq, add_right_inj]
    constructor <;> intro u hu v hv e
    · have f := congrArg (fun x ↦ det2 x (s.steps (π (i + 1)))) e
      exact hu.2.ne (mul_right_cancel₀ adj (by simpa using f))
    obtain ⟨r,t⟩ := FiveRays.rulers e
    simp only [segment_eq_image', sub_zero, zero_add, Set.mem_image, smul_eq_mul] at sep
    exact sep ⟨⟨v, ⟨hv.1, hv.2.le⟩, t⟩, ⟨1 - u, by grind, by linarith⟩⟩
  intro i j h
  grind only [Disjoint.symm, distance i j h, miss i, miss j]

/-- All even orders win. Doubling injects the losers into them, and the bound is sharp. -/
theorem classify : s.treatProb = 1 / 2 ∧ ∀ π, s.IsSimpleWalk π ↔ sign π = 1 := by
  let winners := {π | s.IsSimpleWalk π}
  let even := {π | sign π = 1}
  have good : even ⊆ winners := by
    intro π hp
    by_contra h
    exact absurd (show sign π = 1 from hp) (by rw [failure hs π h]; decide)
  have more : winnersᶜ.ncard ≤ even.ncard := by
    refine Set.ncard_le_ncard_of_injOn (double * ·) ?_ (mul_right_injective double).injOn
    intro π bad
    change sign (double * π) = 1
    rw [flips, failure hs π bad, neg_neg]
  have total := winners.ncard_add_ncard_compl
  have up := (quota (m := 3) (by decide) s 1).1
  change (↑winners.ncard : ℝ) / (5 : ℕ).factorial ≤ _ at up
  norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial] at total up
  have bound : winners.ncard ≤ 60 := by
    exact_mod_cast (show (↑winners.ncard : ℝ) ≤ 60 by linarith)
  have eq := Set.eq_of_subset_of_ncard_le good (by omega)
  refine ⟨?_, fun π ↦ Set.ext_iff.mp eq.symm π⟩
  change (↑winners.ncard : ℝ) / (5 : ℕ).factorial = _
  norm_num [Nat.factorial, show winners.ncard = 60 by rw [eq] at more; omega]

end Pentagon

/-- The even-diagonal orders account for exactly half the orderings. -/
theorem treatProb_eq_half_of_strictPentagon {s : StepList 5}
    (hs : s.IsStrictAlternatingFive) : s.treatProb = 1 / 2 :=
  (Pentagon.classify hs).1

/-- The precise geometric equality cases at every size at least three. -/
theorem treatProb_eq_maximum_iff_hasMaximizingGeometry (s : StepList n) (hn : 3 ≤ n) :
    s.treatProb = 2 / ((n : ℝ) - 1) ↔ s.HasMaximizingGeometry := by
  refine ⟨fun h ↦ (Classical.em (Deep s.steps)).symm.imp (shallow hn h) (star hn h),
    Or.rec (treatProb_eq_target_of_separator hn) ?_⟩
  intro h
  obtain rfl := eq_five_of_hasStrictPentagon h
  obtain ⟨σ, hσ⟩ := h
  convert (s.relabel σ).treatProb_eq_half_of_strictPentagon hσ using 1 <;>
    norm_num [s.treatProb_relabel]

/-! ## Corollaries and invariance -/

/-- The geometric alternatives are sufficient at every size. -/
theorem treatProb_eq_target_of_shape (hn : 3 ≤ n) (h : s.HasMaximizingGeometry) :
    s.treatProb = 2 / ((n : ℝ) - 1) :=
  (s.treatProb_eq_maximum_iff_hasMaximizingGeometry hn).mpr h

/-- At size other than five only the separating-step family attains the bound. -/
theorem treatProb_eq_iff_of_ne_five (s : StepList n) (hn : 3 ≤ n) (h5 : n ≠ 5) :
    s.treatProb = 2 / ((n : ℝ) - 1) ↔ s.HasTransverseOpenHalfPlane := by
  simp [s.treatProb_eq_maximum_iff_hasMaximizingGeometry hn, HasMaximizingGeometry,
    mt (@eq_five_of_hasStrictPentagon n s) h5]

/-- At every size at least six equality is exactly the separating-step test. -/
theorem treatProb_eq_iff_of_six_le (s : StepList n) (hn : 6 ≤ n) :
    s.treatProb = 2 / ((n : ℝ) - 1) ↔ s.HasTransverseOpenHalfPlane :=
  s.treatProb_eq_iff_of_ne_five (by omega) (by omega)

/-- The maximizing family is independent of labels. -/
theorem hasMaximizingGeometry_relabel (s : StepList n) (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (s.relabel σ).HasMaximizingGeometry ↔ s.HasMaximizingGeometry := by
  simp only [← treatProb_eq_maximum_iff_hasMaximizingGeometry _ hn, s.treatProb_relabel]

/-- The maximizing family is invariant under invertible linear maps, including reflections. -/
theorem hasMaximizingGeometry_mapLinear (s : StepList n) (hn : 3 ≤ n)
    (A : Plane ≃ₗ[ℝ] Plane) :
    (s.mapLinear A).HasMaximizingGeometry ↔ s.HasMaximizingGeometry := by
  simp only [← treatProb_eq_maximum_iff_hasMaximizingGeometry _ hn, s.treatProb_mapLinear]

end StepList

/-! ## Sharp examples -/

/-- The integer pentagon in the paper, listed in ring order. -/
def integerPentagon : StepList 5 where
  steps := ![(2, 0), (1, 2), (-2, 1), (-2, -1), (1, -2)]
  nonzero i := by fin_cases i <;> norm_num
  sum_eq_zero := by ext <;> norm_num [Fin.sum_univ_five]

/-- The explicit integer pentagon passes both tests in ring order. -/
lemma integerPentagon_isStrictAlternatingFive : integerPentagon.IsStrictAlternatingFive := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [integerPentagon, det2_apply]

lemma integerPentagon_isAlternatingFive : integerPentagon.IsAlternatingFive :=
  integerPentagon_isStrictAlternatingFive.1

/-- The conjectured list has a separating step: its leftward arrow. -/
theorem conjecturedList_hasTransverseOpenHalfPlane {n : ℕ} (hn : 3 ≤ n) :
    (conjecturedList n hn).HasTransverseOpenHalfPlane := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨0, det2 (1,2), ?_, ?_, ?_⟩
  · simp [conjecturedList, det2_apply]; linarith
  · intro i hi
    by_cases k : i.val = 1 <;> simp [conjecturedList, hi, k, det2_apply]; linarith
  intro A ha hA hp
  have small := card_lt_card ((subset_erase.mpr ⟨subset_univ _,ha⟩).ssubset_of_ne hp)
  have y (i) (hi : i ∈ A) :
      ((conjecturedList (m + 3) hn).steps i).2 = 1 - if i = 1 then (m : ℝ) + 2 else 0 := by
    simp [conjecturedList, ne_of_mem_of_not_mem hi ha, @Fin.ext_iff _ i 1]
    split <;> ring
  rw [det2_apply, Prod.snd_sum, sum_congr rfl y, sum_sub_distrib]
  have pos := hA.card_pos
  simp [conjecturedList, mul_eq_zero, sub_eq_zero] at small ⊢
  split <;> norm_cast <;> omega

/-- The explicit sharp example attains the bound. -/
theorem treatProb_conjecturedList {n : ℕ} (hn : 3 ≤ n) :
    (conjecturedList n hn).treatProb = 2 / ((n : ℝ) - 1) :=
  StepList.treatProb_eq_target_of_separator hn (conjecturedList_hasTransverseOpenHalfPlane hn)

private theorem greatest_target {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest (Set.range (StepList.treatProb (n := n))) (2 / ((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨⟨_, treatProb_conjecturedList hn⟩, by rintro _ ⟨s, rfl⟩; exact (MainLie.quota hn s 1).1⟩

/-- The maximum treat probability is attained and equals 2 / (n - 1). -/
theorem mainConjecture : MainConjecture :=
  fun _ hn ↦ (greatest_target hn).csSup_eq

/-- For every allowed size, the supremum is a maximum. -/
theorem isGreatest_maxTreatProb {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest (Set.range (StepList.treatProb (n := n))) (maxTreatProb n) := by
  simpa [mainConjecture n hn] using greatest_target hn

/-- The conjectured list belongs to the maximizing family. -/
theorem conjecturedList_hasMaximizingGeometry {n : ℕ} (hn : 3 ≤ n) :
    (conjecturedList n hn).HasMaximizingGeometry :=
  Or.inl (conjecturedList_hasTransverseOpenHalfPlane hn)

/-- The integer pentagon belongs to the exceptional geometric family. -/
theorem integerPentagon_hasStrictPentagon : integerPentagon.HasStrictPentagon :=
  ⟨Equiv.refl _, integerPentagon_isStrictAlternatingFive⟩

/-- The integer pentagon belongs to the maximizing family. -/
theorem integerPentagon_hasMaximizingGeometry : integerPentagon.HasMaximizingGeometry :=
  Or.inr integerPentagon_hasStrictPentagon

/-- The strict pentagon attains the sharp probability at size five. -/
theorem treatProb_integerPentagon : integerPentagon.treatProb = 1 / 2 :=
  integerPentagon.treatProb_eq_half_of_strictPentagon integerPentagon_isStrictAlternatingFive

end Rwd
