/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.HullSpitzer
public import Rwd.ThreeRay.CircleArc

/-!
# Sparse backtracking at the insertion seam of a horizontal closing step

The two ends of the residual word are tested separately; the point where an internal
edge meets the horizontal line must belong to the finite closing segment.
-/

@[expose] public section

namespace Rwd.GiantSeam

/-- Residual longitudinal steps are nonzero, each advance exceeds the total retreat,
and every retreat is steeper in absolute transverse slope than every advance. -/
structure Metric {N : ℕ} (x y : Fin N → ℝ) : Prop where
  nz : ∀ i, x i ≠ 0
  budget : ∀ i, 0 < x i → (∑ k, max (-x k) 0) < x i
  steep : ∀ k i, x k < 0 → 0 < x i → |y i| * (-x k) < |y k| * x i

private lemma sum_pos_of_advance {N : ℕ} {x y : Fin N → ℝ} (h : Metric x y)
    (S : Finset (Fin N)) {a : Fin N} (ha : a ∈ S) (hp : 0 < x a) :
    0 < ∑ k ∈ S, x k := by
  have h1 := Finset.single_le_sum (f := fun k => max (x k) 0)
    (fun k (_ : k ∈ S) => le_max_right _ _) ha
  have h2 := Finset.sum_le_univ_sum_of_nonneg (s := S) (fun k => le_max_right (-x k) 0)
  have he : ∑ k ∈ S, x k = (∑ k ∈ S, max (x k) 0) - ∑ k ∈ S, max (-x k) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rcases le_total (x k) 0 <;> grind
  rw [max_eq_left hp.le] at h1
  linarith [h.budget a hp]

private lemma excursion {a b c d u : ℝ} (hu : 0 ≤ u)
    (hs : |d| * (-a) < |b| * c) (hz : b + u * d = 0) : 0 < a + u * c := by
  have hb : |b| = u * |d| := by
    rw [show b = -(u * d) by linarith, abs_neg, abs_mul, abs_of_nonneg hu]
  rw [hb] at hs
  by_contra! hn
  have hle := mul_le_mul_of_nonneg_right (show u * c ≤ -a by linarith) (abs_nonneg d)
  linarith only [hs, show u * |d| * c ≤ |d| * (-a) by nlinarith only [hle]]

private lemma side_pos {N : ℕ} {x y : Fin N → ℝ} (h : Metric x y)
    (S : Finset (Fin N)) (j : Fin N) (hj : j ∉ S) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hz : (∑ i ∈ S, y i) + u * y j = 0)
    (hside : (∃ a ∈ S, 0 < x a) ∨ ∃ k, S = {k} ∧ x k < 0 ∧ 0 < x j) :
    0 < (∑ i ∈ S, x i) + u * x j := by
  rcases hside with ⟨a, ha, hp⟩ | ⟨k, rfl, hk, hp⟩
  · have h1 := sum_pos_of_advance h S ha hp
    have h2 := sum_pos_of_advance h (insert j S) (Finset.mem_insert_of_mem ha) hp
    rw [Finset.sum_insert hj] at h2
    rcases le_total 0 (x j) with hpos | hneg
    · linarith [mul_nonneg hu.1 hpos]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2) hneg]
  · simp only [Finset.sum_singleton] at hz ⊢
    exact excursion hu.1 (h.steep k j hk hp) hz

private lemma left_alternative {N : ℕ} {x y : Fin N → ℝ} (h : Metric x y)
    (j : Fin N) (hj : 0 < j.val) (hclean : ∃ a : Fin N, a.val < 2 ∧ 0 < x a) :
    let S := Finset.univ.filter fun i : Fin N => i < j
    (∃ a ∈ S, 0 < x a) ∨ ∃ k, S = {k} ∧ x k < 0 ∧ 0 < x j := by
  classical
  dsimp only
  by_cases hp : ∃ a ∈ (Finset.univ.filter fun i : Fin N => i < j), 0 < x a
  · exact Or.inl hp
  right
  obtain ⟨a, ha, hpa⟩ := hclean
  have haj : ¬ a < j := fun hh => hp ⟨a, by simpa using hh, hpa⟩
  have hav := a.isLt
  have hjv := j.isLt
  have hja : a = j := Fin.ext (by change ¬ a.val < j.val at haj; omega)
  subst a
  let k : Fin N := ⟨0, by omega⟩
  have hk : k < j := hj
  refine ⟨k, ?_, lt_of_le_of_ne (le_of_not_gt fun hh => hp ⟨k, by simpa using hk, hh⟩)
    (h.nz k), hpa⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  change i.val < j.val ↔ i.val = 0
  omega

private lemma right_alternative {N : ℕ} {x y : Fin N → ℝ} (h : Metric x y)
    (j : Fin N) (hj : j.val + 1 < N) (hclean : ∃ a : Fin N, N ≤ a.val + 2 ∧ 0 < x a) :
    let S := Finset.univ.filter fun i : Fin N => j < i
    (∃ a ∈ S, 0 < x a) ∨ ∃ k, S = {k} ∧ x k < 0 ∧ 0 < x j := by
  classical
  dsimp only
  by_cases hp : ∃ a ∈ (Finset.univ.filter fun i : Fin N => j < i), 0 < x a
  · exact Or.inl hp
  right
  obtain ⟨a, ha, hpa⟩ := hclean
  have haj : ¬ j < a := fun hh => hp ⟨a, by simpa using hh, hpa⟩
  have hav := a.isLt
  have hjv := j.isLt
  have hja : a = j := Fin.ext (by change ¬ j.val < a.val at haj; omega)
  subst a
  let k : Fin N := ⟨N - 1, by omega⟩
  have hk : j < k := by change j.val < N - 1; omega
  refine ⟨k, ?_, lt_of_le_of_ne (le_of_not_gt fun hh => hp ⟨k, by simpa using hk, hh⟩)
    (h.nz k), hpa⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  change j.val < i.val ↔ i.val = N - 1
  have := i.isLt
  omega

private lemma split_at {N : ℕ} (v : Fin N → ℝ) (j : Fin N) :
    (∑ i, v i) = (∑ i : Fin N with i < j, v i) + v j + ∑ i : Fin N with j < i, v i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i < j) v]
  have he : (Finset.univ.filter fun i : Fin N => ¬ i < j) =
      insert j (Finset.univ.filter fun i : Fin N => j < i) := by
    ext i
    simp [le_iff_eq_or_lt, eq_comm]
  rw [he, Finset.sum_insert (by simp), add_assoc]

/-- **Two-sided clean-seam crossing.** Every transverse zero on a nonincident edge of a
clean rooted residual word lies strictly inside the finite horizontal closing segment. -/
theorem clean_seam_interior {N : ℕ} {x y : Fin N → ℝ} (h : Metric x y)
    (hy : ∑ i, y i = 0) (hl : ∃ a : Fin N, a.val < 2 ∧ 0 < x a)
    (hr : ∃ a : Fin N, N ≤ a.val + 2 ∧ 0 < x a)
    (j : Fin N) (hj : 0 < j.val) (hj' : j.val + 1 < N) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hz : (∑ i : Fin N with i < j, y i) + u * y j = 0) :
    (∑ i : Fin N with i < j, x i) + u * x j ∈ Set.Ioo 0 (∑ i, x i) := by
  have hleft := side_pos h _ j (by simp) hu hz (left_alternative h j hj hl)
  have hback : (∑ i : Fin N with j < i, y i) + (1 - u) * y j = 0 := by
    linarith [split_at y j]
  have hright := side_pos h _ j (by simp) (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    hback (right_alternative h j hj' hr)
  exact ⟨hleft, by linarith [split_at x j]⟩

/-- Order with the giant (label zero) followed by the full residual permutation. -/
noncomputable def rooted {N : ℕ} (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

private lemma rooted_zero {N : ℕ} (σ : Equiv.Perm (Fin N)) : rooted σ 0 = 0 := by
  simp [rooted]

private lemma rooted_succ {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    rooted σ i.succ = (σ i).succ := by simp [rooted]

private lemma waypoint_rooted {N : ℕ} {T : ℝ} (s : StepList (N + 1)) {x y : Fin N → ℝ}
    (hg : s.steps 0 = (-T, 0)) (hv : ∀ i, s.steps i.succ = (x i, y i))
    (σ : Equiv.Perm (Fin N)) {k : ℕ} (hk : k ≤ N) :
    s.waypoint (rooted σ) (k + 1) = (-T + prefixSum x σ k, prefixSum y σ k) := by
  induction k with
  | zero =>
    simpa [rooted_zero, hg, prefixSum_zero] using s.waypoint_succ (rooted σ) 0
  | succ k ih =>
    let i : Fin N := ⟨k, by omega⟩
    rw [show k + 1 + 1 = i.succ.val + 1 by rfl, s.waypoint_succ, rooted_succ, hv,
      show i.succ.val = k + 1 by rfl, ih (by omega), prefixSum_succ x σ i.isLt,
      prefixSum_succ y σ i.isLt]
    ext <;> simp [i, add_assoc]

private lemma metric_perm {N : ℕ} {x y : Fin N → ℝ} (h : Metric x y)
    (σ : Equiv.Perm (Fin N)) : Metric (x ∘ σ) (y ∘ σ) where
  nz i := h.nz (σ i)
  budget i hi := by
    change (∑ k, (fun a => max (-x a) 0) (σ k)) < x (σ i)
    rw [Equiv.sum_comp σ (fun a => max (-x a) 0)]
    exact h.budget _ hi
  steep k i := h.steep (σ k) (σ i)

private lemma actual_hit {N : ℕ} {T : ℝ} (s : StepList (N + 1)) {x y : Fin N → ℝ}
    (hg : s.steps 0 = (-T, 0)) (hv : ∀ i, s.steps i.succ = (x i, y i))
    (σ : Equiv.Perm (Fin N)) (j : Fin N) (hj : 0 < j.val) (hj' : j.val + 1 < N)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hz : prefixSum y σ j.val + u * y (σ j) = 0)
    (hx : prefixSum x σ j.val + u * x (σ j) ∈ Set.Ioo 0 T) :
    ¬ s.IsSimpleWalk (rooted σ) := by
  intro hs
  let X := prefixSum x σ j.val + u * x (σ j)
  have hX : X ∈ Set.Ioo 0 T := hx
  have hT : 0 < T := hX.1.trans hX.2
  let p : Plane := (X - T, 0)
  have p0 : p ∈ s.closedStepSeg (rooted σ) 0 := by
    change p ∈ closedSeg (s.waypoint (rooted σ) 0) (s.waypoint (rooted σ) 1)
    rw [s.waypoint_zero, waypoint_rooted s hg hv σ (k := 0) (by omega), prefixSum_zero,
      prefixSum_zero, add_zero]
    refine ⟨(T - X) / T, ⟨div_nonneg (by linarith [hX.2]) hT.le,
      (div_le_one hT).mpr (by linarith [hX.1])⟩, ?_⟩
    ext <;> simp [p]
    field_simp
    ring
  have pj : p ∈ s.closedStepSeg (rooted σ) j.succ := by
    refine ⟨u, hu, ?_⟩
    rw [s.waypoint_succ_sub, rooted_succ, hv, show j.succ.val = j.val + 1 by rfl,
      waypoint_rooted s hg hv σ j.isLt.le]
    ext <;> simp [p, X, hz]
    ring
  have hd := (s.isSimpleWalk_iff_closedStepSeg_inter (by omega) _).mp hs 0 j.succ
    (Fin.succ_pos _)
  have ha : ¬ j.succ.val = (0 : Fin (N + 1)).val + 1 := by simp [Fin.val_succ]; omega
  have hb : ¬ ((0 : Fin (N + 1)).val = 0 ∧ j.succ.val + 1 = N + 1) := by
    simp only [Fin.val_zero, Fin.val_succ, true_and]; omega
  simp only [ha, hb, ↓reduceIte] at hd
  have hh : p ∈ s.closedStepSeg (rooted σ) 0 ∩ s.closedStepSeg (rooted σ) j.succ := ⟨p0, pj⟩
  rw [hd] at hh
  exact hh

private lemma avoid_zero_pos {a b : ℝ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, a + u * b ≠ 0) : 0 < a * (a + b) := by
  have hc : ContinuousOn (fun u : ℝ => a + u * b) (Set.Icc 0 1) := by fun_prop
  by_contra! hn
  rcases mul_nonpos_iff.mp hn with hp | hp
  · have hz := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hc
    obtain ⟨u, hu, he⟩ := hz (show 0 ∈ Set.Icc (a + 1 * b) (a + 0 * b) by simpa using hp.symm)
    exact h u hu he
  · have hz := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hc
    obtain ⟨u, hu, he⟩ := hz (show 0 ∈ Set.Icc (a + 0 * b) (a + 1 * b) by simpa using hp)
    exact h u hu he

/-- A simple *closed* walk at a clean insertion seam must have a one-sided residual height
word. The implication does not use simplicity of the residual open path as a surrogate. -/
theorem simple_clean_extreme {N : ℕ} (hN : 4 ≤ N) {T : ℝ} (s : StepList (N + 1))
    {x y : Fin N → ℝ} (hg : s.steps 0 = (-T, 0)) (hv : ∀ i, s.steps i.succ = (x i, y i))
    (hm : Metric x y) (hx : ∑ i, x i = T) (hy : ∑ i, y i = 0)
    (σ : Equiv.Perm (Fin N)) (hs : s.IsSimpleWalk (rooted σ))
    (hl : ∃ a : Fin N, a.val < 2 ∧ 0 < x (σ a))
    (hr : ∃ a : Fin N, N ≤ a.val + 2 ∧ 0 < x (σ a)) :
    (∀ k, 0 < k → k < N → 0 < prefixSum y σ k) ∨
      (∀ k, 0 < k → k < N → prefixSum y σ k < 0) := by
  let Y := prefixSum y σ
  have hstep (j : Fin N) (hj : 0 < j.val) (hj' : j.val + 1 < N) :
      0 < Y j.val * Y (j.val + 1) := by
    change 0 < prefixSum y σ j.val * prefixSum y σ (j.val + 1)
    rw [prefixSum_succ _ _ j.isLt]
    apply avoid_zero_pos
    intro u hu hz
    have hy' : ∑ i, (y ∘ σ) i = 0 := (Equiv.sum_comp σ y).trans hy
    have hx' : ∑ i, (x ∘ σ) i = T := (Equiv.sum_comp σ x).trans hx
    have inside := clean_seam_interior (metric_perm hm σ) hy' hl hr j hj hj' hu hz
    rw [hx'] at inside
    exact actual_hit s hg hv σ j hj hj' hu hz inside hs
  have h1 := hstep ⟨1, by omega⟩ (by change 0 < 1; decide) (by change 1 + 1 < N; omega)
  change 0 < Y 1 * Y 2 at h1
  have hind : ∀ k, 0 < k → k < N → 0 < Y 1 * Y k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ hk
      by_cases hk0 : k = 0
      · subst k
        rcases mul_pos_iff.mp h1 with hp | hp
        · exact mul_pos hp.1 hp.1
        · exact mul_pos_of_neg_of_neg hp.1 hp.1
      · have hi := ih (by omega) (by omega)
        have hj := hstep ⟨k, by omega⟩ (by simpa using Nat.pos_of_ne_zero hk0) hk
        change 0 < Y k * Y (k + 1) at hj
        rcases mul_pos_iff.mp hi with ha | ha <;> rcases mul_pos_iff.mp hj with hb | hb
        · exact mul_pos ha.1 hb.2
        · linarith [ha.2, hb.1]
        · linarith [ha.2, hb.1]
        · exact mul_pos_of_neg_of_neg ha.1 hb.2
  rcases mul_pos_iff.mp h1 with h | h
  · exact Or.inl fun k hk hn => pos_of_mul_pos_right (hind k hk hn) h.1.le
  · right
    intro k hk hn
    rcases mul_pos_iff.mp (hind k hk hn) with hh | hh
    · linarith [hh.1, h.1]
    · exact hh.2

open Classical in
private noncomputable def allIn {N : ℕ} (A T : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ => ∀ i ∈ A, σ i ∈ T

private lemma allIn_ratio {N : ℕ} (A T : Finset (Fin N)) :
    ((allIn A T).card : ℝ) / N.factorial =
      (T.card.descFactorial A.card : ℝ) / N.descFactorial A.card := by
  classical
  let f (σ : Equiv.Perm (Fin N)) : A ↪ Fin N :=
    (Function.Embedding.subtype fun i => i ∈ A).trans σ.toEmbedding
  let e0 := f 1
  let F (e : A ↪ Fin N) := Finset.univ.filter fun σ => f σ = e
  have hconst (e : A ↪ Fin N) : (F e0).card = (F e).card := by
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair e0 e e0.injective e.injective
    have iff_mem (σ : Equiv.Perm (Fin N)) : σ ∈ F e0 ↔ π * σ ∈ F e := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        apply Function.Embedding.ext
        intro a
        change π (f σ a) = e a
        rw [h, hπ]
      · intro h
        apply Function.Embedding.ext
        intro a
        apply π.injective
        rw [hπ]
        exact DFunLike.congr_fun h a
    refine Finset.card_bij (fun σ _ => π * σ) (fun σ hs => (iff_mem σ).mp hs)
      (fun _ _ _ _ he => mul_left_cancel he) ?_
    intro τ ht
    exact ⟨π⁻¹ * τ, (iff_mem _).mpr (by simpa using ht), by simp⟩
  have hcount (U : Finset (A ↪ Fin N)) :
      (Finset.univ.filter fun σ => f σ ∈ U).card = U.card * (F e0).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.sum_const_nat fun e _ => (hconst e).symm
  let G := Finset.univ.filter fun e : A ↪ Fin N => ∀ a, e a ∈ T
  have hg : G.card = T.card.descFactorial A.card := by
    have hbij : (Finset.univ : Finset (A ↪ T)).card = G.card := by
      let ι := Function.Embedding.subtype fun i => i ∈ T
      refine Finset.card_bij (fun e _ => e.trans ι) ?_ ?_ ?_
      · intro e _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (e a).property⟩
      · intro e₁ _ e₂ _ he
        apply Function.Embedding.ext
        intro a
        exact Subtype.ext (DFunLike.congr_fun he a)
      · intro e he
        let g : A ↪ T := ⟨fun a => ⟨e a, (Finset.mem_filter.mp he).2 a⟩,
          fun _ _ hh => e.injective (congrArg Subtype.val hh)⟩
        exact ⟨g, Finset.mem_univ _, rfl⟩
    simpa [Fintype.card_embedding_eq] using hbij.symm
  have ht : allIn A T = Finset.univ.filter fun σ => f σ ∈ G := by
    ext σ
    simp [allIn, G, f]
  have htotal := hcount Finset.univ
  have ht' : N.factorial = N.descFactorial A.card * (F e0).card := by
    simpa [Fintype.card_perm, Fintype.card_embedding_eq] using htotal
  have hgood := hcount G
  rw [← ht, hg] at hgood
  have hn0 : 0 < N.factorial := Nat.factorial_pos _
  have ha : A.card ≤ N := by simpa using A.card_le_univ
  have hd := Nat.descFactorial_pos.mpr ha
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast (show (allIn A T).card * N.descFactorial A.card =
    T.card.descFactorial A.card * N.factorial by rw [ht', hgood]; ring)

open Classical in
private lemma rooted_ratio {N : ℕ} (s : StepList (N + 1)) :
    s.treatProb =
      ((Finset.univ.filter fun σ => s.IsSimpleWalk (rooted σ)).card : ℝ) / N.factorial := by
  classical
  let P := Finset.univ.filter fun σ => s.IsSimpleWalk (rooted σ)
  let Q := Finset.univ.filter fun π : Equiv.Perm (Fin (N + 1)) => π 0 = 0 ∧ s.IsSimpleWalk π
  have hbij : P.card = Q.card := by
    refine Finset.card_bij (fun σ _ => rooted σ) ?_ ?_ ?_
    · intro σ hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rooted_zero σ, (Finset.mem_filter.mp hσ).2⟩
    · intro σ _ τ _ h
      exact (Prod.mk.inj (Equiv.Perm.decomposeFin.symm.injective h)).2
    · intro π hπ
      rcases hp : Equiv.Perm.decomposeFin π with ⟨r, σ⟩
      have he : Equiv.Perm.decomposeFin.symm (r, σ) = π := by rw [← hp]; simp
      have hr : r = 0 := by
        rw [← Equiv.Perm.decomposeFin_symm_apply_zero r σ, he]
        exact (Finset.mem_filter.mp hπ).2.1
      subst r
      have hs : s.IsSimpleWalk (rooted σ) := by
        rw [rooted, he]
        exact (Finset.mem_filter.mp hπ).2.2
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, he⟩
  have hc : ThreeRay.simpleCount s = (N + 1) * Q.card :=
    ThreeRay.simpleCount_eq_mul_card_start_zero (by omega) s 0
  unfold StepList.treatProb
  rw [← ThreeRay.simpleCount_eq_natCard, hc, ← hbij, Nat.factorial_succ]
  change (↑((N + 1) * P.card) : ℝ) / ↑((N + 1) * N.factorial) = ↑P.card / ↑N.factorial
  push_cast
  field_simp

private def Roof {N : ℕ} (z : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ j, 0 < j → j < N → 0 < prefixSum z σ j

private lemma roof_neg {N : ℕ} (z : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    Roof (fun i => -z i) σ ↔ ∀ j, 0 < j → j < N → prefixSum z σ j < 0 := by
  simp [Roof, prefixSum, Finset.sum_neg_distrib]

private lemma neg_no_zero {N : ℕ} (z : Fin N → ℝ)
    (hno : ∀ S : Finset (Fin N), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, z i ≠ 0) :
    ∀ S : Finset (Fin N), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, -z i ≠ 0 := by
  intro S hs hn
  simpa using hno S hs hn

open Classical in
/-- Exactly two of the seam choices in every oriented residual cycle are strict extrema. -/
theorem card_extreme_seams {N : ℕ} [NeZero N] (hN : 2 ≤ N) (z : Fin N → ℝ)
    (hz : ∑ i, z i = 0)
    (hno : ∀ S : Finset (Fin N), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, z i ≠ 0)
    (τ : Equiv.Perm (Fin N)) :
    (Finset.univ.filter fun r : Fin N =>
      (∀ j, 0 < j → j < N → 0 < prefixSum z (τ * Equiv.addRight r) j) ∨
      (∀ j, 0 < j → j < N → prefixSum z (τ * Equiv.addRight r) j < 0)).card = 2 := by
  classical
  let E (y : Fin N → ℝ) := Finset.univ.filter fun r : Fin N => Roof y (τ * Equiv.addRight r)
  let w := fun i => -z i
  have hw : ∑ i, w i = 0 := by simp [w, hz]
  have he : (Finset.univ.filter fun r : Fin N =>
      (∀ j, 0 < j → j < N → 0 < prefixSum z (τ * Equiv.addRight r) j) ∨
      (∀ j, 0 < j → j < N → prefixSum z (τ * Equiv.addRight r) j < 0)) = E z ∪ E w := by
    ext r
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, w, roof_neg]
    rfl
  have hd : Disjoint (E z) (E w) := by
    apply Finset.disjoint_left.mpr
    intro r h₁ h₂
    have hpos := (Finset.mem_filter.mp h₁).2 1 (by omega) (by omega)
    have hneg := ((roof_neg z _).mp (Finset.mem_filter.mp h₂).2) 1 (by omega) (by omega)
    exact (not_lt_of_gt hpos) hneg
  rw [he, Finset.card_union_of_disjoint hd]
  exact congrArg₂ (· + ·) (card_positive_cyclic_roots_eq_one z hz hno τ)
    (card_positive_cyclic_roots_eq_one w hw (neg_no_zero z hno) τ)

open Classical in
/-- General planar sparse-backtracking bound. Label zero is the horizontal giant; t is
the number of residual retreats. The overlap subtraction uses four distinct slots, with
natural falling factorials before coercion and real subtraction after normalization. -/
theorem treatProb_le {N : ℕ} (hN : 4 ≤ N) {T : ℝ} (s : StepList (N + 1))
    {x y : Fin N → ℝ} (hg : s.steps 0 = (-T, 0)) (hv : ∀ i, s.steps i.succ = (x i, y i))
    (hm : Metric x y)
    (hno : ∀ S : Finset (Fin N), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, y i ≠ 0) :
    let t := (Finset.univ.filter fun i => x i < 0).card
    s.treatProb ≤ 2 / N + 2 * (t.descFactorial 2 : ℝ) / N.descFactorial 2 -
      (t.descFactorial 4 : ℝ) / N.descFactorial 4 := by
  classical
  let B := Finset.univ.filter fun i => x i < 0
  let L := Finset.Iio (⟨2, by omega⟩ : Fin N)
  let R := Finset.Ioi (⟨N - 3, by omega⟩ : Fin N)
  let D := allIn L B ∪ allIn R B
  let P := Finset.univ.filter fun σ => s.IsSimpleWalk (rooted σ)
  let E (z : Fin N → ℝ) := Finset.univ.filter fun σ => Roof z σ
  let w := fun i => -y i
  change s.treatProb ≤ 2 / N + 2 * (B.card.descFactorial 2 : ℝ) / N.descFactorial 2 -
    (B.card.descFactorial 4 : ℝ) / N.descFactorial 4
  have hsum := s.sum_eq_zero
  rw [Fin.sum_univ_succ, hg] at hsum
  simp_rw [hv] at hsum
  have hx : ∑ i, x i = T := by
    have hh := congrArg Prod.fst hsum
    simp [Prod.fst_sum] at hh
    linarith
  have hy : ∑ i, y i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hsum
  have hsub : P ⊆ (E y ∪ E w) ∪ D := by
    intro σ hσ
    by_cases hd : σ ∈ D
    · exact Finset.mem_union_right _ hd
    apply Finset.mem_union_left
    have notL : σ ∉ allIn L B := fun hh => hd (Finset.mem_union_left _ hh)
    have notR : σ ∉ allIn R B := fun hh => hd (Finset.mem_union_right _ hh)
    simp only [allIn, Finset.mem_filter, Finset.mem_univ, true_and, B] at notL notR
    push Not at notL notR
    obtain ⟨a, ha, hpa⟩ := notL
    obtain ⟨b, hb, hpb⟩ := notR
    have hl : a.val < 2 := (Finset.mem_Iio (α := Fin N)).mp ha
    have hr : N - 3 < b.val := (Finset.mem_Ioi (α := Fin N)).mp hb
    rcases simple_clean_extreme hN s hg hv hm hx hy σ (Finset.mem_filter.mp hσ).2
      ⟨a, hl, lt_of_le_of_ne hpa (hm.nz _).symm⟩
      ⟨b, by omega, lt_of_le_of_ne hpb (hm.nz _).symm⟩ with hh | hh
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (roof_neg _ _).2 hh⟩)
  have he : (E y).card = (N - 1).factorial := card_posRoot_eq_factorial (by omega) y hy hno
  have hw : (E w).card = (N - 1).factorial :=
    card_posRoot_eq_factorial (by omega) w (by simp [w, hy]) (neg_no_zero y hno)
  have hcnt := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcap := Finset.card_union_le (E y) (E w)
  rw [he, hw] at hcap
  have hn : P.card ≤ 2 * (N - 1).factorial + D.card := by omega
  have hL : L.card = 2 := Fin.card_Iio _
  have hR : R.card = 2 := by rw [Fin.card_Ioi]; dsimp; omega
  have hdLR : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h1 : i.val < 2 := (Finset.mem_Iio (α := Fin N)).mp hi
    have h2 : N - 3 < i.val := (Finset.mem_Ioi (α := Fin N)).mp hj
    omega
  have hLR : (L ∪ R).card = 4 := by rw [Finset.card_union_of_disjoint hdLR, hL, hR]
  have hint : allIn L B ∩ allIn R B = allIn (L ∪ R) B := by
    ext σ
    simp only [allIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      Finset.mem_union]
    aesop
  have hi := Finset.card_union_add_card_inter (allIn L B) (allIn R B)
  rw [hint] at hi
  have hireal : (D.card : ℝ) + (allIn (L ∪ R) B).card =
      (allIn L B).card + (allIn R B).card := by exact_mod_cast hi
  have hdiv := congrArg (fun a : ℝ => a / N.factorial) hireal
  simp only [add_div] at hdiv
  rw [allIn_ratio, allIn_ratio, allIn_ratio, hL, hR, hLR] at hdiv
  have hn' : (P.card : ℝ) ≤ 2 * ((N - 1).factorial : ℝ) + D.card := by exact_mod_cast hn
  have hdiv' := div_le_div_of_nonneg_right hn' (by positivity : (0 : ℝ) ≤ N.factorial)
  have hfact : N.factorial = N * (N - 1).factorial := by
    cases N with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have hratio : ((N - 1).factorial : ℝ) / N.factorial = 1 / N := by
    rw [hfact, Nat.cast_mul]
    field_simp
  rw [add_div, mul_div_assoc, hratio] at hdiv'
  rw [rooted_ratio]
  change (P.card : ℝ) / N.factorial ≤ _
  apply hdiv'.trans_eq
  linear_combination hdiv

end Rwd.GiantSeam
