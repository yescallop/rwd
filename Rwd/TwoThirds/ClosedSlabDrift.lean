/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.GiantSeamBound
public import Rwd.ConicalTail.ConeComplementSingleton

/-!
# Closed-slab drift for a fixed closing edge

Only the two ends of the actual residual word are sampled. Both slab boundaries are
included: even an endpoint contact with a nonincident edge forbids simplicity.
-/

@[expose] public section

namespace Rwd.ClosedSlab

open GiantSeam (rooted)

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

private lemma actual_hit {N : ℕ} {T : ℝ} (hT : 0 < T) (s : StepList (N + 1)) {x y : Fin N → ℝ}
    (hg : s.steps 0 = (-T, 0)) (hv : ∀ i, s.steps i.succ = (x i, y i))
    (σ : Equiv.Perm (Fin N)) (j : Fin N) (hj : 0 < j.val) (hj' : j.val + 1 < N)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hz : prefixSum y σ j.val + u * y (σ j) = 0)
    (hx : prefixSum x σ j.val + u * x (σ j) ∈ Set.Icc 0 T) :
    ¬ s.IsSimpleWalk (rooted σ) := by
  intro hs
  let X := prefixSum x σ j.val + u * x (σ j)
  have hX : X ∈ Set.Icc 0 T := hx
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

/-- Strictly one-sided central heights, without assumptions on tied heights elsewhere. -/
def CentralSign {N : ℕ} (h : ℕ) (y : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Prop :=
  (∀ k, h ≤ k → k ≤ N - h → 0 < prefixSum y σ k) ∨
  (∀ k, h ≤ k → k ≤ N - h → prefixSum y σ k < 0)

/-- Central vertices in the closed slab of a simple closed polygon lie strictly on one side
of the giant's line. This uses an actual nonincident edge even if contact is at a vertex. -/
theorem centralSign_of_simple {N h : ℕ} (hh : 1 ≤ h) (hhN : 2 * h < N)
    {T : ℝ} (hT : 0 < T) (s : StepList (N + 1)) {x y : Fin N → ℝ}
    (hg : s.steps 0 = (-T, 0)) (hv : ∀ i, s.steps i.succ = (x i, y i))
    (σ : Equiv.Perm (Fin N)) (hs : s.IsSimpleWalk (rooted σ))
    (hc : ∀ k, h ≤ k → k ≤ N - h → prefixSum x σ k ∈ Set.Icc 0 T) : CentralSign h y σ := by
  let Y := prefixSum y σ
  have step (k : ℕ) (hk : h ≤ k) (hk' : k + 1 ≤ N - h) : 0 < Y k * Y (k + 1) := by
    let j : Fin N := ⟨k, by omega⟩
    change 0 < prefixSum y σ k * prefixSum y σ (k + 1)
    rw [prefixSum_succ _ _ j.isLt]
    apply avoid_zero_pos
    intro u hu hz
    apply actual_hit hT s hg hv σ j (by dsimp [j]; omega) (by dsimp [j]; omega) hu hz _ hs
    have h₀ := hc k hk (by omega)
    have h₁ := hc (k + 1) (by omega) hk'
    rw [prefixSum_succ _ _ j.isLt] at h₁
    change prefixSum x σ k + u * x (σ j) ∈ Set.Icc 0 T
    have he : prefixSum x σ k + u * x (σ j) =
        (1 - u) * prefixSum x σ k + u * (prefixSum x σ k + x (σ j)) := by ring
    rw [he]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) h₀.1) (mul_nonneg hu.1 h₁.1)
    · calc _ ≤ (1 - u) * T + u * T :=
            add_le_add (mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.mpr hu.2))
              (mul_le_mul_of_nonneg_left h₁.2 hu.1)
        _ = T := by ring
  have ini := step h le_rfl (by omega)
  have prop (k : ℕ) (hk : h ≤ k) (hk' : k ≤ N - h) : 0 < Y h * Y k := by
    induction k, hk using Nat.le_induction with
    | base =>
      rcases mul_pos_iff.mp ini with hp | hn
      · exact mul_pos hp.1 hp.1
      · exact mul_pos_of_neg_of_neg hn.1 hn.1
    | succ k hk ih =>
      have h₁ := ih (by omega)
      have h₂ := step k hk hk'
      rcases mul_pos_iff.mp h₁ with ha | ha <;> rcases mul_pos_iff.mp h₂ with hb | hb
      · exact mul_pos ha.1 hb.2
      · linarith [ha.2, hb.1]
      · linarith [ha.2, hb.1]
      · exact mul_pos_of_neg_of_neg ha.1 hb.2
  rcases mul_pos_iff.mp ini with hp | hn
  · exact Or.inl fun k hk hk' => pos_of_mul_pos_right (prop k hk hk') hp.1.le
  · right
    intro k hk hk'
    rcases mul_pos_iff.mp (prop k hk hk') with ha | ha
    · linarith [ha.1, hn.1]
    · exact ha.2

/-- Minimize height, then the outgoing *label*, not the position in a rooted word. -/
private lemma label_min {N : ℕ} [NeZero N] (H : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    ∃ a, (∀ i, H a ≤ H i) ∧ ∀ i, H i = H a → τ a ≤ τ i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ H Finset.univ_nonempty
  let A := Finset.univ.filter fun j => H j = H i
  have hne : A.Nonempty := ⟨i, by simp [A]⟩
  obtain ⟨a, ha, ht⟩ := Finset.exists_min_image A τ hne
  have he := (Finset.mem_filter.mp ha).2
  exact ⟨a, fun j => he.trans_le (hi j (Finset.mem_univ _)),
    fun j hj => ht j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans he⟩)⟩

open Classical in
/-- Unconditional rotor cap, on every oriented residual cycle, with tied heights allowed. -/
theorem card_centralSign_rotations {N h : ℕ} [NeZero N] (hh : 1 ≤ h) (hhN : 2 * h < N)
    (y : Fin N → ℝ) (hy : ∑ i, y i = 0) (τ : Equiv.Perm (Fin N)) :
    (Finset.univ.filter fun r : Fin N => CentralSign h y (τ * Equiv.addRight r)).card ≤
      min N (4 * h - 2) := by
  classical
  let H (j : Fin N) := prefixSum y τ j.val
  obtain ⟨a, hmin, _⟩ := label_min H τ
  obtain ⟨b, hmax, _⟩ := label_min (fun j => -H j) τ
  let lo : Fin N := ⟨h, by omega⟩
  let hi : Fin N := ⟨N - h, by omega⟩
  let J := Finset.Icc lo hi
  let miss (v : Fin N) := Finset.univ.filter fun r => v - r ∉ J
  have hmiss (v : Fin N) : (miss v).card ≤ 2 * h - 1 := by
    have hle : (miss v).card ≤ Jᶜ.card :=
      Finset.card_le_card_of_injOn (fun r => v - r)
        (fun _ hr => Finset.mem_compl.mpr (Finset.mem_filter.mp hr).2)
        (fun _ _ _ _ he => sub_right_injective he)
    rw [Finset.card_compl, Fintype.card_fin, Fin.card_Icc] at hle
    dsimp only [lo, hi] at hle
    omega
  apply le_min
  · trans Fintype.card (Fin N)
    · exact Finset.card_le_univ _
    · simp
  have hsub : (Finset.univ.filter fun r : Fin N => CentralSign h y (τ * Equiv.addRight r)) ⊆
      miss a ∪ miss b := by
    intro r hr
    have escape (v : Fin N) (hzero : (v - r) ∈ J →
        prefixSum y (τ * Equiv.addRight r) (v - r).val ≠ H v - H r) : r ∈ miss v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => hzero hmem ?_⟩
      simpa only [sub_add_cancel] using prefixSum_shift_zero y hy τ r (v - r)
    rcases (Finset.mem_filter.mp hr).2 with hp | hn
    · apply Finset.mem_union_left _ (escape a ?_)
      intro ha he
      have hh' := hp _ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
      linarith [hmin r]
    · apply Finset.mem_union_right _ (escape b ?_)
      intro hb he
      have hh' := hn _ (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
      linarith [hmax r]
  have hcnt := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := hmiss a
  have := hmiss b
  omega

open Classical in
private lemma central_ratio {N h : ℕ} (hh : 1 ≤ h) (hhN : 2 * h < N)
    (y : Fin N → ℝ) (hy : ∑ i, y i = 0) :
    ((Finset.univ.filter (CentralSign h y)).card : ℝ) / N.factorial ≤
      (min N (4 * h - 2) : ℕ) / (N : ℝ) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let P := CentralSign h y
  let K := min N (4 * h - 2)
  have hc (r : Fin N) : (Finset.univ.filter fun σ => P (σ * Equiv.addRight r)).card =
      (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun σ _ => σ * Equiv.addRight r) ?_ ?_ ?_
    · intro σ hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
    · exact fun _ _ _ _ he => mul_right_cancel he
    · intro σ hσ
      have he : σ * (Equiv.addRight r)⁻¹ * Equiv.addRight r = σ := by
        rw [mul_assoc, inv_mul_cancel, mul_one]
      refine ⟨σ * (Equiv.addRight r)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
      rw [he]
      exact (Finset.mem_filter.mp hσ).2
  have hdouble : N * (Finset.univ.filter P).card =
      ∑ σ : Equiv.Perm (Fin N), (Finset.univ.filter fun r => P (σ * Equiv.addRight r)).card := by
    calc _ = ∑ r : Fin N, (Finset.univ.filter fun σ => P (σ * Equiv.addRight r)).card := by
            simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = _ := by simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hcount : N * (Finset.univ.filter P).card ≤ N.factorial * K := by
    rw [hdouble]
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin N), K :=
            Finset.sum_le_sum fun σ _ => card_centralSign_rotations hh hhN y hy σ
        _ = _ := by simp [Fintype.card_perm]
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < N by omega))).mpr
  change _ * (N : ℝ) ≤ (K : ℝ) * N.factorial
  rw [mul_comm _ (N : ℝ), mul_comm (K : ℝ)]
  simpa only [Nat.cast_mul] using
    (Nat.cast_le.mpr hcount : ((N * (Finset.univ.filter P).card : ℕ) : ℝ) ≤ (N.factorial * K : ℕ))

open Classical in
/-- Labeled subsets of the given size whose longitudinal sum is strictly negative. -/
noncomputable def badSets {N : ℕ} (x : Fin N → ℝ) (k : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ.powersetCard k).filter fun B => ∑ i ∈ B, x i < 0

open Classical in
/-- Permutations whose sum at the specified set of positions is strictly negative. -/
noncomputable def badAt {N : ℕ} (x : Fin N → ℝ) (A : Finset (Fin N)) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ => (∑ i ∈ A, x (σ i)) < 0

/-- Exact subset-sum marginal at *any* specified set of positions of a uniform word. -/
theorem badAt_ratio {N k : ℕ} (x : Fin N → ℝ) (A : Finset (Fin N)) (hA : A.card = k) :
    ((badAt x A).card : ℝ) / N.factorial = ((badSets x k).card : ℝ) / N.choose k := by
  classical
  let f (σ : Equiv.Perm (Fin N)) := A.map σ.toEmbedding
  have hmem (σ : Equiv.Perm (Fin N)) : f σ ∈ badSets x k ↔ (∑ i ∈ A, x (σ i)) < 0 := by
    simp [f, badSets, hA, Finset.sum_map]
  have hfiber (B : Finset (Fin N)) (hB : B ∈ badSets x k) :
      (Finset.univ.filter fun σ => f σ = B).card = k.factorial * (N - k).factorial := by
    have hBc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    have he : (Finset.univ.filter fun σ => f σ = B) =
        (Finset.univ.filter fun σ => ConeComplementCore.corePositions B σ = A) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        subst B
        ext i
        simp [f, ConeComplementCore.corePositions]
      · intro h
        ext b
        have heq := Finset.ext_iff.mp h (σ.symm b)
        simpa [f, ConeComplementCore.corePositions, Finset.mem_map_equiv, iff_comm] using heq
    rw [he]
    exact ConeComplementSingleton.card_perm_corePositions_eq B A hBc hA
  have hcard : (badAt x A).card = (badSets x k).card * (k.factorial * (N - k).factorial) := by
    have he : badAt x A = Finset.univ.filter fun σ => f σ ∈ badSets x k := by
      ext σ
      simp [badAt, hmem]
    rw [he, ← Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.sum_const_nat hfiber
  have hk : k ≤ N := by simpa [hA] using A.card_le_univ
  have hc := Nat.choose_pos hk
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast (show (badAt x A).card * N.choose k = (badSets x k).card * N.factorial by
    rw [hcard, ← Nat.choose_mul_factorial_mul_factorial hk]
    ring)

private lemma union_ratio {N : ℕ} (x : Fin N → ℝ) (J : Finset ℕ)
    (A : ℕ → Finset (Fin N)) (hA : ∀ k ∈ J, (A k).card = k) :
    ((J.biUnion fun k => badAt x (A k)).card : ℝ) / N.factorial ≤
      ∑ k ∈ J, ((badSets x k).card : ℝ) / N.choose k := by
  have h : (J.biUnion fun k => badAt x (A k)).card ≤ ∑ k ∈ J, (badAt x (A k)).card :=
    Finset.card_biUnion_le
  calc _ ≤ (∑ k ∈ J, ((badAt x (A k)).card : ℝ)) / N.factorial := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast h
      _ = _ := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        simp_rw [← div_eq_mul_inv]
        exact Finset.sum_congr rfl fun k hk => badAt_ratio x _ (hA k hk)

/-- Closed-slab bound for the actual polygon, with no separation, genericity, or slope
assumptions. Both endpoints of the sum are included and each marginal uses strict negativity. -/
theorem treatProb_le {N h : ℕ} (hh : 1 ≤ h) (hhN : 2 * h < N) {T : ℝ} (hT : 0 < T)
    (s : StepList (N + 1)) {x y : Fin N → ℝ} (hg : s.steps 0 = (-T, 0))
    (hv : ∀ i, s.steps i.succ = (x i, y i)) :
    s.treatProb ≤ min 1 (min (N : ℝ) (4 * (h : ℝ) - 2) / N +
      2 * ∑ k ∈ Finset.Icc h (N - h), ((badSets x k).card : ℝ) / N.choose k) := by
  classical
  apply le_min s.treatProb_le_one
  have hsum := s.sum_eq_zero
  rw [Fin.sum_univ_succ, hg] at hsum
  simp_rw [hv] at hsum
  have hx : ∑ i, x i = T := by
    have he := congrArg Prod.fst hsum
    simp [Prod.fst_sum] at he
    linarith
  have hy : ∑ i, y i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hsum
  let P := Finset.univ.filter fun σ => s.IsSimpleWalk (rooted σ)
  let E := Finset.univ.filter (CentralSign h y)
  let J := Finset.Icc h (N - h)
  let A (k : ℕ) := Finset.univ.filter fun i : Fin N => i.val < k
  let B (k : ℕ) := (A (N - k))ᶜ
  let L := J.biUnion fun k => badAt x (A k)
  let R := J.biUnion fun k => badAt x (B k)
  have hA (k : ℕ) (hk : k < N) : (A k).card = k := by
    let j : Fin N := ⟨k, hk⟩
    have he : A k = Finset.Iio j := by ext i; simp [A, j, Fin.lt_def]
    rw [he, Fin.card_Iio]
  have hL := union_ratio x J A fun k hk => hA k (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hR := union_ratio x J B (by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    simp only [B, Finset.card_compl, Fintype.card_fin]
    rw [hA _ (by omega)]
    omega)
  have hsub : P ⊆ E ∪ L ∪ R := by
    intro σ hσ
    by_cases hr : σ ∈ R
    · exact Finset.mem_union_right _ hr
    apply Finset.mem_union_left
    by_cases hl : σ ∈ L
    · exact Finset.mem_union_right _ hl
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, centralSign_of_simple hh hhN hT s hg hv σ
      (Finset.mem_filter.mp hσ).2 ?_⟩
    intro k hk₁ hk₂
    have hk : k ∈ J := Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩
    have hc : N - k ∈ J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have left : ¬ (∑ i ∈ A k, x (σ i)) < 0 := fun hn =>
      hl (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩)
    have right : ¬ (∑ i ∈ B (N - k), x (σ i)) < 0 := fun hn =>
      hr (Finset.mem_biUnion.mpr ⟨N - k, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩)
    have he : B (N - k) = (A k)ᶜ := by simp only [B, show N - (N - k) = k by omega]
    rw [he] at right
    have hfull := Finset.sum_add_sum_compl (A k) (fun i => x (σ i))
    rw [Equiv.sum_comp σ x, hx] at hfull
    exact ⟨le_of_not_gt left, by change (∑ i ∈ A k, x (σ i)) ≤ T; linarith⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have he := Finset.card_union_le E L
  have hn : P.card ≤ E.card + L.card + R.card := by omega
  have hr := central_ratio hh hhN y hy
  rw [Nat.cast_min, Nat.cast_sub (by omega : 2 ≤ 4 * h), Nat.cast_mul] at hr
  norm_num only [Nat.cast_ofNat] at hr
  rw [rooted_ratio]
  calc (P.card : ℝ) / N.factorial ≤ (E.card + L.card + R.card : ℝ) / N.factorial := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast hn
      _ = (E.card : ℝ) / N.factorial + L.card / (N.factorial : ℝ) +
          R.card / (N.factorial : ℝ) := by rw [add_div, add_div]
      _ ≤ _ := by
          dsimp only [E, L, R, J] at *
          linarith only [hr, hL, hR]

/-- Nonnegative longitudinal increments give the sharp two-over-N bound even with height ties. -/
theorem treatProb_le_nonneg {N : ℕ} (hN : 2 < N) {T : ℝ} (hT : 0 < T)
    (s : StepList (N + 1)) {x y : Fin N → ℝ} (hg : s.steps 0 = (-T, 0))
    (hv : ∀ i, s.steps i.succ = (x i, y i)) (hx : ∀ i, 0 ≤ x i) :
    s.treatProb ≤ 2 / N := by
  classical
  have he (k : ℕ) : badSets x k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => hx i)) (Finset.mem_filter.mp hS).2
  have hh := (treatProb_le (h := 1) (by decide) (by omega) hT s hg hv).trans (min_le_right _ _)
  norm_num [he] at hh
  rwa [min_eq_right (by exact_mod_cast hN.le : (2 : ℝ) ≤ N)] at hh

end Rwd.ClosedSlab
