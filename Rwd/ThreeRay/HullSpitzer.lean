/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.LowDepth

/-!
# Exact Distribution-Free Convex-Hull Laws for Planar Zero-Sum Bridges

This module establishes the exact, distribution-free convex-hull edge law and expectations for
uniformly random permutations of any general-position zero-sum step list `s : StepList n`
(`3 ≤ n`), corresponding to the `d = 2` bridge case of Baxter / Kabluchko--Vysotsky--Zaporozhets:

* `Rwd.card_posRoot_eq_factorial`: Exact Raney Cycle Lemma — for any zero-sum `z : Fin m → ℝ`
  (`m ≥ 1`) with no nonempty proper subset summing to `0`, exactly `(m - 1)!` permutations
  `σ : Equiv.Perm (Fin m)` have all proper prefix sums strictly positive.
* `Rwd.StepList.IsCcwHullEdge`: the chord from waypoint `i` to waypoint `i + k` (mod `n`) has all
  other waypoints strictly to its left (`0 < det2 (v_{i+k} - v_i) (v_j - v_i)`).
* `Rwd.StepList.card_isCcwHullEdge_eq`: for every `k ∈ {1, ..., n - 1}` and every `i : Fin n`, the
  number of permutations `π ∈ S_n` where `(i, i + k)` is a CCW hull edge is **exact** and
  distribution-free:
  `k * (n - k) * card = n!`.
* `Rwd.StepList.expected_ccwHullEdgeCount_eq`: the expected number of CCW convex-hull edges
  (equivalently, extreme vertices of `conv(γ_{s,π})`) is **exact**:
  `(1 / n!) ∑_π ccwHullEdgeCount π = 2 * harmonicSum (n - 1)`.
* `Rwd.StepList.expected_hullWinding_eq`: the expected hull winding number
  `W_hull(π) = (1 / n) ∑_{e ∈ E_CCW(π)} |e|` is **exact**:
  `(1 / n!) ∑_π hullWinding π = harmonicSum (n - 1)`.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

/-! ### Section 1: Exact Raney Cycle Lemma (strictly positive proper prefix sums) -/

open Classical in
open Classical in
/-- For a zero-sum tuple `z : Fin m → ℝ` (`m ≥ 1`) whose proper cyclic shifts have distinct
prefix sums, a cyclic shift `r : Fin m` has all proper prefix sums strictly positive iff `r` is
the unique strict minimizer of `prefixSum z τ`. -/
lemma positive_root_iff_strict_min {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) (r : Fin m) :
    (∀ j : ℕ, 0 < j → j < m → 0 < prefixSum z (τ * Equiv.addRight r) j) ↔
      ∀ a : Fin m, a ≠ r → prefixSum z τ r.val < prefixSum z τ a.val := by
  have hneg : ∑ i : Fin m, (-z i) = 0 := by rw [Finset.sum_neg_distrib, hz, neg_zero]
  have hps : ∀ (σ : Equiv.Perm (Fin m)) (j : ℕ),
      prefixSum (fun i => -z i) σ j = -prefixSum z σ j := by
    intro σ j
    unfold prefixSum
    rw [Finset.sum_neg_distrib]
  have hiff := negative_root_iff_strict_max (fun i => -z i) hneg τ r
  simp_rw [hps, neg_lt_zero, neg_lt_neg_iff] at hiff
  exact hiff

/-- If no nonempty proper subset of `Fin m` sums to `0` under `z`, then all `m` prefix sums
`prefixSum z τ a.val` (`a : Fin m`) are pairwise distinct. -/
lemma prefixSum_injective_of_no_zero_subset {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hno : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, z i ≠ 0)
    (τ : Equiv.Perm (Fin m)) :
    Function.Injective (fun a : Fin m => prefixSum z τ a.val) := by
  intro a b hab
  by_contra hne
  wlog hlt : a.val < b.val generalizing a b
  · exact this hab.symm (Ne.symm hne) (by omega)
  let I : Finset (Fin m) := Finset.univ.filter fun i : Fin m => a.val ≤ i.val ∧ i.val < b.val
  let S : Finset (Fin m) := I.image τ
  have hIne : I.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩
  have hSne : S.Nonempty := hIne.image τ
  have hSnu : S ≠ Finset.univ := by
    intro hU
    have hb_mem : τ b ∈ S := by rw [hU]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hb_mem with ⟨i, hi, heq⟩
    have hib : i = b := τ.injective heq
    have hi_lt := (Finset.mem_filter.mp hi).2.2
    rw [hib] at hi_lt; exact lt_irrefl _ hi_lt
  have hsum_zero : ∑ x ∈ S, z x = 0 := by
    rw [Finset.sum_image (fun x _ y _ h => τ.injective h)]
    have hsplit : (Finset.univ.filter fun i : Fin m => i.val < b.val) =
        (Finset.univ.filter fun i : Fin m => i.val < a.val) ∪ I := by
      ext i
      simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => i.val < a.val) I := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hpb : prefixSum z τ b.val = prefixSum z τ a.val + ∑ i ∈ I, z (τ i) := by
      unfold prefixSum
      rw [hsplit, Finset.sum_union hdisj]
    linarith
  exact hno S hSne hSnu hsum_zero

open Classical in
/-- **Exact Raney Cycle Lemma (per-cycle)**:
if `∑ z_i = 0` and no nonempty proper subset sums to `0`, then every permutation `τ ∈ S_m` has
**exact count 1** of cyclic shifts `r : Fin m` whose proper prefix sums are all
strictly positive. -/
theorem card_positive_cyclic_roots_eq_one {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0)
    (hno : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, z i ≠ 0)
    (τ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun r : Fin m =>
      ∀ j : ℕ, 0 < j → j < m → 0 < prefixSum z (τ * Equiv.addRight r) j).card = 1 := by
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  obtain ⟨r₀, _, hr₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun a : Fin m => prefixSum z τ a.val) hne_univ
  have hinj := prefixSum_injective_of_no_zero_subset z hno τ
  have hr₀_strict : ∀ a : Fin m, a ≠ r₀ →
      prefixSum z τ r₀.val < prefixSum z τ a.val := by
    intro a ha
    exact lt_of_le_of_ne (hr₀_min a (Finset.mem_univ a))
      (fun heq => ha (hinj heq.symm))
  have hfilt : (Finset.univ.filter fun r : Fin m =>
      ∀ j : ℕ, 0 < j → j < m → 0 < prefixSum z (τ * Equiv.addRight r) j) = {r₀} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      positive_root_iff_strict_min z hz τ r]
    constructor
    · intro hr
      by_contra hne
      linarith [hr r₀ (Ne.symm hne), hr₀_strict r hne]
    · rintro rfl
      exact hr₀_strict
  rw [hfilt, Finset.card_singleton]

open Classical in
/-- **Exact Raney Cycle Lemma (permutation count)**:
if `m ≥ 1`, `∑ z_i = 0`, and no nonempty proper subset sums to `0`, then **exactly `(m - 1)!`**
permutations `σ : Equiv.Perm (Fin m)` have all proper prefix sums strictly positive. -/
theorem card_posRoot_eq_factorial {m : ℕ} (hm : 1 ≤ m) (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0)
    (hno : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, z i ≠ 0) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
      ∀ j : ℕ, 0 < j → j < m → 0 < prefixSum z σ j).card = (m - 1).factorial := by
  have : NeZero m := ⟨by omega⟩
  let P : Equiv.Perm (Fin m) → Prop :=
    fun σ => ∀ j : ℕ, 0 < j → j < m → 0 < prefixSum z σ j
  have hdouble :
      m * (Finset.univ.filter P).card =
        ∑ σ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m => P (σ * Equiv.addRight r)).card := by
    have h1 :
        m * (Finset.univ.filter P).card =
          ∑ r : Fin m, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            P (σ * Equiv.addRight r)).card := by
      have hconst : ∀ r : Fin m,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            P (σ * Equiv.addRight r)).card = (Finset.univ.filter P).card := fun r => by
        refine Finset.card_bij (fun σ _ => σ * Equiv.addRight r) ?_ ?_ ?_
        · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
        · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
        · intro τ hτ
          refine ⟨τ * (Equiv.addRight r)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [mul_assoc, inv_mul_cancel, mul_one]; exact (Finset.mem_filter.mp hτ).2
          · rw [mul_assoc, inv_mul_cancel, mul_one]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h1]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum :
      ∑ σ : Equiv.Perm (Fin m),
        (Finset.univ.filter fun r : Fin m => P (σ * Equiv.addRight r)).card = m.factorial := by
    calc
      ∑ σ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m => P (σ * Equiv.addRight r)).card
          = ∑ _σ : Equiv.Perm (Fin m), 1 :=
            Finset.sum_congr rfl fun σ _ => card_positive_cyclic_roots_eq_one z hz hno σ
      _ = m.factorial := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              smul_eq_mul, mul_one]
  rw [hsum] at hdouble
  have hm_fac : m * (m - 1).factorial = m.factorial := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (hdouble.trans hm_fac.symm)

/-! ### Section 2: Exact Distribution-Free CCW Hull-Edge Law -/

namespace StepList

/-- The chord from waypoint `0` to waypoint `k` (`1 ≤ k < n`) is a *strict CCW hull edge* of
`γ_{s, π}` if every other waypoint `v_j` (`0 < j < n`, `j ≠ k`) lies strictly to the left of
`v_k = s.waypoint π k`. -/
def IsCcwHullEdgeAtZero {n : ℕ} (s : StepList n) (k : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin n, j.val ≠ 0 → j.val ≠ k → 0 < det2 (s.waypoint π k) (s.waypoint π j.val)

/-- The chord from waypoint `i` to waypoint `i + k` (mod `n`) is a *strict CCW hull edge* of
`γ_{s, π}` (defined via cyclic shift by `i`). -/
def IsCcwHullEdge {n : ℕ} [NeZero n] (s : StepList n) (i : Fin n) (k : ℕ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  s.IsCcwHullEdgeAtZero k (π * Equiv.addRight i)

open Classical in
/-- For a fixed subset `A : Finset (Fin n)` of size `k` (`1 ≤ k < n`), the set of permutations
`π ∈ S_n` whose first `k` steps are precisely `A` and for which `[0, v_k]` is a strict CCW hull
edge has **exact cardinality `(k - 1)! * (n - k - 1)!`**. -/
lemma card_isCcwHullEdgeAtZero_fixedSet {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {s : StepList n} (hgp : s.IsGeneralPosition)
    (A : Finset (Fin n)) (hA : A.card = k) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      (Finset.univ.filter fun i : Fin n => i.val < k).image π = A ∧
      s.IsCcwHullEdgeAtZero k π).card = (k - 1).factorial * (n - k - 1).factorial := by
  let m := n - k
  have hm1 : 1 ≤ m := by omega
  have hkm : k + m = n := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc_card : Aᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
  have hAc_ne : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
  -- Fix bijections `eA : Fin k ≃ A` and `eB : Fin m ≃ Aᶜ`.
  let eA : Fin k ≃ {x : Fin n // x ∈ A} :=
    (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let eB : Fin m ≃ {x : Fin n // x ∈ Aᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hAc_card)).symm
  let w : Plane := ∑ x ∈ A, s.steps x
  let zA : Fin k → ℝ := fun a => det2 w (s.steps (eA a).val)
  let zB : Fin m → ℝ := fun b => det2 w (s.steps (eB b).val)
  have hzA_sum : ∑ a : Fin k, zA a = 0 := by
    have hsum_A : ∑ a : Fin k, s.steps (eA a).val = w := by
      calc ∑ a : Fin k, s.steps (eA a).val
          = ∑ x : {x : Fin n // x ∈ A}, s.steps x.val :=
            Fintype.sum_equiv eA _ _ fun _ => rfl
        _ = ∑ x ∈ A, s.steps x := Finset.sum_coe_sort A s.steps
    change ∑ a : Fin k, det2Linear w (s.steps (eA a).val) = 0
    rw [← map_sum, hsum_A]
    exact det2_self w
  have hzB_sum : ∑ b : Fin m, zB b = 0 := by
    have hsum_B : ∑ b : Fin m, s.steps (eB b).val = -w := by
      have htot : ∑ x ∈ A, s.steps x + ∑ x ∈ Aᶜ, s.steps x = 0 := by
        rw [Finset.sum_add_sum_compl, s.sum_eq_zero]
      calc ∑ b : Fin m, s.steps (eB b).val
          = ∑ x : {x : Fin n // x ∈ Aᶜ}, s.steps x.val :=
            Fintype.sum_equiv eB _ _ fun _ => rfl
        _ = ∑ x ∈ Aᶜ, s.steps x := Finset.sum_coe_sort Aᶜ s.steps
        _ = -w := eq_neg_of_add_eq_zero_right htot
    change ∑ b : Fin m, det2Linear w (s.steps (eB b).val) = 0
    rw [← map_sum, hsum_B, det2Linear_apply, det2_neg_right, det2_self, neg_zero]
  have hzA_no : ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ → ∑ a ∈ S, zA a ≠ 0 := by
    intro S hSne hSnu
    let S' : Finset (Fin n) := S.image (fun a => (eA a).val)
    let T' : Finset (Fin n) := (Finset.univ \ S).image (fun a => (eA a).val)
    have hinjA : Function.Injective (fun a : Fin k => (eA a).val) :=
      Subtype.val_injective.comp eA.injective
    have hS'_ne : S'.Nonempty := hSne.image _
    have hT'_ne : T'.Nonempty := by
      have : (Finset.univ \ S).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hsub; exact hSnu (Finset.eq_univ_iff_forall.mpr fun x =>
          hsub (Finset.mem_univ x))
      exact this.image _
    have hdisj : Disjoint S' T' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a2, ha2, heq⟩
      have h12 : a1 = a2 := hinjA heq.symm
      subst h12
      exact (Finset.mem_sdiff.mp ha2).2 ha1
    have hunion : S' ∪ T' = A := by
      ext x
      simp only [S', T', Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact (eA a).property
      · intro hx
        by_cases hmem : eA.symm ⟨x, hx⟩ ∈ S
        · left; exact ⟨eA.symm ⟨x, hx⟩, hmem, by simp⟩
        · right; exact ⟨eA.symm ⟨x, hx⟩, hmem, by simp⟩
    have hunion_nu : S' ∪ T' ≠ Finset.univ := by
      rw [hunion]; intro hU; rw [hU, Finset.card_univ, Fintype.card_fin] at hA; omega
    have hdet_ne := hgp.2 S' T' hdisj hS'_ne hT'_ne hunion_nu
    have hsum_eq : ∑ a ∈ S, zA a = det2 (∑ x ∈ T', s.steps x) (∑ x ∈ S', s.steps x) := by
      have hw_split : w = ∑ x ∈ S', s.steps x + ∑ x ∈ T', s.steps x := by
        change ∑ x ∈ A, s.steps x = _
        rw [← hunion, Finset.sum_union hdisj]
      have hsumS : ∑ a ∈ S, s.steps (eA a).val = ∑ x ∈ S', s.steps x :=
        (Finset.sum_image (fun x _ y _ h => hinjA h)).symm
      calc ∑ a ∈ S, zA a
          = det2 w (∑ a ∈ S, s.steps (eA a).val) := by
            change ∑ a ∈ S, det2Linear w (s.steps (eA a).val) = det2Linear w _
            rw [← map_sum]
        _ = det2 (∑ x ∈ S', s.steps x + ∑ x ∈ T', s.steps x) (∑ x ∈ S', s.steps x) := by
            rw [hw_split, hsumS]
        _ = det2 (∑ x ∈ T', s.steps x) (∑ x ∈ S', s.steps x) := by
            rw [det2_add_left, det2_self, zero_add]
    rw [hsum_eq, det2_swap]
    exact neg_ne_zero.mpr hdet_ne
  have hzB_no : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ → ∑ b ∈ S, zB b ≠ 0 := by
    intro S hSne hSnu
    let S' : Finset (Fin n) := S.image (fun b => (eB b).val)
    have hinjB : Function.Injective (fun b : Fin m => (eB b).val) :=
      Subtype.val_injective.comp eB.injective
    have hS'_ne : S'.Nonempty := hSne.image _
    have hS'_sub : S' ⊆ Aᶜ := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact (eB b).property
    have hdisj : Disjoint A S' := Finset.disjoint_left.mpr fun x hxA hxS =>
      Finset.mem_compl.mp (hS'_sub hxS) hxA
    have hunion_nu : A ∪ S' ≠ Finset.univ := by
      intro hU
      have hcard_S' : S'.card = S.card := Finset.card_image_of_injective S hinjB
      have hS_lt : S.card < m := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSnu)
        simpa using this
      have hcard_U : (A ∪ S').card = n := by rw [hU, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj, hA, hcard_S'] at hcard_U
      omega
    have hdet_ne := hgp.2 A S' hdisj hA_ne hS'_ne hunion_nu
    have hsum_eq : ∑ b ∈ S, zB b = det2 (∑ x ∈ A, s.steps x) (∑ x ∈ S', s.steps x) := by
      have hsumS : ∑ b ∈ S, s.steps (eB b).val = ∑ x ∈ S', s.steps x :=
        (Finset.sum_image (fun x _ y _ h => hinjB h)).symm
      change ∑ b ∈ S, det2Linear w (s.steps (eB b).val) = _
      rw [← map_sum, hsumS]; rfl
    rw [hsum_eq]
    exact hdet_ne
  -- Bijection between valid permutations `π` and pairs `(σA, σB)` with strictly positive proper
  -- prefix sums!
  let PA : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun σ => ∀ j : ℕ, 0 < j → j < k → 0 < prefixSum zA σ j
  let PB : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun σ => ∀ j : ℕ, 0 < j → j < m → 0 < prefixSum zB σ j
  have hPA : PA.card = (k - 1).factorial := card_posRoot_eq_factorial hk1 zA hzA_sum hzA_no
  have hPB : PB.card = (m - 1).factorial := card_posRoot_eq_factorial hm1 zB hzB_sum hzB_no
  let buildPerm : Equiv.Perm (Fin k) × Equiv.Perm (Fin m) → Equiv.Perm (Fin n) := fun ⟨σA, σB⟩ =>
    { toFun := fun i =>
        if h : i.val < k then (eA (σA ⟨i.val, h⟩)).val
        else (eB (σB ⟨i.val - k, by omega⟩)).val
      invFun := fun x =>
        if h : x ∈ A then ⟨(σA⁻¹ (eA.symm ⟨x, h⟩)).val, by omega⟩
        else ⟨k + (σB⁻¹ (eB.symm ⟨x, Finset.mem_compl.mpr h⟩)).val, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < k
        · simp only [h, ↓reduceDIte]
          have hmem : (eA (σA ⟨i.val, h⟩)).val ∈ A := (eA _).property
          simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          change (⟨(σA.symm (σA ⟨i.val, h⟩)).val, _⟩ : Fin n) = i
          simp
        · simp only [h, ↓reduceDIte]
          have hnmem : (eB (σB ⟨i.val - k, by omega⟩)).val ∉ A :=
            Finset.mem_compl.mp (eB _).property
          simp only [hnmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          change (⟨k + (σB.symm (σB ⟨i.val - k, _⟩)).val, _⟩ : Fin n) = i
          apply Fin.ext; simp only [Equiv.symm_apply_apply]; omega
      right_inv := fun x => by
        by_cases h : x ∈ A
        · simp only [h, ↓reduceDIte]
          have hlt : (σA⁻¹ (eA.symm ⟨x, h⟩)).val < k := (σA⁻¹ _).isLt
          simp
        · simp only [h, ↓reduceDIte]
          have hnlt : ¬ (k + (σB⁻¹ (eB.symm ⟨x, Finset.mem_compl.mpr h⟩)).val < k) := by omega
          simp only [hnlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
          change (eB (σB (σB.symm (eB.symm ⟨x, _⟩)))).val = x
          simp }
  have hcard_eq :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        (Finset.univ.filter fun i : Fin n => i.val < k).image π = A ∧
        s.IsCcwHullEdgeAtZero k π).card = (PA ×ˢ PB).card := by
    symm
    refine Finset.card_bij (fun p _ => buildPerm p) ?_ ?_ ?_
    · rintro ⟨σA, σB⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hσA, hσB⟩
      have hposA := (Finset.mem_filter.mp hσA).2
      have hposB := (Finset.mem_filter.mp hσB).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; simp [buildPerm, hi]
        · intro hx
          refine ⟨⟨(σA⁻¹ (eA.symm ⟨x, hx⟩)).val, by omega⟩, (σA⁻¹ _).isLt, ?_⟩
          simp [buildPerm]
      · have hwp_k : s.waypoint (buildPerm (σA, σB)) k = w := by
          unfold waypoint
          have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
              s.steps (buildPerm (σA, σB) i) = ∑ a : Fin k, s.steps (eA (σA a)).val := by
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro a _; exact ⟨⟨a.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
            · intro i hi; have hlt := (Finset.mem_filter.mp hi).2; simp [buildPerm, hlt]
          rw [hbij]
          calc ∑ a : Fin k, s.steps (eA (σA a)).val
              = ∑ a : Fin k, s.steps (eA a).val := Fintype.sum_equiv σA _ _ fun _ => rfl
            _ = ∑ x : {x : Fin n // x ∈ A}, s.steps x.val :=
                Fintype.sum_equiv eA _ _ fun _ => rfl
            _ = w := Finset.sum_coe_sort A s.steps
        intro j hj0 hjk
        rw [hwp_k]
        rcases lt_or_gt_of_ne hjk with hj_lt | hj_gt
        · have hdet_eq : det2 w (s.waypoint (buildPerm (σA, σB)) j.val) =
              prefixSum zA σA j.val := by
            unfold waypoint prefixSum
            rw [show det2 w _ = det2Linear w _ from rfl, map_sum]
            refine Finset.sum_bij (fun i hi => ⟨i.val, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro a ha
              have ha_lt := (Finset.mem_filter.mp ha).2
              exact ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt⟩, rfl⟩
            · intro i hi
              have hi_lt : i.val < k := by have := (Finset.mem_filter.mp hi).2; omega
              simp [buildPerm, hi_lt, zA]
          rw [hdet_eq]
          exact hposA j.val (by omega) hj_lt
        · have hdet_eq : det2 w (s.waypoint (buildPerm (σA, σB)) j.val) =
              prefixSum zB σB (j.val - k) := by
            have hsplit : s.waypoint (buildPerm (σA, σB)) j.val =
                w + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val ∧ i.val < j.val),
                  s.steps (buildPerm (σA, σB) i) := by
              rw [← hwp_k]
              unfold waypoint
              have hU : (Finset.univ.filter fun i : Fin n => i.val < j.val) =
                  (Finset.univ.filter fun i : Fin n => i.val < k) ∪
                  (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ i.val < j.val) := by
                ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              have hD : Disjoint (Finset.univ.filter fun i : Fin n => i.val < k)
                  (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ i.val < j.val) := by
                rw [Finset.disjoint_left]; intro i h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
              rw [hU, Finset.sum_union hD]
            rw [hsplit, det2_add_right, det2_self, zero_add]
            unfold prefixSum
            rw [show det2 w _ = det2Linear w _ from rfl, map_sum]
            refine Finset.sum_bij (fun i hi => ⟨i.val - k, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
            · intro i hi
              have h := (Finset.mem_filter.mp hi).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
            · intro i₁ hi₁ i₂ hi₂ h
              have h1 := (Finset.mem_filter.mp hi₁).2.1
              have h2 := (Finset.mem_filter.mp hi₂).2.1
              have hv := congrArg Fin.val h; dsimp at hv
              exact Fin.ext (by omega)
            · intro b hb
              have hb_lt := (Finset.mem_filter.mp hb).2
              refine ⟨⟨k + b.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
              apply Fin.ext; dsimp; omega
            · intro i hi
              have h := (Finset.mem_filter.mp hi).2
              have hnlt : ¬ (i.val < k) := by omega
              simp [buildPerm, hnlt, zB]
          rw [hdet_eq]
          exact hposB (j.val - k) (by omega) (by omega)
    · rintro ⟨σA₁, σB₁⟩ _ ⟨σA₂, σB₂⟩ _ heq
      apply Prod.ext
      · ext a
        have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨a.val, by omega⟩) heq
        simp only [buildPerm, Equiv.coe_fn_mk, a.isLt, ↓reduceDIte] at h1
        exact congrArg Fin.val (eA.injective (Subtype.ext h1))
      · ext b
        have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨k + b.val, by omega⟩) heq
        have hnlt : ¬ (k + b.val < k) := by omega
        simp only [buildPerm, Equiv.coe_fn_mk, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left,
          Fin.eta] at h1
        exact congrArg Fin.val (eB.injective (Subtype.ext h1))
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨himg, hccw⟩
      have hmemA : ∀ i : Fin n, i.val < k → π i ∈ A := fun i hi => by
        rw [← himg]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      have hmemB : ∀ i : Fin n, k ≤ i.val → π i ∈ Aᶜ := fun i hi => by
        rw [Finset.mem_compl, ← himg]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
        have hji : j = i := π.injective heq
        have hjlt := (Finset.mem_filter.mp hj).2
        omega
      let fA : Fin k → Fin k := fun a => eA.symm ⟨π ⟨a.val, by omega⟩, hmemA _ a.isLt⟩
      have hfA_inj : Function.Injective fA := fun a₁ a₂ h => by
        have h1 := congrArg (fun x => (eA x).val) h
        simp only [fA, Equiv.apply_symm_apply] at h1
        exact Fin.ext (by simpa using congrArg Fin.val (π.injective h1))
      let σA : Equiv.Perm (Fin k) :=
        Equiv.ofBijective fA (Finite.injective_iff_bijective.mp hfA_inj)
      let fB : Fin m → Fin m := fun b =>
        eB.symm ⟨π ⟨k + b.val, by omega⟩, hmemB _ (by dsimp; omega)⟩
      have hfB_inj : Function.Injective fB := fun b₁ b₂ h => by
        have h1 := congrArg (fun x => (eB x).val) h
        simp only [fB, Equiv.apply_symm_apply] at h1
        have h2 := congrArg Fin.val (π.injective h1)
        dsimp at h2; exact Fin.ext (by omega)
      let σB : Equiv.Perm (Fin m) :=
        Equiv.ofBijective fB (Finite.injective_iff_bijective.mp hfB_inj)
      have hbuild_eq : buildPerm (σA, σB) = π := by
        ext i
        by_cases hi : i.val < k
        · simp only [buildPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte, σA, Equiv.ofBijective_apply,
            fA, Equiv.apply_symm_apply]
        · simp only [buildPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte, σB, Equiv.ofBijective_apply,
            fB, Equiv.apply_symm_apply]
          have : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [this]
      refine ⟨(σA, σB), Finset.mem_product.mpr ⟨?_, ?_⟩, hbuild_eq⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj0 hjk => ?_⟩
        have hwp_k : s.waypoint π k = w := by
          unfold waypoint
          rw [← Finset.sum_image (fun x _ y _ h => π.injective h), himg]
        have hdet := hccw ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hwp_k] at hdet
        have hdet_eq : det2 w (s.waypoint π j) = prefixSum zA σA j := by
          unfold waypoint prefixSum
          rw [show det2 w _ = det2Linear w _ from rfl, map_sum]
          refine Finset.sum_bij (fun i hi => ⟨i.val, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro a ha
            have ha_lt := (Finset.mem_filter.mp ha).2
            exact ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt⟩, rfl⟩
          · intro i hi
            have hi_lt : i.val < k := by have := (Finset.mem_filter.mp hi).2; omega
            simp [zA, σA, fA]
        rwa [← hdet_eq]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj0 hjm => ?_⟩
        have hwp_k : s.waypoint π k = w := by
          unfold waypoint
          rw [← Finset.sum_image (fun x _ y _ h => π.injective h), himg]
        have hdet := hccw ⟨k + j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hwp_k] at hdet
        have hdet_eq : det2 w (s.waypoint π (k + j)) = prefixSum zB σB j := by
          have hsplit : s.waypoint π (k + j) =
              w + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val ∧ i.val < k + j),
                s.steps (π i) := by
            rw [← hwp_k]
            unfold waypoint
            have hU : (Finset.univ.filter fun i : Fin n => i.val < k + j) =
                (Finset.univ.filter fun i : Fin n => i.val < k) ∪
                (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ i.val < k + j) := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have hD : Disjoint (Finset.univ.filter fun i : Fin n => i.val < k)
                (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ i.val < k + j) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            rw [hU, Finset.sum_union hD]
          rw [hsplit, det2_add_right, det2_self, zero_add]
          unfold prefixSum
          rw [show det2 w _ = det2Linear w _ from rfl, map_sum]
          refine Finset.sum_bij (fun i hi => ⟨i.val - k, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            have h := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := (Finset.mem_filter.mp hi₁).2.1
            have h2 := (Finset.mem_filter.mp hi₂).2.1
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega)
          · intro b hb
            have hb_lt := (Finset.mem_filter.mp hb).2
            refine ⟨⟨k + b.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
            apply Fin.ext; dsimp; omega
          · intro i hi
            have h := (Finset.mem_filter.mp hi).2
            simp only [zB, σB, Equiv.ofBijective_apply, fB, Equiv.apply_symm_apply,
              det2Linear_apply]
            have : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
            rw [this]
        rwa [← hdet_eq]
  rw [hcard_eq, Finset.card_product, hPA, hPB]

open Classical in
/-- **Exact Distribution-Free CCW Hull-Edge Count**:
for every general-position zero-sum step list `s : StepList n`, every `i : Fin n`, and every
arc length `k ∈ {1, ..., n - 1}`,
`k * (n - k) * #{π ∈ S_n : IsCcwHullEdge i k π} = n!`. -/
theorem card_isCcwHullEdge_eq {n : ℕ} [NeZero n] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {s : StepList n} (hgp : s.IsGeneralPosition) (i : Fin n) :
    k * (n - k) * (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      s.IsCcwHullEdge i k π).card = n.factorial := by
  have hshift :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsCcwHullEdge i k π).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsCcwHullEdgeAtZero k π).card := by
    refine Finset.card_bij (fun π _ => π * Equiv.addRight i) ?_ ?_ ?_
    · intro π hπ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * (Equiv.addRight i)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold IsCcwHullEdge
        rw [mul_assoc, inv_mul_cancel, mul_one]
        exact (Finset.mem_filter.mp hτ).2
      · rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [hshift]
  have hpart :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsCcwHullEdgeAtZero k π).card =
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (Finset.univ.filter fun j : Fin n => j.val < k).image π = A ∧
            s.IsCcwHullEdgeAtZero k π).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hccw
        refine ⟨(Finset.univ.filter fun j : Fin n => j.val < k).image π, ?_, rfl, hccw⟩
        rw [Finset.card_image_of_injective _ π.injective]
        have hlt_card : (Finset.univ.filter fun j : Fin n => j.val < k).card = k := by
          have e : {j : Fin n // j ∈ Finset.univ.filter fun j : Fin n => j.val < k} ≃ Fin k :=
            { toFun := fun j => ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩
              invFun := fun a =>
                ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
        exact hlt_card
      · rintro ⟨_, _, _, hccw⟩; exact hccw
    · intro A₁ _ A₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hpart]
  have hsum :
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (Finset.univ.filter fun j : Fin n => j.val < k).image π = A ∧
          s.IsCcwHullEdgeAtZero k π).card =
      Nat.choose n k * ((k - 1).factorial * (n - k - 1).factorial) := by
    calc
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, _
          = ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (k - 1).factorial * (n - k - 1).factorial :=
            Finset.sum_congr rfl fun A hA =>
              card_isCcwHullEdgeAtZero_fixedSet hk1 hkn hgp A (Finset.mem_powersetCard.mp hA).2
      _ = Nat.choose n k * ((k - 1).factorial * (n - k - 1).factorial) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
  rw [hsum]
  have hk_fac : k * (k - 1).factorial = k.factorial := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.factorial_succ]
  have hnk_fac : (n - k) * (n - k - 1).factorial = (n - k).factorial := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
    rw [hm']; simp [Nat.factorial_succ]
  calc
    k * (n - k) * (Nat.choose n k * ((k - 1).factorial * (n - k - 1).factorial))
        = Nat.choose n k * (k * (k - 1).factorial) * ((n - k) * (n - k - 1).factorial) := by ring
    _ = Nat.choose n k * k.factorial * (n - k).factorial := by rw [hk_fac, hnk_fac]
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hkn.le

/-! ### Section 3: Exact Expected Convex Hull Size `2 H_{n-1}` and Winding `H_{n-1}` -/

open Classical in
/-- Number of CCW convex-hull edges (= number of extreme vertices of `conv(γ_{s, π})`). -/
noncomputable def ccwHullEdgeCount {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ k ∈ Finset.Ico 1 n, if s.IsCcwHullEdge i k π then 1 else 0

open Classical in
/-- Total arc-length sum of CCW convex-hull edges (`= n * W_hull(π)`). -/
noncomputable def ccwHullTotalLen {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ k ∈ Finset.Ico 1 n, if s.IsCcwHullEdge i k π then k else 0

/-- **Exact Distribution-Free Expected Convex Hull Size (2D Bridge Baxter / KVZ Theorem)**:
for every general-position zero-sum step list `s : StepList n` (`2 ≤ n`),
`(1 / n!) ∑_{π ∈ S_n} ccwHullEdgeCount π = 2 * harmonicSum (n - 1)`. -/
theorem expected_ccwHullEdgeCount_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition) :
    (∑ π : Equiv.Perm (Fin n), (s.ccwHullEdgeCount π : ℝ)) / (n.factorial : ℝ) =
      2 * harmonicSum (n - 1) := by
  classical
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hterm : ∀ (i : Fin n) (k : ℕ), k ∈ Finset.Ico 1 n →
      (∑ π : Equiv.Perm (Fin n),
        (if s.IsCcwHullEdge i k π then (1 : ℝ) else 0)) / (n.factorial : ℝ) =
      1 / ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
    intro i k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have hcard := s.card_isCcwHullEdge_eq hk1 hkn hgp i
    have hcard_r : (k : ℝ) * ((n - k : ℕ) : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          s.IsCcwHullEdge i k π).card : ℝ) = (n.factorial : ℝ) := by exact_mod_cast hcard
    have hsum_eq : ∑ π : Equiv.Perm (Fin n),
        (if s.IsCcwHullEdge i k π then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          s.IsCcwHullEdge i k π).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hsum_eq]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
    field_simp [hfac_ne, hk_ne, hnk_ne]
    linarith
  have hswap :
      (∑ π : Equiv.Perm (Fin n), (s.ccwHullEdgeCount π : ℝ)) / (n.factorial : ℝ) =
      ∑ i : Fin n, ∑ k ∈ Finset.Ico 1 n,
        (∑ π : Equiv.Perm (Fin n),
          (if s.IsCcwHullEdge i k π then (1 : ℝ) else 0)) / (n.factorial : ℝ) := by
    unfold ccwHullEdgeCount
    push_cast
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner :
      ∑ i : Fin n, ∑ k ∈ Finset.Ico 1 n,
        (∑ π : Equiv.Perm (Fin n),
          (if s.IsCcwHullEdge i k π then (1 : ℝ) else 0)) / (n.factorial : ℝ) =
      (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
    calc
      ∑ i : Fin n, ∑ k ∈ Finset.Ico 1 n, _
          = ∑ _i : Fin n, ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => hterm i k hk
      _ = (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner, Finset.mul_sum]
  have hpf : ∀ k ∈ Finset.Ico 1 n,
      (n : ℝ) * ((1 : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) =
      1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
    have hadd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hkn.le
    field_simp [hk_ne, hnk_ne]
    linarith
  rw [Finset.sum_congr rfl hpf, Finset.sum_add_distrib]
  have hleft : ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (k : ℝ) = harmonicSum (n - 1) := by
    unfold harmonicSum
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := (Finset.mem_Ico.mp hk₁).1
      have h2 := (Finset.mem_Ico.mp hk₂).1
      omega
    · intro j hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by omega⟩
    · intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
      rw [this]
  have hright : ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) = harmonicSum (n - 1) := by
    unfold harmonicSum
    refine Finset.sum_bij (fun k _ => n - k - 1) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_Ico.mp hk₁
      have h2 := Finset.mem_Ico.mp hk₂
      omega
    · intro j hj
      have hjlt := Finset.mem_range.mp hj
      exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hkn := (Finset.mem_Ico.mp hk).2
      have : ((n - k - 1 : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n - k)
      rw [this]
  rw [hleft, hright]; ring

open Classical in
/-- **Exact Distribution-Free Expected Hull Winding**:
for every general-position zero-sum step list `s : StepList n` (`2 ≤ n`),
`(1 / n!) ∑_{π ∈ S_n} (ccwHullTotalLen π / n) = harmonicSum (n - 1)`. -/
theorem expected_hullWinding_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition) :
    (∑ π : Equiv.Perm (Fin n), ((s.ccwHullTotalLen π : ℝ) / (n : ℝ))) / (n.factorial : ℝ) =
      harmonicSum (n - 1) := by
  classical
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hterm : ∀ (i : Fin n) (k : ℕ), k ∈ Finset.Ico 1 n →
      (∑ π : Equiv.Perm (Fin n),
        (if s.IsCcwHullEdge i k π then (k : ℝ) else 0)) / (n.factorial : ℝ) =
      1 / ((n - k : ℕ) : ℝ) := by
    intro i k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have hcard := s.card_isCcwHullEdge_eq hk1 hkn hgp i
    have hcard_r : (k : ℝ) * ((n - k : ℕ) : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          s.IsCcwHullEdge i k π).card : ℝ) = (n.factorial : ℝ) := by exact_mod_cast hcard
    have hsum_eq : ∑ π : Equiv.Perm (Fin n),
        (if s.IsCcwHullEdge i k π then (k : ℝ) else 0) =
        (k : ℝ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          s.IsCcwHullEdge i k π).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_eq]
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
    field_simp [hfac_ne, hnk_ne]
    linarith
  have hpull :
      (∑ π : Equiv.Perm (Fin n), ((s.ccwHullTotalLen π : ℝ) / (n : ℝ))) / (n.factorial : ℝ) =
      (1 / (n : ℝ)) *
        ((∑ π : Equiv.Perm (Fin n), (s.ccwHullTotalLen π : ℝ)) / (n.factorial : ℝ)) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; ring
  rw [hpull]
  have hswap :
      (∑ π : Equiv.Perm (Fin n), (s.ccwHullTotalLen π : ℝ)) / (n.factorial : ℝ) =
      ∑ i : Fin n, ∑ k ∈ Finset.Ico 1 n,
        (∑ π : Equiv.Perm (Fin n),
          (if s.IsCcwHullEdge i k π then (k : ℝ) else 0)) / (n.factorial : ℝ) := by
    unfold ccwHullTotalLen
    push_cast
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner :
      ∑ i : Fin n, ∑ k ∈ Finset.Ico 1 n,
        (∑ π : Equiv.Perm (Fin n),
          (if s.IsCcwHullEdge i k π then (k : ℝ) else 0)) / (n.factorial : ℝ) =
      (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) := by
    calc
      ∑ i : Fin n, ∑ k ∈ Finset.Ico 1 n, _
          = ∑ _i : Fin n, ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => hterm i k hk
      _ = (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner]
  have hright : ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) = harmonicSum (n - 1) := by
    unfold harmonicSum
    refine Finset.sum_bij (fun k _ => n - k - 1) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_Ico.mp hk₁
      have h2 := Finset.mem_Ico.mp hk₂
      omega
    · intro j hj
      have hjlt := Finset.mem_range.mp hj
      exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hkn := (Finset.mem_Ico.mp hk).2
      have : ((n - k - 1 : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n - k)
      rw [this]
  rw [hright]
  field_simp [hn_ne]

end StepList

/-! ### Section 4: Exposed-vertex all-left relaxation and `(R, R)` upper-hull lemma -/

namespace StepList

/-- Vertex `k : Fin n` is a strictly exposed (extreme) vertex of `conv(γ_{s, π})` if some linear
functional `ℓ : Plane →ₗ[ℝ] ℝ` attains its unique strict maximum on `{v_0, ..., v_{n-1}}` at `k`. -/
def IsExposedVertex {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) (k : Fin n) : Prop :=
  ∃ ℓ : Plane →ₗ[ℝ] ℝ, ∀ j : Fin n, j ≠ k →
    ℓ (s.waypoint π j.val) < ℓ (s.waypoint π k.val)

/-- Every strictly exposed vertex of `conv(γ_{s, π})` is a strict left turn (`det2 > 0`). -/
def IsAllHullLeft {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, s.IsExposedVertex π k →
    0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k))

/-- Every strictly exposed vertex of `conv(γ_{s, π})` is a strict right turn (`det2 < 0`). -/
def IsAllHullRight {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, s.IsExposedVertex π k →
    det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) < 0

/-- **`(R, R)` Upper-Hull Lemma**: if a vertex `k` strictly maximizes `p ↦ α * p.1 + β * p.2` with
`β > 0`, and both its incoming step `s_in` and outgoing step `s_out` satisfy `x > 0`, then the
turn at `k` is strictly clockwise (`det2 s_in s_out < 0`). -/
lemma det2_neg_of_upperHull_pos_x {n : ℕ} (hn : 3 ≤ n) {s : StepList n}
    {π : Equiv.Perm (Fin n)} {k : Fin n} {α β : ℝ} (hβ : 0 < β)
    (hmax : ∀ j : Fin n, j ≠ k →
      α * (s.waypoint π j.val).1 + β * (s.waypoint π j.val).2 <
      α * (s.waypoint π k.val).1 + β * (s.waypoint π k.val).2)
    (hin : 0 < (s.steps (π ((finRotate n)⁻¹ k))).1)
    (hout : 0 < (s.steps (π k)).1) :
    det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) < 0 := by
  let prev : Fin n := (finRotate n)⁻¹ k
  let next : Fin n := finRotate n k
  have hprev_ne : prev ≠ k := fun h => by
    have h1 : k = finRotate n k := (Equiv.symm_apply_eq (finRotate n)).mp h
    rcases n with _ | m
    · omega
    · by_cases hk : k = Fin.last m
      · rw [hk, finRotate_last] at h1
        have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
      · have hval := congrArg Fin.val h1
        rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)] at hval; simp at hval
  have hnext_ne : next ≠ k := fun h => by
    rcases n with _ | m
    · omega
    · by_cases hk : k = Fin.last m
      · have h1 : finRotate (m + 1) k = k := h
        rw [hk, finRotate_last] at h1
        have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
      · have hval := congrArg Fin.val h
        rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)] at hval; simp at hval
  have hprev_step : s.waypoint π k.val - s.waypoint π prev.val = s.steps (π prev) := by
    rcases n with _ | m
    · omega
    · have hrot : finRotate (m + 1) prev = k := Equiv.apply_symm_apply _ k
      by_cases hp : prev = Fin.last m
      · have hk0 : k = 0 := by rw [← hrot, hp, finRotate_last]
        have hsub := s.waypoint_succ_sub π prev
        rw [hk0, Fin.val_zero, s.waypoint_zero, hp, Fin.val_last]
        rw [hp, Fin.val_last, s.waypoint_self] at hsub
        exact hsub
      · have hkval : k.val = prev.val + 1 := by
          have := congrArg Fin.val hrot
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hp)] at this
          simpa using this.symm
        rw [hkval]; exact s.waypoint_succ_sub π prev
  have hnext_step : s.waypoint π next.val - s.waypoint π k.val = s.steps (π k) := by
    rcases n with _ | m
    · omega
    · by_cases hk : k = Fin.last m
      · have hn0 : next = 0 := by change finRotate (m + 1) k = 0; rw [hk, finRotate_last]
        have hsub := s.waypoint_succ_sub π k
        rw [hn0, Fin.val_zero, s.waypoint_zero, hk, Fin.val_last]
        rw [hk, Fin.val_last, s.waypoint_self] at hsub
        exact hsub
      · have hnval : next.val = k.val + 1 := by
          change (finRotate (m + 1) k).val = k.val + 1
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)]
        rw [hnval]; exact s.waypoint_succ_sub π k
  have hlin_in : 0 < α * (s.steps (π prev)).1 + β * (s.steps (π prev)).2 := by
    have h1 := hmax prev hprev_ne
    have hx := congrArg Prod.fst hprev_step
    have hy := congrArg Prod.snd hprev_step
    simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
    have heq : α * (s.steps (π prev)).1 + β * (s.steps (π prev)).2 =
        (α * (s.waypoint π k.val).1 + β * (s.waypoint π k.val).2) -
        (α * (s.waypoint π prev.val).1 + β * (s.waypoint π prev.val).2) := by
      rw [← hx, ← hy]; ring
    linarith
  have hlin_out : α * (s.steps (π k)).1 + β * (s.steps (π k)).2 < 0 := by
    have h1 := hmax next hnext_ne
    have hx := congrArg Prod.fst hnext_step
    have hy := congrArg Prod.snd hnext_step
    simp only [Prod.fst_sub, Prod.snd_sub] at hx hy
    have heq : α * (s.steps (π k)).1 + β * (s.steps (π k)).2 =
        (α * (s.waypoint π next.val).1 + β * (s.waypoint π next.val).2) -
        (α * (s.waypoint π k.val).1 + β * (s.waypoint π k.val).2) := by
      rw [← hx, ← hy]; ring
    linarith
  have hmul : β * det2 (s.steps (π prev)) (s.steps (π k)) < 0 := by
    have hid : β * det2 (s.steps (π prev)) (s.steps (π k)) =
        (s.steps (π prev)).1 * (α * (s.steps (π k)).1 + β * (s.steps (π k)).2) -
        (s.steps (π k)).1 * (α * (s.steps (π prev)).1 + β * (s.steps (π prev)).2) := by
      unfold det2; ring
    rw [hid]
    have h1 : (s.steps (π prev)).1 * (α * (s.steps (π k)).1 + β * (s.steps (π k)).2) < 0 :=
      mul_neg_of_pos_of_neg hin hlin_out
    have h2 : 0 < (s.steps (π k)).1 * (α * (s.steps (π prev)).1 + β * (s.steps (π prev)).2) :=
      mul_pos hout hlin_in
    linarith
  exact (mul_neg_iff.mp hmul).resolve_right (fun h => by linarith) |>.2

/-- Reversal symmetry: reversing a permutation via `Fin.revPerm` swaps `IsAllHullRight` and
`IsAllHullLeft`. -/
lemma isAllHullRight_iff_isAllHullLeft_rev {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) :
    s.IsAllHullRight π ↔ s.IsAllHullLeft (π * Fin.revPerm) := by
  have hwp_rev : ∀ k : Fin n,
      s.waypoint (π * Fin.revPerm) k.val = -s.waypoint π (n - k.val) := by
    intro k
    have hsum_all : s.waypoint π (n - k.val) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => n - k.val ≤ i.val), s.steps (π i) = 0 := by
      unfold waypoint
      have hU : (Finset.univ.filter fun i : Fin n => i.val < n - k.val) ∪
          (Finset.univ.filter fun i : Fin n => n - k.val ≤ i.val) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have hD : Disjoint (Finset.univ.filter fun i : Fin n => i.val < n - k.val)
          (Finset.univ.filter fun i : Fin n => n - k.val ≤ i.val) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [← Finset.sum_union hD, hU, Equiv.sum_comp π s.steps, s.sum_eq_zero]
    have hbij : s.waypoint (π * Fin.revPerm) k.val =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => n - k.val ≤ i.val), s.steps (π i) := by
      unfold waypoint
      refine Finset.sum_bij (fun i _ => Fin.rev i) ?_ ?_ ?_ ?_
      · intro i hi
        have hilt := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.val_rev]; omega
      · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
      · intro j hj
        have hjge := (Finset.mem_filter.mp hj).2
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; omega
      · intro i _; rfl
    rw [hbij]
    exact eq_neg_of_add_eq_zero_right hsum_all
  -- Map `k : Fin n` to `k' : Fin n` with `k'.val = (n - k.val) % n` (so `k' = 0` iff `k = 0`).
  let flip : Fin n ≃ Fin n :=
    { toFun := fun k => if h : k.val = 0 then ⟨0, by omega⟩ else ⟨n - k.val, by omega⟩
      invFun := fun k => if h : k.val = 0 then ⟨0, by omega⟩ else ⟨n - k.val, by omega⟩
      left_inv := fun k => by
        by_cases h : k.val = 0
        · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
        · have hne : n - k.val ≠ 0 := by omega
          simp only [h, hne, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      right_inv := fun k => by
        by_cases h : k.val = 0
        · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
        · have hne : n - k.val ≠ 0 := by omega
          simp only [h, hne, ↓reduceDIte]; apply Fin.ext; dsimp; omega }
  have hwp_flip : ∀ k : Fin n,
      s.waypoint (π * Fin.revPerm) k.val = -s.waypoint π (flip k).val := by
    intro k
    rw [hwp_rev k]
    by_cases h : k.val = 0
    · simp [flip, h, s.waypoint_zero]
    · simp [flip, h]
  have hstep_flip : ∀ k : Fin n,
      (π * (Fin.revPerm : Equiv.Perm (Fin n))) k = π ((finRotate n)⁻¹ (flip k)) ∧
      (π * (Fin.revPerm : Equiv.Perm (Fin n))) ((finRotate n)⁻¹ k) = π (flip k) := by
    intro k
    rcases n with _ | m
    · omega
    · have hrev_apply : ∀ x : Fin (m + 1),
          (π * (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) x = π (Fin.rev x) := fun _ => rfl
      rw [hrev_apply, hrev_apply]
      have h1 : Fin.rev k = (finRotate (m + 1))⁻¹ (flip k) := by
        apply (finRotate (m + 1)).injective
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        by_cases h : k.val = 0
        · have hk0 : k = 0 := Fin.ext h
          have hrev0 : Fin.rev (0 : Fin (m + 1)) = Fin.last m := by
            apply Fin.ext; rw [Fin.val_rev, Fin.val_zero, Fin.val_last]; omega
          rw [hk0, hrev0, finRotate_last]; apply Fin.ext; simp [flip]
        · have hnl : Fin.rev k ≠ Fin.last m := fun heq => by
            have := congrArg Fin.val heq; rw [Fin.val_rev, Fin.val_last] at this; omega
          have hne0 : k ≠ 0 := fun hk => h (congrArg Fin.val hk)
          apply Fin.ext
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hnl)]
          simp [flip, hne0, Fin.val_rev]; omega
      have h2 : Fin.rev ((finRotate (m + 1))⁻¹ k) = flip k := by
        have hrot : finRotate (m + 1) ((finRotate (m + 1))⁻¹ k) = k := by
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        by_cases h : k.val = 0
        · have hk0 : k = 0 := Fin.ext h
          have hinv0 : (finRotate (m + 1))⁻¹ 0 = Fin.last m := by
            apply (finRotate (m + 1)).injective
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_last]
          rw [hk0, hinv0]; apply Fin.ext; rw [Fin.val_rev, Fin.val_last]; simp [flip]
        · have hinv_val : ((finRotate (m + 1))⁻¹ k).val = k.val - 1 := by
            by_cases hl : (finRotate (m + 1))⁻¹ k = Fin.last m
            · rw [hl, finRotate_last] at hrot; rw [← hrot] at h; simp at h
            · have := congrArg Fin.val hrot
              rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hl)] at this
              have hadd : ((finRotate (m + 1))⁻¹ k).val + 1 = k.val := by simpa using this
              omega
          have hne0 : k ≠ 0 := fun hk => h (congrArg Fin.val hk)
          apply Fin.ext; rw [Fin.val_rev, hinv_val]; simp [flip, hne0]; omega
      exact ⟨congrArg π h1, congrArg π h2⟩
  have hexp_iff : ∀ k : Fin n,
      s.IsExposedVertex (π * Fin.revPerm) k ↔ s.IsExposedVertex π (flip k) := by
    intro k
    constructor
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨-ℓ, fun j hj => ?_⟩
      have hlt := hℓ (flip.symm j) (fun h => hj (by rw [← h, Equiv.apply_symm_apply]))
      rw [hwp_flip, hwp_flip, Equiv.apply_symm_apply] at hlt
      simp only [LinearMap.neg_apply, map_neg] at hlt ⊢
      linarith
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨-ℓ, fun j hj => ?_⟩
      have hlt := hℓ (flip j) (fun h => hj (flip.injective h))
      rw [hwp_flip, hwp_flip]
      simp only [LinearMap.neg_apply, map_neg, neg_neg]
      exact hlt
  constructor
  · intro hR k hk
    have hk' := (hexp_iff k).mp hk
    have hneg := hR (flip k) hk'
    have ⟨hs1, hs2⟩ := hstep_flip k
    rw [hs1, hs2, det2_swap]
    linarith
  · intro hL k hk
    have hk' : s.IsExposedVertex (π * Fin.revPerm) (flip.symm k) := by
      rw [hexp_iff, Equiv.apply_symm_apply]; exact hk
    have hpos := hL (flip.symm k) hk'
    have ⟨hs1, hs2⟩ := hstep_flip (flip.symm k)
    rw [Equiv.apply_symm_apply] at hs1 hs2
    rw [hs1, hs2, det2_swap] at hpos
    linarith

open Classical in
/-- **All-Hull-Left Relaxation Upper Bound**:
for any general-position zero-sum step list `s : StepList n` (`3 ≤ n`),
`s.treatProb ≤ 2 * #{π ∈ S_n : IsAllHullLeft π} / n!`. -/
theorem treatProb_le_two_mul_allHullLeft {n : ℕ} (hn : 3 ≤ n) {s : StepList n}
    (hgp : s.IsGeneralPosition) :
    s.treatProb ≤
      2 * ((Finset.univ.filter s.IsAllHullLeft).card : ℝ) / (n.factorial : ℝ) := by
  have hsub : (Finset.univ.filter s.IsSimpleWalk) ⊆
      (Finset.univ.filter s.IsAllHullLeft) ∪ (Finset.univ.filter s.IsAllHullRight) := by
    intro π hπ
    have hsimp := (Finset.mem_filter.mp hπ).2
    obtain ⟨ccw, hccw⟩ := s.exists_orient_exposed_turn hn hgp π hsimp
    rw [Finset.mem_union]
    cases ccw with
    | true =>
      left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ⟨ℓ, hℓ⟩ => ?_⟩
      simpa using hccw k ℓ hℓ
    | false =>
      right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ⟨ℓ, hℓ⟩ => ?_⟩
      simpa using hccw k ℓ hℓ
  have hcard_R : (Finset.univ.filter s.IsAllHullRight).card =
      (Finset.univ.filter s.IsAllHullLeft).card := by
    refine Finset.card_bij (fun π _ => π * Fin.revPerm) ?_ ?_ ?_
    · intro π hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (s.isAllHullRight_iff_isAllHullLeft_rev hn π).mp (Finset.mem_filter.mp hπ).2⟩
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [s.isAllHullRight_iff_isAllHullLeft_rev hn]
        have hsq : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin n)) := by
          ext i; simp [Fin.revPerm]
        rw [mul_assoc, hsq, mul_one]
        exact (Finset.mem_filter.mp hτ).2
      · have hsq : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin n)) := by
          ext i; simp [Fin.revPerm]
        rw [mul_assoc, hsq, mul_one]
  have hcard_le : (Finset.univ.filter s.IsSimpleWalk).card ≤
      2 * (Finset.univ.filter s.IsAllHullLeft).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.univ.filter s.IsAllHullLeft)
      (Finset.univ.filter s.IsAllHullRight)
    omega
  unfold StepList.treatProb
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hle_r : ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
      2 * ((Finset.univ.filter s.IsAllHullLeft).card : ℝ) := by exact_mod_cast hcard_le
  exact div_le_div_of_nonneg_right hle_r (by positivity)

end StepList

/-! ### Section 5: Exact expected exposed and right-turn hull vertex counts -/

namespace StepList

open Classical in
/-- Number of strictly exposed (extreme) vertices of `conv(γ_{s, π})`. -/
noncomputable def exposedVertexCount {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun k : Fin n => s.IsExposedVertex π k).card

open Classical in
/-- Number of strictly exposed vertices of `conv(γ_{s, π})` that are strict right turns. -/
noncomputable def rightHullVertexCount {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun k : Fin n =>
    s.IsExposedVertex π k ∧ det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) < 0).card

open Classical in
/-- Number of strictly exposed vertices of `conv(γ_{s, π})` that are strict left turns. -/
noncomputable def leftHullVertexCount {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun k : Fin n =>
    s.IsExposedVertex π k ∧ 0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k))).card

/-- Shifting waypoints by `i : Fin n`: `v_{i+k}(π) - v_i(π) = v_k(π * addRight i)`. -/
private lemma waypoint_shift_sub {n : ℕ} [NeZero n] (s : StepList n) (π : Equiv.Perm (Fin n))
    (i j : Fin n) :
    s.waypoint (π * Equiv.addRight i) j.val =
      s.waypoint π (i + j).val - s.waypoint π i.val := by
  have hsum : ∀ a b : Fin n,
      s.waypoint π (a + b).val - s.waypoint π a.val =
        ∑ t : Fin n with t.val < b.val, s.steps (π (a + t)) := by
    intro a b
    by_cases hwrap : a.val + b.val < n
    · have hab : (a + b).val = a.val + b.val := by
        rw [Fin.val_add, Nat.mod_eq_of_lt hwrap]
      rw [hab]
      unfold waypoint
      have hU : (Finset.univ.filter fun t : Fin n => t.val < a.val + b.val) =
          (Finset.univ.filter fun t : Fin n => t.val < a.val) ∪
          (Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val < a.val + b.val) := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hD : Disjoint (Finset.univ.filter fun t : Fin n => t.val < a.val)
          (Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val < a.val + b.val) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hU, Finset.sum_union hD, add_sub_cancel_left]
      refine Finset.sum_bij (fun t ht => ⟨t.val - a.val, by
        have := (Finset.mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_ ?_
      · intro t ht; have := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro t₁ ht₁ t₂ ht₂ h
        have h1 := (Finset.mem_filter.mp ht₁).2.1
        have h2 := (Finset.mem_filter.mp ht₂).2.1
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · intro u hu; have := (Finset.mem_filter.mp hu).2
        refine ⟨⟨a.val + u.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
        apply Fin.ext; dsimp; omega
      · intro t ht; have h1 := (Finset.mem_filter.mp ht).2.1
        have h2 := (Finset.mem_filter.mp ht).2.2
        congr 2; apply Fin.ext; rw [Fin.val_add]; dsimp
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hab : (a + b).val = a.val + b.val - n := by
        rw [Fin.val_add]
        have hlt2 : a.val + b.val < n + n := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hab]
      -- Total sum is 0, so `v_{a+b-n} - v_a` equals the complementary arc sum.
      have htot : ∑ t : Fin n, s.steps (π t) = 0 := by
        rw [Equiv.sum_comp π s.steps, s.sum_eq_zero]
      have hmid : s.waypoint π a.val =
          s.waypoint π (a.val + b.val - n) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin n => a.val + b.val - n ≤ t.val ∧ t.val < a.val),
            s.steps (π t) := by
        unfold waypoint
        have hU : (Finset.univ.filter fun t : Fin n => t.val < a.val) =
            (Finset.univ.filter fun t : Fin n => t.val < a.val + b.val - n) ∪
            (Finset.univ.filter fun t : Fin n => a.val + b.val - n ≤ t.val ∧ t.val < a.val) := by
          ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hD : Disjoint (Finset.univ.filter fun t : Fin n => t.val < a.val + b.val - n)
            (Finset.univ.filter fun t : Fin n => a.val + b.val - n ≤ t.val ∧ t.val < a.val) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        rw [hU, Finset.sum_union hD]
      have hcompl :
          ∑ t ∈ Finset.univ.filter (fun t : Fin n => a.val + b.val - n ≤ t.val ∧ t.val < a.val),
            s.steps (π t) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < a.val + b.val - n ∨ a.val ≤ t.val),
            s.steps (π t) = 0 := by
        have hU :
            (Finset.univ.filter fun t : Fin n => a.val + b.val - n ≤ t.val ∧ t.val < a.val) ∪
            (Finset.univ.filter fun t : Fin n => t.val < a.val + b.val - n ∨ a.val ≤ t.val) =
            Finset.univ := by
          ext t
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have hD : Disjoint
            (Finset.univ.filter fun t : Fin n => a.val + b.val - n ≤ t.val ∧ t.val < a.val)
            (Finset.univ.filter fun t : Fin n => t.val < a.val + b.val - n ∨ a.val ≤ t.val) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        rw [← Finset.sum_union hD, hU, htot]
      have hdiff : s.waypoint π (a.val + b.val - n) - s.waypoint π a.val =
          ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < a.val + b.val - n ∨ a.val ≤ t.val),
            s.steps (π t) := by
        have h1 : s.waypoint π (a.val + b.val - n) - s.waypoint π a.val =
            -(∑ t ∈ Finset.univ.filter (fun t : Fin n =>
              a.val + b.val - n ≤ t.val ∧ t.val < a.val), s.steps (π t)) := by
          rw [hmid]; abel
        rw [h1]
        exact (eq_neg_of_add_eq_zero_right hcompl).symm
      rw [hdiff]
      refine Finset.sum_bij (fun t _ => t - a) ?_ ?_ ?_ ?_
      · intro t ht
        have h := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.val_sub]
        rcases h with hlt | hge
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have : n - a.val + t.val = n + (t.val - a.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      · intro t₁ _ t₂ _ h; exact sub_left_inj.mp h
      · intro u hu
        have hu_lt := (Finset.mem_filter.mp hu).2
        refine ⟨a + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left a u⟩
        rw [Fin.val_add]
        by_cases hle : a.val + u.val < n
        · right; rw [Nat.mod_eq_of_lt hle]; omega
        · left; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · intro t _; rw [add_sub_cancel]
  rw [hsum i j]
  unfold waypoint
  refine Finset.sum_congr rfl fun t _ => ?_
  change s.steps (π (t + i)) = s.steps (π (i + t))
  rw [add_comm]

/-- For a general-position step list `s` (`3 ≤ n`), a vertex `i : Fin n` is strictly exposed iff
there exists `k ∈ [1, n)` such that `(i, k)` is a strict CCW hull edge (and such `k` is unique). -/
lemma isExposedVertex_iff_exists_unique_isCcwHullEdge {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    s.IsExposedVertex π i ↔ ∃! k : ℕ, k ∈ Finset.Ico 1 n ∧ s.IsCcwHullEdge i k π := by
  let π' := π * Equiv.addRight i
  have hne_det : ∀ a b : Fin n, a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
      det2 (s.waypoint π' a.val) (s.waypoint π' b.val) ≠ 0 := by
    intro a b ha hb hab
    wlog hlt : a.val < b.val generalizing a b
    · rw [det2_swap]; exact neg_ne_zero.mpr (this b a hb ha (Ne.symm hab) (by omega))
    let A : Finset (Fin n) := (Finset.univ.filter fun t : Fin n => t.val < a.val).image π'
    let B : Finset (Fin n) :=
      (Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val < b.val).image π'
    have hAne : A.Nonempty := ⟨π' ⟨0, by omega⟩, Finset.mem_image.mpr
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩⟩
    have hBne : B.Nonempty := ⟨π' a, Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩, rfl⟩⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨t1, ht1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨t2, ht2, heq⟩
      have h12 : t1 = t2 := π'.injective heq.symm
      subst h12
      have := (Finset.mem_filter.mp ht1).2
      have := (Finset.mem_filter.mp ht2).2.1
      omega
    have hunion_nu : A ∪ B ≠ Finset.univ := by
      intro hU
      have hmem : π' b ∈ A ∪ B := by rw [hU]; exact Finset.mem_univ _
      rw [Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, ht, heq⟩
        have := π'.injective heq; subst this
        have := (Finset.mem_filter.mp ht).2; omega
      · rcases Finset.mem_image.mp h2 with ⟨t, ht, heq⟩
        have := π'.injective heq; subst this
        have := (Finset.mem_filter.mp ht).2.2; omega
    have hsumA : ∑ x ∈ A, s.steps x = s.waypoint π' a.val := by
      unfold waypoint; exact Finset.sum_image fun x _ y _ h => π'.injective h
    have hsumB : ∑ x ∈ B, s.steps x = s.waypoint π' b.val - s.waypoint π' a.val := by
      rw [Finset.sum_image (fun x _ y _ h => π'.injective h)]
      unfold waypoint
      have hU : (Finset.univ.filter fun t : Fin n => t.val < b.val) =
          (Finset.univ.filter fun t : Fin n => t.val < a.val) ∪
          (Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val < b.val) := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hD : Disjoint (Finset.univ.filter fun t : Fin n => t.val < a.val)
          (Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val < b.val) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hU, Finset.sum_union hD, add_sub_cancel_left]
    have hdet := hgp.2 A B hdisj hAne hBne hunion_nu
    rw [hsumA, hsumB, det2_sub_right, det2_self, sub_zero] at hdet
    exact hdet
  have huniq : ∀ k₁ k₂ : ℕ, k₁ ∈ Finset.Ico 1 n → s.IsCcwHullEdge i k₁ π →
      k₂ ∈ Finset.Ico 1 n → s.IsCcwHullEdge i k₂ π → k₁ = k₂ := by
    intro k₁ k₂ hk₁ h1 hk₂ h2
    by_contra hne
    have h1_lt := (Finset.mem_Ico.mp hk₁).2
    have h1_ge := (Finset.mem_Ico.mp hk₁).1
    have h2_lt := (Finset.mem_Ico.mp hk₂).2
    have h2_ge := (Finset.mem_Ico.mp hk₂).1
    have hp1 : 0 < det2 (s.waypoint π' k₁) (s.waypoint π' k₂) :=
      h1 ⟨k₂, h2_lt⟩ (by dsimp; omega) (by dsimp; exact Ne.symm hne)
    have hp2 : 0 < det2 (s.waypoint π' k₂) (s.waypoint π' k₁) :=
      h2 ⟨k₁, h1_lt⟩ (by dsimp; omega) (by dsimp; exact hne)
    rw [det2_swap] at hp2; linarith
  constructor
  · rintro ⟨ℓ, hℓ⟩
    -- Write `ℓ(p) = a * p.1 + b * p.2 = det2 (-b, a) p`.
    let a : ℝ := ℓ (1, 0)
    let b : ℝ := ℓ (0, 1)
    let u : Plane := (b, -a)
    have hℓ_eq : ∀ p : Plane, ℓ p = det2 u p := fun p => by
      have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul]
      simp only [smul_eq_mul, det2, u, a, b]; ring
    have hneg : ∀ j : Fin n, j.val ≠ 0 → det2 u (s.waypoint π' j.val) < 0 := by
      intro j hj0
      rw [← hℓ_eq, s.waypoint_shift_sub π i j, map_sub]
      have hij : i + j ≠ i := fun h => by
        have hjz : j = 0 := by simpa using congrArg (· - i) h
        exact hj0 (congrArg Fin.val hjz)
      linarith [hℓ (i + j) hij]
    have hu_sq : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      have h1 := hneg ⟨1, by omega⟩ (by dsimp; omega)
      by_contra hle; push Not at hle
      have hu1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have hu2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      simp [det2, hu1, hu2] at h1
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val ≠ 0
    have hSne : S.Nonempty :=
      ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    let slope : Fin n → ℝ := fun j =>
      (u.1 * (s.waypoint π' j.val).1 + u.2 * (s.waypoint π' j.val).2) /
        (-det2 u (s.waypoint π' j.val))
    obtain ⟨j₀, hj₀S, hj₀_min⟩ := Finset.exists_min_image S slope hSne
    have hj₀0 : j₀.val ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    refine ⟨j₀.val, ⟨Finset.mem_Ico.mpr ⟨by omega, j₀.isLt⟩, ?_⟩, fun k ⟨hkI, hkE⟩ =>
      huniq k j₀.val hkI hkE (Finset.mem_Ico.mpr ⟨by omega, j₀.isLt⟩) ?_⟩
    · intro j hj0 hjj₀
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
      have hle := hj₀_min j hjS
      have hy0 : 0 < -det2 u (s.waypoint π' j₀.val) := neg_pos.mpr (hneg j₀ hj₀0)
      have hyj : 0 < -det2 u (s.waypoint π' j.val) := neg_pos.mpr (hneg j hj0)
      have hprod_le : (u.1 * (s.waypoint π' j₀.val).1 + u.2 * (s.waypoint π' j₀.val).2) *
          (-det2 u (s.waypoint π' j.val)) ≤
          (u.1 * (s.waypoint π' j.val).1 + u.2 * (s.waypoint π' j.val).2) *
          (-det2 u (s.waypoint π' j₀.val)) := by
        have := (div_le_div_iff₀ hy0 hyj).mp hle
        exact this
      have hlag : (u.1 ^ 2 + u.2 ^ 2) * det2 (s.waypoint π' j₀.val) (s.waypoint π' j.val) =
          (u.1 * (s.waypoint π' j.val).1 + u.2 * (s.waypoint π' j.val).2) *
          (-det2 u (s.waypoint π' j₀.val)) -
          (u.1 * (s.waypoint π' j₀.val).1 + u.2 * (s.waypoint π' j₀.val).2) *
          (-det2 u (s.waypoint π' j.val)) := by
        unfold det2; ring
      have hnn : 0 ≤ det2 (s.waypoint π' j₀.val) (s.waypoint π' j.val) := by
        nlinarith [hlag, hprod_le, hu_sq]
      exact lt_of_le_of_ne hnn
        (hne_det j₀ j hj₀0 hj0 (fun h => hjj₀ (congrArg Fin.val h.symm))).symm
    · intro j hj0 hjj₀
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
      have hle := hj₀_min j hjS
      have hy0 : 0 < -det2 u (s.waypoint π' j₀.val) := neg_pos.mpr (hneg j₀ hj₀0)
      have hyj : 0 < -det2 u (s.waypoint π' j.val) := neg_pos.mpr (hneg j hj0)
      have hprod_le := (div_le_div_iff₀ hy0 hyj).mp hle
      have hlag : (u.1 ^ 2 + u.2 ^ 2) * det2 (s.waypoint π' j₀.val) (s.waypoint π' j.val) =
          (u.1 * (s.waypoint π' j.val).1 + u.2 * (s.waypoint π' j.val).2) *
          (-det2 u (s.waypoint π' j₀.val)) -
          (u.1 * (s.waypoint π' j₀.val).1 + u.2 * (s.waypoint π' j₀.val).2) *
          (-det2 u (s.waypoint π' j.val)) := by
        unfold det2; ring
      have hnn : 0 ≤ det2 (s.waypoint π' j₀.val) (s.waypoint π' j.val) := by
        nlinarith [hlag, hprod_le, hu_sq]
      exact lt_of_le_of_ne hnn
        (hne_det j₀ j hj₀0 hj0 (fun h => hjj₀ (congrArg Fin.val h.symm))).symm
  · rintro ⟨k, ⟨hkI, hkE⟩, _⟩
    have hk1 := (Finset.mem_Ico.mp hkI).1
    have hkn := (Finset.mem_Ico.mp hkI).2
    let w : Plane := s.waypoint π' k
    have hw_ne : w ≠ 0 := by
      have hA : (Finset.univ.filter fun t : Fin n => t.val < k).image π' ≠ Finset.univ := by
        intro hU
        have hmem : π' ⟨k, hkn⟩ ∈ (Finset.univ.filter fun t : Fin n => t.val < k).image π' :=
          by rw [hU]; exact Finset.mem_univ _
        rcases Finset.mem_image.mp hmem with ⟨t, ht, heq⟩
        have := π'.injective heq; subst this
        have := (Finset.mem_filter.mp ht).2; dsimp at this; omega
      have hAne : ((Finset.univ.filter fun t : Fin n => t.val < k).image π').Nonempty :=
        ⟨π' ⟨0, by omega⟩, Finset.mem_image.mpr
          ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩⟩
      have h1 := (hgp.1 _ hAne hA).1
      rw [Finset.sum_image (fun x _ y _ h => π'.injective h)] at h1
      intro h0; exact h1 (by simpa [w, waypoint] using congrArg Prod.fst h0)
    have hw_sq : 0 < w.1 ^ 2 + w.2 ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      have h2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      exact hw_ne (Prod.ext h1 h2)
    let S' : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val ≠ 0 ∧ j.val ≠ k
    have hS'ne : S'.Nonempty := by
      by_cases hk1_eq : k = 1
      · refine ⟨⟨2, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
      · refine ⟨⟨1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
    obtain ⟨j₁, hj₁S, hj₁_min⟩ :=
      Finset.exists_min_image S' (fun j => det2 w (s.waypoint π' j.val)) hS'ne
    have hmin_pos : 0 < det2 w (s.waypoint π' j₁.val) :=
      hkE j₁ (Finset.mem_filter.mp hj₁S).2.1 (Finset.mem_filter.mp hj₁S).2.2
    obtain ⟨j₂, _, hj₂_max⟩ := Finset.exists_max_image S'
      (fun j => |w.1 * (s.waypoint π' j.val).1 + w.2 * (s.waypoint π' j.val).2|) hS'ne
    let M : ℝ := |w.1 * (s.waypoint π' j₂.val).1 + w.2 * (s.waypoint π' j₂.val).2| + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := det2 w (s.waypoint π' j₁.val) / (2 * M)
    have hε_pos : 0 < ε := div_pos hmin_pos (by positivity)
    let ℓ : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun p => -det2 w p - ε * (w.1 * p.1 + w.2 * p.2)
        map_add' := fun p q => by simp only [det2_add_right, Prod.fst_add, Prod.snd_add]; ring
        map_smul' := fun r p => by
          simp only [det2_smul_right, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring }
    refine ⟨ℓ, fun j hj => ?_⟩
    have hsub : ℓ (s.waypoint π j.val) - ℓ (s.waypoint π i.val) =
        ℓ (s.waypoint π' (j - i).val) := by
      rw [← map_sub, s.waypoint_shift_sub π i (j - i), add_sub_cancel]
    suffices hlt : ℓ (s.waypoint π' (j - i).val) < 0 by linarith
    have hji_ne0 : (j - i).val ≠ 0 := fun h0 => hj (sub_eq_zero.mp (Fin.ext h0))
    by_cases hjik : (j - i).val = k
    · change -det2 w (s.waypoint π' (j - i).val) -
          ε * (w.1 * (s.waypoint π' (j - i).val).1 + w.2 * (s.waypoint π' (j - i).val).2) < 0
      rw [hjik]
      change -det2 w w - ε * (w.1 * w.1 + w.2 * w.2) < 0
      rw [det2_self]
      nlinarith [hw_sq, hε_pos]
    · have hmem : j - i ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji_ne0, hjik⟩
      have hdet_ge : det2 w (s.waypoint π' j₁.val) ≤ det2 w (s.waypoint π' (j - i).val) :=
        hj₁_min (j - i) hmem
      have hdot_le :
          |w.1 * (s.waypoint π' (j - i).val).1 + w.2 * (s.waypoint π' (j - i).val).2| ≤ M := by
        have := hj₂_max (j - i) hmem
        dsimp [M]; linarith
      have hε_bound :
          ε * |w.1 * (s.waypoint π' (j - i).val).1 + w.2 * (s.waypoint π' (j - i).val).2| ≤
          det2 w (s.waypoint π' j₁.val) / 2 := by
        calc ε * |w.1 * (s.waypoint π' (j - i).val).1 + w.2 * (s.waypoint π' (j - i).val).2|
            ≤ ε * M := mul_le_mul_of_nonneg_left hdot_le hε_pos.le
          _ = det2 w (s.waypoint π' j₁.val) / 2 := by
              dsimp [ε]; field_simp [hM_pos.ne']
      have habs :=
        neg_abs_le (w.1 * (s.waypoint π' (j - i).val).1 + w.2 * (s.waypoint π' (j - i).val).2)
      change -det2 w (s.waypoint π' (j - i).val) -
          ε * (w.1 * (s.waypoint π' (j - i).val).1 + w.2 * (s.waypoint π' (j - i).val).2) < 0
      nlinarith

/-- For every general-position `s : StepList n` (`3 ≤ n`) and every `π ∈ S_n`, the number of
CCW convex-hull edges equals the number of strictly exposed vertices. -/
theorem ccwHullEdgeCount_eq_exposedVertexCount {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) :
    s.ccwHullEdgeCount π = s.exposedVertexCount π := by
  classical
  unfold ccwHullEdgeCount exposedVertexCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hexp : s.IsExposedVertex π i
  · simp only [hexp, ↓reduceIte]
    obtain ⟨k₀, ⟨hk₀I, hk₀E⟩, hk₀U⟩ :=
      (s.isExposedVertex_iff_exists_unique_isCcwHullEdge hn hgp π i).mp hexp
    have hfilt : (Finset.Ico 1 n).filter (fun k => s.IsCcwHullEdge i k π) = {k₀} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hk₀U k h, fun h => h ▸ ⟨hk₀I, hk₀E⟩⟩
    rw [← Finset.card_filter, hfilt, Finset.card_singleton]
  · simp only [hexp, ↓reduceIte]
    have hfilt : (Finset.Ico 1 n).filter (fun k => s.IsCcwHullEdge i k π) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk hE
      apply hexp
      exact (s.isExposedVertex_iff_exists_unique_isCcwHullEdge hn hgp π i).mpr
        ⟨k, ⟨hk, hE⟩, fun k' ⟨hk', hE'⟩ => by
          -- uniqueness from earlier
          by_contra hne
          have h1 := hE ⟨k', (Finset.mem_Ico.mp hk').2⟩
            (by dsimp; have := (Finset.mem_Ico.mp hk').1; omega) (by dsimp; exact hne)
          have h2 := hE' ⟨k, (Finset.mem_Ico.mp hk).2⟩
            (by dsimp; have := (Finset.mem_Ico.mp hk).1; omega) (by dsimp; exact Ne.symm hne)
          rw [det2_swap] at h2; linarith⟩
    rw [← Finset.card_filter, hfilt, Finset.card_empty]

/-- **Exact Distribution-Free Expected Exposed-Vertex Count**:
`(1 / n!) ∑_{π ∈ S_n} exposedVertexCount π = 2 * harmonicSum (n - 1)`. -/
theorem expected_exposedVertexCount_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition) :
    (∑ π : Equiv.Perm (Fin n), (s.exposedVertexCount π : ℝ)) / (n.factorial : ℝ) =
      2 * harmonicSum (n - 1) := by
  simp_rw [← s.ccwHullEdgeCount_eq_exposedVertexCount hn hgp]
  exact s.expected_ccwHullEdgeCount_eq (by omega) hgp

end StepList

namespace StepList

/-- Under general position, every strictly exposed vertex is either a strict left turn or a strict
right turn, so `exposedVertexCount π = leftHullVertexCount π + rightHullVertexCount π`. -/
lemma exposedVertexCount_eq_left_add_right {n : ℕ} (hn : 3 ≤ n) {s : StepList n}
    (hgp : s.IsGeneralPosition) (π : Equiv.Perm (Fin n)) :
    s.exposedVertexCount π = s.leftHullVertexCount π + s.rightHullVertexCount π := by
  classical
  unfold exposedVertexCount leftHullVertexCount rightHullVertexCount
  have hU : (Finset.univ.filter fun k : Fin n => s.IsExposedVertex π k) =
      (Finset.univ.filter fun k : Fin n =>
        s.IsExposedVertex π k ∧
        0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k))) ∪
      (Finset.univ.filter fun k : Fin n =>
        s.IsExposedVertex π k ∧
        det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) < 0) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hexp
      have hne_idx : (finRotate n)⁻¹ k ≠ k := fun h => by
        have h1 : k = finRotate n k := (Equiv.symm_apply_eq (finRotate n)).mp h
        rcases n with _ | m
        · omega
        · by_cases hk : k = Fin.last m
          · rw [hk, finRotate_last] at h1
            have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
          · have hval := congrArg Fin.val h1
            rw [coe_finRotate, ite_eq_right_iff.mpr (fun h' => absurd h' hk)] at hval
            simp at hval
      have hne_step : π ((finRotate n)⁻¹ k) ≠ π k := π.injective.ne hne_idx
      have hdet_ne : det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) ≠ 0 := by
        let A : Finset (Fin n) := {π ((finRotate n)⁻¹ k)}
        let B : Finset (Fin n) := {π k}
        have hdisj : Disjoint A B := Finset.disjoint_singleton.mpr hne_step
        have hunion_nu : A ∪ B ≠ Finset.univ := by
          intro hU'
          have hcard : (A ∪ B).card = n := by rw [hU', Finset.card_univ, Fintype.card_fin]
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
            Finset.card_singleton] at hcard
          omega
        simpa [A, B] using hgp.2 A B hdisj (Finset.singleton_nonempty _)
          (Finset.singleton_nonempty _) hunion_nu
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · exact Or.inr ⟨hexp, hneg⟩
      · exact Or.inl ⟨hexp, hpos⟩
    · rintro (⟨hexp, _⟩ | ⟨hexp, _⟩) <;> exact hexp
  have hD : Disjoint
      (Finset.univ.filter fun k : Fin n =>
        s.IsExposedVertex π k ∧
        0 < det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)))
      (Finset.univ.filter fun k : Fin n =>
        s.IsExposedVertex π k ∧
        det2 (s.steps (π ((finRotate n)⁻¹ k))) (s.steps (π k)) < 0) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have hp := (Finset.mem_filter.mp h1).2.2
    have hn' := (Finset.mem_filter.mp h2).2.2
    linarith
  rw [hU, Finset.card_union_of_disjoint hD]

/-- Reversal symmetry: `rightHullVertexCount π = leftHullVertexCount (π * Fin.revPerm)`. -/
lemma rightHullVertexCount_eq_leftHullVertexCount_rev {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) :
    s.rightHullVertexCount π = s.leftHullVertexCount (π * Fin.revPerm) := by
  classical
  -- Reuse the same involution `flip : Fin n ≃ Fin n` as in `isAllHullRight_iff_isAllHullLeft_rev`.
  let flip : Fin n ≃ Fin n :=
    { toFun := fun k => if h : k.val = 0 then ⟨0, by omega⟩ else ⟨n - k.val, by omega⟩
      invFun := fun k => if h : k.val = 0 then ⟨0, by omega⟩ else ⟨n - k.val, by omega⟩
      left_inv := fun k => by
        by_cases h : k.val = 0
        · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
        · have hne : n - k.val ≠ 0 := by omega
          simp only [h, hne, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      right_inv := fun k => by
        by_cases h : k.val = 0
        · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
        · have hne : n - k.val ≠ 0 := by omega
          simp only [h, hne, ↓reduceDIte]; apply Fin.ext; dsimp; omega }
  have hwp_rev : ∀ k : Fin n,
      s.waypoint (π * Fin.revPerm) k.val = -s.waypoint π (n - k.val) := by
    intro k
    have hsum_all : s.waypoint π (n - k.val) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => n - k.val ≤ i.val), s.steps (π i) = 0 := by
      unfold waypoint
      have hU : (Finset.univ.filter fun i : Fin n => i.val < n - k.val) ∪
          (Finset.univ.filter fun i : Fin n => n - k.val ≤ i.val) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have hD : Disjoint (Finset.univ.filter fun i : Fin n => i.val < n - k.val)
          (Finset.univ.filter fun i : Fin n => n - k.val ≤ i.val) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [← Finset.sum_union hD, hU, Equiv.sum_comp π s.steps, s.sum_eq_zero]
    have hbij : s.waypoint (π * Fin.revPerm) k.val =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => n - k.val ≤ i.val), s.steps (π i) := by
      unfold waypoint
      refine Finset.sum_bij (fun i _ => Fin.rev i) ?_ ?_ ?_ ?_
      · intro i hi
        have hilt := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.val_rev]; omega
      · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
      · intro j hj
        have hjge := (Finset.mem_filter.mp hj).2
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; omega
      · intro i _; rfl
    rw [hbij]; exact eq_neg_of_add_eq_zero_right hsum_all
  have hwp_flip : ∀ k : Fin n,
      s.waypoint (π * Fin.revPerm) k.val = -s.waypoint π (flip k).val := fun k => by
    rw [hwp_rev k]
    by_cases h : k.val = 0
    · simp [flip, h, s.waypoint_zero]
    · simp [flip, h]
  have hstep_flip : ∀ k : Fin n,
      (π * (Fin.revPerm : Equiv.Perm (Fin n))) k = π ((finRotate n)⁻¹ (flip k)) ∧
      (π * (Fin.revPerm : Equiv.Perm (Fin n))) ((finRotate n)⁻¹ k) = π (flip k) := by
    intro k
    rcases n with _ | m
    · omega
    · have hrev_apply : ∀ x : Fin (m + 1),
          (π * (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) x = π (Fin.rev x) := fun _ => rfl
      rw [hrev_apply, hrev_apply]
      have h1 : Fin.rev k = (finRotate (m + 1))⁻¹ (flip k) := by
        apply (finRotate (m + 1)).injective
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        by_cases h : k.val = 0
        · have hk0 : k = 0 := Fin.ext h
          have hrev0 : Fin.rev (0 : Fin (m + 1)) = Fin.last m := by
            apply Fin.ext; rw [Fin.val_rev, Fin.val_zero, Fin.val_last]; omega
          rw [hk0, hrev0, finRotate_last]; apply Fin.ext; simp [flip]
        · have hnl : Fin.rev k ≠ Fin.last m := fun heq => by
            have := congrArg Fin.val heq; rw [Fin.val_rev, Fin.val_last] at this; omega
          have hne0 : k ≠ 0 := fun hk => h (congrArg Fin.val hk)
          apply Fin.ext
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h' => absurd h' hnl)]
          simp [flip, hne0, Fin.val_rev]; omega
      have h2 : Fin.rev ((finRotate (m + 1))⁻¹ k) = flip k := by
        have hrot : finRotate (m + 1) ((finRotate (m + 1))⁻¹ k) = k := by
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        by_cases h : k.val = 0
        · have hk0 : k = 0 := Fin.ext h
          have hinv0 : (finRotate (m + 1))⁻¹ 0 = Fin.last m := by
            apply (finRotate (m + 1)).injective
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_last]
          rw [hk0, hinv0]; apply Fin.ext; rw [Fin.val_rev, Fin.val_last]; simp [flip]
        · have hinv_val : ((finRotate (m + 1))⁻¹ k).val = k.val - 1 := by
            by_cases hl : (finRotate (m + 1))⁻¹ k = Fin.last m
            · rw [hl, finRotate_last] at hrot; rw [← hrot] at h; simp at h
            · have := congrArg Fin.val hrot
              rw [coe_finRotate, ite_eq_right_iff.mpr (fun h' => absurd h' hl)] at this
              have hadd : ((finRotate (m + 1))⁻¹ k).val + 1 = k.val := by simpa using this
              omega
          have hne0 : k ≠ 0 := fun hk => h (congrArg Fin.val hk)
          apply Fin.ext; rw [Fin.val_rev, hinv_val]; simp [flip, hne0]; omega
      exact ⟨congrArg π h1, congrArg π h2⟩
  have hexp_iff : ∀ k : Fin n,
      s.IsExposedVertex (π * Fin.revPerm) k ↔ s.IsExposedVertex π (flip k) := fun k => by
    constructor
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨-ℓ, fun j hj => ?_⟩
      have hlt := hℓ (flip.symm j) (fun h => hj (by rw [← h, Equiv.apply_symm_apply]))
      rw [hwp_flip, hwp_flip, Equiv.apply_symm_apply] at hlt
      simp only [LinearMap.neg_apply, map_neg] at hlt ⊢; linarith
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨-ℓ, fun j hj => ?_⟩
      have hlt := hℓ (flip j) (fun h => hj (flip.injective h))
      rw [hwp_flip, hwp_flip]; simp only [LinearMap.neg_apply, map_neg, neg_neg]; exact hlt
  unfold rightHullVertexCount leftHullVertexCount
  refine Finset.card_bij (fun k _ => flip.symm k) ?_ ?_ ?_
  · intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨hexp, hneg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hexp_iff, Equiv.apply_symm_apply]; exact hexp
    · have ⟨hs1, hs2⟩ := hstep_flip (flip.symm k)
      rw [Equiv.apply_symm_apply] at hs1 hs2
      rw [hs1, hs2, det2_swap]; linarith
  · intro k₁ _ k₂ _ h; exact flip.symm.injective h
  · intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨hexp, hpos⟩
    refine ⟨flip k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hexp_iff k).mp hexp, ?_⟩,
      flip.symm_apply_apply k⟩
    have ⟨hs1, hs2⟩ := hstep_flip k
    rw [hs1, hs2, det2_swap] at hpos; linarith

/-- **Exact Distribution-Free Expected Right-Turn and Left-Turn Hull Vertex Counts**:
for every general-position zero-sum step list `s : StepList n` (`3 ≤ n`),
`(1 / n!) ∑_{π ∈ S_n} rightHullVertexCount π = harmonicSum (n - 1)` and
`(1 / n!) ∑_{π ∈ S_n} leftHullVertexCount π = harmonicSum (n - 1)`. -/
theorem expected_rightHullVertexCount_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition) :
    (∑ π : Equiv.Perm (Fin n), (s.rightHullVertexCount π : ℝ)) / (n.factorial : ℝ) =
      harmonicSum (n - 1) ∧
    (∑ π : Equiv.Perm (Fin n), (s.leftHullVertexCount π : ℝ)) / (n.factorial : ℝ) =
      harmonicSum (n - 1) := by
  have hsum_eq : ∑ π : Equiv.Perm (Fin n), (s.rightHullVertexCount π : ℝ) =
      ∑ π : Equiv.Perm (Fin n), (s.leftHullVertexCount π : ℝ) := by
    calc
      ∑ π : Equiv.Perm (Fin n), (s.rightHullVertexCount π : ℝ)
          = ∑ π : Equiv.Perm (Fin n), (s.leftHullVertexCount (π * Fin.revPerm) : ℝ) :=
            Finset.sum_congr rfl fun π _ => by
              exact_mod_cast s.rightHullVertexCount_eq_leftHullVertexCount_rev hn π
      _ = ∑ π : Equiv.Perm (Fin n), (s.leftHullVertexCount π : ℝ) := by
            refine Finset.sum_bij (fun π _ => π * Fin.revPerm) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => mul_right_cancel h) (fun τ _ => ⟨τ * Fin.revPerm, Finset.mem_univ _,
                by
                  have hsq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
                    ext i; simp [Fin.revPerm]
                  rw [mul_assoc, hsq, mul_one]⟩) (fun _ _ => rfl)
  have htot := s.expected_exposedVertexCount_eq hn hgp
  have hadd : ∑ π : Equiv.Perm (Fin n), (s.exposedVertexCount π : ℝ) =
      ∑ π : Equiv.Perm (Fin n), (s.leftHullVertexCount π : ℝ) +
      ∑ π : Equiv.Perm (Fin n), (s.rightHullVertexCount π : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => by
      rw [s.exposedVertexCount_eq_left_add_right hn hgp π, Nat.cast_add]
  rw [hadd, ← hsum_eq, add_div] at htot
  have hR : (∑ π : Equiv.Perm (Fin n), (s.rightHullVertexCount π : ℝ)) / (n.factorial : ℝ) =
      harmonicSum (n - 1) := by linarith
  exact ⟨hR, by rw [← hsum_eq]; exact hR⟩

/-! ### Section 5: Exact Depth-1 Characterization of `IsAllHullLeft` -/

lemma isAllHullLeft_mul_addRight {n : ℕ} [NeZero n] (hn : 3 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (q : Fin n) :
    s.IsAllHullLeft (π * Equiv.addRight q) ↔ s.IsAllHullLeft π := by
  have hwp_shift : ∀ j : Fin n,
      s.waypoint (π * Equiv.addRight q) j.val =
        s.waypoint π (j + q).val - s.waypoint π q.val := fun j =>
    by rw [s.waypoint_shift_sub π q j, add_comm]
  have hrot_add : ∀ k : Fin n,
      (finRotate n)⁻¹ k + q = (finRotate n)⁻¹ (k + q) := by
    intro k
    apply (finRotate n).injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rcases n with _ | m
    · omega
    · have h1 : ∀ x : Fin (m + 1), finRotate (m + 1) x = x + 1 := fun x => by
        by_cases hx : x = Fin.last m
        · subst hx
          rw [finRotate_last]
          apply Fin.ext
          rw [Fin.val_zero, Fin.val_add, Fin.val_last, Fin.val_one',
            Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_self]
        · apply Fin.ext
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hx),
            Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
          have hlt : x.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt)
            (fun h => hx (Fin.ext (by simpa [Fin.val_last] using h)))
          rw [Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : (finRotate (m + 1)).symm k + 1 = k := by
        rw [← h1, Equiv.apply_symm_apply]
      rw [add_right_comm, h2]
  have hexp_iff : ∀ k : Fin n,
      s.IsExposedVertex (π * Equiv.addRight q) k ↔ s.IsExposedVertex π (k + q) := fun k => by
    constructor
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨ℓ, fun j hj => ?_⟩
      have hlt := hℓ (j - q) (fun h => hj (by rw [← h, sub_add_cancel]))
      rw [hwp_shift, hwp_shift, sub_add_cancel] at hlt
      simp only [map_sub] at hlt; linarith
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨ℓ, fun j hj => ?_⟩
      have hlt := hℓ (j + q) (fun h => hj (add_right_cancel h))
      rw [hwp_shift, hwp_shift]; simp only [map_sub]; linarith
  constructor
  · intro h k hk
    have h' := h (k - q) (by rw [hexp_iff, sub_add_cancel]; exact hk)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight] at h'
    rw [hrot_add, sub_add_cancel] at h'
    simpa [sub_add_cancel] using h'
  · intro h k hk
    have h' := h (k + q) ((hexp_iff k).mp hk)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight]
    rw [hrot_add]
    exact h'

/-- **Exact Depth-1 Characterization of `IsAllHullLeft`**:
For a general-position zero-sum step list `s : StepList n` (`3 ≤ n`) with open-halfplane
Tukey depth 1 witnessed by step `i₀` and normal `u : Plane` (`u · s_{i₀} < 0` and
`u · s_i > 0` for all `i ≠ i₀`), a permutation `π : Equiv.Perm (Fin n)` has every exposed
vertex of `conv(γ_{s, π})` as a strict left turn **if and only if** step `i₀` forms a
strict CCW hull edge of `γ_{s, π}`. -/
theorem isAllHullLeft_iff_isCcwHullEdge_of_depth_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition)
    (i₀ : Fin n) (u : Plane)
    (hu0 : u.1 * (s.steps i₀).1 + u.2 * (s.steps i₀).2 < 0)
    (hupos : ∀ i : Fin n, i ≠ i₀ → 0 < u.1 * (s.steps i).1 + u.2 * (s.steps i).2)
    (π : Equiv.Perm (Fin n)) :
    s.IsAllHullLeft π ↔ s.IsCcwHullEdge (π.symm i₀) 1 π := by
  let q : Fin n := π.symm i₀
  let σ : Equiv.Perm (Fin n) := π * Equiv.addRight q
  have hσ0 : σ 0 = i₀ := by
    simp [σ, q]
  rw [← s.isAllHullLeft_mul_addRight hn π q]
  change s.IsAllHullLeft σ ↔ s.IsCcwHullEdgeAtZero 1 σ
  let v₀ : Plane := s.steps i₀
  let D : ℝ := -(u.1 * v₀.1 + u.2 * v₀.2)
  have hD : 0 < D := by dsimp [D, v₀]; linarith
  let x' : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p => u.1 * p.1 + u.2 * p.2
      map_add' := fun a b => by simp; ring
      map_smul' := fun r a => by simp; ring }
  let y' : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p => v₀.2 * p.1 - v₀.1 * p.2
      map_add' := fun a b => by simp; ring
      map_smul' := fun r a => by simp; ring }
  have hdet_xy : ∀ a b : Plane, x' a * y' b - y' a * x' b = D * det2 a b := fun a b => by
    dsimp [x', y', D, det2]; ring
  have hy_eq_neg_det : ∀ p : Plane, y' p = -det2 v₀ p := fun p => by
    dsimp [y', det2]; ring
  have hwp1 : s.waypoint σ 1 = v₀ := by
    have h1 := s.waypoint_succ σ 0
    rw [Fin.val_zero, s.waypoint_zero, zero_add, hσ0] at h1
    simpa [v₀] using h1
  have hxv0 : x' v₀ = -D := by dsimp [x', D]; ring
  have hyv0 : y' v₀ = 0 := by dsimp [y']; ring
  have hxpos_step : ∀ k : Fin n, k.val ≠ 0 → 0 < x' (s.steps (σ k)) := by
    intro k hk
    have hne : σ k ≠ i₀ := fun h => hk (by
      have := σ.injective (h.trans hσ0.symm); rw [this]; rfl)
    exact hupos (σ k) hne
  have hwp_step_prev : ∀ k : Fin n,
      s.waypoint σ k.val - s.waypoint σ ((finRotate n)⁻¹ k).val =
        s.steps (σ ((finRotate n)⁻¹ k)) := by
    intro k
    rcases n with _ | m
    · omega
    · let prev := (finRotate (m + 1))⁻¹ k
      have hrot : finRotate (m + 1) prev = k := Equiv.apply_symm_apply _ k
      by_cases hp : prev = Fin.last m
      · have hk0 : k = 0 := by rw [← hrot, hp, finRotate_last]
        have hsub := s.waypoint_succ_sub σ prev
        change s.waypoint σ k.val - s.waypoint σ prev.val = s.steps (σ prev)
        rw [hk0, Fin.val_zero, s.waypoint_zero, hp, Fin.val_last]
        rw [hp, Fin.val_last, s.waypoint_self] at hsub
        exact hsub
      · have hkval : k.val = prev.val + 1 := by
          have := congrArg Fin.val hrot
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hp)] at this
          simpa using this.symm
        rw [hkval]
        exact s.waypoint_succ_sub σ prev
  have hwp_step_next : ∀ k : Fin n,
      s.waypoint σ (finRotate n k).val - s.waypoint σ k.val = s.steps (σ k) := by
    intro k
    have h := hwp_step_prev (finRotate n k)
    simpa [Equiv.symm_apply_apply] using h
  -- Distinctness of `y'` values except between `0` and `1`:
  have hy_ne : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
      ¬ ((j₁.val = 0 ∧ j₂.val = 1) ∨ (j₁.val = 1 ∧ j₂.val = 0)) →
      y' (s.waypoint σ j₁.val) ≠ y' (s.waypoint σ j₂.val) := by
    intro j₁ j₂ hne hnot01 heq
    have hdet0 : det2 v₀ (s.waypoint σ j₂.val - s.waypoint σ j₁.val) = 0 := by
      have h1 : y' (s.waypoint σ j₂.val - s.waypoint σ j₁.val) = 0 := by
        rw [map_sub, heq, sub_self]
      rw [hy_eq_neg_det] at h1; linarith
    -- Reduce to `j₁.val < j₂.val` by symmetry:
    suffices hlt : ∀ a b : Fin n, a.val < b.val → ¬ (a.val = 0 ∧ b.val = 1) →
        det2 v₀ (s.waypoint σ b.val - s.waypoint σ a.val) ≠ 0 by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact hlt j₁ j₂ h (fun hp => hnot01 (Or.inl hp)) hdet0
      · apply hlt j₂ j₁ h (fun hp => hnot01 (Or.inr ⟨hp.2, hp.1⟩))
        have : s.waypoint σ j₁.val - s.waypoint σ j₂.val =
            -(s.waypoint σ j₂.val - s.waypoint σ j₁.val) := by abel
        rw [this, det2_neg_right, hdet0, neg_zero]
    intro a b hab hnot
    -- The arc `B = {σ t | a.val ≤ t < b.val}` has sum `W(b) - W(a)`.
    let idxB : Finset (Fin n) := Finset.univ.filter fun t : Fin n => a.val ≤ t.val ∧ t.val < b.val
    let B : Finset (Fin n) := idxB.image σ
    have hsumB : ∑ i ∈ B, s.steps i = s.waypoint σ b.val - s.waypoint σ a.val := by
      rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
      have hwp_sum : ∀ m : ℕ, m ≤ n →
          s.waypoint σ m = ∑ t : Fin n with t.val < m, s.steps (σ t) := by
        intro m hm
        induction m with
        | zero => simp [s.waypoint_zero]
        | succ m ih =>
          have hsucc := s.waypoint_succ σ ⟨m, by omega⟩
          rw [hsucc, ih (by omega)]
          have hset : (Finset.univ.filter fun t : Fin n => t.val < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter fun t : Fin n => t.val < m) := by
            ext t; simp [Fin.ext_iff]; omega
          rw [hset, Finset.sum_insert (by simp)]
          abel
      rw [hwp_sum b.val b.isLt.le, hwp_sum a.val a.isLt.le]
      have hpart : (Finset.univ.filter fun t : Fin n => t.val < b.val) =
          (Finset.univ.filter fun t : Fin n => t.val < a.val) ∪ idxB := by
        ext t; simp [idxB]; omega
      have hdisj : Disjoint (Finset.univ.filter fun t : Fin n => t.val < a.val) idxB := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp [idxB] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]
    have hB_ne : B.Nonempty := by
      refine ⟨σ a, Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩, rfl⟩⟩
    by_cases ha0 : a.val = 0
    · -- Here `0 ∈ idxB`, so `i₀ ∈ B`, and `b.val ≥ 2`! Let `B' = B.erase i₀`!
      have hb2 : 2 ≤ b.val := by omega
      let B' : Finset (Fin n) := B.erase i₀
      have hi0_B : i₀ ∈ B :=
        Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [ha0], by rw [Fin.val_zero]; omega⟩, hσ0⟩
      have hB'_ne : B'.Nonempty := by
        refine ⟨σ ⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr
          ⟨⟨1, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [ha0], by simp; omega⟩, rfl⟩⟩⟩
        intro h; have := σ.injective (h.trans hσ0.symm)
        have := congrArg Fin.val this; simp at this
      have hdisj : Disjoint ({i₀} : Finset (Fin n)) B' := by simp [B']
      have hunion_ne : ({i₀} : Finset (Fin n)) ∪ B' ≠ Finset.univ := by
        intro h
        have hlast : σ ⟨b.val, b.isLt⟩ ∈ ({i₀} : Finset (Fin n)) ∪ B' := by rw [h]; simp
        have hmemB : σ ⟨b.val, b.isLt⟩ ∈ B := by
          rcases Finset.mem_union.mp hlast with h1 | h2
          · rw [Finset.mem_singleton.mp h1]; exact hi0_B
          · exact Finset.mem_of_mem_erase h2
        rcases Finset.mem_image.mp hmemB with ⟨t, ht, hteq⟩
        have ht_eq := σ.injective hteq
        have := (Finset.mem_filter.mp ht).2.2
        rw [ht_eq] at this; exact lt_irrefl _ this
      have hgp2 := hgp.2 {i₀} B' hdisj (Finset.singleton_nonempty i₀) hB'_ne hunion_ne
      rw [Finset.sum_singleton] at hgp2
      have hsumB' : ∑ i ∈ B, s.steps i = v₀ + ∑ i ∈ B', s.steps i :=
        (Finset.add_sum_erase B s.steps hi0_B).symm
      rw [← hsumB, hsumB', det2_add_right, det2_self, zero_add]
      exact hgp2
    · -- Here `0 ∉ idxB`, so `i₀ ∉ B`!
      have hi0_not : i₀ ∉ B := by
        intro h
        rcases Finset.mem_image.mp h with ⟨t, ht, hteq⟩
        have ht0 : t = 0 := σ.injective (hteq.trans hσ0.symm)
        have := (Finset.mem_filter.mp ht).2.1
        rw [ht0, Fin.val_zero] at this; omega
      have hdisj : Disjoint ({i₀} : Finset (Fin n)) B := by simp [hi0_not]
      by_cases hall : ({i₀} : Finset (Fin n)) ∪ B = Finset.univ
      · -- Impossible since `b ∉ idxB` and `b ≠ 0`:
        have hb_mem : σ b ∈ ({i₀} : Finset (Fin n)) ∪ B := by rw [hall]; simp
        rcases Finset.mem_union.mp hb_mem with h1 | h2
        · have hb0 : b = 0 := σ.injective ((Finset.mem_singleton.mp h1).trans hσ0.symm)
          rw [hb0, Fin.val_zero] at hab; omega
        · rcases Finset.mem_image.mp h2 with ⟨t, ht, hteq⟩
          have htb := σ.injective hteq
          have := (Finset.mem_filter.mp ht).2.2
          rw [htb] at this; exact absurd this (lt_irrefl _)
      · have hgp2 := hgp.2 {i₀} B hdisj (Finset.singleton_nonempty i₀) hB_ne hall
        rw [Finset.sum_singleton, hsumB] at hgp2
        exact hgp2
  constructor
  · -- `→`: `IsAllHullLeft σ → IsCcwHullEdgeAtZero 1 σ`
    intro hAL j hj0 hj1
    -- Show `y' (W j) < 0` (i.e. `0 < det2 v₀ (W j)`).
    rw [hwp1]
    by_contra hle; push Not at hle
    have hyj_ge : 0 ≤ y' (s.waypoint σ j.val) := by rw [hy_eq_neg_det]; linarith
    have hyj_ne : y' (s.waypoint σ j.val) ≠ 0 := by
      have hne0 : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
      have h := hy_ne 0 j hne0.symm (by simp [hj1])
      rw [Fin.val_zero, s.waypoint_zero, map_zero] at h
      exact h.symm
    have hyj_pos : 0 < y' (s.waypoint σ j.val) := lt_of_le_of_ne hyj_ge hyj_ne.symm
    -- Pick `k : Fin n` maximizing `y' (W k)`:
    obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun t => y' (s.waypoint σ t.val)) Finset.univ_nonempty
    have hyk_pos : 0 < y' (s.waypoint σ k.val) :=
      lt_of_lt_of_le hyj_pos (hk_max j (Finset.mem_univ _))
    have hk0 : k.val ≠ 0 := fun h => by
      rw [h, s.waypoint_zero, map_zero] at hyk_pos; exact lt_irrefl 0 hyk_pos
    have hk1 : k.val ≠ 1 := fun h => by
      rw [h, hwp1, hyv0] at hyk_pos; exact lt_irrefl 0 hyk_pos
    have hk_strict : ∀ t : Fin n, t ≠ k → y' (s.waypoint σ t.val) < y' (s.waypoint σ k.val) := by
      intro t ht
      refine lt_of_le_of_ne (hk_max t (Finset.mem_univ _)) ?_
      exact hy_ne t k ht (by simp [hk0, hk1])
    have hk_exp : s.IsExposedVertex σ k := ⟨y', hk_strict⟩
    have hleft := hAL k hk_exp
    -- Both incident steps at `k` have `x' > 0`, and `y'` is strictly maximized at `k`,
    -- so `det2 (s_in) (s_out) < 0`!
    let prev := (finRotate n)⁻¹ k
    let next := finRotate n k
    have hprev_ne : prev ≠ k := fun h => by
      have h1 : k = finRotate n k := (Equiv.symm_apply_eq (finRotate n)).mp h
      rcases n with _ | m
      · omega
      · by_cases hk : k = Fin.last m
        · rw [hk, finRotate_last] at h1
          have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
        · have hval := congrArg Fin.val h1
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)] at hval; simp at hval
    have hnext_ne : next ≠ k := fun h => by
      rcases n with _ | m
      · omega
      · by_cases hk : k = Fin.last m
        · have h1 : finRotate (m + 1) k = k := h
          rw [hk, finRotate_last] at h1
          have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
        · have hval := congrArg Fin.val h
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)] at hval; simp at hval
    have hprev_ne0 : prev.val ≠ 0 := by
      intro hp0
      have hp_eq : prev = 0 := Fin.ext hp0
      have hk_eq : k = finRotate n 0 := by rw [← hp_eq]; dsimp [prev]; rw [Equiv.apply_symm_apply]
      rcases n with _ | m
      · omega
      · have h0nl : (0 : Fin (m + 1)) ≠ Fin.last m := fun h => by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        have := congrArg Fin.val hk_eq
        rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h h0nl), Fin.val_zero] at this
        exact hk1 this
    have hxin : 0 < x' (s.steps (σ prev)) := hxpos_step prev hprev_ne0
    have hxout : 0 < x' (s.steps (σ k)) := hxpos_step k hk0
    have hyin : 0 < y' (s.steps (σ prev)) := by
      rw [← hwp_step_prev k, map_sub]; linarith [hk_strict prev hprev_ne]
    have hyout : y' (s.steps (σ k)) < 0 := by
      rw [← hwp_step_next k, map_sub]; linarith [hk_strict next hnext_ne]
    have hdet_neg : D * det2 (s.steps (σ prev)) (s.steps (σ k)) < 0 := by
      rw [← hdet_xy]; nlinarith
    nlinarith
  · -- `←`: `IsCcwHullEdgeAtZero 1 σ → IsAllHullLeft σ`
    intro hEdge k hk_exp
    rcases hk_exp with ⟨ℓ, hℓ⟩
    have hy_lt0 : ∀ j : Fin n, j.val ≠ 0 → j.val ≠ 1 → y' (s.waypoint σ j.val) < 0 := by
      intro j hj0 hj1
      have h := hEdge j hj0 hj1
      rw [hwp1] at h; rw [hy_eq_neg_det]; linarith
    -- Express `ℓ` in the basis `(x', y')`: `ℓ p = α * x' p + β * y' p`.
    let α : ℝ := (-v₀.1 * ℓ (1, 0) - v₀.2 * ℓ (0, 1)) / D
    let β : ℝ := (-u.2 * ℓ (1, 0) + u.1 * ℓ (0, 1)) / D
    have hℓ_eq : ∀ p : Plane, ℓ p = α * x' p + β * y' p := by
      intro p
      have hp : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by ext <;> simp
      conv_lhs => rw [hp, map_add, map_smul, map_smul]
      simp only [smul_eq_mul, α, β, x', y', LinearMap.coe_mk, AddHom.coe_mk]
      have hDne : D ≠ 0 := ne_of_gt hD
      field_simp [hDne]
      dsimp [D]; ring
    by_cases hk0 : k.val = 0
    · -- Case `k = 0`: incoming step is `σ (n - 1)`, outgoing step is `σ 0 = i₀`.
      have hk_eq0 : k = 0 := Fin.ext hk0
      let prev := (finRotate n)⁻¹ k
      have hprev_val : prev.val = n - 1 := by
        rcases n with _ | m
        · omega
        · have hp : (finRotate (m + 1))⁻¹ 0 = Fin.last m := by
            apply (finRotate (m + 1)).injective
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_last]
          have hp' : prev = (finRotate (m + 1))⁻¹ 0 := by dsimp [prev]; rw [hk_eq0]
          rw [hp', hp, Fin.val_last]; omega
      have hy_prev : y' (s.waypoint σ prev.val) < 0 := hy_lt0 prev (by omega) (by omega)
      have hy_in : 0 < y' (s.steps (σ prev)) := by
        rw [← hwp_step_prev k, map_sub, hk0, s.waypoint_zero, map_zero]; linarith
      have hdet_pos : 0 < D * det2 (s.steps (σ prev)) (s.steps (σ k)) := by
        rw [← hdet_xy, hk_eq0, hσ0]
        change 0 < x' (s.steps (σ prev)) * y' v₀ - y' (s.steps (σ prev)) * x' v₀
        rw [hyv0, hxv0]; nlinarith
      nlinarith
    · by_cases hk1 : k.val = 1
      · -- Case `k = 1`: incoming step is `σ 0 = i₀`, outgoing step is `σ 1`.
        have hprev0 : (finRotate n)⁻¹ k = 0 := by
          apply (finRotate n).injective
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          rcases n with _ | m
          · omega
          · have h0nl : (0 : Fin (m + 1)) ≠ Fin.last m := fun h => by
              have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
            apply Fin.ext
            rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h h0nl), Fin.val_zero, hk1]
        let next := finRotate n k
        have hnext_val : next.val = 2 := by
          rcases n with _ | m
          · omega
          · have hknl : k ≠ Fin.last m := fun h => by
              have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
            dsimp [next]
            rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hknl), hk1]
        have hy_next : y' (s.waypoint σ next.val) < 0 := hy_lt0 next (by omega) (by omega)
        have hy_out : y' (s.steps (σ k)) < 0 := by
          rw [← hwp_step_next k, map_sub, hk1, hwp1, hyv0]; linarith
        have hdet_pos : 0 < D * det2 (s.steps (σ ((finRotate n)⁻¹ k))) (s.steps (σ k)) := by
          rw [← hdet_xy, hprev0, hσ0]
          change 0 < x' v₀ * y' (s.steps (σ k)) - y' v₀ * x' (s.steps (σ k))
          rw [hyv0, hxv0]; nlinarith
        nlinarith
      · -- Case `k ∉ {0, 1}` (`2 ≤ k.val < n`):
        have hx_mono : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ n →
            x' (s.waypoint σ a) < x' (s.waypoint σ b) := by
          intro a b ha hab hbn
          induction b with
          | zero => omega
          | succ b ih =>
            have hstep : x' (s.waypoint σ (b + 1)) =
                x' (s.waypoint σ b) + x' (s.steps (σ ⟨b, by omega⟩)) := by
              rw [s.waypoint_succ σ ⟨b, by omega⟩, map_add]
            have hpos : 0 < x' (s.steps (σ ⟨b, by omega⟩)) :=
              hxpos_step ⟨b, by omega⟩ (by simp; omega)
            by_cases hab' : a = b
            · subst hab'; linarith
            · have := ih (by omega) (by omega); linarith
        have hx1_lt : x' (s.waypoint σ 1) < x' (s.waypoint σ k.val) :=
          hx_mono 1 k.val le_rfl (by omega) k.isLt.le
        have hxk_lt : x' (s.waypoint σ k.val) < x' (s.waypoint σ 0) := by
          have := hx_mono k.val n (by omega) k.isLt le_rfl
          rwa [s.waypoint_self, ← s.waypoint_zero σ] at this
        have hℓ0 : ℓ (s.waypoint σ 0) < ℓ (s.waypoint σ k.val) :=
          hℓ 0 (fun h => hk0 (congrArg Fin.val h.symm))
        have hℓ1 : ℓ (s.waypoint σ 1) < ℓ (s.waypoint σ k.val) :=
          hℓ ⟨1, by omega⟩ (fun h => hk1 (congrArg Fin.val h.symm))
        rw [hℓ_eq, hℓ_eq, s.waypoint_zero, map_zero, map_zero, mul_zero, mul_zero, add_zero] at hℓ0
        rw [hℓ_eq, hℓ_eq, hwp1, hyv0, mul_zero, add_zero] at hℓ1
        have hyk : y' (s.waypoint σ k.val) < 0 := hy_lt0 k hk0 hk1
        have hβ_neg : β < 0 := by
          have h1 : x' (s.waypoint σ 1) = -D := by rw [hwp1, hxv0]
          have h2 : x' (s.waypoint σ 0) = 0 := by rw [s.waypoint_zero, map_zero]
          rw [h1] at hx1_lt
          rw [hxv0] at hℓ1
          rw [h2] at hxk_lt
          -- Convex combination of `hℓ1` and `hℓ0`:
          have hcomb : 0 < (-x' (s.waypoint σ k.val)) * (α * x' (s.waypoint σ k.val) +
                β * y' (s.waypoint σ k.val) - α * (-D)) +
              (x' (s.waypoint σ k.val) + D) * (α * x' (s.waypoint σ k.val) +
                β * y' (s.waypoint σ k.val)) := by nlinarith
          have hsimp : (-x' (s.waypoint σ k.val)) * (α * x' (s.waypoint σ k.val) +
                β * y' (s.waypoint σ k.val) - α * (-D)) +
              (x' (s.waypoint σ k.val) + D) * (α * x' (s.waypoint σ k.val) +
                β * y' (s.waypoint σ k.val)) =
              D * (β * y' (s.waypoint σ k.val)) := by ring
          rw [hsimp] at hcomb
          have hby : 0 < β * y' (s.waypoint σ k.val) := pos_of_mul_pos_right hcomb hD.le
          nlinarith
        let prev := (finRotate n)⁻¹ k
        let next := finRotate n k
        have hprev_ne : prev ≠ k := fun h => by
          have h1 : k = finRotate n k := (Equiv.symm_apply_eq (finRotate n)).mp h
          rcases n with _ | m
          · omega
          · by_cases hk : k = Fin.last m
            · rw [hk, finRotate_last] at h1
              have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
            · have hval := congrArg Fin.val h1
              rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)] at hval; simp at hval
        have hnext_ne : next ≠ k := fun h => by
          rcases n with _ | m
          · omega
          · by_cases hk : k = Fin.last m
            · have h1 : finRotate (m + 1) k = k := h
              rw [hk, finRotate_last] at h1
              have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
            · have hval := congrArg Fin.val h
              rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hk)] at hval; simp at hval
        have hprev_ne0 : prev.val ≠ 0 := by
          intro hp0
          have hp_eq : prev = 0 := Fin.ext hp0
          have hk_eq : k = finRotate n 0 := by
            rw [← hp_eq]; dsimp [prev]; rw [Equiv.apply_symm_apply]
          rcases n with _ | m
          · omega
          · have h0nl : (0 : Fin (m + 1)) ≠ Fin.last m := fun h => by
              have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
            have := congrArg Fin.val hk_eq
            rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h h0nl), Fin.val_zero] at this
            exact hk1 this
        have hxin : 0 < x' (s.steps (σ prev)) := hxpos_step prev hprev_ne0
        have hxout : 0 < x' (s.steps (σ k)) := hxpos_step k hk0
        have hin_pos : 0 < α * x' (s.steps (σ prev)) + β * y' (s.steps (σ prev)) := by
          have h := hℓ prev hprev_ne
          rw [← hℓ_eq, ← hwp_step_prev k, map_sub]; linarith
        have hout_neg : α * x' (s.steps (σ k)) + β * y' (s.steps (σ k)) < 0 := by
          have h := hℓ next hnext_ne
          rw [← hℓ_eq, ← hwp_step_next k, map_sub]; linarith
        have hdet_pos : 0 < (-β) * (x' (s.steps (σ prev)) * y' (s.steps (σ k)) -
            y' (s.steps (σ prev)) * x' (s.steps (σ k))) := by nlinarith
        rw [hdet_xy] at hdet_pos
        have h1 : 0 < D * det2 (s.steps (σ prev)) (s.steps (σ k)) :=
          pos_of_mul_pos_right hdet_pos (by linarith)
        exact pos_of_mul_pos_right h1 hD.le

open Classical in
/-- **Exact Depth-1 Cardinality of `IsAllHullLeft`**:
For any general-position zero-sum step list `s : StepList n` (`3 ≤ n`) of open-halfplane
Tukey depth 1, `#{π ∈ S_n | s.IsAllHullLeft π} = n * (n - 2)!` (exact probability `1 / (n - 1)`),
and consequently `s.treatProb ≤ 2 / (n - 1)`. -/
theorem card_isAllHullLeft_eq_of_depth_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition)
    (i₀ : Fin n) (u : Plane)
    (hu0 : u.1 * (s.steps i₀).1 + u.2 * (s.steps i₀).2 < 0)
    (hupos : ∀ i : Fin n, i ≠ i₀ → 0 < u.1 * (s.steps i).1 + u.2 * (s.steps i).2) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsAllHullLeft π).card =
      n * (n - 2).factorial := by
  have hiff : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsAllHullLeft π) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsCcwHullEdge (π.symm i₀) 1 π := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact s.isAllHullLeft_iff_isCcwHullEdge_of_depth_one hn hgp i₀ u hu0 hupos π
  rw [hiff]
  -- Partition by `q = π.symm i₀`: each fiber maps via `π ↦ π * Equiv.addRight q`
  -- to `{σ | σ 0 = i₀ ∧ IsCcwHullEdgeAtZero 1 σ}`, whose cardinality is `(n - 2)!` by
  -- `card_isCcwHullEdgeAtZero_fixedSet` at `k = 1`, `A = {i₀}`!
  have hfiber : ∀ q : Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        π.symm i₀ = q ∧ s.IsCcwHullEdge q 1 π).card = (n - 2).factorial := by
    intro q
    have hbij : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          π.symm i₀ = q ∧ s.IsCcwHullEdge q 1 π).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter fun i : Fin n => i.val < 1).image σ = {i₀} ∧
          s.IsCcwHullEdgeAtZero 1 σ).card := by
      refine Finset.card_bij (fun π _ => π * Equiv.addRight q) ?_ ?_ ?_
      · intro π hπ
        rcases (Finset.mem_filter.mp hπ).2 with ⟨hq, hedge⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hedge⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          rw [hi0, zero_add, ← hq, Equiv.apply_symm_apply]
        · rintro rfl
          exact ⟨0, by simp, by rw [zero_add, ← hq, Equiv.apply_symm_apply]⟩
      · intro π₁ _ π₂ _ h; exact mul_right_cancel h
      · intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨himg, hedge⟩
        have hσ0 : σ 0 = i₀ := by
          have hmem : σ 0 ∈ ({i₀} : Finset (Fin n)) := by
            rw [← himg]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
          exact Finset.mem_singleton.mp hmem
        refine ⟨σ * (Equiv.addRight q)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · apply (σ * (Equiv.addRight q)⁻¹).injective
          rw [Equiv.apply_symm_apply]
          simp [Equiv.Perm.coe_mul, hσ0]
        · unfold IsCcwHullEdge
          rw [mul_assoc, inv_mul_cancel, mul_one]; exact hedge
        · rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hbij]
    have hfixed := s.card_isCcwHullEdgeAtZero_fixedSet (k := 1) le_rfl (by omega) hgp
      {i₀} (Finset.card_singleton i₀)
    simpa [Nat.sub_sub] using hfixed
  have hpart : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        s.IsCcwHullEdge (π.symm i₀) 1 π).card =
      ∑ q : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        π.symm i₀ = q ∧ s.IsCcwHullEdge q 1 π).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext π
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun h => ⟨π.symm i₀, rfl, h⟩, fun ⟨q, hq, h⟩ => by rwa [hq]⟩
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hpart]
  calc ∑ q : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          π.symm i₀ = q ∧ s.IsCcwHullEdge q 1 π).card
      = ∑ _q : Fin n, (n - 2).factorial := Finset.sum_congr rfl fun q _ => hfiber q
    _ = n * (n - 2).factorial := by simp

/-- **Direct Convex-Hull Proof of `MainConjecture` for General-Position Depth-1 Lists**:
combining `treatProb_le_two_mul_allHullLeft` with `card_isAllHullLeft_eq_of_depth_one`
immediately yields `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_depth_one_via_hull {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {s : StepList n} (hgp : s.IsGeneralPosition)
    (i₀ : Fin n) (u : Plane)
    (hu0 : u.1 * (s.steps i₀).1 + u.2 * (s.steps i₀).2 < 0)
    (hupos : ∀ i : Fin n, i ≠ i₀ → 0 < u.1 * (s.steps i).1 + u.2 * (s.steps i).2) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hle := s.treatProb_le_two_mul_allHullLeft hn hgp
  have hcard := s.card_isAllHullLeft_eq_of_depth_one hn hgp i₀ u hu0 hupos
  have hfac : n.factorial = n * (n - 1) * (n - 2).factorial := by
    have h1 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
    have h2 : (n - 1) * (n - 1 - 1).factorial = (n - 1).factorial :=
      Nat.mul_factorial_pred (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at h2
    rw [← h1, ← h2, mul_assoc]
  have hcast : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hfac, Nat.cast_mul, Nat.cast_mul, h1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hfac2_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n - 2)
  have heq : 2 * ((n * (n - 2).factorial : ℕ) : ℝ) / (n.factorial : ℝ) = 2 / ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, hcast]
    field_simp [ne_of_gt hn_pos, ne_of_gt hnm1_pos, ne_of_gt hfac2_pos]
  rw [hcard, heq] at hle
  exact hle

end StepList

end Rwd
