/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.IndividualDropCount
public import Rwd.Eight

/-!
# All-`n` Arbitrary-Direction Individual-Drop Depth-3 Theorem

This module proves the coordinate-free headline theorem
`Rwd.treatProb_le_of_three_descents_individual_drop`: for every `n ≥ 3`, if `s : StepList n`
admits a linear functional `ℓ : Plane →ₗ[ℝ] ℝ` and three distinct indices `u, t₁, t₂ : Fin n`
with `ℓ (s.steps u) < 0`, `ℓ (s.steps t₁) < 0`, `ℓ (s.steps t₂) < 0` such that every remaining
step `j` satisfies `max (-ℓ (s.steps t₁)) (-ℓ (s.steps t₂)) < ℓ (s.steps j)`, then
`s.treatProb ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

open TallRisesComb TallRisesGeom IndividualDropModel IndividualDropCount

/-! ### Section 1: Normalization Linear Equivalences & Relabeling -/

private noncomputable def alignFunctionalEquivInd (ℓ : Plane →ₗ[ℝ] ℝ)
    (hne : ℓ (1, 0) ≠ 0 ∨ ℓ (0, 1) ≠ 0) : Plane ≃ₗ[ℝ] Plane :=
  let a := ℓ (1, 0)
  let b := ℓ (0, 1)
  let d := a ^ 2 + b ^ 2
  have hd : 0 < a ^ 2 + b ^ 2 := by
    rcases hne with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  { toFun := fun v => (b * v.1 - a * v.2, a * v.1 + b * v.2)
    invFun := fun w => ((b * w.1 + a * w.2) / d, (-a * w.1 + b * w.2) / d)
    map_add' := fun v w => by ext <;> simp <;> ring
    map_smul' := fun r v => by ext <;> simp <;> ring
    left_inv := fun v => by
      ext
      · dsimp only [d]; field_simp [hd.ne']; ring
      · dsimp only [d]; field_simp [hd.ne']; ring
    right_inv := fun w => by
      ext
      · dsimp only [d]; field_simp [hd.ne']; ring
      · dsimp only [d]; field_simp [hd.ne']; ring }

private lemma alignFunctionalEquivInd_snd (ℓ : Plane →ₗ[ℝ] ℝ)
    (hne : ℓ (1, 0) ≠ 0 ∨ ℓ (0, 1) ≠ 0) (v : Plane) :
    (alignFunctionalEquivInd ℓ hne v).2 = ℓ v := by
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp [alignFunctionalEquivInd, smul_eq_mul, mul_comm]

private noncomputable def horizShearEquivInd (α : ℝ) : Plane ≃ₗ[ℝ] Plane where
  toFun v := (v.1 - α * v.2, v.2)
  invFun w := (w.1 + α * w.2, w.2)
  map_add' v w := by
    ext
    · simp; ring
    · simp
  map_smul' r v := by
    ext
    · simp; ring
    · simp
  left_inv v := by ext <;> simp
  right_inv w := by ext <;> simp

private lemma slope_horizShearEquivInd (α : ℝ) {v : Plane} (hv : v.2 ≠ 0) :
    slope (horizShearEquivInd α v) = slope v - α := by
  unfold TallRisesGeom.slope
  simp only [horizShearEquivInd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp [hv]

private def moveThreeToFrontInd {m : ℕ} (u t₁ t₂ : Fin (m + 3))
    (hu1 : u ≠ t₁) (hu2 : u ≠ t₂) (h12 : t₁ ≠ t₂) :
    {σ : Equiv.Perm (Fin (m + 3)) //
      σ ⟨0, by omega⟩ = u ∧ σ ⟨1, by omega⟩ = t₁ ∧ σ ⟨2, by omega⟩ = t₂} := by
  let σ₁ : Equiv.Perm (Fin (m + 3)) := Equiv.swap ⟨0, by omega⟩ u
  let t₁' : Fin (m + 3) := σ₁.symm t₁
  have ht1'_ne0 : t₁' ≠ ⟨0, by omega⟩ := fun h => by
    have : t₁ = σ₁ ⟨0, by omega⟩ := by rw [← h, Equiv.apply_symm_apply]
    exact hu1 (by simpa [σ₁] using this.symm)
  let σ₂ : Equiv.Perm (Fin (m + 3)) := σ₁ * Equiv.swap ⟨1, by omega⟩ t₁'
  have hσ₂0 : σ₂ ⟨0, by omega⟩ = u := by
    simp only [σ₂, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)) ht1'_ne0.symm]
    simp [σ₁]
  have hσ₂1 : σ₂ ⟨1, by omega⟩ = t₁ := by
    simp only [σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left, t₁', Equiv.apply_symm_apply]
  let t₂' : Fin (m + 3) := σ₂.symm t₂
  have ht2'_ne0 : t₂' ≠ ⟨0, by omega⟩ := fun h => by
    have : t₂ = σ₂ ⟨0, by omega⟩ := by rw [← h, Equiv.apply_symm_apply]
    exact hu2 (by rw [hσ₂0] at this; exact this.symm)
  have ht2'_ne1 : t₂' ≠ ⟨1, by omega⟩ := fun h => by
    have : t₂ = σ₂ ⟨1, by omega⟩ := by rw [← h, Equiv.apply_symm_apply]
    exact h12 (by rw [hσ₂1] at this; exact this.symm)
  let σ : Equiv.Perm (Fin (m + 3)) := σ₂ * Equiv.swap ⟨2, by omega⟩ t₂'
  refine ⟨σ, ?_, ?_, ?_⟩
  · simp only [σ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by omega)) ht2'_ne0.symm,
      hσ₂0]
  · simp only [σ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by omega)) ht2'_ne1.symm,
      hσ₂1]
  · simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, t₂', Equiv.apply_symm_apply]

/-! ### Section 2: Main Coordinate-Free Theorem (All `n ≥ 3`) -/

/-- **All-`n` Arbitrary-Direction Individual-Drop Depth-3 Theorem**:
Let `s : StepList n` (`n ≥ 3`) admit a linear functional `ℓ : Plane →ₗ[ℝ] ℝ` and three distinct
indices `u, t₁, t₂ : Fin n` with `ℓ (s.steps u) < 0`, `ℓ (s.steps t₁) < 0`, `ℓ (s.steps t₂) < 0`,
and `∀ j, j ≠ u → j ≠ t₁ → j ≠ t₂ → max (-ℓ (s.steps t₁)) (-ℓ (s.steps t₂)) < ℓ (s.steps j)`.
Then `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_of_three_descents_individual_drop {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (ℓ : Plane →ₗ[ℝ] ℝ) (u t₁ t₂ : Fin n)
    (hu1 : u ≠ t₁) (hu2 : u ≠ t₂) (h12 : t₁ ≠ t₂)
    (hu : ℓ (s.steps u) < 0) (ht₁ : ℓ (s.steps t₁) < 0) (ht₂ : ℓ (s.steps t₂) < 0)
    (hrise : ∀ j : Fin n, j ≠ u → j ≠ t₁ → j ≠ t₂ →
      max (-ℓ (s.steps t₁)) (-ℓ (s.steps t₂)) < ℓ (s.steps j)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  classical
  -- Small cases `3 ≤ n ≤ 8` are unconditionally proved.
  by_cases hn8 : n ≤ 8
  · have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num; exact s.treatProb_le_one
    · norm_num; exact treatProb_four_le s
    · norm_num; exact treatProb_five_le s
    · norm_num; exact treatProb_six_le s
    · norm_num; exact treatProb_seven_le s
    · norm_num; exact treatProb_eight_le s
  -- Main case: `n ≥ 9`, write `n = m + 3` with `m ≥ 6`.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have hm : 6 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  -- Step 1: Relabel `u, t₁, t₂` to `0, 1, 2`.
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := moveThreeToFrontInd u t₁ t₂ hu1 hu2 h12
  let s₁ : StepList (m + 3) := s.relabel σ
  have hprob1 : s.treatProb = s₁.treatProb := (s.treatProb_relabel σ).symm
  -- Step 2: Apply `GL₂(ℝ)` equivalence sending `ℓ ↦ y`.
  have hℓ_ne : ℓ (1, 0) ≠ 0 ∨ ℓ (0, 1) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hv : s.steps u =
        (s.steps u).1 • ((1, 0) : Plane) + (s.steps u).2 • ((0, 1) : Plane) := by
      ext <;> simp
    have h0 : ℓ (s.steps u) = 0 := by
      rw [hv, map_add, map_smul, map_smul, hboth.1, hboth.2]; simp
    linarith
  let A₁ := alignFunctionalEquivInd ℓ hℓ_ne
  let s₂ : StepList (m + 3) := s₁.mapLinear A₁
  have hprob2 : s₁.treatProb = s₂.treatProb := (s₁.treatProb_mapLinear A₁).symm
  have hy_eq : ∀ i : Fin (m + 3), (s₂.steps i).2 = ℓ (s.steps (σ i)) := fun i =>
    alignFunctionalEquivInd_snd ℓ hℓ_ne (s.steps (σ i))
  have hy0 : (s₂.steps ⟨0, by omega⟩).2 < 0 := by rw [hy_eq, hσ0]; exact hu
  have hy1 : (s₂.steps ⟨1, by omega⟩).2 < 0 := by rw [hy_eq, hσ1]; exact ht₁
  have hy2 : (s₂.steps ⟨2, by omega⟩).2 < 0 := by rw [hy_eq, hσ2]; exact ht₂
  have hy_rise : ∀ j : Fin (m + 3), 3 ≤ j.val →
      max (-(s₂.steps ⟨1, by omega⟩).2) (-(s₂.steps ⟨2, by omega⟩).2) < (s₂.steps j).2 := by
    intro j hj
    rw [hy_eq, hy_eq, hy_eq, hσ1, hσ2]
    refine hrise (σ j) ?_ ?_ ?_
    · intro h; have hv := congrArg Fin.val (σ.injective (h.trans hσ0.symm))
      change j.val = 0 at hv; omega
    · intro h; have hv := congrArg Fin.val (σ.injective (h.trans hσ1.symm))
      change j.val = 1 at hv; omega
    · intro h; have hv := congrArg Fin.val (σ.injective (h.trans hσ2.symm))
      change j.val = 2 at hv; omega
  have hy_ne0 : ∀ i : Fin (m + 3), (s₂.steps i).2 ≠ 0 := fun i => by
    by_cases hi : 3 ≤ i.val
    · have := hy_rise i hi
      have h1 : 0 < -(s₂.steps ⟨1, by omega⟩).2 := neg_pos.mpr hy1
      have h2 : -(s₂.steps ⟨1, by omega⟩).2 ≤
          max (-(s₂.steps ⟨1, by omega⟩).2) (-(s₂.steps ⟨2, by omega⟩).2) := le_max_left _ _
      linarith
    · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h
      · have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this]; exact hy0.ne
      · have : i = ⟨1, by omega⟩ := Fin.ext h; rw [this]; exact hy1.ne
      · have : i = ⟨2, by omega⟩ := Fin.ext h; rw [this]; exact hy2.ne
  -- Step 3: Perturb `x`-coordinates in the zero-sum subspace to avoid slope ties & subset `x`-sums.
  obtain ⟨δ, hδ, hclose⟩ := s₂.exists_pos_treatProb_le_of_close (by omega)
  let pairConstraints : List ((Fin (m + 3) → ℝ) × ℝ) :=
    (List.finRange (m + 3)).flatMap fun i =>
      ((List.finRange (m + 3)).filter fun j => decide (i ≠ j)).map fun j =>
        (fun k => (if k = i then (s₂.steps j).2 else 0) - (if k = j then (s₂.steps i).2 else 0),
         (s₂.steps i).2 * (s₂.steps j).1 - (s₂.steps j).2 * (s₂.steps i).1)
  let resSet : Finset (Fin (m + 3)) := Finset.univ.erase ⟨0, by omega⟩
  let properSubsets : Finset (Finset (Fin (m + 3))) :=
    resSet.powerset.filter fun A => A.Nonempty ∧ A ⊂ resSet
  let subsumConstraints : List ((Fin (m + 3) → ℝ) × ℝ) :=
    properSubsets.toList.map fun A =>
      (fun k => (if k ∈ A then (s₂.steps ⟨0, by omega⟩).2 else 0) -
          (if k = ⟨0, by omega⟩ then ∑ i ∈ A, (s₂.steps i).2 else 0),
       (∑ i ∈ A, (s₂.steps i).2) * (s₂.steps ⟨0, by omega⟩).1 -
         (s₂.steps ⟨0, by omega⟩).2 * (∑ i ∈ A, (s₂.steps i).1))
  let L := pairConstraints ++ subsumConstraints
  have hL : ∀ cr ∈ L, ∃ a b : Fin (m + 3), cr.1 a ≠ cr.1 b := by
    intro cr hcr
    rw [List.mem_append] at hcr
    rcases hcr with hp | hs
    · rw [List.mem_flatMap] at hp
      obtain ⟨i, _, hp2⟩ := hp
      rw [List.mem_map] at hp2
      obtain ⟨j, hjf, rfl⟩ := hp2
      have hij : i ≠ j := by have := (List.mem_filter.mp hjf).2; simpa using this
      have hex_k : ∃ k : Fin (m + 3), k ≠ i ∧ k ≠ j := by
        have hlt : ({i, j} : Finset (Fin (m + 3))).card <
            (Finset.univ : Finset (Fin (m + 3))).card := by
          rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact ⟨k, hk.1, hk.2⟩
      obtain ⟨k, hki, hkj⟩ := hex_k
      exact ⟨i, k, by simp [hij, hki, hkj, hy_ne0 j]⟩
    · rw [List.mem_map] at hs
      obtain ⟨A, hA_mem, rfl⟩ := hs
      rw [Finset.mem_toList] at hA_mem
      have hA_prop := (Finset.mem_filter.mp hA_mem).2
      obtain ⟨a, haA⟩ := hA_prop.1
      obtain ⟨b, hbRes, hbNotA⟩ := Finset.exists_of_ssubset hA_prop.2
      have ha0 : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (hA_prop.2.subset haA)).1
      have hb0 : b ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hbRes).1
      refine ⟨a, b, ?_⟩
      dsimp only
      simp only [haA, hbNotA, ha0, hb0, ↓reduceIte, sub_zero]
      exact hy0.ne
  obtain ⟨dx, hdx_sum, hdx_small, hdx_avoid⟩ :=
    exists_zeroSum_avoid_hyperplanes (by omega) hδ L hL
  let s₃ : StepList (m + 3) :=
    { steps := fun i => ((s₂.steps i).1 + dx i, (s₂.steps i).2)
      nonzero := fun i h => hy_ne0 i (congrArg Prod.snd h)
      sum_eq_zero := by
        ext
        · simp only [Prod.fst_sum, Finset.sum_add_distrib, hdx_sum, add_zero]
          have := congrArg Prod.fst s₂.sum_eq_zero
          simpa [Prod.fst_sum] using this
        · simp only [Prod.snd_sum]
          have := congrArg Prod.snd s₂.sum_eq_zero
          simpa [Prod.snd_sum] using this }
  have hprob3 : s₂.treatProb ≤ s₃.treatProb :=
    hclose s₃ fun i => ⟨by simpa [s₃] using hdx_small i, by simp [s₃, hδ]⟩
  have hs3_dist : ∀ i j : Fin (m + 3), i ≠ j → slope (s₃.steps i) ≠ slope (s₃.steps j) := by
    intro i j hij heq
    have hmem : (fun k => (if k = i then (s₂.steps j).2 else 0) -
          (if k = j then (s₂.steps i).2 else 0),
        (s₂.steps i).2 * (s₂.steps j).1 - (s₂.steps j).2 * (s₂.steps i).1) ∈ L := by
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
      exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hij]⟩, rfl⟩
    apply hdx_avoid _ hmem
    have hsum_eval : ∑ k : Fin (m + 3),
        ((if k = i then (s₂.steps j).2 else 0) - (if k = j then (s₂.steps i).2 else 0)) * dx k =
        (s₂.steps j).2 * dx i - (s₂.steps i).2 * dx j := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsum_eval]
    simp only [TallRisesGeom.slope, s₃] at heq
    have hcross : ((s₂.steps i).1 + dx i) * (s₂.steps j).2 =
        ((s₂.steps j).1 + dx j) * (s₂.steps i).2 :=
      (div_eq_div_iff (hy_ne0 i) (hy_ne0 j)).mp heq
    linarith
  -- Step 4: Apply horizontal shear `A₂` sending `s₃.steps 0` to the negative `y`-axis.
  let α : ℝ := slope (s₃.steps ⟨0, by omega⟩)
  let A₂ := horizShearEquivInd α
  let s₄ : StepList (m + 3) := s₃.mapLinear A₂
  have hprob4 : s₃.treatProb = s₄.treatProb := (s₃.treatProb_mapLinear A₂).symm
  have hs4_u_x : (s₄.steps ⟨0, by omega⟩).1 = 0 := by
    simp only [s₄, StepList.mapLinear, A₂, horizShearEquivInd, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, α, TallRisesGeom.slope]
    rw [div_mul_cancel₀ _ (hy_ne0 ⟨0, by omega⟩), sub_self]
  have hs4_slope : ∀ i : Fin (m + 3), slope (s₄.steps i) = slope (s₃.steps i) - α := fun i =>
    slope_horizShearEquivInd α (hy_ne0 i)
  have hs4_dist : ∀ i j : Fin (m + 3), i ≠ j → slope (s₄.steps i) ≠ slope (s₄.steps j) := by
    intro i j hij heq
    rw [hs4_slope i, hs4_slope j, sub_left_inj] at heq
    exact hs3_dist i j hij heq
  have hs4_subsum_x : ∀ A : Finset (Fin (m + 3)), A.Nonempty → A ⊂ resSet →
      (∑ i ∈ A, (s₄.steps i).1) ≠ 0 := by
    intro A hAne hAss hzero
    have hAmem : A ∈ properSubsets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAss.subset, hAne, hAss⟩
    have hmem : (fun k => (if k ∈ A then (s₂.steps ⟨0, by omega⟩).2 else 0) -
          (if k = ⟨0, by omega⟩ then ∑ i ∈ A, (s₂.steps i).2 else 0),
        (∑ i ∈ A, (s₂.steps i).2) * (s₂.steps ⟨0, by omega⟩).1 -
          (s₂.steps ⟨0, by omega⟩).2 * (∑ i ∈ A, (s₂.steps i).1)) ∈ L :=
      List.mem_append_right _ (List.mem_map.mpr ⟨A, Finset.mem_toList.mpr hAmem, rfl⟩)
    apply hdx_avoid _ hmem
    have hsum_eval : ∑ k : Fin (m + 3),
        ((if k ∈ A then (s₂.steps ⟨0, by omega⟩).2 else 0) -
          (if k = ⟨0, by omega⟩ then ∑ i ∈ A, (s₂.steps i).2 else 0)) * dx k =
        (s₂.steps ⟨0, by omega⟩).2 * (∑ i ∈ A, dx i) -
          (∑ i ∈ A, (s₂.steps i).2) * dx ⟨0, by omega⟩ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    rw [hsum_eval]
    have hs4_sum : ∑ i ∈ A, (s₄.steps i).1 =
        (∑ i ∈ A, ((s₂.steps i).1 + dx i)) - α * (∑ i ∈ A, (s₂.steps i).2) := by
      simp only [s₄, StepList.mapLinear, A₂, horizShearEquivInd, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, s₃, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs4_sum, sub_eq_zero] at hzero
    have hα : α * (s₂.steps ⟨0, by omega⟩).2 = (s₂.steps ⟨0, by omega⟩).1 + dx ⟨0, by omega⟩ := by
      simp only [α, TallRisesGeom.slope, s₃]
      exact div_mul_cancel₀ _ hy0.ne
    have hmul := congrArg (fun x => x * (s₂.steps ⟨0, by omega⟩).2) hzero
    rw [mul_assoc, mul_comm (∑ i ∈ A, (s₂.steps i).2), ← mul_assoc, hα] at hmul
    rw [Finset.sum_add_distrib] at hmul
    linarith
  -- Step 5: Either `s₄.HasClosedDepthTwo` (done by `DepthTwo`) or `NormIndDrop` applies!
  have hs4_bound : s₄.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
    by_cases h2 : s₄.HasClosedDepthTwo
    · exact s₄.treatProb_le_of_closedDepthTwo (by omega) h2
    · let T : NormIndDrop m :=
        { hm := hm
          s := s₄
          hu_x := hs4_u_x
          hu_y := hy0
          ht1_y := hy1
          ht2_y := hy2
          hrise := hy_rise
          hdist := hs4_dist
          hsubsum_x := hs4_subsum_x
          hnotDepth2 := h2 }
      simpa [Nat.cast_add] using treatProb_le_of_normIndDrop T
  linarith

end Rwd
