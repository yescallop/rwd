/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.TallRisesAssembly
public import Rwd.DepthTwo

/-!
# All-`n` Arbitrary-Direction Tall-Rise Depth-3 Theorem (`042`)

This module proves the coordinate-free headline theorem
`Rwd.treatProb_le_of_three_descents_tall_rises`: for every `n ≥ 3`, if `s : StepList n` admits a
linear functional `ℓ : Plane →ₗ[ℝ] ℝ` and three distinct indices `u, t₁, t₂ : Fin n` with
`ℓ (s.steps u) < 0`, `ℓ (s.steps t₁) < 0`, `ℓ (s.steps t₂) < 0` such that every remaining step `j`
satisfies `-(ℓ (s.steps t₁) + ℓ (s.steps t₂)) < ℓ (s.steps j)`, then `s.treatProb ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

open TallRisesComb TallRisesGeom TallRisesWalk TallRisesAssembly

/-! ### Section 1: Normalization Linear Equivalences & Relabeling -/

/-- Orthogonal rotation-scaling `Plane ≃ₗ[ℝ] Plane` sending `ℓ (x, y) = a * x + b * y` to the
second coordinate (`(A v).2 = ℓ v`), whenever `(a, b) ≠ (0, 0)`. -/
private noncomputable def alignFunctionalEquiv (ℓ : Plane →ₗ[ℝ] ℝ)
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

private lemma alignFunctionalEquiv_snd (ℓ : Plane →ₗ[ℝ] ℝ)
    (hne : ℓ (1, 0) ≠ 0 ∨ ℓ (0, 1) ≠ 0) (v : Plane) :
    (alignFunctionalEquiv ℓ hne v).2 = ℓ v := by
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]
  simp [alignFunctionalEquiv, smul_eq_mul, mul_comm]

/-- Horizontal shear `Plane ≃ₗ[ℝ] Plane` sending `(x, y) ↦ (x - α * y, y)`. -/
private noncomputable def horizShearEquiv (α : ℝ) : Plane ≃ₗ[ℝ] Plane where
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

private lemma slope_horizShearEquiv (α : ℝ) {v : Plane} (hv : v.2 ≠ 0) :
    slope (horizShearEquiv α v) = slope v - α := by
  simp only [slope, horizShearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp [hv]

/-- Permutation of `Fin (m + 3)` mapping `0 ↦ u`, `1 ↦ t₁`, `2 ↦ t₂`. -/
private def moveThreeToFront {m : ℕ} (u t₁ t₂ : Fin (m + 3))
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

/-! ### Section 2: Boundary-Slope Depth-2 Reduction -/

/-- If a secondary descent `t ∈ {1, 2}` has slope outside the open range of the rising slopes,
then `s` has closed Tukey depth at most `2`. -/
private lemma hasClosedDepthTwo_of_extreme_slope {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 3))
    (t other : Fin (m + 3)) (ht_lt : t.val < 3) (ho_lt : other.val < 3)
    (ht_ne0 : t ≠ ⟨0, by omega⟩) (ho_ne0 : other ≠ ⟨0, by omega⟩) (hto : t ≠ other)
    (ht_y : (s.steps t).2 ≠ 0)
    (hrise_pos : ∀ j : Fin (m + 3), 3 ≤ j.val → 0 < (s.steps j).2)
    (hdist : ∀ j : Fin (m + 3), 3 ≤ j.val → slope (s.steps j) ≠ slope (s.steps t))
    (hext : (∀ j : Fin (m + 3), 3 ≤ j.val → slope (s.steps t) ≤ slope (s.steps j)) ∨
            (∀ j : Fin (m + 3), 3 ≤ j.val → slope (s.steps j) ≤ slope (s.steps t))) :
    s.HasClosedDepthTwo := by
  set k := slope (s.steps t)
  have hbuild : ∀ sgn : ℝ,
      (∀ j : Fin (m + 3), 3 ≤ j.val → sgn * (slope (s.steps j) - k) < 0) →
      s.HasClosedDepthTwo := fun sgn hsgn => by
    let ℓ : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun v => sgn * (v.1 - k * v.2)
        map_add' := fun v w => by simp; ring
        map_smul' := fun r v => by simp; ring }
    have hℓ_t : ℓ (s.steps t) = 0 := by
      simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, k, slope]
      rw [div_mul_cancel₀ _ ht_y, sub_self, mul_zero]
    have hℓ_rise_neg : ∀ j : Fin (m + 3), 3 ≤ j.val → ℓ (s.steps j) < 0 := by
      intro j hj
      have hjy : 0 < (s.steps j).2 := hrise_pos j hj
      have hlin : (s.steps j).1 - k * (s.steps j).2 =
          (s.steps j).2 * (slope (s.steps j) - k) := by
        simp only [slope]; field_simp [hjy.ne']
      simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, hlin]
      have hmul : sgn * ((s.steps j).2 * (slope (s.steps j) - k)) =
          (s.steps j).2 * (sgn * (slope (s.steps j) - k)) := by ring
      rw [hmul]
      exact mul_neg_of_pos_of_neg hjy (hsgn j hj)
    have hrest_le : ∀ j : Fin (m + 3), j ≠ ⟨0, by omega⟩ → j ≠ other → ℓ (s.steps j) ≤ 0 := by
      intro j hj0 hjo
      by_cases hj3 : 3 ≤ j.val
      · exact (hℓ_rise_neg j hj3).le
      · have hjt : j = t := by
          have hv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have hvo : j.val ≠ other.val := fun h => hjo (Fin.ext h)
          have hvt0 : t.val ≠ 0 := fun h => ht_ne0 (Fin.ext h)
          have hvo0 : other.val ≠ 0 := fun h => ho_ne0 (Fin.ext h)
          have hvto : t.val ≠ other.val := fun h => hto (Fin.ext h)
          exact Fin.ext (by omega)
        rw [hjt, hℓ_t]
    have hsum_zero : ∑ j : Fin (m + 3), ℓ (s.steps j) = 0 := by
      rw [← map_sum, s.sum_eq_zero, map_zero]
    have hsum_two_pos : 0 < ℓ (s.steps ⟨0, by omega⟩) + ℓ (s.steps other) := by
      let pair : Finset (Fin (m + 3)) := {⟨0, by omega⟩, other}
      have hdisj : ∑ j ∈ pair, ℓ (s.steps j) + ∑ j ∈ Finset.univ \ pair, ℓ (s.steps j) = 0 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ pair), hsum_zero]
      have hpair_eq : ∑ j ∈ pair, ℓ (s.steps j) =
          ℓ (s.steps ⟨0, by omega⟩) + ℓ (s.steps other) :=
        Finset.sum_pair ho_ne0.symm
      have h3_mem : (⟨3, by omega⟩ : Fin (m + 3)) ∈ Finset.univ \ pair := by
        simp only [pair, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or, Fin.ext_iff]
        omega
      have hcompl_neg : ∑ j ∈ Finset.univ \ pair, ℓ (s.steps j) < 0 := by
        rw [← Finset.add_sum_erase _ _ h3_mem]
        have h3_lt : ℓ (s.steps ⟨3, by omega⟩) < 0 := hℓ_rise_neg ⟨3, by omega⟩ (by simp)
        have hrest_nonpos :
            ∑ j ∈ (Finset.univ \ pair).erase ⟨3, by omega⟩, ℓ (s.steps j) ≤ 0 :=
          Finset.sum_nonpos fun j hj => by
            have hj_sdiff := (Finset.mem_erase.mp hj).2
            have hj_not := (Finset.mem_sdiff.mp hj_sdiff).2
            simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
            exact hrest_le j hj_not.1 hj_not.2
        linarith
      linarith
    by_cases h0pos : 0 < ℓ (s.steps ⟨0, by omega⟩)
    · exact ⟨⟨0, by omega⟩, other, ℓ, h0pos, hrest_le⟩
    · have hopos : 0 < ℓ (s.steps other) := by linarith
      exact ⟨other, ⟨0, by omega⟩, ℓ, hopos, fun j hjo hj0 => hrest_le j hj0 hjo⟩
  rcases hext with hle | hge
  · exact hbuild (-1) fun j hj => by
      have := lt_of_le_of_ne (hle j hj) (hdist j hj).symm; linarith
  · exact hbuild 1 fun j hj => by
      have := lt_of_le_of_ne (hge j hj) (hdist j hj); linarith

/-! ### Section 3: Main Coordinate-Free Theorem -/

/-- **All-`n` Tall-Rise Depth-3 Theorem (`042`)**: Let `s : StepList n` (`n ≥ 3`) admit a linear
functional `ℓ : Plane →ₗ[ℝ] ℝ` and three distinct indices `u, t₁, t₂ : Fin n` with
`ℓ (s.steps u) < 0`, `ℓ (s.steps t₁) < 0`, `ℓ (s.steps t₂) < 0`, and
`∀ j, j ≠ u → j ≠ t₁ → j ≠ t₂ → -(ℓ (s.steps t₁) + ℓ (s.steps t₂)) < ℓ (s.steps j)`.
Then `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_of_three_descents_tall_rises {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (ℓ : Plane →ₗ[ℝ] ℝ) (u t₁ t₂ : Fin n)
    (hu1 : u ≠ t₁) (hu2 : u ≠ t₂) (h12 : t₁ ≠ t₂)
    (hu : ℓ (s.steps u) < 0) (ht₁ : ℓ (s.steps t₁) < 0) (ht₂ : ℓ (s.steps t₂) < 0)
    (hrise : ∀ j : Fin n, j ≠ u → j ≠ t₁ → j ≠ t₂ →
      -(ℓ (s.steps t₁) + ℓ (s.steps t₂)) < ℓ (s.steps j)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  by_cases hn3 : n = 3
  · subst hn3
    have h1 := s.treatProb_le_one
    norm_num at h1 ⊢
    exact h1
  by_cases hn4 : n = 4
  · subst hn4
    have hex_r : ∃ r : Fin 4, r ≠ u ∧ r ≠ t₁ ∧ r ≠ t₂ := by
      have hcard : ({u, t₁, t₂} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
        have h1 : ({u, t₁, t₂} : Finset (Fin 4)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (by
            have := Finset.card_insert_le t₁ ({t₂} : Finset (Fin 4)); simp at this; omega)
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact ⟨r, hr.1, hr.2.1, hr.2.2⟩
    obtain ⟨r, hru, hrt1, hrt2⟩ := hex_r
    apply s.treatProb_le_of_closedDepthTwo (by omega)
    refine ⟨r, r, ℓ, ?_, fun j hjr _ => ?_⟩
    · have := hrise r hru hrt1 hrt2; linarith
    · have hmem : j ∈ ({u, t₁, t₂} : Finset (Fin 4)) := by
        have huniv : ({r, u, t₁, t₂} : Finset (Fin 4)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [hru, hrt1, hrt2]),
              Finset.card_insert_of_notMem (by simp [hu1, hu2]),
              Finset.card_pair h12]
          simp
        have hj : j ∈ ({r, u, t₁, t₂} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        exact hj.resolve_left hjr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hu.le
      · exact ht₁.le
      · exact ht₂.le
  -- Main case: `n ≥ 5`, write `n = m + 3` with `m ≥ 2`.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have hm : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  -- Step 1: Relabel `u, t₁, t₂` to `0, 1, 2`.
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := moveThreeToFront u t₁ t₂ hu1 hu2 h12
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
  let A₁ := alignFunctionalEquiv ℓ hℓ_ne
  let s₂ : StepList (m + 3) := s₁.mapLinear A₁
  have hprob2 : s₁.treatProb = s₂.treatProb := (s₁.treatProb_mapLinear A₁).symm
  have hy_eq : ∀ i : Fin (m + 3), (s₂.steps i).2 = ℓ (s.steps (σ i)) := fun i =>
    alignFunctionalEquiv_snd ℓ hℓ_ne (s.steps (σ i))
  have hy0 : (s₂.steps ⟨0, by omega⟩).2 < 0 := by rw [hy_eq, hσ0]; exact hu
  have hy1 : (s₂.steps ⟨1, by omega⟩).2 < 0 := by rw [hy_eq, hσ1]; exact ht₁
  have hy2 : (s₂.steps ⟨2, by omega⟩).2 < 0 := by rw [hy_eq, hσ2]; exact ht₂
  have hy_rise : ∀ j : Fin (m + 3), 3 ≤ j.val →
      -((s₂.steps ⟨1, by omega⟩).2 + (s₂.steps ⟨2, by omega⟩).2) < (s₂.steps j).2 := by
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
    · have := hy_rise i hi; linarith
    · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h
      · have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this]; exact hy0.ne
      · have : i = ⟨1, by omega⟩ := Fin.ext h; rw [this]; exact hy1.ne
      · have : i = ⟨2, by omega⟩ := Fin.ext h; rw [this]; exact hy2.ne
  -- Step 3: Perturb `x`-coordinates inside the zero-sum subspace to avoid all slope ties.
  obtain ⟨δ, hδ, hclose⟩ := s₂.exists_pos_treatProb_le_of_close (by omega)
  let pairConstraints : List ((Fin (m + 3) → ℝ) × ℝ) :=
    (List.finRange (m + 3)).flatMap fun i =>
      ((List.finRange (m + 3)).filter fun j => decide (i ≠ j)).map fun j =>
        (fun k => (if k = i then (s₂.steps j).2 else 0) - (if k = j then (s₂.steps i).2 else 0),
         (s₂.steps i).2 * (s₂.steps j).1 - (s₂.steps j).2 * (s₂.steps i).1)
  let y12 : ℝ := (s₂.steps ⟨1, by omega⟩).2 + (s₂.steps ⟨2, by omega⟩).2
  let sumConstraints : List ((Fin (m + 3) → ℝ) × ℝ) :=
    ((List.finRange (m + 3)).filter fun j => decide (3 ≤ j.val)).map fun j =>
      (fun k => (if k = j then y12 else 0) -
          (if k = ⟨1, by omega⟩ then (s₂.steps j).2 else 0) -
          (if k = ⟨2, by omega⟩ then (s₂.steps j).2 else 0),
       (s₂.steps j).2 * ((s₂.steps ⟨1, by omega⟩).1 + (s₂.steps ⟨2, by omega⟩).1) -
         y12 * (s₂.steps j).1)
  let L := pairConstraints ++ sumConstraints
  have hL : ∀ cr ∈ L, ∃ a b : Fin (m + 3), cr.1 a ≠ cr.1 b := by
    intro cr hcr
    rw [List.mem_append] at hcr
    rcases hcr with hp | hs
    · rw [List.mem_flatMap] at hp
      obtain ⟨i, _, hp2⟩ := hp
      rw [List.mem_map] at hp2
      obtain ⟨j, hjf, rfl⟩ := hp2
      have hij : i ≠ j := by
        have := (List.mem_filter.mp hjf).2; simpa using this
      have hex_k : ∃ k : Fin (m + 3), k ≠ i ∧ k ≠ j := by
        have hlt : ({i, j} : Finset (Fin (m + 3))).card <
            (Finset.univ : Finset (Fin (m + 3))).card := by
          rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact ⟨k, hk.1, hk.2⟩
      obtain ⟨k, hki, hkj⟩ := hex_k
      refine ⟨i, k, ?_⟩
      simp [hij, hki, hkj, hy_ne0 j]
    · rw [List.mem_map] at hs
      obtain ⟨j, hjf, rfl⟩ := hs
      have hj3 : 3 ≤ j.val := by
        have := (List.mem_filter.mp hjf).2; simpa using this
      have hj0 : j ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (show j.val ≠ 0 by omega)
      have hj1 : j ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (show j.val ≠ 1 by omega)
      have hj2 : j ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (show j.val ≠ 2 by omega)
      have h01 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨1, by omega⟩ :=
        Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)
      have h02 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨2, by omega⟩ :=
        Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by omega)
      refine ⟨j, ⟨0, by omega⟩, ?_⟩
      dsimp only
      simp only [hj0.symm, hj1, hj2, h01, h02, ↓reduceIte, sub_zero]
      exact ne_of_lt (add_neg hy1 hy2)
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
    have hne := hdx_avoid _ hmem
    apply hne
    have hsum_eval : ∑ k : Fin (m + 3),
        ((if k = i then (s₂.steps j).2 else 0) - (if k = j then (s₂.steps i).2 else 0)) * dx k =
        (s₂.steps j).2 * dx i - (s₂.steps i).2 * dx j := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsum_eval]
    simp only [slope, s₃] at heq
    have hcross : ((s₂.steps i).1 + dx i) * (s₂.steps j).2 =
        ((s₂.steps j).1 + dx j) * (s₂.steps i).2 :=
      (div_eq_div_iff (hy_ne0 i) (hy_ne0 j)).mp heq
    linarith
  have hs3_sum_ne : ∀ j : Fin (m + 3), 3 ≤ j.val →
      slope (s₃.steps j) ≠ slope (s₃.steps ⟨1, by omega⟩ + s₃.steps ⟨2, by omega⟩) := by
    intro j hj3 heq
    have hmem : (fun k => (if k = j then y12 else 0) -
          (if k = ⟨1, by omega⟩ then (s₂.steps j).2 else 0) -
          (if k = ⟨2, by omega⟩ then (s₂.steps j).2 else 0),
        (s₂.steps j).2 * ((s₂.steps ⟨1, by omega⟩).1 + (s₂.steps ⟨2, by omega⟩).1) -
          y12 * (s₂.steps j).1) ∈ L := by
      refine List.mem_append_right _ ?_
      exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj3]⟩, rfl⟩
    have hne := hdx_avoid _ hmem
    apply hne
    have hsum_eval : ∑ k : Fin (m + 3),
        ((if k = j then y12 else 0) -
          (if k = ⟨1, by omega⟩ then (s₂.steps j).2 else 0) -
          (if k = ⟨2, by omega⟩ then (s₂.steps j).2 else 0)) * dx k =
        y12 * dx j - (s₂.steps j).2 * dx ⟨1, by omega⟩ - (s₂.steps j).2 * dx ⟨2, by omega⟩ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsum_eval]
    simp only [slope, s₃, Prod.fst_add, Prod.snd_add] at heq
    have hy12_ne : y12 ≠ 0 := ne_of_lt (add_neg hy1 hy2)
    have hcross : ((s₂.steps j).1 + dx j) * y12 =
        ((s₂.steps ⟨1, by omega⟩).1 + dx ⟨1, by omega⟩ +
          ((s₂.steps ⟨2, by omega⟩).1 + dx ⟨2, by omega⟩)) * (s₂.steps j).2 :=
      (div_eq_div_iff (hy_ne0 j) hy12_ne).mp heq
    linarith
  -- Step 4: Apply horizontal shear `A₂` sending `s₃.steps 0` to the negative `y`-axis.
  let α : ℝ := slope (s₃.steps ⟨0, by omega⟩)
  let A₂ := horizShearEquiv α
  let s₄ : StepList (m + 3) := s₃.mapLinear A₂
  have hprob4 : s₃.treatProb = s₄.treatProb := (s₃.treatProb_mapLinear A₂).symm
  have hs4_y : ∀ i : Fin (m + 3), (s₄.steps i).2 = (s₂.steps i).2 := fun _ => rfl
  have hs4_u_x : (s₄.steps ⟨0, by omega⟩).1 = 0 := by
    simp only [s₄, StepList.mapLinear, A₂, horizShearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, α, slope]
    rw [div_mul_cancel₀ _ (hy_ne0 ⟨0, by omega⟩), sub_self]
  have hs4_slope : ∀ i : Fin (m + 3), slope (s₄.steps i) = slope (s₃.steps i) - α := fun i =>
    slope_horizShearEquiv α (hy_ne0 i)
  have hs4_dist : ∀ i j : Fin (m + 3), i ≠ j → slope (s₄.steps i) ≠ slope (s₄.steps j) := by
    intro i j hij heq
    rw [hs4_slope i, hs4_slope j, sub_left_inj] at heq
    exact hs3_dist i j hij heq
  have hs4_sum_ne : ∀ j : Fin (m + 3), 3 ≤ j.val →
      slope (s₄.steps j) ≠ slope (s₄.steps ⟨1, by omega⟩ + s₄.steps ⟨2, by omega⟩) := by
    intro j hj3 heq
    have hsum_map : s₄.steps ⟨1, by omega⟩ + s₄.steps ⟨2, by omega⟩ =
        A₂ (s₃.steps ⟨1, by omega⟩ + s₃.steps ⟨2, by omega⟩) := (map_add A₂ _ _).symm
    have hy12_ne : (s₃.steps ⟨1, by omega⟩ + s₃.steps ⟨2, by omega⟩).2 ≠ 0 := by
      simp only [Prod.snd_add, s₃]; exact ne_of_lt (add_neg hy1 hy2)
    rw [hs4_slope j, hsum_map, slope_horizShearEquiv α hy12_ne, sub_left_inj] at heq
    exact hs3_sum_ne j hj3 heq
  -- Step 5: Either some secondary slope is extreme (⇒ closed depth ≤ 2) or `NormTallRise` applies!
  have hs4_bound : s₄.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
    have hrise_pos : ∀ j : Fin (m + 3), 3 ≤ j.val → 0 < (s₄.steps j).2 := fun j hj => by
      rw [hs4_y]; linarith [hy_rise j hj]
    by_cases ht1_lo : ∃ j : Fin (m + 3),
        3 ≤ j.val ∧ slope (s₄.steps j) < slope (s₄.steps ⟨1, by omega⟩)
    · by_cases ht1_hi : ∃ j : Fin (m + 3),
          3 ≤ j.val ∧ slope (s₄.steps ⟨1, by omega⟩) < slope (s₄.steps j)
      · by_cases ht2_lo : ∃ j : Fin (m + 3),
            3 ≤ j.val ∧ slope (s₄.steps j) < slope (s₄.steps ⟨2, by omega⟩)
        · by_cases ht2_hi : ∃ j : Fin (m + 3),
              3 ≤ j.val ∧ slope (s₄.steps ⟨2, by omega⟩) < slope (s₄.steps j)
          · let T : NormTallRise m :=
              { hm := hm
                s := s₄
                hu_x := hs4_u_x
                hu_y := hy0
                ht1_y := hy1
                ht2_y := hy2
                hrise := hy_rise
                hdist := hs4_dist
                hsum_ne := hs4_sum_ne
                ht1_lo := ht1_lo
                ht1_hi := ht1_hi
                ht2_lo := ht2_lo
                ht2_hi := ht2_hi }
            exact treatProb_le_of_normTallRise T
          · push Not at ht2_hi
            exact s₄.treatProb_le_of_closedDepthTwo (by omega)
              (hasClosedDepthTwo_of_extreme_slope hm s₄ ⟨2, by omega⟩ ⟨1, by omega⟩
                (by simp) (by simp)
                (Fin.ne_of_val_ne (show (2 : ℕ) ≠ 0 by omega))
                (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 0 by omega))
                (Fin.ne_of_val_ne (show (2 : ℕ) ≠ 1 by omega))
                hy2.ne hrise_pos
                (fun j hj => hs4_dist j ⟨2, by omega⟩
                  (Fin.ne_of_val_ne (show j.val ≠ 2 by omega)))
                (Or.inr ht2_hi))
        · push Not at ht2_lo
          exact s₄.treatProb_le_of_closedDepthTwo (by omega)
            (hasClosedDepthTwo_of_extreme_slope hm s₄ ⟨2, by omega⟩ ⟨1, by omega⟩
              (by simp) (by simp)
              (Fin.ne_of_val_ne (show (2 : ℕ) ≠ 0 by omega))
              (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 0 by omega))
              (Fin.ne_of_val_ne (show (2 : ℕ) ≠ 1 by omega))
              hy2.ne hrise_pos
              (fun j hj => hs4_dist j ⟨2, by omega⟩
                (Fin.ne_of_val_ne (show j.val ≠ 2 by omega)))
              (Or.inl ht2_lo))
      · push Not at ht1_hi
        exact s₄.treatProb_le_of_closedDepthTwo (by omega)
          (hasClosedDepthTwo_of_extreme_slope hm s₄ ⟨1, by omega⟩ ⟨2, by omega⟩
            (by simp) (by simp)
            (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 0 by omega))
            (Fin.ne_of_val_ne (show (2 : ℕ) ≠ 0 by omega))
            (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by omega))
            hy1.ne hrise_pos
            (fun j hj => hs4_dist j ⟨1, by omega⟩
              (Fin.ne_of_val_ne (show j.val ≠ 1 by omega)))
            (Or.inr ht1_hi))
    · push Not at ht1_lo
      exact s₄.treatProb_le_of_closedDepthTwo (by omega)
        (hasClosedDepthTwo_of_extreme_slope hm s₄ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp) (by simp)
          (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 0 by omega))
          (Fin.ne_of_val_ne (show (2 : ℕ) ≠ 0 by omega))
          (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by omega))
          hy1.ne hrise_pos
          (fun j hj => hs4_dist j ⟨1, by omega⟩
            (Fin.ne_of_val_ne (show j.val ≠ 1 by omega)))
          (Or.inl ht1_lo))
  linarith

end Rwd
