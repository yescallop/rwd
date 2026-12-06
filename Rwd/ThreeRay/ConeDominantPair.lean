/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ThreeRay.DominantPair

/-!
# General-Cone Dominant-Pair Exact `2 / (n - 1)` Theorem

Strictly generalizes `Rwd.ThreeRayDominantPair` from 3 rays to **arbitrary cone-supported step
lists with arbitrarily many distinct directions and arbitrary Tukey depth `d = nC`**:

Given ANY two linearly independent dominant steps `a₀ • u` and `b₀ • v` (`det2 u v ≠ 0`),
ANY `nR` steps `rx i • u + ry i • v` in the closed positive cone `ℝ≥0 • u + ℝ≥0 • v`
(arbitrary directions inside the cone!), and ANY `nC ≥ 1` return steps `c r • w` on a return
ray `w`, if the normalized residual masses along `u` and `v` are at most `min_r c r / ∑ c`:
$$\max\!\left(\frac{\sum rx_i}{a_0 + \sum rx_i},\; \frac{\sum ry_i}{b_0 + \sum ry_i}\right)
  \le \frac{\min_r c_r}{\sum_r c_r},$$
then
$$s.\mathrm{treatProb} \le \frac{2}{n - 1}$$
**exact** (`Rwd.cone_dominantPair_treatProb_le`), for all `n = 2 + nR + nC ≥ 3`, with zero
asymptotics and zero general position assumptions.
-/

@[expose] public section

namespace Rwd

namespace ConeDominantPair

open scoped BigOperators

/-! ### Section 1: Normalized Cone Step List & Coordinate Sum Bounds -/

/-- Normalized cone step list of length `2 + nR + nC`:
* index `0`: `A₀ = (a₀, 0)`
* index `1`: `B₀ = (0, b₀)`
* indices `2 .. 2 + nR - 1`: `(rx i, ry i)` in the closed first quadrant `Q₁`
* indices `2 + nR .. 2 + nR + nC - 1`: `(-c r, -c r)` on the return diagonal. -/
noncomputable def normConeStepList {nR nC : ℕ}
    (a₀ b₀ : ℝ) (rx ry : Fin nR → ℝ) (c : Fin nC → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR_nz : ∀ i, rx i ≠ 0 ∨ ry i ≠ 0)
    (hc : ∀ r, 0 < c r)
    (hsumX : a₀ + ∑ i, rx i = 1) (hsumY : b₀ + ∑ i, ry i = 1) (hc_sum : ∑ r, c r = 1) :
    StepList (2 + nR + nC) where
  steps j :=
    if h0 : j.val = 0 then (a₀, 0)
    else if h1 : j.val = 1 then (0, b₀)
    else if h : j.val < 2 + nR then (rx ⟨j.val - 2, by omega⟩, ry ⟨j.val - 2, by omega⟩)
    else (-c ⟨j.val - (2 + nR), by omega⟩, -c ⟨j.val - (2 + nR), by omega⟩)
  nonzero j := by
    split_ifs with h0 h1 h2
    · intro h; have := congrArg Prod.fst h; dsimp at this; linarith
    · intro h; have := congrArg Prod.snd h; dsimp at this; linarith
    · intro h
      have h1' := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
      dsimp at h1' h2'
      rcases hR_nz ⟨j.val - 2, by omega⟩ with hx | hy
      · exact hx h1'
      · exact hy h2'
    · intro h; have := congrArg Prod.fst h; dsimp at this
      linarith [hc ⟨j.val - (2 + nR), by omega⟩]
  sum_eq_zero := by
    let sFun : Fin (2 + nR + nC) → Plane := fun j =>
      if h0 : j.val = 0 then (a₀, 0)
      else if h1 : j.val = 1 then (0, b₀)
      else if h : j.val < 2 + nR then (rx ⟨j.val - 2, by omega⟩, ry ⟨j.val - 2, by omega⟩)
      else (-c ⟨j.val - (2 + nR), by omega⟩, -c ⟨j.val - (2 + nR), by omega⟩)
    change ∑ j : Fin (2 + nR + nC), sFun j = 0
    let S0 : Finset (Fin (2 + nR + nC)) := {⟨0, by omega⟩}
    let S1 : Finset (Fin (2 + nR + nC)) := {⟨1, by omega⟩}
    let SR : Finset (Fin (2 + nR + nC)) :=
      Finset.univ.filter fun j => 2 ≤ j.val ∧ j.val < 2 + nR
    let SC : Finset (Fin (2 + nR + nC)) :=
      Finset.univ.filter fun j => 2 + nR ≤ j.val
    have huniv : (Finset.univ : Finset (Fin (2 + nR + nC))) = (S0 ∪ S1) ∪ (SR ∪ SC) := by
      ext j; simp only [S0, S1, SR, SC, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, Fin.ext_iff, true_and, true_iff]; omega
    have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hdRC : Disjoint SR SC := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [SR, SC, Finset.mem_filter] at h1 h2; omega
    have hd01RC : Disjoint (S0 ∪ S1) (SR ∪ SC) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [S0, S1, SR, SC, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Fin.ext_iff] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    have hsumR : ∑ j ∈ SR, sFun j = (∑ i : Fin nR, rx i, ∑ i : Fin nR, ry i) := by
      ext
      · rw [Prod.fst_sum]
        refine Finset.sum_bij (fun j hj => (⟨j.val - 2, by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nR))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => by
            have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun i _ => ⟨⟨2 + i.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun j hj => by
            have h := (Finset.mem_filter.mp hj).2
            have h0 : j.val ≠ 0 := by omega
            have h1 : j.val ≠ 1 := by omega
            simp only [sFun, h0, h1, h.2, ↓reduceDIte])
      · rw [Prod.snd_sum]
        refine Finset.sum_bij (fun j hj => (⟨j.val - 2, by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nR))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => by
            have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun i _ => ⟨⟨2 + i.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun j hj => by
            have h := (Finset.mem_filter.mp hj).2
            have h0 : j.val ≠ 0 := by omega
            have h1 : j.val ≠ 1 := by omega
            simp only [sFun, h0, h1, h.2, ↓reduceDIte])
    have hsumC : ∑ j ∈ SC, sFun j = (-(∑ r : Fin nC, c r), -(∑ r : Fin nC, c r)) := by
      ext
      · rw [Prod.fst_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun j hj => (⟨j.val - (2 + nR), by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nC))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => by
            have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun r _ => ⟨⟨2 + nR + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun j hj => by
            have h := (Finset.mem_filter.mp hj).2
            have h0 : j.val ≠ 0 := by omega
            have h1 : j.val ≠ 1 := by omega
            have h2 : ¬ j.val < 2 + nR := by omega
            simp only [sFun, h0, h1, h2, ↓reduceDIte])
      · rw [Prod.snd_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun j hj => (⟨j.val - (2 + nR), by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nC))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => by
            have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun r _ => ⟨⟨2 + nR + r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun j hj => by
            have h := (Finset.mem_filter.mp hj).2
            have h0 : j.val ≠ 0 := by omega
            have h1 : j.val ≠ 1 := by omega
            have h2 : ¬ j.val < 2 + nR := by omega
            simp only [sFun, h0, h1, h2, ↓reduceDIte])
    rw [huniv, Finset.sum_union hd01RC, Finset.sum_union hd01, Finset.sum_union hdRC,
      hsumR, hsumC]
    simp only [S0, S1, Finset.sum_singleton, sFun]
    ext <;> simp <;> linarith

lemma sum_x_nonA0_nonC_le {nR nC : ℕ}
    (a₀ b₀ : ℝ) (rx ry : Fin nR → ℝ) (c : Fin nC → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR_nz : ∀ i, rx i ≠ 0 ∨ ry i ≠ 0)
    (hc : ∀ r, 0 < c r)
    (hrx : ∀ i, 0 ≤ rx i)
    (hsumX : a₀ + ∑ i, rx i = 1) (hsumY : b₀ + ∑ i, ry i = 1) (hc_sum : ∑ r, c r = 1)
    (S : Finset (Fin (2 + nR + nC)))
    (hnoA0 : ∀ j ∈ S, j.val ≠ 0) (hnoC : ∀ j ∈ S, j.val < 2 + nR) :
    0 ≤ ∑ j ∈ S,
      ((normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).steps j).1 ∧
    ∑ j ∈ S,
      ((normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).steps j).1 ≤
      1 - a₀ := by
  let s := normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum
  let AllR : Finset (Fin (2 + nR + nC)) :=
    Finset.univ.filter fun j => j.val ≠ 0 ∧ j.val < 2 + nR
  have hsub : S ⊆ AllR := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnoA0 j hj, hnoC j hj⟩
  have hnn : ∀ j ∈ AllR, 0 ≤ (s.steps j).1 := fun j hj => by
    have h := (Finset.mem_filter.mp hj).2
    by_cases h1 : j.val = 1
    · change (if h0' : j.val = 0 then (a₀, 0) else if h1' : j.val = 1 then (0, b₀) else _).1 ≥ 0
      rw [dite_eq_right h.1, dite_eq_left h1]
    · simp only [s, normConeStepList, h.1, h1, h.2, ↓reduceDIte]; exact hrx _
  have hAllR : ∑ j ∈ AllR, (s.steps j).1 = ∑ i : Fin nR, rx i := by
    let SR : Finset (Fin (2 + nR + nC)) :=
      Finset.univ.filter fun j => 2 ≤ j.val ∧ j.val < 2 + nR
    have heq : ∑ j ∈ AllR, (s.steps j).1 = ∑ j ∈ SR, (s.steps j).1 := by
      refine (Finset.sum_subset (fun j hj => by
        have h := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h.2⟩) ?_).symm
      intro j hj hnot
      have h := (Finset.mem_filter.mp hj).2
      have h1 : j.val = 1 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h.2⟩)
      change (if h0' : j.val = 0 then (a₀, 0) else if h1' : j.val = 1 then (0, b₀) else _).1 = 0
      rw [dite_eq_right h.1, dite_eq_left h1]
    rw [heq]
    refine Finset.sum_bij (fun j hj => (⟨j.val - 2, by
        have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nR))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun i _ => ⟨⟨2 + i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun j hj => by
        have h := (Finset.mem_filter.mp hj).2
        have h0 : j.val ≠ 0 := by omega
        have h1 : j.val ≠ 1 := by omega
        simp only [s, normConeStepList, h0, h1, h.2, ↓reduceDIte])
  constructor
  · exact Finset.sum_nonneg fun j hj => hnn j (hsub hj)
  · have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnn j hj
    linarith

lemma sum_y_nonB0_nonC_le {nR nC : ℕ}
    (a₀ b₀ : ℝ) (rx ry : Fin nR → ℝ) (c : Fin nC → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hR_nz : ∀ i, rx i ≠ 0 ∨ ry i ≠ 0)
    (hc : ∀ r, 0 < c r) (hry : ∀ i, 0 ≤ ry i)
    (hsumX : a₀ + ∑ i, rx i = 1) (hsumY : b₀ + ∑ i, ry i = 1) (hc_sum : ∑ r, c r = 1)
    (S : Finset (Fin (2 + nR + nC)))
    (hnoB0 : ∀ j ∈ S, j.val ≠ 1) (hnoC : ∀ j ∈ S, j.val < 2 + nR) :
    0 ≤ ∑ j ∈ S,
      ((normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).steps j).2 ∧
    ∑ j ∈ S,
      ((normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).steps j).2 ≤
      1 - b₀ := by
  let s := normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum
  let AllR : Finset (Fin (2 + nR + nC)) :=
    Finset.univ.filter fun j => j.val ≠ 1 ∧ j.val < 2 + nR
  have hsub : S ⊆ AllR := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnoB0 j hj, hnoC j hj⟩
  have hnn : ∀ j ∈ AllR, 0 ≤ (s.steps j).2 := fun j hj => by
    have h := (Finset.mem_filter.mp hj).2
    by_cases h0 : j.val = 0
    · simp only [s, normConeStepList, h0, ↓reduceDIte]; exact le_rfl
    · simp only [s, normConeStepList, h0, h.1, h.2, ↓reduceDIte]; exact hry _
  have hAllR : ∑ j ∈ AllR, (s.steps j).2 = ∑ i : Fin nR, ry i := by
    let SR : Finset (Fin (2 + nR + nC)) :=
      Finset.univ.filter fun j => 2 ≤ j.val ∧ j.val < 2 + nR
    have heq : ∑ j ∈ AllR, (s.steps j).2 = ∑ j ∈ SR, (s.steps j).2 := by
      refine (Finset.sum_subset (fun j hj => by
        have h := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h.2⟩) ?_).symm
      intro j hj hnot
      have h := (Finset.mem_filter.mp hj).2
      have h0 : j.val = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h.2⟩)
      simp only [s, normConeStepList, h0, ↓reduceDIte]
    rw [heq]
    refine Finset.sum_bij (fun j hj => (⟨j.val - 2, by
        have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nR))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun i _ => ⟨⟨2 + i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun j hj => by
        have h := (Finset.mem_filter.mp hj).2
        have h0 : j.val ≠ 0 := by omega
        have h1 : j.val ≠ 1 := by omega
        simp only [s, normConeStepList, h0, h1, h.2, ↓reduceDIte])
  constructor
  · exact Finset.sum_nonneg fun j hj => hnn j (hsub hj)
  · have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnn j hj
    linarith

/-! ### Section 2: Geometric Exclusion & 1D-IVT Corner Ballots -/

theorem not_simple_of_B0_between_C {nR nC : ℕ} (hnC : 2 ≤ nC)
    (a₀ b₀ : ℝ) (rx ry : Fin nR → ℝ) (c : Fin nC → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hrx : ∀ i, 0 ≤ rx i) (hry : ∀ i, 0 ≤ ry i)
    (hR_nz : ∀ i, rx i ≠ 0 ∨ ry i ≠ 0) (hc : ∀ r, 0 < c r)
    (hsumX : a₀ + ∑ i, rx i = 1) (hsumY : b₀ + ∑ i, ry i = 1)
    (hc_sum : ∑ r, c r = 1)
    (hdomA : ∀ r : Fin nC, 1 - a₀ ≤ c r)
    (hdomB : ∀ r : Fin nC, 1 - b₀ ≤ c r)
    (π : Equiv.Perm (Fin (2 + nR + nC))) (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (p₁ p₂ : Fin (2 + nR + nC))
    (hC1 : 2 + nR ≤ (π p₁).val) (hC2 : 2 + nR ≤ (π p₂).val)
    (hord1 : p₁.val < (π.symm ⟨1, by omega⟩).val)
    (hord2 : (π.symm ⟨1, by omega⟩).val < p₂.val) :
    ¬ (normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).IsSimpleWalk π := by
  intro hsimp
  let s := normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum
  have hinj := (s.isSimpleWalk_iff_injOn_Ico (by omega) π).mp hsimp
  set pB : Fin (2 + nR + nC) := π.symm ⟨1, by omega⟩
  have hpB_step : s.steps (π pB) = (0, b₀) := by
    have : π pB = ⟨1, by omega⟩ := π.apply_symm_apply _
    rw [this]
    simp [s, normConeStepList]
  have hp0_step : s.steps (π ⟨0, by omega⟩) = (a₀, 0) := by
    rw [hπ0]; simp [s, normConeStepList]
  have hp1_pos : 1 ≤ p₁.val := by
    by_contra h0
    have hp1_eq : p₁ = ⟨0, by omega⟩ := Fin.ext (by change p₁.val = 0; omega)
    rw [hp1_eq, hπ0] at hC1; dsimp at hC1; omega
  -- Split `s.waypoint π pB.val` into `A₀ + A_1 + B_1 - C_1`:
  let I : Finset (Fin (2 + nR + nC)) :=
    Finset.univ.filter fun i => 1 ≤ i.val ∧ i.val < pB.val
  let S : Finset (Fin (2 + nR + nC)) := I.image π
  let SC : Finset (Fin (2 + nR + nC)) := S.filter fun j => 2 + nR ≤ j.val
  let SAB : Finset (Fin (2 + nR + nC)) := S.filter fun j => j.val < 2 + nR
  have hwp_split : s.waypoint π pB.val =
      (a₀, 0) + (∑ j ∈ SAB, s.steps j) + (∑ j ∈ SC, s.steps j) := by
    unfold StepList.waypoint
    have hflt : (Finset.univ.filter fun i : Fin (2 + nR + nC) => i.val < pB.val) =
        insert ⟨0, by omega⟩ I := by
      ext i; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      have hpB_pos : 1 ≤ pB.val := by omega
      constructor
      · intro h
        by_cases h0 : i.val = 0
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, h⟩
      · rintro (h0 | ⟨_, hlt⟩)
        · have hi : i.val = 0 := h0; omega
        · exact hlt
    have hnot : (⟨0, by omega⟩ : Fin (2 + nR + nC)) ∉ I := by simp [I]
    rw [hflt, Finset.sum_insert hnot, hp0_step]
    have hS_sum : ∑ i ∈ I, s.steps (π i) = ∑ j ∈ S, s.steps j :=
      (Finset.sum_image (fun _ _ _ _ h => π.injective h)).symm
    have hS_part : S = SAB ∪ SC := by
      ext j; simp only [SAB, SC, Finset.mem_union, Finset.mem_filter]
      by_cases hj : j.val < 2 + nR
      · have hge : ¬ 2 + nR ≤ j.val := by omega
        simp [hj, hge]
      · have hge : 2 + nR ≤ j.val := by omega
        simp [hj, hge]
    have hS_disj : Disjoint SAB SC := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [SAB, SC, Finset.mem_filter] at h1 h2; omega
    rw [hS_sum, hS_part, Finset.sum_union hS_disj, ← add_assoc]
  have hAB_noA0 : ∀ j ∈ SAB, j.val ≠ 0 := fun j hj => by
    obtain ⟨hjS, _⟩ := Finset.mem_filter.mp hj
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hjS
    intro h0
    have hi0 : i = ⟨0, by omega⟩ := π.injective (Fin.ext h0 |>.trans hπ0.symm)
    have := (Finset.mem_filter.mp hiI).2.1
    rw [hi0] at this; dsimp at this; omega
  have hAB_noB0 : ∀ j ∈ SAB, j.val ≠ 1 := fun j hj => by
    obtain ⟨hjS, _⟩ := Finset.mem_filter.mp hj
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hjS
    intro hB
    have hiB : i = pB := π.injective (Fin.ext hB |>.trans (π.apply_symm_apply _).symm)
    have := (Finset.mem_filter.mp hiI).2.2
    rw [hiB] at this; omega
  have hAB_noC : ∀ j ∈ SAB, j.val < 2 + nR := fun j hj => (Finset.mem_filter.mp hj).2
  obtain ⟨hA1_lo, hA1_hi⟩ :=
    sum_x_nonA0_nonC_le a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hrx
      hsumX hsumY hc_sum SAB hAB_noA0 hAB_noC
  obtain ⟨hB1_lo, hB1_hi⟩ :=
    sum_y_nonB0_nonC_le a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hry
      hsumX hsumY hc_sum SAB hAB_noB0 hAB_noC
  -- `C_1 = -(∑ j ∈ SC, (s.steps j).1) = -(∑ j ∈ SC, (s.steps j).2)` satisfies
  -- `c_1 ≤ C_1 ≤ 1 - c_2`.
  have hSC_xy : (∑ j ∈ SC, s.steps j).1 = (∑ j ∈ SC, s.steps j).2 := by
    rw [Prod.fst_sum, Prod.snd_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjC := (Finset.mem_filter.mp hj).2
    have h1 : j.val ≠ 0 := by omega
    have h1b : j.val ≠ 1 := by omega
    have h2 : ¬ j.val < 2 + nR := by omega
    simp only [s, normConeStepList, h1, h1b, h2, ↓reduceDIte]
  set C1 : ℝ := -(∑ j ∈ SC, s.steps j).1
  have hC1_lo : c ⟨(π p₁).val - (2 + nR), by omega⟩ ≤ C1 := by
    have hp1_mem : π p₁ ∈ SC := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_pos, hord1⟩, rfl⟩,
       hC1⟩
    have hnonneg : ∀ j ∈ SC, 0 ≤ -(s.steps j).1 := fun j hj => by
      have hjC := (Finset.mem_filter.mp hj).2
      have h1 : j.val ≠ 0 := by omega
      have h1b : j.val ≠ 1 := by omega
      have h2 : ¬ j.val < 2 + nR := by omega
      simp only [s, normConeStepList, h1, h1b, h2, ↓reduceDIte, neg_neg]
      exact le_of_lt (hc _)
    have hle := Finset.single_le_sum hnonneg hp1_mem
    have hp1_val : -(s.steps (π p₁)).1 = c ⟨(π p₁).val - (2 + nR), by omega⟩ := by
      have h1 : (π p₁).val ≠ 0 := by omega
      have h1b : (π p₁).val ≠ 1 := by omega
      have h2 : ¬ (π p₁).val < 2 + nR := by omega
      simp only [s, normConeStepList, h1, h1b, h2, ↓reduceDIte, neg_neg]
    rw [hp1_val] at hle
    have hC1_eq : C1 = ∑ j ∈ SC, -(s.steps j).1 := by
      simp [C1, Prod.fst_sum, Finset.sum_neg_distrib]
    linarith
  have hC1_hi : C1 ≤ 1 - c ⟨(π p₂).val - (2 + nR), by omega⟩ := by
    have hp2_not : π p₂ ∉ SC := by
      intro hmem
      obtain ⟨hS, _⟩ := Finset.mem_filter.mp hmem
      obtain ⟨i, hiI, heq⟩ := Finset.mem_image.mp hS
      have hip2 : i = p₂ := π.injective heq
      have := (Finset.mem_filter.mp hiI).2.2
      rw [hip2] at this; omega
    let AllC := Finset.univ.filter fun j : Fin (2 + nR + nC) => 2 + nR ≤ j.val
    have hsub : insert (π p₂) SC ⊆ AllC := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjSC
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjSC).2⟩
    have hnonneg : ∀ j ∈ AllC, 0 ≤ -(s.steps j).1 := fun j hj => by
      have hjC := (Finset.mem_filter.mp hj).2
      have h1 : j.val ≠ 0 := by omega
      have h1b : j.val ≠ 1 := by omega
      have h2 : ¬ j.val < 2 + nR := by omega
      simp only [s, normConeStepList, h1, h1b, h2, ↓reduceDIte, neg_neg]
      exact le_of_lt (hc _)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnonneg j hj
    rw [Finset.sum_insert hp2_not] at hle
    have hAllC_eq : ∑ j ∈ AllC, -(s.steps j).1 = 1 := by
      rw [← hc_sum]
      refine Finset.sum_bij
        (fun j hj => (⟨j.val - (2 + nR), by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nC))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg (Fin.val : Fin nC → ℕ) h; dsimp at hv; exact Fin.ext (by omega))
        (fun r _ => ⟨⟨2 + nR + r.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have hjC := (Finset.mem_filter.mp hj).2
          have h1 : j.val ≠ 0 := by omega
          have h1b : j.val ≠ 1 := by omega
          have h2 : ¬ j.val < 2 + nR := by omega
          simp only [s, normConeStepList, h1, h1b, h2, ↓reduceDIte, neg_neg])
    have hp2_val : -(s.steps (π p₂)).1 = c ⟨(π p₂).val - (2 + nR), by omega⟩ := by
      have h1 : (π p₂).val ≠ 0 := by omega
      have h1b : (π p₂).val ≠ 1 := by omega
      have h2 : ¬ (π p₂).val < 2 + nR := by omega
      simp only [s, normConeStepList, h1, h1b, h2, ↓reduceDIte, neg_neg]
    have hC1_eq : C1 = ∑ j ∈ SC, -(s.steps j).1 := by
      simp [C1, Prod.fst_sum, Finset.sum_neg_distrib]
    linarith
  have hwp_x : (s.waypoint π pB.val).1 = a₀ + (∑ j ∈ SAB, (s.steps j).1) - C1 := by
    have := congrArg Prod.fst hwp_split
    simp only [Prod.fst_add, Prod.fst_sum] at this
    dsimp only [C1]; rw [Prod.fst_sum] at *; linarith
  have hwp_y : (s.waypoint π pB.val).2 = (∑ j ∈ SAB, (s.steps j).2) - C1 := by
    have := congrArg Prod.snd hwp_split
    simp only [Prod.snd_add, Prod.snd_sum, zero_add] at this
    dsimp only [C1]; rw [hSC_xy, Prod.snd_sum] at *; linarith
  have hdomA1 := hdomA ⟨(π p₁).val - (2 + nR), by omega⟩
  have hdomA2 := hdomA ⟨(π p₂).val - (2 + nR), by omega⟩
  have hdomB1 := hdomB ⟨(π p₁).val - (2 + nR), by omega⟩
  have hdomB2 := hdomB ⟨(π p₂).val - (2 + nR), by omega⟩
  -- Point `(wp_x, 0)` lies on BOTH edge `0` (`A₀`) and edge `pB` (`B₀`)!
  let uA : ℝ := (s.waypoint π pB.val).1 / a₀
  let uB : ℝ := -(s.waypoint π pB.val).2 / b₀
  have ha0_pos : 0 < a₀ := ha₀
  have hb0_pos : 0 < b₀ := hb₀
  have huA_Icc : uA ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) ha0_pos.le, (div_le_one ha0_pos).mpr (by linarith)⟩
  have huB_Icc : uB ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) hb0_pos.le, (div_le_one hb0_pos).mpr (by linarith)⟩
  have hwalk_A : s.walk π uA = ((s.waypoint π pB.val).1, 0) := by
    have h0 := s.walk_eq_on_Icc π ⟨0, by omega⟩ (by simpa using huA_Icc)
    rw [h0, s.waypoint_zero, hp0_step]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, zero_add, Nat.cast_zero, sub_zero, uA]
      exact div_mul_cancel₀ _ ha0_pos.ne'
    · simp
  have hwalk_B : s.walk π ((pB.val : ℝ) + uB) = ((s.waypoint π pB.val).1, 0) := by
    have ht : (pB.val : ℝ) + uB ∈ Set.Icc (pB.val : ℝ) ((pB.val : ℝ) + 1) :=
      ⟨by linarith [huB_Icc.1], by linarith [huB_Icc.2]⟩
    rw [s.walk_eq_on_Icc π pB ht, hpB_step]
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_sub_cancel_left, uB]
      rw [div_mul_cancel₀ _ hb0_pos.ne']; ring
  have huA_mem : uA ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) := by
    refine ⟨huA_Icc.1, ?_⟩
    have : (1 : ℝ) < ((2 + nR + nC : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 + nR + nC by omega)
    linarith [huA_Icc.2]
  have huB_mem : (pB.val : ℝ) + uB ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) := by
    have hpB_ge2 : (2 : ℝ) ≤ (pB.val : ℝ) := by exact_mod_cast (show 2 ≤ pB.val by omega)
    have hpB_le : (pB.val : ℝ) + 1 < ((2 + nR + nC : ℕ) : ℝ) := by
      have : pB.val + 1 < 2 + nR + nC := by have := p₂.isLt; omega
      exact_mod_cast this
    refine ⟨by linarith [huB_Icc.1], by linarith [huB_Icc.2]⟩
  have hne : uA ≠ (pB.val : ℝ) + uB := by
    have hpB_ge2 : (2 : ℝ) ≤ (pB.val : ℝ) := by exact_mod_cast (show 2 ≤ pB.val by omega)
    linarith [huA_Icc.2, huB_Icc.1]
  exact hne (hinj huA_mem huB_mem (hwalk_A.trans hwalk_B.symm))


/-- **Corner Ballot 1**: If `π 0 = 0`, `s.IsSimpleWalk π`, `pB < pFirst`, and `pFirst` is the
first `C`-step (`∀ i, i.val < pFirst.val → (π i).val < 2 + nR`), then every non-empty suffix of
`(pB, pFirst)` has `∑ ((s.steps (π i)).1 - (s.steps (π i)).2) < 0`. -/
theorem ballot1_of_simple {nR nC : ℕ} (hnC : 2 ≤ nC)
    (a₀ b₀ : ℝ) (rx ry : Fin nR → ℝ) (c : Fin nC → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hrx : ∀ i, 0 ≤ rx i) (hry : ∀ i, 0 ≤ ry i)
    (hR_nz : ∀ i, rx i ≠ 0 ∨ ry i ≠ 0) (hc : ∀ r, 0 < c r)
    (hsumX : a₀ + ∑ i, rx i = 1) (hsumY : b₀ + ∑ i, ry i = 1)
    (hc_sum : ∑ r, c r = 1)
    (hdomA : ∀ r : Fin nC, 1 - a₀ ≤ c r)
    (hdomB : ∀ r : Fin nC, 1 - b₀ ≤ c r)
    (π : Equiv.Perm (Fin (2 + nR + nC))) (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).IsSimpleWalk π)
    (pFirst : Fin (2 + nR + nC))
    (hCfirst : 2 + nR ≤ (π pFirst).val)
    (hnoC_before : ∀ i : Fin (2 + nR + nC), i.val < pFirst.val → (π i).val < 2 + nR)
    (hord : (π.symm ⟨1, by omega⟩).val < pFirst.val)
    (t : ℕ) (ht1 : (π.symm ⟨1, by omega⟩).val < t) (ht2 : t < pFirst.val) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 + nR + nC) => t ≤ i.val ∧ i.val < pFirst.val),
      (((normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).steps (π i)).1
        -
      ((normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).steps
        (π i)).2) < 0 := by
  let s := normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum
  have hinj := (s.isSimpleWalk_iff_injOn_Ico (by omega) π).mp hsimp
  set pB : Fin (2 + nR + nC) := π.symm ⟨1, by omega⟩
  have hpB_pos : 1 ≤ pB.val := by
    by_contra h0
    have hpeq : pB = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have h1 := π.apply_symm_apply ⟨1, by omega⟩
    rw [show π pB = π ⟨0, by omega⟩ by rw [hpeq], hπ0] at h1
    have hv := congrArg Fin.val h1; dsimp at hv; omega
  set cF : ℝ := c ⟨(π pFirst).val - (2 + nR), by omega⟩
  have hcF_pos : 0 < cF := hc _
  have hstep_cF : s.steps (π pFirst) = (-cF, -cF) := by
    have h1 : (π pFirst).val ≠ 0 := by omega
    have h1b : (π pFirst).val ≠ 1 := by omega
    have h2 : ¬ (π pFirst).val < 2 + nR := by omega
    simp only [s, normConeStepList, h1, h1b, h2, ↓reduceDIte, cF]
  have hstep_B0 : s.steps (π pB) = (0, b₀) := by
    have : π pB = ⟨1, by omega⟩ := π.apply_symm_apply _
    rw [this]
    simp [s, normConeStepList]
  -- Waypoint difference helper for `j ∈ [pB, pFirst]`
  have hwp_diff : ∀ j : ℕ, pB.val ≤ j → j ≤ pFirst.val →
      s.waypoint π pFirst.val - s.waypoint π j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 + nR + nC) => j ≤ i.val ∧ i.val < pFirst.val),
          s.steps (π i) := fun j hj1 hj2 => by
    unfold StepList.waypoint
    have hunion : (Finset.univ.filter fun i : Fin (2 + nR + nC) => i.val < pFirst.val) =
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => i.val < j) ∪
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => j ≤ i.val ∧ i.val < pFirst.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => i.val < j)
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => j ≤ i.val ∧ i.val < pFirst.val) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  -- Every vertex `j ∈ [pB, pFirst]` has `x ∈ [p*.1 - cF, p*.1]`.
  have hwp_x_bounds : ∀ j : ℕ, pB.val ≤ j → j ≤ pFirst.val →
      (s.waypoint π pFirst.val).1 - cF ≤ (s.waypoint π j).1 ∧
      (s.waypoint π j).1 ≤ (s.waypoint π pFirst.val).1 := by
    intro j hj1 hj2
    let I := Finset.univ.filter fun i : Fin (2 + nR + nC) => j ≤ i.val ∧ i.val < pFirst.val
    have hnoA0 : ∀ x ∈ I.image π, x.val ≠ 0 := fun x hx h0 => by
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      have hi0 : i = ⟨0, by omega⟩ := π.injective (Fin.ext h0 |>.trans hπ0.symm)
      have := (Finset.mem_filter.mp hiI).2.1
      rw [hi0] at this; dsimp at this; omega
    have hnoC : ∀ x ∈ I.image π, x.val < 2 + nR := fun x hx => by
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      exact hnoC_before i (Finset.mem_filter.mp hiI).2.2
    obtain ⟨hlo, hhi⟩ :=
      sum_x_nonA0_nonC_le a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hrx
      hsumX hsumY hc_sum (I.image π) hnoA0 hnoC
    have hsum_eq : ∑ i ∈ I, (s.steps (π i)).1 = ∑ x ∈ I.image π, (s.steps x).1 :=
      (Finset.sum_image (f := fun x => (s.steps x).1) (fun _ _ _ _ h => π.injective h)).symm
    have hd := congrArg Prod.fst (hwp_diff j hj1 hj2)
    rw [Prod.fst_sub, Prod.fst_sum, hsum_eq] at hd
    have hdom := hdomA ⟨(π pFirst).val - (2 + nR), by omega⟩
    constructor <;> linarith
  -- By contradiction: assume the suffix sum at `t` is `≥ 0`.
  by_contra hge
  push Not at hge
  set pStar : Plane := s.waypoint π pFirst.val
  let f : ℝ → ℝ := fun τ => (s.walk π τ).1 - (s.walk π τ).2
  have hf_cont : Continuous f :=
    (continuous_fst.comp (s.continuous_walk π)).sub (continuous_snd.comp (s.continuous_walk π))
  have hf_t : f (t : ℝ) ≤ pStar.1 - pStar.2 := by
    dsimp only [f]
    rw [s.walk_nat π (by have := pFirst.isLt; omega)]
    have hd1 := congrArg Prod.fst (hwp_diff t (by omega) (by omega))
    have hd2 := congrArg Prod.snd (hwp_diff t (by omega) (by omega))
    rw [Prod.fst_sub, Prod.fst_sum] at hd1
    rw [Prod.snd_sub, Prod.snd_sum] at hd2
    rw [Finset.sum_sub_distrib] at hge
    linarith
  have hf_pB : pStar.1 - pStar.2 ≤ f (pB.val : ℝ) := by
    dsimp only [f]
    rw [s.walk_nat π (by have := pB.isLt; omega)]
    let I := Finset.univ.filter fun i : Fin (2 + nR + nC) => pB.val ≤ i.val ∧ i.val < pFirst.val
    let I' := Finset.univ.filter fun i : Fin (2 + nR + nC) =>
      pB.val + 1 ≤ i.val ∧ i.val < pFirst.val
    have hins : I = insert pB I' := by
      ext i; simp only [I, I', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : pB ∉ I' := by simp [I']
    have hnoA0 : ∀ x ∈ I'.image π, x.val ≠ 0 := fun x hx h0 => by
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      have hi0 : i = ⟨0, by omega⟩ := π.injective (Fin.ext h0 |>.trans hπ0.symm)
      have := (Finset.mem_filter.mp hiI).2.1
      rw [hi0] at this; dsimp at this; omega
    have hnoB0 : ∀ x ∈ I'.image π, x.val ≠ 1 := fun x hx hB => by
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      have hiB : i = pB := π.injective (Fin.ext hB |>.trans (π.apply_symm_apply _).symm)
      have := (Finset.mem_filter.mp hiI).2.1
      rw [hiB] at this; omega
    have hnoC : ∀ x ∈ I'.image π, x.val < 2 + nR := fun x hx => by
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      exact hnoC_before i (Finset.mem_filter.mp hiI).2.2
    obtain ⟨_, hA_hi⟩ :=
      sum_x_nonA0_nonC_le a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hrx
      hsumX hsumY hc_sum (I'.image π) hnoA0 hnoC
    obtain ⟨hB_lo, _⟩ :=
      sum_y_nonB0_nonC_le a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hry
      hsumX hsumY hc_sum (I'.image π) hnoB0 hnoC
    have hsum_x : ∑ i ∈ I', (s.steps (π i)).1 = ∑ x ∈ I'.image π, (s.steps x).1 :=
      (Finset.sum_image (f := fun x => (s.steps x).1) (fun _ _ _ _ h => π.injective h)).symm
    have hsum_y : ∑ i ∈ I', (s.steps (π i)).2 = ∑ x ∈ I'.image π, (s.steps x).2 :=
      (Finset.sum_image (f := fun x => (s.steps x).2) (fun _ _ _ _ h => π.injective h)).symm
    have hd1 := congrArg Prod.fst (hwp_diff pB.val le_rfl (by omega))
    have hd2 := congrArg Prod.snd (hwp_diff pB.val le_rfl (by omega))
    change pStar.1 - (s.waypoint π pB.val).1 = (∑ i ∈ I, s.steps (π i)).1 at hd1
    change pStar.2 - (s.waypoint π pB.val).2 = (∑ i ∈ I, s.steps (π i)).2 at hd2
    rw [hins, Finset.sum_insert hnot, Prod.fst_add, Prod.fst_sum, hstep_B0, hsum_x] at hd1
    rw [hins, Finset.sum_insert hnot, Prod.snd_add, Prod.snd_sum, hstep_B0, hsum_y] at hd2
    have hΔA_half := DominantPairThreeRay.residual_le_half_of_le_c c hnC hc hc_sum hdomA
    have hΔB_half := DominantPairThreeRay.residual_le_half_of_le_c c hnC hc hc_sum hdomB
    linarith
  have hpB_le_t : (pB.val : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show pB.val ≤ t by omega)
  obtain ⟨τ, hτ_Icc, hfτ⟩ := intermediate_value_Icc' hpB_le_t hf_cont.continuousOn ⟨hf_t, hf_pB⟩
  -- `(s.walk π τ).1 ∈ [pStar.1 - cF, pStar.1]` since `τ ∈ [pB, t] ⊆ [pB, pFirst]`.
  have hτ_x : pStar.1 - cF ≤ (s.walk π τ).1 ∧ (s.walk π τ).1 ≤ pStar.1 := by
    have hτ_lt : τ < ((2 + nR + nC : ℕ) : ℝ) := by
      have : (t : ℝ) < ((2 + nR + nC : ℕ) : ℝ) := by
        exact_mod_cast (show t < 2 + nR + nC by have := pFirst.isLt; omega)
      linarith [hτ_Icc.2]
    have hτ_nn : 0 ≤ τ := le_trans (Nat.cast_nonneg _) hτ_Icc.1
    have hk_lt : Nat.floor τ < 2 + nR + nC := by exact_mod_cast (Nat.floor_lt hτ_nn).mpr hτ_lt
    let k : Fin (2 + nR + nC) := ⟨Nat.floor τ, hk_lt⟩
    have hτ_k : τ ∈ Set.Icc (k.val : ℝ) (k.val + 1) :=
      ⟨Nat.floor_le hτ_nn, le_of_lt (Nat.lt_floor_add_one τ)⟩
    have hk_ge : pB.val ≤ k.val := Nat.le_floor hτ_Icc.1
    rcases eq_or_lt_of_le hτ_Icc.2 with rfl | hlt_t
    · rw [s.walk_nat π (by have := pFirst.isLt; omega)]
      exact hwp_x_bounds t (by omega) (by omega)
    · have hk_lt_t : k.val < t := by exact_mod_cast (Nat.floor_lt hτ_nn).mpr hlt_t
      obtain ⟨hl1, hu1⟩ := hwp_x_bounds k.val hk_ge (by omega)
      obtain ⟨hl2, hu2⟩ := hwp_x_bounds (k.val + 1) (by omega) (by omega)
      rw [s.walk_eq_on_Icc π k hτ_k, ← s.waypoint_succ_sub π k]
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      have ha' : 0 ≤ τ - (k.val : ℝ) := by linarith [hτ_k.1]
      have hb' : τ - (k.val : ℝ) ≤ 1 := by linarith [hτ_k.2]
      constructor <;> nlinarith
  let u : ℝ := (pStar.1 - (s.walk π τ).1) / cF
  have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hτ_x.2]) hcF_pos.le, (div_le_one hcF_pos).mpr (by linarith [hτ_x.1])⟩
  have hwalk_u : s.walk π ((pFirst.val : ℝ) + u) = s.walk π τ := by
    have ht' : (pFirst.val : ℝ) + u ∈ Set.Icc (pFirst.val : ℝ) ((pFirst.val : ℝ) + 1) :=
      ⟨by linarith [hu_Icc.1], by linarith [hu_Icc.2]⟩
    rw [s.walk_eq_on_Icc π pFirst ht', hstep_cF]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_sub_cancel_left, u, mul_neg]
      rw [div_mul_cancel₀ _ hcF_pos.ne']; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_sub_cancel_left, u, mul_neg]
      rw [div_mul_cancel₀ _ hcF_pos.ne']
      dsimp only [f] at hfτ; linarith
  have hτ_mem : τ ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) := by
    have h1 : (0 : ℝ) < (pB.val : ℝ) := by exact_mod_cast (show 0 < pB.val by omega)
    have h2 : (t : ℝ) < ((2 + nR + nC : ℕ) : ℝ) := by
      exact_mod_cast (show t < 2 + nR + nC by have := pFirst.isLt; omega)
    exact ⟨by linarith [hτ_Icc.1], by linarith [hτ_Icc.2]⟩
  have hu_le_n : (pFirst.val : ℝ) + u ≤ ((2 + nR + nC : ℕ) : ℝ) := by
    have : (pFirst.val : ℝ) + 1 ≤ ((2 + nR + nC : ℕ) : ℝ) := by
      exact_mod_cast (show pFirst.val + 1 ≤ 2 + nR + nC by have := pFirst.isLt; omega)
    linarith [hu_Icc.2]
  rcases eq_or_lt_of_le hu_le_n with heq_n | hlt_n
  · have hwalk0 : s.walk π 0 = s.walk π τ := by
      rw [s.walk_zero, ← s.walk_n π, ← heq_n, hwalk_u]
    have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) :=
      ⟨le_rfl, by exact_mod_cast (show 0 < 2 + nR + nC by omega)⟩
    have h0_ne : (0 : ℝ) ≠ τ := by
      have : (1 : ℝ) ≤ (pB.val : ℝ) := by exact_mod_cast hpB_pos
      linarith [hτ_Icc.1]
    exact h0_ne (hinj h0_mem hτ_mem hwalk0)
  · have hu_mem : (pFirst.val : ℝ) + u ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) :=
      ⟨by have : (0 : ℝ) ≤ (pFirst.val : ℝ) := Nat.cast_nonneg _; linarith [hu_Icc.1], hlt_n⟩
    have hne : (pFirst.val : ℝ) + u ≠ τ := by
      have : (t : ℝ) < (pFirst.val : ℝ) := by exact_mod_cast ht2
      linarith [hτ_Icc.2, hu_Icc.1]
    exact hne (hinj hu_mem hτ_mem hwalk_u)

/-- **Corner Ballot 2**: If `π 0 = 0`, `s.IsSimpleWalk π`, `pB < pLast` (with `2 ≤ pLast.val`),
and `pLast` is the last `C`-step (`∀ i, pLast.val < i.val → (π i).val < 2 + nR`), then every
non-empty prefix of `(pLast, N)` has `0 < ∑ ((s.steps (π i)).1 - (s.steps (π i)).2)`. -/
theorem ballot2_of_simple {nR nC : ℕ} (hnC : 2 ≤ nC)
    (a₀ b₀ : ℝ) (rx ry : Fin nR → ℝ) (c : Fin nC → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hrx : ∀ i, 0 ≤ rx i) (hry : ∀ i, 0 ≤ ry i)
    (hR_nz : ∀ i, rx i ≠ 0 ∨ ry i ≠ 0) (hc : ∀ r, 0 < c r)
    (hsumX : a₀ + ∑ i, rx i = 1) (hsumY : b₀ + ∑ i, ry i = 1)
    (hc_sum : ∑ r, c r = 1)
    (hdomA : ∀ r : Fin nC, 1 - a₀ ≤ c r)
    (hdomB : ∀ r : Fin nC, 1 - b₀ ≤ c r)
    (π : Equiv.Perm (Fin (2 + nR + nC))) (hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).IsSimpleWalk π)
    (pLast : Fin (2 + nR + nC))
    (hClast : 2 + nR ≤ (π pLast).val)
    (hnoC_after : ∀ i : Fin (2 + nR + nC), pLast.val < i.val → (π i).val < 2 + nR)
    (hpLast_ge2 : 2 ≤ pLast.val)
    (hord : (π.symm ⟨1, by omega⟩).val < pLast.val)
    (t : ℕ) (ht1 : pLast.val < t) (ht2 : t < 2 + nR + nC) :
    0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (2 + nR + nC) => pLast.val < i.val ∧ i.val ≤ t),
      (((normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).steps (π i)).1
        -
      ((normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).steps
        (π i)).2) := by
  let s := normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum
  have hinj := (s.isSimpleWalk_iff_injOn_Ico (by omega) π).mp hsimp
  set pB : Fin (2 + nR + nC) := π.symm ⟨1, by omega⟩
  set cL : ℝ := c ⟨(π pLast).val - (2 + nR), by omega⟩
  have hcL_pos : 0 < cL := hc _
  have hstep_cL : s.steps (π pLast) = (-cL, -cL) := by
    have h1 : (π pLast).val ≠ 0 := by omega
    have h1b : (π pLast).val ≠ 1 := by omega
    have h2 : ¬ (π pLast).val < 2 + nR := by omega
    simp only [s, normConeStepList, h1, h1b, h2, ↓reduceDIte, cL]
  have hstep_A0 : s.steps (π ⟨0, by omega⟩) = (a₀, 0) := by
    rw [hπ0]; simp [s, normConeStepList]
  set tE : ℕ := pLast.val + 1
  set qStar : Plane := s.waypoint π tE
  have hwp_diff : ∀ j : ℕ, tE ≤ j → j ≤ 2 + nR + nC →
      s.waypoint π j - qStar =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 + nR + nC) => tE ≤ i.val ∧ i.val < j),
          s.steps (π i) := fun j hj1 hj2 => by
    dsimp only [qStar]
    unfold StepList.waypoint
    have hunion : (Finset.univ.filter fun i : Fin (2 + nR + nC) => i.val < j) =
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => i.val < tE) ∪
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => tE ≤ i.val ∧ i.val < j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => i.val < tE)
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => tE ≤ i.val ∧ i.val < j) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  -- Every vertex `j ∈ [tE, N]` has `y ∈ [qStar.2, qStar.2 + cL]`.
  have hwp_y_bounds : ∀ j : ℕ, tE ≤ j → j ≤ 2 + nR + nC →
      qStar.2 ≤ (s.waypoint π j).2 ∧ (s.waypoint π j).2 ≤ qStar.2 + cL := by
    intro j hj1 hj2
    let I := Finset.univ.filter fun i : Fin (2 + nR + nC) => tE ≤ i.val ∧ i.val < j
    have hnoB0 : ∀ x ∈ I.image π, x.val ≠ 1 := fun x hx hB => by
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      have hiB : i = pB := π.injective (Fin.ext hB |>.trans (π.apply_symm_apply _).symm)
      have := (Finset.mem_filter.mp hiI).2.1
      rw [hiB] at this; omega
    have hnoC : ∀ x ∈ I.image π, x.val < 2 + nR := fun x hx => by
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
      exact hnoC_after i (by have := (Finset.mem_filter.mp hiI).2.1; omega)
    obtain ⟨hlo, hhi⟩ :=
      sum_y_nonB0_nonC_le a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hry
      hsumX hsumY hc_sum (I.image π) hnoB0 hnoC
    have hsum_eq : ∑ i ∈ I, (s.steps (π i)).2 = ∑ x ∈ I.image π, (s.steps x).2 :=
      (Finset.sum_image (f := fun x => (s.steps x).2) (fun _ _ _ _ h => π.injective h)).symm
    have hd := congrArg Prod.snd (hwp_diff j hj1 hj2)
    rw [Prod.snd_sub, Prod.snd_sum, hsum_eq] at hd
    have hdom := hdomB ⟨(π pLast).val - (2 + nR), by omega⟩
    constructor <;> linarith
  by_contra hle
  push Not at hle
  let f : ℝ → ℝ := fun τ => (s.walk π τ).1 - (s.walk π τ).2
  have hf_cont : Continuous f :=
    (continuous_fst.comp (s.continuous_walk π)).sub (continuous_snd.comp (s.continuous_walk π))
  have hf_t1 : f ((t + 1 : ℕ) : ℝ) ≤ qStar.1 - qStar.2 := by
    dsimp only [f]
    rw [s.walk_nat π (by omega)]
    have hfilt : (Finset.univ.filter fun i : Fin (2 + nR + nC) => tE ≤ i.val ∧ i.val < t + 1) =
        (Finset.univ.filter fun i : Fin (2 + nR + nC) => pLast.val < i.val ∧ i.val ≤ t) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tE]; omega
    have hd1 := congrArg Prod.fst (hwp_diff (t + 1) (by omega) (by omega))
    have hd2 := congrArg Prod.snd (hwp_diff (t + 1) (by omega) (by omega))
    rw [hfilt, Prod.fst_sub, Prod.fst_sum] at hd1
    rw [hfilt, Prod.snd_sub, Prod.snd_sum] at hd2
    rw [Finset.sum_sub_distrib] at hle
    linarith
  -- Helper: any `τ` with `f τ = qStar.1 - qStar.2` and `(s.walk π τ).2 ∈ [qStar.2, qStar.2 + cL]`
  -- collides with `s.walk π (pLast.val + (1 - u))` on edge `pLast`.
  have hcollide : ∀ τ : ℝ, f τ = qStar.1 - qStar.2 →
      qStar.2 ≤ (s.walk π τ).2 → (s.walk π τ).2 ≤ qStar.2 + cL →
      ∃ u ∈ Set.Icc (0 : ℝ) 1, s.walk π ((pLast.val : ℝ) + (1 - u)) = s.walk π τ := by
    intro τ hfτ hy1 hy2
    let u : ℝ := ((s.walk π τ).2 - qStar.2) / cL
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hcL_pos.le, (div_le_one hcL_pos).mpr (by linarith)⟩
    refine ⟨u, hu_Icc, ?_⟩
    have ht' : (pLast.val : ℝ) + (1 - u) ∈ Set.Icc (pLast.val : ℝ) ((pLast.val : ℝ) + 1) :=
      ⟨by linarith [hu_Icc.2], by linarith [hu_Icc.1]⟩
    rw [s.walk_eq_on_Icc π pLast ht', hstep_cL]
    have hq_eq : qStar = s.waypoint π pLast.val + (-cL, -cL) := by
      dsimp only [qStar, tE]
      rw [s.waypoint_succ π pLast, hstep_cL]
    have hq1 := congrArg Prod.fst hq_eq
    have hq2 := congrArg Prod.snd hq_eq
    simp only [Prod.fst_add, Prod.snd_add] at hq1 hq2
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_sub_cancel_left]
      have huc : u * cL = (s.walk π τ).2 - qStar.2 := div_mul_cancel₀ _ hcL_pos.ne'
      dsimp only [f] at hfτ; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_sub_cancel_left]
      have huc : u * cL = (s.walk π τ).2 - qStar.2 := div_mul_cancel₀ _ hcL_pos.ne'
      linarith
  by_cases hq_sign : qStar.1 - qStar.2 ≤ 0
  · -- Case (i): `f(t + 1) ≤ qStar.1 - qStar.2 ≤ 0 = f(N)`: IVT on `[t + 1, N]`.
    have hle_N : ((t + 1 : ℕ) : ℝ) ≤ ((2 + nR + nC : ℕ) : ℝ) := by
      exact_mod_cast (by omega : t + 1 ≤ 2 + nR + nC)
    have hf_N : qStar.1 - qStar.2 ≤ f ((2 + nR + nC : ℕ) : ℝ) := by
      dsimp only [f]; rw [s.walk_n]; simp; linarith
    obtain ⟨τ, hτ_Icc, hfτ⟩ := intermediate_value_Icc hle_N hf_cont.continuousOn ⟨hf_t1, hf_N⟩
    have hτ_y : qStar.2 ≤ (s.walk π τ).2 ∧ (s.walk π τ).2 ≤ qStar.2 + cL := by
      rcases eq_or_lt_of_le hτ_Icc.2 with rfl | hlt_N
      · rw [s.walk_n, ← s.waypoint_self π]; exact hwp_y_bounds (2 + nR + nC) (by omega) le_rfl
      · have hτ_nn : 0 ≤ τ := le_trans (Nat.cast_nonneg _) hτ_Icc.1
        have hk_lt : Nat.floor τ < 2 + nR + nC := by exact_mod_cast (Nat.floor_lt hτ_nn).mpr hlt_N
        let k : Fin (2 + nR + nC) := ⟨Nat.floor τ, hk_lt⟩
        have hτ_k : τ ∈ Set.Icc (k.val : ℝ) (k.val + 1) :=
          ⟨Nat.floor_le hτ_nn, le_of_lt (Nat.lt_floor_add_one τ)⟩
        have hk_ge : tE ≤ k.val := le_trans (by omega : tE ≤ t + 1) (Nat.le_floor hτ_Icc.1)
        obtain ⟨hl1, hu1⟩ := hwp_y_bounds k.val hk_ge (by omega)
        obtain ⟨hl2, hu2⟩ := hwp_y_bounds (k.val + 1) (by omega) (by omega)
        rw [s.walk_eq_on_Icc π k hτ_k, ← s.waypoint_succ_sub π k]
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        have ha' : 0 ≤ τ - (k.val : ℝ) := by linarith [hτ_k.1]
        have hb' : τ - (k.val : ℝ) ≤ 1 := by linarith [hτ_k.2]
        constructor <;> nlinarith
    obtain ⟨u, hu_Icc, hwalk_u⟩ := hcollide τ hfτ hτ_y.1 hτ_y.2
    have hlast_mem : (pLast.val : ℝ) + (1 - u) ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) := by
      have h1 : (pLast.val : ℝ) + 1 < ((2 + nR + nC : ℕ) : ℝ) := by
        exact_mod_cast (show pLast.val + 1 < 2 + nR + nC by omega)
      exact ⟨by have : (0 : ℝ) ≤ (pLast.val : ℝ) := Nat.cast_nonneg _; linarith [hu_Icc.2],
        by linarith [hu_Icc.1]⟩
    rcases eq_or_lt_of_le hτ_Icc.2 with rfl | hlt_N
    · have hwalk0 : s.walk π ((pLast.val : ℝ) + (1 - u)) = s.walk π 0 := by
        rw [hwalk_u, s.walk_n, s.walk_zero]
      have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) :=
        ⟨le_rfl, by exact_mod_cast (show 0 < 2 + nR + nC by omega)⟩
      have hne : (pLast.val : ℝ) + (1 - u) ≠ 0 := by
        have : (2 : ℝ) ≤ (pLast.val : ℝ) := by exact_mod_cast hpLast_ge2
        linarith [hu_Icc.2]
      exact hne (hinj hlast_mem h0_mem hwalk0)
    · have hτ_mem : τ ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) :=
        ⟨le_trans (Nat.cast_nonneg _) hτ_Icc.1, hlt_N⟩
      have hne : (pLast.val : ℝ) + (1 - u) ≠ τ := by
        have : (pLast.val : ℝ) + 1 < ((t + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show pLast.val + 1 < t + 1 by omega)
        linarith [hτ_Icc.1, hu_Icc.1]
      exact hne (hinj hlast_mem hτ_mem hwalk_u)
  · -- Case (ii): `0 < qStar.1 - qStar.2 ≤ a 0`: IVT on `[0, 1]` (edge `A₀`).
    push Not at hq_sign
    have hf_0 : f 0 ≤ qStar.1 - qStar.2 := by
      dsimp only [f]; rw [s.walk_zero]; simp; linarith
    have hf_1 : qStar.1 - qStar.2 ≤ f 1 := by
      dsimp only [f]
      have hw1 : s.walk π 1 = (a₀, 0) := by
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, s.walk_nat π (by omega),
          show (1 : ℕ) = 0 + 1 by rfl, s.waypoint_succ π ⟨0, by omega⟩,
          s.waypoint_zero, zero_add, hstep_A0]
      rw [hw1]
      -- `0 - qStar = ∑_{i ≥ tE} s.steps (π i)`, so `qStar.1 - qStar.2 ≤ Δ_B ≤ a 0`.
      let I := Finset.univ.filter fun i : Fin (2 + nR + nC) => tE ≤ i.val ∧ i.val < 2 + nR + nC
      have hnoA0 : ∀ x ∈ I.image π, x.val ≠ 0 := fun x hx h0 => by
        obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
        have hi0 : i = ⟨0, by omega⟩ := π.injective (Fin.ext h0 |>.trans hπ0.symm)
        have := (Finset.mem_filter.mp hiI).2.1
        rw [hi0] at this; dsimp at this; omega
      have hnoB0 : ∀ x ∈ I.image π, x.val ≠ 1 := fun x hx hB => by
        obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
        have hiB : i = pB := π.injective (Fin.ext hB |>.trans (π.apply_symm_apply _).symm)
        have := (Finset.mem_filter.mp hiI).2.1
        rw [hiB] at this; omega
      have hnoC : ∀ x ∈ I.image π, x.val < 2 + nR := fun x hx => by
        obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
        exact hnoC_after i (by have := (Finset.mem_filter.mp hiI).2.1; omega)
      obtain ⟨hA_lo, _⟩ :=
        sum_x_nonA0_nonC_le a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hrx
          hsumX hsumY hc_sum (I.image π) hnoA0 hnoC
      obtain ⟨_, hB_hi⟩ :=
        sum_y_nonB0_nonC_le a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hry
          hsumX hsumY hc_sum (I.image π) hnoB0 hnoC
      have hsum_x : ∑ i ∈ I, (s.steps (π i)).1 = ∑ x ∈ I.image π, (s.steps x).1 :=
        (Finset.sum_image (f := fun x => (s.steps x).1) (fun _ _ _ _ h => π.injective h)).symm
      have hsum_y : ∑ i ∈ I, (s.steps (π i)).2 = ∑ x ∈ I.image π, (s.steps x).2 :=
        (Finset.sum_image (f := fun x => (s.steps x).2) (fun _ _ _ _ h => π.injective h)).symm
      have hd1 := congrArg Prod.fst (hwp_diff (2 + nR + nC) (by omega) le_rfl)
      have hd2 := congrArg Prod.snd (hwp_diff (2 + nR + nC) (by omega) le_rfl)
      rw [s.waypoint_self, Prod.fst_sub, Prod.fst_zero, Prod.fst_sum, hsum_x] at hd1
      rw [s.waypoint_self, Prod.snd_sub, Prod.snd_zero, Prod.snd_sum, hsum_y] at hd2
      have hΔA_half := DominantPairThreeRay.residual_le_half_of_le_c c hnC hc hc_sum hdomA
      have hΔB_half := DominantPairThreeRay.residual_le_half_of_le_c c hnC hc hc_sum hdomB
      linarith
    obtain ⟨τ, hτ_Icc, hfτ⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hf_cont.continuousOn ⟨hf_0, hf_1⟩
    have hτ_y0 : (s.walk π τ).2 = 0 := by
      rw [s.walk_eq_on_Icc π ⟨0, by omega⟩ (by simpa using hτ_Icc), s.waypoint_zero, hstep_A0]
      simp
    have h0_y := hwp_y_bounds (2 + nR + nC) (by omega) le_rfl
    rw [s.waypoint_self, Prod.snd_zero] at h0_y
    obtain ⟨u, hu_Icc, hwalk_u⟩ := hcollide τ hfτ (by linarith [h0_y.1]) (by linarith [h0_y.2])
    have hlast_mem : (pLast.val : ℝ) + (1 - u) ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) := by
      have h1 : (pLast.val : ℝ) + 1 < ((2 + nR + nC : ℕ) : ℝ) := by
        exact_mod_cast (show pLast.val + 1 < 2 + nR + nC by omega)
      exact ⟨by have : (0 : ℝ) ≤ (pLast.val : ℝ) := Nat.cast_nonneg _; linarith [hu_Icc.2],
        by linarith [hu_Icc.1]⟩
    have hτ_mem : τ ∈ Set.Ico (0 : ℝ) (2 + nR + nC : ℕ) := by
      have : (1 : ℝ) < ((2 + nR + nC : ℕ) : ℝ) := by
        exact_mod_cast (show 1 < 2 + nR + nC by omega)
      exact ⟨hτ_Icc.1, by linarith [hτ_Icc.2]⟩
    have hne : (pLast.val : ℝ) + (1 - u) ≠ τ := by
      have : (2 : ℝ) ≤ (pLast.val : ℝ) := by exact_mod_cast hpLast_ge2
      linarith [hτ_Icc.2, hu_Icc.2]
    exact hne (hinj hlast_mem hτ_mem hwalk_u)


/-! ### Section 3: C-Span Block Collapse & Normalized Exact `2 / (n - 1)` Theorem -/

set_option maxHeartbeats 800000 in
-- Fiberwise C-span collapse bijection requires extra heartbeats.
/-- **Normalized General-Cone Dominant-Pair Exact `2 / (n - 1)` Theorem**:
for ANY `nR ≥ 0`, `nC ≥ 1`, dominant axis steps `(a₀, 0)` and `(0, b₀)`, arbitrary `Q₁` steps
`(rx i, ry i)` (`rx i ≥ 0, ry i ≥ 0`) with `a₀ + ∑ rx = 1, b₀ + ∑ ry = 1`, and return steps
`(-c r, -c r)` (`c r > 0, ∑ c = 1`), if `max(1 - a₀, 1 - b₀) ≤ min_r c r`, then
`s.treatProb ≤ 2 / ((2 + nR + nC : ℝ) - 1)`. -/
theorem treatProb_le_norm {nR nC : ℕ} (hnC : 1 ≤ nC)
    (a₀ b₀ : ℝ) (rx ry : Fin nR → ℝ) (c : Fin nC → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hrx : ∀ i, 0 ≤ rx i) (hry : ∀ i, 0 ≤ ry i)
    (hR_nz : ∀ i, rx i ≠ 0 ∨ ry i ≠ 0) (hc : ∀ r, 0 < c r)
    (hsumX : a₀ + ∑ i, rx i = 1) (hsumY : b₀ + ∑ i, ry i = 1)
    (hc_sum : ∑ r, c r = 1)
    (hdomA : ∀ r : Fin nC, 1 - a₀ ≤ c r)
    (hdomB : ∀ r : Fin nC, 1 - b₀ ≤ c r) :
    (normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum).treatProb ≤
      2 / (((2 + nR + nC : ℕ) : ℝ) - 1) := by
  classical
  let N := 2 + nR + nC
  let s := normConeStepList a₀ b₀ rx ry c ha₀ hb₀ hR_nz hc hsumX hsumY hc_sum
  -- Case 1: `nC = 1` (depth 1: `C₀` is separated by `ℓ(x, y) = -(x + y)`).
  by_cases hnC1 : nC = 1
  · have hN3 : 3 ≤ N := by omega
    let ℓ : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun p => -(p.1 + p.2)
        map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add]; ring
        map_smul' := fun r v => by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
    have hchp : s.HasClosedHalfPlane := by
      refine ⟨⟨2 + nR, by omega⟩, ℓ, ?_, fun j hj => ?_⟩
      · have h0 : (2 + nR : ℕ) ≠ 0 := by omega
        have h1 : (2 + nR : ℕ) ≠ 1 := by omega
        have h2 : ¬ 2 + nR < 2 + nR := by omega
        change -((s.steps ⟨2 + nR, by omega⟩).1 + (s.steps ⟨2 + nR, by omega⟩).2) > 0
        simp only [s, normConeStepList, h0, h1, h2, ↓reduceDIte]
        linarith [hc ⟨2 + nR - (2 + nR), by omega⟩]
      · have hjlt : j.val < 2 + nR := by
          have := j.isLt
          have hne : j.val ≠ 2 + nR := fun hv => hj (Fin.ext hv)
          omega
        change -((s.steps j).1 + (s.steps j).2) ≤ 0
        by_cases h0 : j.val = 0
        · simp only [s, normConeStepList, h0, ↓reduceDIte]; linarith
        · by_cases h1 : j.val = 1
          · change -((if h0' : j.val = 0 then (a₀, 0) else if h1' : j.val = 1 then (0, b₀)
              else _).1 + (if h0' : j.val = 0 then (a₀, 0) else if h1' : j.val = 1 then (0, b₀)
              else _).2) ≤ 0
            rw [dite_eq_right h0, dite_eq_left h1]; linarith
          · simp only [s, normConeStepList, h0, h1, hjlt, ↓reduceDIte]
            linarith [hrx ⟨j.val - 2, by omega⟩, hry ⟨j.val - 2, by omega⟩]
    exact s.treatProb_le_of_closedHalfPlane hN3 hchp
  -- Case 2: `2 ≤ nC` (main C-span collapse + ballot argument).
  have hnC2 : 2 ≤ nC := by omega
  have hN4 : 4 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  -- Nonempty `C`-positions for any permutation `π : Equiv.Perm (Fin N)`.
  let Cpos (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
    Finset.univ.filter fun p : Fin N => 2 + nR ≤ (π p).val
  have hCpos_ne : ∀ π : Equiv.Perm (Fin N), (Cpos π).Nonempty := fun π =>
    ⟨π.symm ⟨2 + nR, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [π.apply_symm_apply]⟩⟩
  let pFirst (π : Equiv.Perm (Fin N)) : Fin N := (Cpos π).min' (hCpos_ne π)
  let pLast (π : Equiv.Perm (Fin N)) : Fin N := (Cpos π).max' (hCpos_ne π)
  have hpFirst_mem : ∀ (π : Equiv.Perm (Fin N)), 2 + nR ≤ (π (pFirst π)).val := fun π =>
    (Finset.mem_filter.mp (Finset.min'_mem (Cpos π) (hCpos_ne π))).2
  have hpLast_mem : ∀ (π : Equiv.Perm (Fin N)), 2 + nR ≤ (π (pLast π)).val := fun π =>
    (Finset.mem_filter.mp (Finset.max'_mem (Cpos π) (hCpos_ne π))).2
  have hpFirst_le : ∀ (π : Equiv.Perm (Fin N)) (p : Fin N),
      2 + nR ≤ (π p).val → (pFirst π).val ≤ p.val := fun π p hp =>
    Finset.min'_le (Cpos π) p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hpLast_ge : ∀ (π : Equiv.Perm (Fin N)) (p : Fin N),
      2 + nR ≤ (π p).val → p.val ≤ (pLast π).val := fun π p hp =>
    Finset.le_max' (Cpos π) p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  -- `pFirst π < pLast π` since `2 ≤ nC`.
  have hpFirst_lt_pLast : ∀ (π : Equiv.Perm (Fin N)), (pFirst π).val < (pLast π).val := fun π => by
    have h1 := hpFirst_le π (π.symm ⟨2 + nR, by omega⟩) (by rw [π.apply_symm_apply])
    have h2 := hpLast_ge π (π.symm ⟨2 + nR, by omega⟩) (by rw [π.apply_symm_apply])
    have h3 := hpFirst_le π (π.symm ⟨2 + nR + 1, by omega⟩)
      (by rw [π.apply_symm_apply]; dsimp; omega)
    have h4 := hpLast_ge π (π.symm ⟨2 + nR + 1, by omega⟩)
      (by rw [π.apply_symm_apply]; dsimp; omega)
    have hne : (π.symm ⟨2 + nR, by omega⟩).val ≠ (π.symm ⟨2 + nR + 1, by omega⟩).val :=
      fun h => by
      have := π.symm.injective (Fin.ext h)
      have hv := congrArg Fin.val this; dsimp at hv; omega
    omega
  let Sroot := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
    π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ s.IsSimpleWalk π
  let R1 := Sroot.filter fun π => (π.symm ⟨1, by omega⟩).val < (pFirst π).val
  let R2 := Sroot.filter fun π => (pLast π).val < (π.symm ⟨1, by omega⟩).val
  -- Every `π ∈ Sroot` lies in `R1 ∪ R2` by `not_simple_of_B0_between_C`.
  have hSroot_sub : Sroot ⊆ R1 ∪ R2 := by
    intro π hπ
    obtain ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hπ).2
    have hne1 : (π.symm ⟨1, by omega⟩).val ≠ (pFirst π).val := fun h => by
      have heq : π.symm ⟨1, by omega⟩ = pFirst π := Fin.ext h
      have hC := hpFirst_mem π
      rw [← heq, π.apply_symm_apply] at hC; dsimp at hC; omega
    have hne2 : (π.symm ⟨1, by omega⟩).val ≠ (pLast π).val := fun h => by
      have heq : π.symm ⟨1, by omega⟩ = pLast π := Fin.ext h
      have hC := hpLast_mem π
      rw [← heq, π.apply_symm_apply] at hC; dsimp at hC; omega
    by_cases h1 : (π.symm ⟨1, by omega⟩).val < (pFirst π).val
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hπ, h1⟩)
    · by_cases h2 : (pLast π).val < (π.symm ⟨1, by omega⟩).val
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hπ, h2⟩)
      · exfalso
        exact not_simple_of_B0_between_C hnC2 a₀ b₀ rx ry c ha₀ hb₀ hrx hry hR_nz hc
          hsumX hsumY hc_sum hdomA hdomB π hπ0 (pFirst π) (pLast π)
          (hpFirst_mem π) (hpLast_mem π) (by omega) (by omega) hsimp
  -- Reversal symmetry `π ↦ π * DominantPairThreeRay.revFixZero N` gives `R2.card = R1.card`.
  have hR2_eq_R1 : R2.card = R1.card := by
    refine Finset.card_bij (fun π _ => π * DominantPairThreeRay.revFixZero N) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπS, hord⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hπS).2
      have hπ'_0 : (π * DominantPairThreeRay.revFixZero N) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        rw [Equiv.Perm.mul_apply, DominantPairThreeRay.revFixZero_zero (by omega), hπ0]
      have hπ'_simp : s.IsSimpleWalk (π * DominantPairThreeRay.revFixZero N) :=
        (s.isSimpleWalk_comp_dihedral π (DominantPairThreeRay.revFixZero_mem_dihedral N)).mpr hsimp
      have hrev_symm : ((π * DominantPairThreeRay.revFixZero N).symm ⟨1, by omega⟩).val =
          N - (π.symm ⟨1, by omega⟩).val := by
        have hsq :
            (DominantPairThreeRay.revFixZero N).symm = DominantPairThreeRay.revFixZero N := by
          apply inv_eq_of_mul_eq_one_right; exact DominantPairThreeRay.revFixZero_sq N
        have hsymm : (π * DominantPairThreeRay.revFixZero N).symm ⟨1, by omega⟩ =
            DominantPairThreeRay.revFixZero N (π.symm ⟨1, by omega⟩) := by
          change (π * DominantPairThreeRay.revFixZero N)⁻¹ ⟨1, by omega⟩ = _
          rw [mul_inv_rev, Equiv.Perm.mul_apply,
            show (DominantPairThreeRay.revFixZero N)⁻¹ =
              DominantPairThreeRay.revFixZero N from hsq]
          rfl
        rw [hsymm]
        have hpB_pos : 1 ≤ (π.symm ⟨1, by omega⟩).val := by
          by_contra h0
          have heq : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          have := π.apply_symm_apply ⟨1, by omega⟩
          rw [heq, hπ0] at this; have hv := congrArg Fin.val this; dsimp at hv; omega
        exact DominantPairThreeRay.revFixZero_val_pos (by omega) _ hpB_pos
      have hpF_ge : N - (pLast π).val ≤ (pFirst (π * DominantPairThreeRay.revFixZero N)).val := by
        set q := pFirst (π * DominantPairThreeRay.revFixZero N)
        have hCq : 2 + nR ≤ (π (DominantPairThreeRay.revFixZero N q)).val :=
          hpFirst_mem (π * DominantPairThreeRay.revFixZero N)
        have hq_pos : 1 ≤ q.val := by
          by_contra h0
          have heq : q = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          rw [heq, DominantPairThreeRay.revFixZero_zero (by omega), hπ0] at hCq; dsimp at hCq; omega
        have hle := hpLast_ge π (DominantPairThreeRay.revFixZero N q) hCq
        rw [DominantPairThreeRay.revFixZero_val_pos (by omega) q hq_pos] at hle
        have hqlt := q.isLt; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ'_0, hπ'_simp⟩, ?_⟩
      omega
    · intro _ _ _ _ h; exact mul_right_cancel h
    · intro τ hτ
      obtain ⟨hτS, hord⟩ := Finset.mem_filter.mp hτ
      obtain ⟨hτ0, hsimp⟩ := (Finset.mem_filter.mp hτS).2
      have hτ'_0 : (τ * DominantPairThreeRay.revFixZero N) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        rw [Equiv.Perm.mul_apply, DominantPairThreeRay.revFixZero_zero (by omega), hτ0]
      have hτ'_simp : s.IsSimpleWalk (τ * DominantPairThreeRay.revFixZero N) :=
        (s.isSimpleWalk_comp_dihedral τ (DominantPairThreeRay.revFixZero_mem_dihedral N)).mpr hsimp
      have hrev_symm : ((τ * DominantPairThreeRay.revFixZero N).symm ⟨1, by omega⟩).val =
          N - (τ.symm ⟨1, by omega⟩).val := by
        have hsq :
            (DominantPairThreeRay.revFixZero N).symm = DominantPairThreeRay.revFixZero N := by
          apply inv_eq_of_mul_eq_one_right; exact DominantPairThreeRay.revFixZero_sq N
        have hsymm : (τ * DominantPairThreeRay.revFixZero N).symm ⟨1, by omega⟩ =
            DominantPairThreeRay.revFixZero N (τ.symm ⟨1, by omega⟩) := by
          change (τ * DominantPairThreeRay.revFixZero N)⁻¹ ⟨1, by omega⟩ = _
          rw [mul_inv_rev, Equiv.Perm.mul_apply,
            show (DominantPairThreeRay.revFixZero N)⁻¹ =
              DominantPairThreeRay.revFixZero N from hsq]
          rfl
        rw [hsymm]
        have hpB_pos : 1 ≤ (τ.symm ⟨1, by omega⟩).val := by
          by_contra h0
          have heq : τ.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          have := τ.apply_symm_apply ⟨1, by omega⟩
          rw [heq, hτ0] at this; have hv := congrArg Fin.val this; dsimp at hv; omega
        exact DominantPairThreeRay.revFixZero_val_pos (by omega) _ hpB_pos
      have hpL_le : (pLast (τ * DominantPairThreeRay.revFixZero N)).val ≤ N - (pFirst τ).val := by
        set q := pLast (τ * DominantPairThreeRay.revFixZero N)
        have hCq : 2 + nR ≤ (τ (DominantPairThreeRay.revFixZero N q)).val :=
          hpLast_mem (τ * DominantPairThreeRay.revFixZero N)
        have hq_pos : 1 ≤ q.val := by
          by_contra h0
          have heq : q = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
          rw [heq, DominantPairThreeRay.revFixZero_zero (by omega), hτ0] at hCq; dsimp at hCq; omega
        have hge := hpFirst_le τ (DominantPairThreeRay.revFixZero N q) hCq
        rw [DominantPairThreeRay.revFixZero_val_pos (by omega) q hq_pos] at hge
        have hqlt := q.isLt; omega
      refine ⟨τ * DominantPairThreeRay.revFixZero N,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ'_0, hτ'_simp⟩, ?_⟩, ?_⟩
      · omega
      · rw [mul_assoc, DominantPairThreeRay.revFixZero_sq, mul_one]
  -- Core C-span collapse bound: `R1.card ≤ (N - 2).factorial`.
  have hR1_le : R1.card ≤ (N - 2).factorial := by
    -- C-span list of any permutation `π : Equiv.Perm (Fin N)`: `[π(pFirst), ..., π(pLast)]`.
    let spanList (π : Equiv.Perm (Fin N)) : List (Fin N) :=
      List.ofFn fun t : Fin ((pLast π).val - (pFirst π).val + 1) =>
        π ⟨(pFirst π).val + t.val, by have := (pLast π).isLt; omega⟩
    let Sigs : Finset (List (Fin N)) := R1.image spanList
    have hR1_sum : R1.card = ∑ L ∈ Sigs, (R1.filter fun π => spanList π = L).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π
        simp only [Sigs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun h => ⟨spanList π, ⟨π, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro L₁ _ L₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    -- Universe `U'` of `N - 2` steps excluding `A₀ = 0` and `B₀ = nA`.
    let U' := {x : Fin N // x.val ≠ 0 ∧ x.val ≠ 1}
    have hU'_card : Fintype.card U' = N - 2 := by
      have hflt : (Finset.univ.filter fun x : Fin N => x.val ≠ 0 ∧ x.val ≠ 1).card = N - 2 := by
        have hcompl : (Finset.univ.filter fun x : Fin N => x.val ≠ 0 ∧ x.val ≠ 1) =
            (Finset.univ.erase (⟨0, by omega⟩ : Fin N)).erase ⟨1, by omega⟩ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Fin.ext_iff]
          change x.val ≠ 0 ∧ x.val ≠ 1 ↔ x.val ≠ 1 ∧ x.val ≠ 0 ∧ True
          tauto
        rw [hcompl, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        · omega
        · exact Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega,
            Finset.mem_univ _⟩
      simpa [U', Fintype.card_subtype] using hflt
    -- For each `τ : Equiv.Perm U'`, define its C-span list in `List (Fin N)`.
    let eU : Fin (N - 2) ≃ U' := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hU'_card])
    let CposU (τ : Equiv.Perm (Fin (N - 2))) : Finset (Fin (N - 2)) :=
      Finset.univ.filter fun p : Fin (N - 2) => 2 + nR ≤ (eU (τ p)).val.val
    have hCposU_ne : ∀ τ : Equiv.Perm (Fin (N - 2)), (CposU τ).Nonempty := fun τ => by
      let c0 : U' := ⟨⟨2 + nR, by omega⟩, by dsimp; omega, by dsimp; omega⟩
      refine ⟨τ.symm (eU.symm c0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [τ.apply_symm_apply, eU.apply_symm_apply]
    let spanListU (τ : Equiv.Perm (Fin (N - 2))) : List (Fin N) :=
      let f := (CposU τ).min' (hCposU_ne τ)
      let l := (CposU τ).max' (hCposU_ne τ)
      List.ofFn fun t : Fin (l.val - f.val + 1) =>
        (eU (τ ⟨f.val + t.val, by have := l.isLt; omega⟩)).val
    -- For each `L ∈ Sigs`, prove `(R1.filter (spanList · = L)).card ≤ (Q_L).card` via `(k + 1)!`.
    have hfiber : ∀ L ∈ Sigs,
        (R1.filter fun π => spanList π = L).card ≤
          (Finset.univ.filter fun τ : Equiv.Perm (Fin (N - 2)) => spanListU τ = L).card := by
      intro L hL
      obtain ⟨π₀, hπ₀_R1, rfl⟩ := Finset.mem_image.mp hL
      set L0 := spanList π₀
      set r := L0.length
      have hr_eq : r = (pLast π₀).val - (pFirst π₀).val + 1 := by simp [r, L0, spanList]
      have hπ₀_S := (Finset.mem_filter.mp hπ₀_R1).1
      have hπ₀_0 := (Finset.mem_filter.mp hπ₀_S).2.1
      have hπ₀_ord := (Finset.mem_filter.mp hπ₀_R1).2
      have hL0_nodup : L0.Nodup := by
        rw [List.nodup_ofFn]
        intro a b hab
        have := congrArg Fin.val (π₀.injective hab)
        dsimp at this; exact Fin.ext (by omega)
      have hfl₀ := hpFirst_lt_pLast π₀
      have hL0_mem_iff : ∀ x : Fin N, x ∈ L0 ↔
          (pFirst π₀).val ≤ (π₀.symm x).val ∧ (π₀.symm x).val ≤ (pLast π₀).val := by
        intro x
        simp only [L0, spanList, List.mem_ofFn]
        constructor
        · rintro ⟨t, rfl⟩
          rw [π₀.symm_apply_apply]; dsimp; have := t.isLt; omega
        · rintro ⟨h1, h2⟩
          refine ⟨⟨(π₀.symm x).val - (pFirst π₀).val, by omega⟩, ?_⟩
          have : (⟨(pFirst π₀).val + ((π₀.symm x).val - (pFirst π₀).val), by
              have := (pLast π₀).isLt; omega⟩ : Fin N) = π₀.symm x :=
            Fin.ext (by dsimp; omega)
          rw [this, π₀.apply_symm_apply]
      have hL0_no0 : (⟨0, by omega⟩ : Fin N) ∉ L0 := by
        rw [hL0_mem_iff]; intro ⟨h1, _⟩
        have h0 : π₀.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          apply π₀.injective; rw [π₀.apply_symm_apply, hπ₀_0]
        rw [h0] at h1; dsimp at h1; omega
      have hL0_noB : (⟨1, by omega⟩ : Fin N) ∉ L0 := by
        rw [hL0_mem_iff]; intro ⟨h1, _⟩; omega
      have hL0_allC : ∀ x : Fin N, 2 + nR ≤ x.val → x ∈ L0 := fun x hx => by
        rw [hL0_mem_iff]
        have h1 := hpFirst_le π₀ (π₀.symm x) (by rw [π₀.apply_symm_apply]; exact hx)
        have h2 := hpLast_ge π₀ (π₀.symm x) (by rw [π₀.apply_symm_apply]; exact hx)
        exact ⟨h1, h2⟩
      have hL0_ends : ∀ (h0 : 0 < L0.length),
          2 + nR ≤ (L0[0]'h0).val ∧ 2 + nR ≤ (L0[L0.length - 1]'(by omega)).val := by
        intro _
        constructor
        · simp only [L0, spanList, List.getElem_ofFn, add_zero, Fin.eta]
          exact hpFirst_mem π₀
        · simp only [L0, spanList, List.getElem_ofFn, List.length_ofFn]
          have : (⟨(pFirst π₀).val + ((pLast π₀).val - (pFirst π₀).val + 1 - 1), by
              have := (pLast π₀).isLt; omega⟩ : Fin N) = pLast π₀ := Fin.ext (by dsimp; omega)
          rw [this]; exact hpLast_mem π₀
      -- Outside elements `S_out = {x ∈ U' | x ∉ L0}`, size `k`.
      let S_out : Finset (Fin N) := Finset.univ.filter fun x : Fin N =>
        x.val ≠ 0 ∧ x.val ≠ 1 ∧ x ∉ L0
      let k := S_out.card
      have hk_add : k + r = N - 2 := by
        have hdisj : Disjoint S_out L0.toFinset := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_filter.mp hx1).2.2.2 (List.mem_toFinset.mp hx2)
        have hunion : S_out ∪ L0.toFinset =
            Finset.univ.filter (fun x : Fin N => x.val ≠ 0 ∧ x.val ≠ 1) := by
          ext x
          simp only [S_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset]
          constructor
          · rintro (⟨h1, h2, _⟩ | hxL)
            · exact ⟨h1, h2⟩
            · exact ⟨fun h => hL0_no0 ((Fin.ext h : x = ⟨0, by omega⟩) ▸ hxL),
                fun h => hL0_noB ((Fin.ext h : x = ⟨1, by omega⟩) ▸ hxL)⟩
          · rintro ⟨h1, h2⟩
            by_cases hxL : x ∈ L0
            · exact Or.inr hxL
            · exact Or.inl ⟨h1, h2, hxL⟩
        have hcard_L : L0.toFinset.card = r := List.toFinset_card_of_nodup hL0_nodup
        have hcard_U' :
            (Finset.univ.filter fun x : Fin N => x.val ≠ 0 ∧ x.val ≠ 1).card = N - 2 := by
          simpa [U', Fintype.card_subtype] using hU'_card
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, hcard_L, hcard_U'] at this
        exact this.symm
      let eOut : Fin k ≃ {x : Fin N // x ∈ S_out} :=
        Fintype.equivOfCardEq (by simp [k, Fintype.card_subtype])
      let w : Fin k → ℝ := fun j => (s.steps (eOut j).val).1 - (s.steps (eOut j).val).2
      -- Step A: Upper bound `(R1.filter (spanList · = L0)).card ≤ (k + 1)!`
      -- via `DominantPairThreeRay.card_ballotCollapseEvent_le`.
      have hupper : (R1.filter fun π => spanList π = L0).card ≤ (k + 1).factorial := by
        -- Build an injection from `R1.filter (spanList · = L0)` into
        -- `Finset.univ.filter (DominantPairThreeRay.BallotCollapseEvent w)`.
        have hcol : ∀ π ∈ R1.filter (fun π => spanList π = L0),
            ∃ ρ : Equiv.Perm (Fin (k + 2)), DominantPairThreeRay.BallotCollapseEvent w ρ ∧
              (∀ i : Fin (k + 2),
                if h1 : i.val < (pFirst π).val - 1 then
                  if hB : π ⟨i.val + 1, by omega⟩ = ⟨1, by omega⟩ then ρ i = 0
                  else ∃ hmem : π ⟨i.val + 1, by omega⟩ ∈ S_out,
                    ρ i = ⟨(eOut.symm ⟨π ⟨i.val + 1, by omega⟩, hmem⟩).val + 2, by omega⟩
                else if h2 : i.val = (pFirst π).val - 1 then ρ i = 1
                else ∃ hmem : π ⟨i.val + r, by omega⟩ ∈ S_out,
                  ρ i = ⟨(eOut.symm ⟨π ⟨i.val + r, by omega⟩, hmem⟩).val + 2, by omega⟩) := by
          intro π hπ
          obtain ⟨hπR1, hspan⟩ := Finset.mem_filter.mp hπ
          obtain ⟨hπS, hord⟩ := Finset.mem_filter.mp hπR1
          obtain ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hπS).2
          have hr_π : (pLast π).val - (pFirst π).val + 1 = r := by
            have := congrArg List.length hspan
            simpa [spanList, r] using this
          have hpB_pos : 1 ≤ (π.symm ⟨1, by omega⟩).val := by
            by_contra h0
            have heq : π.symm ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
            have := π.apply_symm_apply ⟨1, by omega⟩
            rw [heq, hπ0] at this; have hv := congrArg Fin.val this; dsimp at hv; omega
          have hpF_ge2 : 2 ≤ (pFirst π).val := by omega
          have hfl_π := hpFirst_lt_pLast π
          have hpL_eq : (pLast π).val = (pFirst π).val + r - 1 := by omega
          have hmem_L0 :
              ∀ p : Fin N, π p ∈ L0 ↔ (pFirst π).val ≤ p.val ∧ p.val ≤ (pLast π).val := by
            intro p
            rw [← hspan]
            simp only [spanList, List.mem_ofFn]
            constructor
            · rintro ⟨t, ht⟩
              have hp := congrArg Fin.val (π.injective ht)
              dsimp at hp; have := t.isLt; omega
            · rintro ⟨h1, h2⟩
              refine ⟨⟨p.val - (pFirst π).val, by omega⟩, ?_⟩
              congr 1; exact Fin.ext (by dsimp; omega)
          let idxMap : Fin (k + 2) → Fin N := fun i =>
            if i.val < (pFirst π).val - 1 then ⟨i.val + 1, by omega⟩
            else if i.val = (pFirst π).val - 1 then pFirst π
            else ⟨i.val + r, by omega⟩
          let ρFun : Fin (k + 2) → Fin (k + 2) := fun i =>
            if h1 : i.val < (pFirst π).val - 1 then
              let x := π ⟨i.val + 1, by omega⟩
              if hB : x = ⟨1, by omega⟩ then 0
              else
                have hxS : x ∈ S_out := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
                  · intro h0
                    have := π.injective (Fin.ext h0 |>.trans hπ0.symm)
                    have hv := congrArg Fin.val this; dsimp at hv; omega
                  · intro hBv; exact hB (Fin.ext hBv)
                  · rw [hmem_L0]; dsimp; omega
                ⟨(eOut.symm ⟨x, hxS⟩).val + 2, by omega⟩
            else if h2 : i.val = (pFirst π).val - 1 then 1
            else
              let x := π ⟨i.val + r, by omega⟩
              have hxS : x ∈ S_out := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
                · intro h0
                  have := π.injective (Fin.ext h0 |>.trans hπ0.symm)
                  have hv := congrArg Fin.val this; dsimp at hv; omega
                · intro hBv
                  have := π.injective ((Fin.ext hBv : x = ⟨1, by omega⟩).trans
                    (π.apply_symm_apply _).symm)
                  have hv := congrArg Fin.val this; dsimp at hv; omega
                · rw [hmem_L0]; dsimp; omega
              ⟨(eOut.symm ⟨x, hxS⟩).val + 2, by omega⟩
          have hρ_inj : Function.Injective ρFun := by
            intro a b hab
            dsimp only [ρFun] at hab
            by_cases ha1 : a.val < (pFirst π).val - 1 <;>
              by_cases hb1 : b.val < (pFirst π).val - 1
            · simp only [ha1, hb1, ↓reduceDIte] at hab
              by_cases haB : π ⟨a.val + 1, by omega⟩ = ⟨1, by omega⟩ <;>
                by_cases hbB : π ⟨b.val + 1, by omega⟩ = ⟨1, by omega⟩
              · have := congrArg Fin.val (π.injective (haB.trans hbB.symm))
                dsimp at this; exact Fin.ext (by omega)
              · simp only [haB, hbB, ↓reduceDIte] at hab
                have hv := congrArg Fin.val hab; dsimp at hv; omega
              · simp only [haB, hbB, ↓reduceDIte] at hab
                have hv := congrArg Fin.val hab; dsimp at hv; omega
              · simp only [haB, hbB, ↓reduceDIte] at hab
                have hv := congrArg Fin.val hab; dsimp at hv
                have heq : eOut.symm ⟨π ⟨a.val + 1, by omega⟩, _⟩ =
                    eOut.symm ⟨π ⟨b.val + 1, by omega⟩, _⟩ := Fin.ext (by omega)
                have hπeq : π ⟨a.val + 1, by omega⟩ = π ⟨b.val + 1, by omega⟩ :=
                  congrArg Subtype.val (eOut.symm.injective heq)
                have := congrArg Fin.val (π.injective hπeq); dsimp at this; exact Fin.ext (by omega)
            · by_cases hb2 : b.val = (pFirst π).val - 1
              · rw [dite_eq_left ha1, dite_eq_right hb1, dite_eq_left hb2] at hab
                have h1v : (1 : Fin (k + 2)).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
                by_cases haB : π ⟨a.val + 1, by omega⟩ = ⟨1, by omega⟩
                · rw [dite_eq_left haB] at hab
                  have hv := congrArg Fin.val hab; rw [h1v] at hv; dsimp at hv; omega
                · rw [dite_eq_right haB] at hab
                  have hv := congrArg Fin.val hab; rw [h1v] at hv; dsimp at hv; omega
              · rw [dite_eq_left ha1, dite_eq_right hb1, dite_eq_right hb2] at hab
                by_cases haB : π ⟨a.val + 1, by omega⟩ = ⟨1, by omega⟩
                · rw [dite_eq_left haB] at hab
                  have hv := congrArg Fin.val hab; dsimp at hv; omega
                · rw [dite_eq_right haB] at hab
                  have hv := congrArg Fin.val hab; dsimp at hv
                  have heq : eOut.symm ⟨π ⟨a.val + 1, by omega⟩, _⟩ =
                      eOut.symm ⟨π ⟨b.val + r, by omega⟩, _⟩ := Fin.ext (by omega)
                  have hπeq := congrArg Subtype.val (eOut.symm.injective heq)
                  have := congrArg Fin.val (π.injective hπeq); dsimp at this; omega
            · by_cases ha2 : a.val = (pFirst π).val - 1
              · rw [dite_eq_right ha1, dite_eq_left ha2, dite_eq_left hb1] at hab
                have h1v : (1 : Fin (k + 2)).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
                by_cases hbB : π ⟨b.val + 1, by omega⟩ = ⟨1, by omega⟩
                · rw [dite_eq_left hbB] at hab
                  have hv := congrArg Fin.val hab; rw [h1v] at hv; dsimp at hv; omega
                · rw [dite_eq_right hbB] at hab
                  have hv := congrArg Fin.val hab; rw [h1v] at hv; dsimp at hv; omega
              · rw [dite_eq_right ha1, dite_eq_right ha2, dite_eq_left hb1] at hab
                by_cases hbB : π ⟨b.val + 1, by omega⟩ = ⟨1, by omega⟩
                · rw [dite_eq_left hbB] at hab
                  have hv := congrArg Fin.val hab; dsimp at hv; omega
                · rw [dite_eq_right hbB] at hab
                  have hv := congrArg Fin.val hab; dsimp at hv
                  have heq : eOut.symm ⟨π ⟨a.val + r, by omega⟩, _⟩ =
                      eOut.symm ⟨π ⟨b.val + 1, by omega⟩, _⟩ := Fin.ext (by omega)
                  have hπeq := congrArg Subtype.val (eOut.symm.injective heq)
                  have := congrArg Fin.val (π.injective hπeq); dsimp at this; omega
            · by_cases ha2 : a.val = (pFirst π).val - 1 <;>
                by_cases hb2 : b.val = (pFirst π).val - 1
              · exact Fin.ext (by omega)
              · rw [dite_eq_right ha1, dite_eq_left ha2,
                  dite_eq_right hb1, dite_eq_right hb2] at hab
                have hv := congrArg Fin.val hab
                have h1v : (1 : Fin (k + 2)).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
                rw [h1v] at hv; dsimp at hv; omega
              · rw [dite_eq_right ha1, dite_eq_right ha2,
                  dite_eq_right hb1, dite_eq_left hb2] at hab
                have hv := congrArg Fin.val hab
                have h1v : (1 : Fin (k + 2)).val = 1 := by
                  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
                rw [h1v] at hv; dsimp at hv; omega
              · rw [dite_eq_right ha1, dite_eq_right ha2,
                  dite_eq_right hb1, dite_eq_right hb2] at hab
                have hv := congrArg Fin.val hab; dsimp at hv
                have heq : eOut.symm ⟨π ⟨a.val + r, by omega⟩, _⟩ =
                    eOut.symm ⟨π ⟨b.val + r, by omega⟩, _⟩ := Fin.ext (by omega)
                have hπeq := congrArg Subtype.val (eOut.symm.injective heq)
                have := congrArg Fin.val (π.injective hπeq); dsimp at this; exact Fin.ext (by omega)
          let ρ : Equiv.Perm (Fin (k + 2)) :=
            Equiv.ofBijective ρFun (Finite.injective_iff_bijective.mp hρ_inj)
          have hρ_pB : ρ.symm 0 = ⟨(π.symm ⟨1, by omega⟩).val - 1, by omega⟩ := by
            apply ρ.injective
            rw [ρ.apply_symm_apply]
            change (0 : Fin (k + 2)) = ρFun ⟨(π.symm ⟨1, by omega⟩).val - 1, by omega⟩
            have hlt1 : (π.symm ⟨1, by omega⟩).val - 1 < (pFirst π).val - 1 := by omega
            have hB : π ⟨(π.symm ⟨1, by omega⟩).val - 1 + 1, by omega⟩ = ⟨1, by omega⟩ := by
              have : (⟨(π.symm ⟨1, by omega⟩).val - 1 + 1, by omega⟩ : Fin N) =
                  π.symm ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, π.apply_symm_apply]
            simp only [ρFun, hlt1, hB, ↓reduceDIte]
          have hρ_pC : ρ.symm 1 = ⟨(pFirst π).val - 1, by omega⟩ := by
            apply ρ.injective
            rw [ρ.apply_symm_apply]
            change (1 : Fin (k + 2)) = ρFun ⟨(pFirst π).val - 1, by omega⟩
            have h1 : ¬ (pFirst π).val - 1 < (pFirst π).val - 1 := by omega
            simp only [ρFun, h1, ↓reduceDIte]
          have hρ_ballot : DominantPairThreeRay.BallotCollapseEvent w ρ := by
            refine ⟨by rw [hρ_pB, hρ_pC]; dsimp; omega, ?_, ?_⟩
            · intro t ht1 ht2
              rw [hρ_pB] at ht1
              rw [hρ_pC] at ht2 ⊢
              dsimp at ht1 ht2 ⊢
              have hnoC :
                  ∀ i : Fin N, i.val < (pFirst π).val → (π i).val < 2 + nR := fun i hi => by
                by_contra hge; push Not at hge
                have := hpFirst_le π i hge; omega
              have hb1 := ballot1_of_simple hnC2 a₀ b₀ rx ry c ha₀ hb₀ hrx hry hR_nz hc
                hsumX hsumY hc_sum hdomA hdomB π hπ0 hsimp (pFirst π) (hpFirst_mem π) hnoC hord
                (t + 1) (by omega) (by omega)
              convert hb1 using 1
              refine Finset.sum_bij (fun i hi => (⟨i.val + 1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
              · intro i hi
                have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
              · intro _ _ _ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro j hj
                have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
                exact ⟨⟨j.val - 1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi
                have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
                have hlt1 : i.val < (pFirst π).val - 1 := by omega
                have hneB : π ⟨i.val + 1, by omega⟩ ≠ ⟨1, by omega⟩ := fun h => by
                  have := congrArg Fin.val (π.injective (h.trans (π.apply_symm_apply _).symm))
                  dsimp at this; omega
                change (if h : 2 ≤ (ρFun i).val then w ⟨(ρFun i).val - 2, by omega⟩ else 0) = _
                simp only [ρFun, hlt1, hneB, ↓reduceDIte]
                rw [dite_eq_left (Nat.le_add_left 2 _)]
                simp only [w, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]; rfl
            · intro t ht1 ht2
              rw [hρ_pC] at ht1 ⊢
              dsimp at ht1 ⊢
              have hnoC : ∀ i : Fin N, (pLast π).val < i.val → (π i).val < 2 + nR := fun i hi => by
                by_contra hge; push Not at hge
                have := hpLast_ge π i hge; omega
              have hpLast_ge2 : 2 ≤ (pLast π).val := by have := hpFirst_lt_pLast π; omega
              have hordL : (π.symm ⟨1, by omega⟩).val < (pLast π).val := by
                have := hpFirst_lt_pLast π; omega
              have hb2 := ballot2_of_simple hnC2 a₀ b₀ rx ry c ha₀ hb₀ hrx hry hR_nz hc
                hsumX hsumY hc_sum hdomA hdomB π hπ0 hsimp (pLast π) (hpLast_mem π) hnoC
                hpLast_ge2 hordL (t + r) (by omega) (by omega)
              convert hb2 using 1
              refine Finset.sum_bij (fun i hi => (⟨i.val + r, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
              · intro i hi
                have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
              · intro _ _ _ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro j hj
                have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
                exact ⟨⟨j.val - r, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi
                have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
                have hn1 : ¬ i.val < (pFirst π).val - 1 := by omega
                have hn2 : i.val ≠ (pFirst π).val - 1 := by omega
                change (if h : 2 ≤ (ρFun i).val then w ⟨(ρFun i).val - 2, by omega⟩ else 0) = _
                simp only [ρFun, hn1, hn2, ↓reduceDIte]
                rw [dite_eq_left (Nat.le_add_left 2 _)]
                simp only [w, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]; rfl
          refine ⟨ρ, hρ_ballot, fun i => ?_⟩
          by_cases h1 : i.val < (pFirst π).val - 1
          · simp only [h1, ↓reduceDIte]
            by_cases hB : π ⟨i.val + 1, by omega⟩ = ⟨1, by omega⟩
            · simp only [hB, ↓reduceDIte]
              change ρFun i = 0; simp [ρFun, h1, hB]
            · simp only [hB, ↓reduceDIte]
              have hxS : π ⟨i.val + 1, by omega⟩ ∈ S_out := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
                · intro h0
                  have := congrArg Fin.val (π.injective (Fin.ext h0 |>.trans hπ0.symm))
                  dsimp at this; omega
                · intro hBv; exact hB (Fin.ext hBv)
                · rw [hmem_L0]; dsimp; omega
              refine ⟨hxS, ?_⟩
              change ρFun i = _; simp only [ρFun, h1, hB, ↓reduceDIte]
          · by_cases h2 : i.val = (pFirst π).val - 1
            · rw [dite_eq_right h1, dite_eq_left h2]
              change ρFun i = 1; simp [ρFun, h2]
            · rw [dite_eq_right h1, dite_eq_right h2]
              have hxS : π ⟨i.val + r, by omega⟩ ∈ S_out := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
                · intro h0
                  have := congrArg Fin.val (π.injective (Fin.ext h0 |>.trans hπ0.symm))
                  dsimp at this; omega
                · intro hBv
                  have := congrArg Fin.val (π.injective
                    ((Fin.ext hBv : π ⟨i.val + r, by omega⟩ = ⟨1, by omega⟩).trans
                      (π.apply_symm_apply _).symm))
                  dsimp at this; omega
                · rw [hmem_L0]; dsimp; omega
              refine ⟨hxS, ?_⟩
              change ρFun i = _; simp only [ρFun, h1, h2, ↓reduceDIte]
        choose ρOf hρOf_bal hρOf_spec using hcol
        have hρOf_inj : ∀ π₁ (h₁ : π₁ ∈ R1.filter (fun π => spanList π = L0))
            π₂ (h₂ : π₂ ∈ R1.filter (fun π => spanList π = L0)),
            ρOf π₁ h₁ = ρOf π₂ h₂ → π₁ = π₂ := by
          intro π₁ h₁ π₂ h₂ heq
          have hπ₁_0 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1 |> Finset.mem_filter.mp |>.2.1
          have hπ₂_0 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 |> Finset.mem_filter.mp |>.2.1
          have hspan₁ := (Finset.mem_filter.mp h₁).2
          have hspan₂ := (Finset.mem_filter.mp h₂).2
          have hr₁ : (pLast π₁).val - (pFirst π₁).val + 1 = r := by
            have := congrArg List.length hspan₁; simpa [spanList, r] using this
          have hr₂ : (pLast π₂).val - (pFirst π₂).val + 1 = r := by
            have := congrArg List.length hspan₂; simpa [spanList, r] using this
          -- `pFirst π₁ = pFirst π₂` since `(ρOf π).symm 1 = pFirst π - 1`.
          have hpF_eq : (pFirst π₁).val = (pFirst π₂).val := by
            have h1_val : ρOf π₁ h₁ ⟨(pFirst π₁).val - 1, by omega⟩ = 1 := by
              have hs := hρOf_spec π₁ h₁ ⟨(pFirst π₁).val - 1, by omega⟩
              have ha : ¬ (pFirst π₁).val - 1 < (pFirst π₁).val - 1 := by omega
              simpa [ha] using hs
            have h2_val : ρOf π₂ h₂ ⟨(pFirst π₂).val - 1, by omega⟩ = 1 := by
              have hs := hρOf_spec π₂ h₂ ⟨(pFirst π₂).val - 1, by omega⟩
              have ha : ¬ (pFirst π₂).val - 1 < (pFirst π₂).val - 1 := by omega
              simpa [ha] using hs
            rw [heq] at h1_val
            have := congrArg Fin.val ((ρOf π₂ h₂).injective (h1_val.trans h2_val.symm))
            dsimp at this
            have hpF₁_ge : 1 ≤ (pFirst π₁).val := by
              by_contra h0; have he : pFirst π₁ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
              have hC := hpFirst_mem π₁; rw [he, hπ₁_0] at hC; dsimp at hC; omega
            have hpF₂_ge : 1 ≤ (pFirst π₂).val := by
              by_contra h0; have he : pFirst π₂ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
              have hC := hpFirst_mem π₂; rw [he, hπ₂_0] at hC; dsimp at hC; omega
            omega
          ext j
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hj, hπ₁_0, hπ₂_0]
          · by_cases hj1 : j.val < (pFirst π₁).val
            · let i : Fin (k + 2) := ⟨j.val - 1, by omega⟩
              have hi1 : i.val < (pFirst π₁).val - 1 := by dsimp [i]; omega
              have hi2 : i.val < (pFirst π₂).val - 1 := by dsimp [i]; omega
              have hs1 := hρOf_spec π₁ h₁ i
              have hs2 := hρOf_spec π₂ h₂ i
              simp only [hi1, ↓reduceDIte] at hs1
              simp only [hi2, ↓reduceDIte] at hs2
              have hji : (⟨i.val + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [i]; omega)
              rw [← hji]
              by_cases hB1 : π₁ ⟨i.val + 1, by omega⟩ = ⟨1, by omega⟩ <;>
                by_cases hB2 : π₂ ⟨i.val + 1, by omega⟩ = ⟨1, by omega⟩
              · rw [hB1, hB2]
              · simp only [hB1, ↓reduceDIte] at hs1
                simp only [hB2, ↓reduceDIte] at hs2
                obtain ⟨_, h2v⟩ := hs2
                rw [heq, h2v] at hs1
                have hv := congrArg Fin.val hs1; dsimp at hv; omega
              · simp only [hB1, ↓reduceDIte] at hs1
                simp only [hB2, ↓reduceDIte] at hs2
                obtain ⟨_, h1v⟩ := hs1
                rw [heq, hs2] at h1v
                have hv := congrArg Fin.val h1v; dsimp at hv; omega
              · simp only [hB1, ↓reduceDIte] at hs1
                simp only [hB2, ↓reduceDIte] at hs2
                obtain ⟨hm1, h1v⟩ := hs1
                obtain ⟨hm2, h2v⟩ := hs2
                rw [heq, h2v] at h1v
                have hv := congrArg Fin.val h1v; dsimp at hv
                have heq' : eOut.symm ⟨π₁ ⟨i.val + 1, by omega⟩, hm1⟩ =
                    eOut.symm ⟨π₂ ⟨i.val + 1, by omega⟩, hm2⟩ := Fin.ext (by omega)
                exact congrArg (fun x : {x : Fin N // x ∈ S_out} => x.val.val)
                  (eOut.symm.injective heq')
            · by_cases hj2 : j.val ≤ (pLast π₁).val
              · have htlt : j.val - (pFirst π₁).val < L0.length := by omega
                have hg1 : L0[j.val - (pFirst π₁).val]'htlt = π₁ j := by
                  have h' := congrArg (fun l : List (Fin N) => l[j.val - (pFirst π₁).val]?) hspan₁
                  have hl1 : j.val - (pFirst π₁).val < (spanList π₁).length := by
                    rw [hspan₁]; exact htlt
                  simp only [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem htlt,
                    Option.some.injEq] at h'
                  rw [← h']
                  simp only [spanList, List.getElem_ofFn]
                  congr 1; exact Fin.ext (by dsimp; omega)
                have hg2 : L0[j.val - (pFirst π₁).val]'htlt = π₂ j := by
                  have h' := congrArg (fun l : List (Fin N) => l[j.val - (pFirst π₁).val]?) hspan₂
                  have hl2 : j.val - (pFirst π₁).val < (spanList π₂).length := by
                    rw [hspan₂]; exact htlt
                  simp only [List.getElem?_eq_getElem hl2, List.getElem?_eq_getElem htlt,
                    Option.some.injEq] at h'
                  rw [← h']
                  simp only [spanList, List.getElem_ofFn]
                  congr 1; exact Fin.ext (by dsimp; omega)
                exact congrArg Fin.val (hg1.symm.trans hg2)
              · have hfl₁ := hpFirst_lt_pLast π₁
                have hfl₂ := hpFirst_lt_pLast π₂
                have hr₁ : (pLast π₁).val - (pFirst π₁).val + 1 = r := by
                  simpa [spanList, r] using congrArg List.length hspan₁
                have hr₂ : (pLast π₂).val - (pFirst π₂).val + 1 = r := by
                  simpa [spanList, r] using congrArg List.length hspan₂
                let i : Fin (k + 2) := ⟨j.val - r, by omega⟩
                have hi_val : i.val = j.val - r := rfl
                have hpF₁_ge : 1 ≤ (pFirst π₁).val := by
                  by_contra h0
                  have he : pFirst π₁ = ⟨0, by omega⟩ := Fin.ext (by change _ = 0; omega)
                  have hC := hpFirst_mem π₁; rw [he, hπ₁_0] at hC; dsimp at hC; omega
                have hi1a : ¬ i.val < (pFirst π₁).val - 1 := by omega
                have hi1b : i.val ≠ (pFirst π₁).val - 1 := by omega
                have hi2a : ¬ i.val < (pFirst π₂).val - 1 := by omega
                have hi2b : i.val ≠ (pFirst π₂).val - 1 := by omega
                have hs1 := hρOf_spec π₁ h₁ i
                have hs2 := hρOf_spec π₂ h₂ i
                simp only [hi1a, hi1b, ↓reduceDIte] at hs1
                simp only [hi2a, hi2b, ↓reduceDIte] at hs2
                have hji : (⟨i.val + r, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [i]; omega)
                rw [← hji]
                obtain ⟨hm1, h1v⟩ := hs1
                obtain ⟨hm2, h2v⟩ := hs2
                rw [heq, h2v] at h1v
                have hv := congrArg Fin.val h1v; dsimp at hv
                have heq' : eOut.symm ⟨π₁ ⟨i.val + r, by omega⟩, hm1⟩ =
                    eOut.symm ⟨π₂ ⟨i.val + r, by omega⟩, hm2⟩ := Fin.ext (by omega)
                exact congrArg (fun x : {x : Fin N // x ∈ S_out} => x.val.val)
                  (eOut.symm.injective heq')
        have hcard_le : (R1.filter fun π => spanList π = L0).card ≤
            (Finset.univ.filter (DominantPairThreeRay.BallotCollapseEvent w)).card := by
          refine Finset.card_le_card_of_injOn
            (fun π => if h : π ∈ R1.filter (fun π => spanList π = L0) then ρOf π h else 1) ?_ ?_
          · intro π hπ
            have hπ' : π ∈ R1.filter (fun π => spanList π = L0) := Finset.mem_coe.mp hπ
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only
            rw [dite_eq_left hπ']
            exact hρOf_bal π hπ'
          · intro π₁ h₁ π₂ h₂ heq
            simp only [Finset.mem_coe] at h₁ h₂
            simp only [dite_eq_left h₁, dite_eq_left h₂] at heq
            exact hρOf_inj π₁ h₁ π₂ h₂ heq
        exact hcard_le.trans (DominantPairThreeRay.card_ballotCollapseEvent_le w)
      -- Step B: Lower bound `(k + 1)! ≤ (Finset.univ.filter (spanListU · = L0)).card`
      -- by expanding `0` in `σ : Perm (Fin (k + 1))` into the contiguous block `L0`.
      have hlower : (k + 1).factorial ≤
          (Finset.univ.filter fun τ : Equiv.Perm (Fin (N - 2)) => spanListU τ = L0).card := by
        have hL0_pos : 0 < r := by omega
        -- Expand `σ : Perm (Fin (k + 1))` into a permutation of `Fin (N - 2)`.
        have hexp : ∀ σ : Equiv.Perm (Fin (k + 1)),
            ∃ τ : Equiv.Perm (Fin (N - 2)), spanListU τ = L0 ∧
              (∀ j : Fin (N - 2),
                if h1 : j.val < (σ.symm 0).val then
                  (eU (τ j)).val = (eOut ⟨(σ ⟨j.val, by omega⟩).val - 1, by
                    have hne : σ ⟨j.val, by omega⟩ ≠ 0 := fun h => by
                      have := congrArg Fin.val (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
                      dsimp at this; omega
                    have hv := (σ ⟨j.val, by omega⟩).isLt
                    have hnv : (σ ⟨j.val, by omega⟩).val ≠ 0 := fun h => hne (Fin.ext h)
                    omega⟩).val
                else if h2 : j.val < (σ.symm 0).val + r then
                  (eU (τ j)).val = L0[j.val - (σ.symm 0).val]'(by omega)
                else
                  (eU (τ j)).val = (eOut ⟨(σ ⟨j.val + 1 - r, by omega⟩).val - 1, by
                    have hne : σ ⟨j.val + 1 - r, by omega⟩ ≠ 0 := fun h => by
                      have := congrArg Fin.val (σ.injective (h.trans (σ.apply_symm_apply 0).symm))
                      dsimp at this; omega
                    have hv := (σ ⟨j.val + 1 - r, by omega⟩).isLt
                    have hnv : (σ ⟨j.val + 1 - r, by omega⟩).val ≠ 0 := fun h => hne (Fin.ext h)
                    omega⟩).val) := by
          intro σ
          set p0 := (σ.symm 0).val
          have hσ_ne0 : ∀ i : Fin (k + 1), i.val ≠ p0 → (σ i).val ≠ 0 := fun i hi hv => by
            have := congrArg Fin.val (σ.injective ((Fin.ext hv).trans (σ.apply_symm_apply 0).symm))
            exact hi this
          let rawVal : Fin (N - 2) → Fin N := fun j =>
            if h1 : j.val < p0 then
              (eOut ⟨(σ ⟨j.val, by omega⟩).val - 1, by
                have := hσ_ne0 ⟨j.val, by omega⟩ (by dsimp; omega)
                have := (σ ⟨j.val, by omega⟩).isLt; omega⟩).val
            else if h2 : j.val < p0 + r then
              L0[j.val - p0]'(by omega)
            else
              (eOut ⟨(σ ⟨j.val + 1 - r, by omega⟩).val - 1, by
                have := hσ_ne0 ⟨j.val + 1 - r, by omega⟩ (by dsimp; omega)
                have := (σ ⟨j.val + 1 - r, by omega⟩).isLt; omega⟩).val
          have hraw_U' : ∀ j : Fin (N - 2), (rawVal j).val ≠ 0 ∧ (rawVal j).val ≠ 1 := by
            intro j; dsimp only [rawVal]
            by_cases h1 : j.val < p0
            · simp only [h1, ↓reduceDIte]
              exact ⟨(Finset.mem_filter.mp (eOut _).property).2.1,
                (Finset.mem_filter.mp (eOut _).property).2.2.1⟩
            · by_cases h2 : j.val < p0 + r
              · simp only [h1, h2, ↓reduceDIte]
                have hmem : L0[j.val - p0]'(by omega) ∈ L0 := List.getElem_mem _
                exact ⟨fun h => hL0_no0
                    ((Fin.ext h : L0[j.val - p0]'(by omega) = ⟨0, by omega⟩) ▸ hmem),
                  fun h => hL0_noB
                    ((Fin.ext h : L0[j.val - p0]'(by omega) = ⟨1, by omega⟩) ▸ hmem)⟩
              · simp only [h1, h2, ↓reduceDIte]
                exact ⟨(Finset.mem_filter.mp (eOut _).property).2.1,
                  (Finset.mem_filter.mp (eOut _).property).2.2.1⟩
          have hraw_inj : Function.Injective rawVal := by
            intro a b hab
            dsimp only [rawVal] at hab
            have hmem_out : ∀ (idx : Fin k), (eOut idx).val ∉ L0 := fun idx =>
              (Finset.mem_filter.mp (eOut idx).property).2.2.2
            by_cases ha1 : a.val < p0 <;> by_cases hb1 : b.val < p0
            · simp only [ha1, hb1, ↓reduceDIte] at hab
              have heq := congrArg Fin.val (eOut.injective (Subtype.ext hab))
              dsimp at heq
              have hneA := hσ_ne0 ⟨a.val, by omega⟩ (by dsimp; omega)
              have hneB := hσ_ne0 ⟨b.val, by omega⟩ (by dsimp; omega)
              have hσeq : σ ⟨a.val, by omega⟩ = σ ⟨b.val, by omega⟩ := Fin.ext (by omega)
              have := congrArg Fin.val (σ.injective hσeq)
              exact Fin.ext this
            · by_cases hb2 : b.val < p0 + r
              · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab
                exact absurd (hab ▸ List.getElem_mem _) (hmem_out _)
              · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab
                have heq := congrArg Fin.val (eOut.injective (Subtype.ext hab))
                dsimp at heq
                have hneA := hσ_ne0 ⟨a.val, by omega⟩ (by dsimp; omega)
                have hneB := hσ_ne0 ⟨b.val + 1 - r, by omega⟩ (by dsimp; omega)
                have hσeq : σ ⟨a.val, by omega⟩ = σ ⟨b.val + 1 - r, by omega⟩ := Fin.ext (by omega)
                have := congrArg Fin.val (σ.injective hσeq)
                dsimp at this; omega
            · by_cases ha2 : a.val < p0 + r
              · simp only [ha1, ha2, hb1, ↓reduceDIte] at hab
                exact absurd (hab.symm ▸ List.getElem_mem _) (hmem_out _)
              · simp only [ha1, ha2, hb1, ↓reduceDIte] at hab
                have heq := congrArg Fin.val (eOut.injective (Subtype.ext hab))
                dsimp at heq
                have hneA := hσ_ne0 ⟨a.val + 1 - r, by omega⟩ (by dsimp; omega)
                have hneB := hσ_ne0 ⟨b.val, by omega⟩ (by dsimp; omega)
                have hσeq : σ ⟨a.val + 1 - r, by omega⟩ = σ ⟨b.val, by omega⟩ := Fin.ext (by omega)
                have := congrArg Fin.val (σ.injective hσeq)
                dsimp at this; omega
            · by_cases ha2 : a.val < p0 + r <;> by_cases hb2 : b.val < p0 + r
              · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
                have := (List.Nodup.getElem_inj_iff hL0_nodup).mp hab
                exact Fin.ext (by omega)
              · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
                exact absurd (hab.symm ▸ List.getElem_mem _) (hmem_out _)
              · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
                exact absurd (hab ▸ List.getElem_mem _) (hmem_out _)
              · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
                have heq := congrArg Fin.val (eOut.injective (Subtype.ext hab))
                dsimp at heq
                have hneA := hσ_ne0 ⟨a.val + 1 - r, by omega⟩ (by dsimp; omega)
                have hneB := hσ_ne0 ⟨b.val + 1 - r, by omega⟩ (by dsimp; omega)
                have hσeq : σ ⟨a.val + 1 - r, by omega⟩ = σ ⟨b.val + 1 - r, by omega⟩ :=
                  Fin.ext (by omega)
                have := congrArg Fin.val (σ.injective hσeq)
                dsimp at this; exact Fin.ext (by omega)
          let τFun : Fin (N - 2) → Fin (N - 2) := fun j => eU.symm ⟨rawVal j, hraw_U' j⟩
          have hτ_inj : Function.Injective τFun := fun a b hab =>
            hraw_inj (congrArg Subtype.val (eU.symm.injective hab))
          let τ : Equiv.Perm (Fin (N - 2)) :=
            Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
          have hτ_val : ∀ j : Fin (N - 2), (eU (τ j)).val = rawVal j := fun j => by
            change (eU (eU.symm ⟨rawVal j, hraw_U' j⟩)).val = rawVal j
            rw [eU.apply_symm_apply]
          -- Show `(CposU τ).min' = p0` and `(CposU τ).max' = p0 + r - 1`.
          have hC_in_block : ∀ j : Fin (N - 2), 2 + nR ≤ (rawVal j).val →
              p0 ≤ j.val ∧ j.val < p0 + r := by
            intro j hj
            have hmem : rawVal j ∈ L0 := hL0_allC (rawVal j) hj
            by_contra hnot
            dsimp only [rawVal] at hmem
            by_cases h1 : j.val < p0
            · simp only [h1, ↓reduceDIte] at hmem
              exact (Finset.mem_filter.mp (eOut _).property).2.2.2 hmem
            · have h2 : ¬ j.val < p0 + r := by omega
              simp only [h1, h2, ↓reduceDIte] at hmem
              exact (Finset.mem_filter.mp (eOut _).property).2.2.2 hmem
          have hminU : (CposU τ).min' (hCposU_ne τ) = ⟨p0, by omega⟩ := by
            apply le_antisymm
            · refine Finset.min'_le _ (⟨p0, by omega⟩ : Fin (N - 2))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              rw [hτ_val]; dsimp only [rawVal]
              have ha : ¬ p0 < p0 := by omega
              have hb : p0 < p0 + r := by omega
              simp only [ha, hb, ↓reduceDIte, Nat.sub_self]
              exact (hL0_ends hL0_pos).1
            · refine Finset.le_min' _ _ _ fun j hj => ?_
              have hC := (Finset.mem_filter.mp hj).2
              rw [hτ_val] at hC
              exact (hC_in_block j hC).1
          have hmaxU : (CposU τ).max' (hCposU_ne τ) = ⟨p0 + r - 1, by omega⟩ := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              have hC := (Finset.mem_filter.mp hj).2
              rw [hτ_val] at hC
              have := (hC_in_block j hC).2
              change j.val ≤ p0 + r - 1; omega
            · refine Finset.le_max' _ (⟨p0 + r - 1, by omega⟩ : Fin (N - 2))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              rw [hτ_val]; dsimp only [rawVal]
              have ha : ¬ p0 + r - 1 < p0 := by omega
              have hb : p0 + r - 1 < p0 + r := by omega
              simp only [ha, hb, ↓reduceDIte]
              have heq : p0 + r - 1 - p0 = L0.length - 1 := by omega
              simp only [heq]
              exact (hL0_ends hL0_pos).2
          have hspan_eq : spanListU τ = L0 := by
            apply List.ext_getElem
            · simp only [spanListU, hminU, hmaxU, List.length_ofFn]; omega
            · intro i hi1 hi2
              simp only [spanListU, hminU, hmaxU, List.getElem_ofFn, hτ_val, Fin.val_cast]
              dsimp only [rawVal]
              have ha : ¬ p0 + i < p0 := by omega
              have hb : p0 + i < p0 + r := by omega
              simp only [ha, hb, ↓reduceDIte, Nat.add_sub_cancel_left]
          refine ⟨τ, hspan_eq, fun j => ?_⟩
          rw [hτ_val]
          dsimp only [rawVal]
          by_cases h1 : j.val < p0
          · simp only [p0, h1, ↓reduceDIte]
          · by_cases h2 : j.val < p0 + r
            · simp only [p0, h1, h2, ↓reduceDIte]
            · simp only [p0, h1, h2, ↓reduceDIte]
        choose τOf hτOf_span hτOf_spec using hexp
        have hτOf_inj : Function.Injective τOf := by
          intro σ₁ σ₂ heq
          -- Recover `σ.symm 0` from the first position of `L0[0]` in `τOf σ`.
          have hp0_eq : (σ₁.symm 0).val = (σ₂.symm 0).val := by
            have h1 := hτOf_spec σ₁ ⟨(σ₁.symm 0).val, by omega⟩
            have h2 := hτOf_spec σ₂ ⟨(σ₁.symm 0).val, by omega⟩
            have ha : ¬ (σ₁.symm 0).val < (σ₁.symm 0).val := by omega
            have hb : (σ₁.symm 0).val < (σ₁.symm 0).val + r := by omega
            simp only [ha, hb, ↓reduceDIte, Nat.sub_self] at h1
            rw [heq] at h1
            by_cases hc1 : (σ₁.symm 0).val < (σ₂.symm 0).val
            · simp only [hc1, ↓reduceDIte] at h2
              rw [h2] at h1
              exact absurd (h1.symm ▸ List.getElem_mem _)
                (Finset.mem_filter.mp (eOut _).property).2.2.2
            · by_cases hc2 : (σ₁.symm 0).val < (σ₂.symm 0).val + r
              · simp only [hc1, hc2, ↓reduceDIte] at h2
                rw [h2] at h1
                have := (List.Nodup.getElem_inj_iff hL0_nodup).mp h1
                omega
              · simp only [hc1, hc2, ↓reduceDIte] at h2
                rw [h2] at h1
                exact absurd (h1.symm ▸ List.getElem_mem _)
                  (Finset.mem_filter.mp (eOut _).property).2.2.2
          ext i
          by_cases hi0 : i.val = (σ₁.symm 0).val
          · have h1 : σ₁ i = 0 := by rw [Fin.ext hi0, σ₁.apply_symm_apply]
            have h2 : σ₂ i = 0 := by rw [Fin.ext (hi0.trans hp0_eq), σ₂.apply_symm_apply]
            rw [h1, h2]
          · by_cases hi1 : i.val < (σ₁.symm 0).val
            · have h1 := hτOf_spec σ₁ ⟨i.val, by omega⟩
              have h2 := hτOf_spec σ₂ ⟨i.val, by omega⟩
              have hi2 : i.val < (σ₂.symm 0).val := by omega
              simp only [hi1, ↓reduceDIte] at h1
              simp only [hi2, ↓reduceDIte] at h2
              rw [heq, h2] at h1
              have hv := congrArg Fin.val (eOut.injective (Subtype.ext h1))
              dsimp at hv
              have hne1 : (σ₁ i).val ≠ 0 := fun h => hi0 (congrArg Fin.val
                (σ₁.injective ((Fin.ext h).trans (σ₁.apply_symm_apply 0).symm)))
              have hne2 : (σ₂ i).val ≠ 0 := fun h => hi0 ((congrArg Fin.val
                (σ₂.injective ((Fin.ext h).trans (σ₂.apply_symm_apply 0).symm))).trans hp0_eq.symm)
              omega
            · have h1 := hτOf_spec σ₁ ⟨i.val + r - 1, by omega⟩
              have h2 := hτOf_spec σ₂ ⟨i.val + r - 1, by omega⟩
              have ha1 : ¬ i.val + r - 1 < (σ₁.symm 0).val := by omega
              have hb1 : ¬ i.val + r - 1 < (σ₁.symm 0).val + r := by omega
              have ha2 : ¬ i.val + r - 1 < (σ₂.symm 0).val := by omega
              have hb2 : ¬ i.val + r - 1 < (σ₂.symm 0).val + r := by omega
              simp only [ha1, hb1, ↓reduceDIte] at h1
              simp only [ha2, hb2, ↓reduceDIte] at h2
              rw [heq, h2] at h1
              have hv := congrArg Fin.val (eOut.injective (Subtype.ext h1))
              dsimp at hv
              have hne1 : (σ₁ i).val ≠ 0 := fun h => hi0 (congrArg Fin.val
                (σ₁.injective ((Fin.ext h).trans (σ₁.apply_symm_apply 0).symm)))
              have hne2 : (σ₂ i).val ≠ 0 := fun h => hi0 ((congrArg Fin.val
                (σ₂.injective ((Fin.ext h).trans (σ₂.apply_symm_apply 0).symm))).trans hp0_eq.symm)
              have hi_eq : (⟨i.val + r - 1 + 1 - r, by omega⟩ : Fin (k + 1)) = i :=
                Fin.ext (by dsimp; omega)
              rw [hi_eq] at hv; omega
        calc (k + 1).factorial
            = (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).card := by
                rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          _ ≤ (Finset.univ.filter fun τ : Equiv.Perm (Fin (N - 2)) => spanListU τ = L0).card := by
                refine Finset.card_le_card_of_injOn τOf ?_ (fun _ _ _ _ h => hτOf_inj h)
                intro σ _
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hτOf_span σ
      exact hupper.trans hlower
    calc R1.card
        = ∑ L ∈ Sigs, (R1.filter fun π => spanList π = L).card := hR1_sum
      _ ≤ ∑ L ∈ Sigs,
            (Finset.univ.filter fun τ : Equiv.Perm (Fin (N - 2)) => spanListU τ = L).card :=
          Finset.sum_le_sum hfiber
      _ = (Sigs.biUnion fun L =>
            Finset.univ.filter fun τ : Equiv.Perm (Fin (N - 2)) => spanListU τ = L).card := by
          rw [Finset.card_biUnion]
          intro L₁ _ L₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro τ h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin (N - 2)))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = (N - 2).factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  -- Assemble `Sall.card = N * Sroot.card ≤ 2 * N * (N - 2)!` → `s.treatProb ≤ 2 / (N - 1)`.
  have hSroot_le : Sroot.card ≤ 2 * (N - 2).factorial := by
    calc Sroot.card ≤ (R1 ∪ R2).card := Finset.card_le_card hSroot_sub
      _ ≤ R1.card + R2.card := Finset.card_union_le _ _
      _ = 2 * R1.card := by omega
      _ ≤ 2 * (N - 2).factorial := Nat.mul_le_mul_left 2 hR1_le
  have hpow0 : ∀ k : Fin N, ((cyclicShift N) ^ k.val) ⟨0, by omega⟩ = k := by
    intro k
    have hgen : ∀ j : ℕ, ((cyclicShift N) ^ j) ⟨0, by omega⟩ = Fin.ofNat N j := by
      intro j
      induction j with
      | zero => exact Fin.ext rfl
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclicShift_apply]
        apply Fin.ext; simp [Fin.val_add]
    rw [hgen]; exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
  let Sall := Finset.univ.filter s.IsSimpleWalk
  have hSall_eq : Sall.card = N * Sroot.card := by
    have hbij : Sall.card = ((Finset.univ : Finset (Fin N)) ×ˢ Sroot).card := by
      refine Finset.card_bij
        (fun π _ => (π.symm ⟨0, by omega⟩, π * (cyclicShift N) ^ (π.symm ⟨0, by omega⟩).val))
        ?_ ?_ ?_
      · intro π hπ
        have hsimp := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · rw [Equiv.Perm.mul_apply, hpow0, π.apply_symm_apply]
        · exact (s.isSimpleWalk_comp_dihedral π
            (pow_mem (cyclicShift_mem_dihedralSubgroup N) _)).mpr hsimp
      · intro π₁ _ π₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rw [heq.1] at heq; exact mul_right_cancel heq.2
      · rintro ⟨k, π⟩ hmem
        obtain ⟨_, hπS⟩ := Finset.mem_product.mp hmem
        obtain ⟨hπ0, hsimp⟩ := (Finset.mem_filter.mp hπS).2
        let τ := π * ((cyclicShift N) ^ k.val)⁻¹
        refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact (s.isSimpleWalk_comp_dihedral π
            (inv_mem (pow_mem (cyclicShift_mem_dihedralSubgroup N) _))).mpr hsimp
        · have hτ0 : τ.symm ⟨0, by omega⟩ = k := by
            change (π * ((cyclicShift N) ^ k.val)⁻¹)⁻¹ ⟨0, by omega⟩ = k
            rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
            have hπinv : π⁻¹ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
              apply π.injective
              change π (π.symm ⟨0, by omega⟩) = _
              rw [π.apply_symm_apply, hπ0]
            rw [hπinv, hpow0]
          refine Prod.ext hτ0 ?_
          rw [hτ0]; exact inv_mul_cancel_right π ((cyclicShift N) ^ k.val)
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hfac_eq : (N.factorial : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).factorial : ℝ) := by
    have h1 : N.factorial = N * ((N - 1) * (N - 2).factorial) := by
      have ha := (Nat.mul_factorial_pred (by omega : N ≠ 0)).symm
      have hb := (Nat.mul_factorial_pred (by omega : N - 1 ≠ 0)).symm
      rw [show N - 1 - 1 = N - 2 by omega] at hb
      rw [ha, hb]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    calc (N.factorial : ℝ) = ((N * ((N - 1) * (N - 2).factorial) : ℕ) : ℝ) := by rw [h1]
      _ = (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).factorial : ℝ) := by push_cast; rw [hcast]; ring
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  rw [StepList.treatProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Sall.card : ℝ) / (N.factorial : ℝ) ≤ 2 / ((N : ℝ) - 1)
  rw [div_le_div_iff₀ hfac_pos hNm1_pos, hfac_eq]
  have hcard_real : (Sall.card : ℝ) ≤ 2 * (N : ℝ) * ((N - 2).factorial : ℝ) := by
    have hnat : Sall.card ≤ 2 * N * (N - 2).factorial := by
      rw [hSall_eq]
      calc N * Sroot.card ≤ N * (2 * (N - 2).factorial) := Nat.mul_le_mul_left _ hSroot_le
        _ = 2 * N * (N - 2).factorial := by ring
    exact_mod_cast hnat
  nlinarith


end ConeDominantPair

/-! ### Section 4: `GL₂(ℝ)` General-Cone Wrapper -/

/-- **General-Cone Dominant-Pair Exact `2 / (n - 1)` Theorem**:
for ANY linearly independent vectors `u, v : Plane` (`det2 u v ≠ 0`), ANY `nR ≥ 0`, `nC ≥ 1`,
ANY zero-sum step list `s : StepList (2 + nR + nC)` whose steps (in ANY index order `e`) are:
* `a₀ • u` (`a₀ > 0`),
* `b₀ • v` (`b₀ > 0`),
* `rx i • u + ry i • v` (`rx i ≥ 0, ry i ≥ 0`) for `i : Fin nR` (arbitrary directions in the
  closed cone `ℝ≥0 • u + ℝ≥0 • v`), and
* `c r • w` (`c r > 0`) for `r : Fin nC` on ANY return ray `w : Plane`,

if the normalized residual masses along `u` and `v` are at most `min_r c r / ∑ c`, then
$$s.\mathrm{treatProb} \le \frac{2}{n - 1}$$
**exact** (for all `n = 2 + nR + nC ≥ 3`, arbitrary Tukey depth `nC`, arbitrary cone directions). -/
theorem cone_dominantPair_treatProb_le {nR nC : ℕ} (hnC : 1 ≤ nC)
    (s : StepList (2 + nR + nC))
    (u v w : Plane) (hdet : det2 u v ≠ 0)
    (e : Equiv.Perm (Fin (2 + nR + nC)))
    (a₀ b₀ : ℝ) (rx ry : Fin nR → ℝ) (c : Fin nC → ℝ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hrx : ∀ i, 0 ≤ rx i) (hry : ∀ i, 0 ≤ ry i)
    (hc : ∀ r, 0 < c r)
    (hs : ∀ j : Fin (2 + nR + nC),
      s.steps (e j) =
        if h0 : j.val = 0 then a₀ • u
        else if h1 : j.val = 1 then b₀ • v
        else if h : j.val < 2 + nR then
          rx ⟨j.val - 2, by omega⟩ • u + ry ⟨j.val - 2, by omega⟩ • v
        else c ⟨j.val - (2 + nR), by omega⟩ • w)
    (hdomA : ∀ r : Fin nC, (∑ i, rx i) / (a₀ + ∑ i, rx i) ≤ c r / (∑ r', c r'))
    (hdomB : ∀ r : Fin nC, (∑ i, ry i) / (b₀ + ∑ i, ry i) ≤ c r / (∑ r', c r')) :
    s.treatProb ≤ 2 / (((2 + nR + nC : ℕ) : ℝ) - 1) := by
  let Su : ℝ := a₀ + ∑ i, rx i
  let Sv : ℝ := b₀ + ∑ i, ry i
  let Sc : ℝ := ∑ r, c r
  have hSu_pos : 0 < Su := by
    have : 0 ≤ ∑ i, rx i := Finset.sum_nonneg fun i _ => hrx i
    linarith
  have hSv_pos : 0 < Sv := by
    have : 0 ≤ ∑ i, ry i := Finset.sum_nonneg fun i _ => hry i
    linarith
  have hSc_pos : 0 < Sc := Finset.sum_pos (fun r _ => hc r) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- Zero-sum gives `Su • u + Sv • v + Sc • w = 0`.
  have hsum_rays : Su • u + Sv • v + Sc • w = 0 := by
    have h0 : ∑ j : Fin (2 + nR + nC), s.steps (e j) = 0 := by
      rw [Equiv.sum_comp e s.steps]; exact s.sum_eq_zero
    let S0 : Finset (Fin (2 + nR + nC)) := {⟨0, by omega⟩}
    let S1 : Finset (Fin (2 + nR + nC)) := {⟨1, by omega⟩}
    let SR : Finset (Fin (2 + nR + nC)) :=
      Finset.univ.filter fun j => 2 ≤ j.val ∧ j.val < 2 + nR
    let SC : Finset (Fin (2 + nR + nC)) :=
      Finset.univ.filter fun j => 2 + nR ≤ j.val
    have huniv : (Finset.univ : Finset (Fin (2 + nR + nC))) = (S0 ∪ S1) ∪ (SR ∪ SC) := by
      ext j; simp only [S0, S1, SR, SC, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, Fin.ext_iff, true_and, true_iff]; omega
    have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hdRC : Disjoint SR SC := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [SR, SC, Finset.mem_filter] at h1 h2; omega
    have hd01RC : Disjoint (S0 ∪ S1) (SR ∪ SC) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [S0, S1, SR, SC, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Fin.ext_iff] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    have hSR : ∑ j ∈ SR, s.steps (e j) = (∑ i, rx i) • u + (∑ i, ry i) • v := by
      rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun j hj => (⟨j.val - 2, by
          have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nR))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun i _ => ⟨⟨2 + i.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have h := (Finset.mem_filter.mp hj).2
          have h0' : j.val ≠ 0 := by omega
          have h1' : j.val ≠ 1 := by omega
          rw [hs j]; simp [h0', h1', h.2])
    have hSC : ∑ j ∈ SC, s.steps (e j) = Sc • w := by
      rw [Finset.sum_smul]
      refine Finset.sum_bij (fun j hj => (⟨j.val - (2 + nR), by
          have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin nC))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun r _ => ⟨⟨2 + nR + r.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have h := (Finset.mem_filter.mp hj).2
          have h0' : j.val ≠ 0 := by omega
          have h1' : j.val ≠ 1 := by omega
          have h2' : ¬ j.val < 2 + nR := by omega
          rw [hs j]; simp [h0', h1', h2'])
    rw [huniv, Finset.sum_union hd01RC, Finset.sum_union hd01, Finset.sum_union hdRC,
      hSR, hSC] at h0
    simp only [S0, S1, Finset.sum_singleton, hs] at h0
    have h0' : a₀ • u + b₀ • v + ((∑ i, rx i) • u + (∑ i, ry i) • v + Sc • w) = 0 := by
      simpa using h0
    have heq : Su • u + Sv • v + Sc • w =
        a₀ • u + b₀ • v + ((∑ i, rx i) • u + (∑ i, ry i) • v + Sc • w) := by
      dsimp only [Su, Sv]; rw [add_smul, add_smul]; abel
    rw [heq, h0']
  -- Build `T : Plane ≃ₗ[ℝ] Plane` sending `Su • u ↦ (1, 0)` and `Sv • v ↦ (0, 1)`.
  let D : ℝ := det2 u v
  let T : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun p => (det2 p v / (Su * D), det2 u p / (Sv * D))
      invFun := fun q => (q.1 * Su) • u + (q.2 * Sv) • v
      map_add' := fun p q => by
        ext <;> (dsimp only; simp only [Prod.fst_add, Prod.snd_add, det2]; ring)
      map_smul' := fun r p => by
        ext <;> (dsimp only; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply, det2]; ring)
      left_inv := fun p => by
        have hD : D ≠ 0 := hdet
        ext
        · change (det2 p v / (Su * D) * Su) * u.1 + (det2 u p / (Sv * D) * Sv) * v.1 = p.1
          field_simp [hD, hSu_pos.ne', hSv_pos.ne']
          simp only [det2, D]; ring
        · change (det2 p v / (Su * D) * Su) * u.2 + (det2 u p / (Sv * D) * Sv) * v.2 = p.2
          field_simp [hD, hSu_pos.ne', hSv_pos.ne']
          simp only [det2, D]; ring
      right_inv := fun q => by
        have hD : D ≠ 0 := hdet
        ext
        · change det2 ((q.1 * Su) • u + (q.2 * Sv) • v) v / (Su * D) = q.1
          field_simp [hD, hSu_pos.ne', hSv_pos.ne']
          simp only [det2, D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        · change det2 u ((q.1 * Su) • u + (q.2 * Sv) • v) / (Sv * D) = q.2
          field_simp [hD, hSu_pos.ne', hSv_pos.ne']
          simp only [det2, D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring }
  have hTu : T u = (1 / Su, 0) := by
    ext
    · change det2 u v / (Su * D) = 1 / Su
      dsimp only [D]; field_simp [hdet, hSu_pos.ne']
    · change det2 u u / (Sv * D) = 0
      rw [det2_self, zero_div]
  have hTv : T v = (0, 1 / Sv) := by
    ext
    · change det2 v v / (Su * D) = 0
      rw [det2_self, zero_div]
    · change det2 u v / (Sv * D) = 1 / Sv
      dsimp only [D]; field_simp [hdet, hSv_pos.ne']
  have hTw : T w = (-(1 / Sc), -(1 / Sc)) := by
    have h0 := congrArg T hsum_rays
    rw [map_zero, map_add, map_add, map_smul, map_smul, map_smul, hTu, hTv] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_add] at h1 h2
    rw [mul_one_div_cancel hSu_pos.ne'] at h1
    rw [mul_one_div_cancel hSv_pos.ne'] at h2
    ext
    · change (T w).1 = -(1 / Sc)
      have hScw : Sc * (T w).1 = -1 := by linarith
      calc (T w).1 = (Sc * (T w).1) / Sc := (mul_div_cancel_left₀ _ hSc_pos.ne').symm
        _ = -1 / Sc := by rw [hScw]
        _ = -(1 / Sc) := by ring
    · change (T w).2 = -(1 / Sc)
      have hScw : Sc * (T w).2 = -1 := by linarith
      calc (T w).2 = (Sc * (T w).2) / Sc := (mul_div_cancel_left₀ _ hSc_pos.ne').symm
        _ = -1 / Sc := by rw [hScw]
        _ = -(1 / Sc) := by ring
  -- Normalized parameters.
  let a₀' : ℝ := a₀ / Su
  let b₀' : ℝ := b₀ / Sv
  let rx' : Fin nR → ℝ := fun i => rx i / Su
  let ry' : Fin nR → ℝ := fun i => ry i / Sv
  let c' : Fin nC → ℝ := fun r => c r / Sc
  have hsumX' : a₀' + ∑ i, rx' i = 1 := by
    dsimp only [a₀', rx']
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_inv_cancel₀ hSu_pos.ne'
  have hsumY' : b₀' + ∑ i, ry' i = 1 := by
    dsimp only [b₀', ry']
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_inv_cancel₀ hSv_pos.ne'
  have hc_sum' : ∑ r, c' r = 1 := by
    dsimp only [c']
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hSc_pos.ne'
  have hdomA' : ∀ r : Fin nC, 1 - a₀' ≤ c' r := fun r => by
    have h1 : 1 - a₀' = (∑ i, rx i) / Su := by
      dsimp only [a₀', Su]
      rw [one_sub_div hSu_pos.ne']; ring
    rw [h1]; exact hdomA r
  have hdomB' : ∀ r : Fin nC, 1 - b₀' ≤ c' r := fun r => by
    have h1 : 1 - b₀' = (∑ i, ry i) / Sv := by
      dsimp only [b₀', Sv]
      rw [one_sub_div hSv_pos.ne']; ring
    rw [h1]; exact hdomB r
  have hR_nz' : ∀ i : Fin nR, rx' i ≠ 0 ∨ ry' i ≠ 0 := fun i => by
    by_contra h
    push Not at h
    have hrx0 : rx i = 0 := by
      have := congrArg (· * Su) h.1
      dsimp only [rx'] at this; rw [div_mul_cancel₀ _ hSu_pos.ne', zero_mul] at this; exact this
    have hry0 : ry i = 0 := by
      have := congrArg (· * Sv) h.2
      dsimp only [ry'] at this; rw [div_mul_cancel₀ _ hSv_pos.ne', zero_mul] at this; exact this
    have hstep0 : s.steps (e ⟨2 + i.val, by omega⟩) = 0 := by
      rw [hs ⟨2 + i.val, by omega⟩]
      have h0 : (2 + i.val : ℕ) ≠ 0 := by omega
      have h1 : (2 + i.val : ℕ) ≠ 1 := by omega
      have h2 : 2 + i.val < 2 + nR := by omega
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
      have hi_eq : (⟨2 + i.val - 2, by omega⟩ : Fin nR) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq, hrx0, hry0, zero_smul, zero_smul, add_zero]
    exact s.nonzero (e ⟨2 + i.val, by omega⟩) hstep0
  let sNorm := ConeDominantPair.normConeStepList a₀' b₀' rx' ry' c'
    (div_pos ha₀ hSu_pos) (div_pos hb₀ hSv_pos) hR_nz' (fun r => div_pos (hc r) hSc_pos)
    hsumX' hsumY' hc_sum'
  have hmatch : (s.mapLinear T).relabel e = sNorm := by
    cases h : (s.mapLinear T).relabel e; cases h2 : sNorm
    congr 1; funext j
    have hsteps : ((s.mapLinear T).relabel e).steps j = sNorm.steps j := by
      simp only [StepList.relabel, StepList.mapLinear, hs j, sNorm,
        ConeDominantPair.normConeStepList]
      split_ifs with h0 h1 h2'
      · rw [map_smul, hTu]; ext <;> simp [a₀', div_eq_mul_inv]
      · rw [map_smul, hTv]; ext <;> simp [b₀', div_eq_mul_inv]
      · rw [map_add, map_smul, map_smul, hTu, hTv]; ext <;> simp [rx', ry', div_eq_mul_inv]
      · rw [map_smul, hTw]; ext <;> simp [c', div_eq_mul_inv]
    simpa [h, h2] using hsteps
  have hprob_eq : s.treatProb = sNorm.treatProb := by
    rw [← hmatch, StepList.treatProb_relabel, s.treatProb_mapLinear T]
  rw [hprob_eq]
  exact ConeDominantPair.treatProb_le_norm hnC a₀' b₀' rx' ry' c'
    (div_pos ha₀ hSu_pos) (div_pos hb₀ hSv_pos)
    (fun i => div_nonneg (hrx i) hSu_pos.le) (fun i => div_nonneg (hry i) hSv_pos.le)
    hR_nz' (fun r => div_pos (hc r) hSc_pos) hsumX' hsumY' hc_sum' hdomA' hdomB'

end Rwd
