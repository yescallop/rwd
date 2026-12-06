/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.ParallelU
public import Rwd.DepthTwo

/-!
# Unconditional Exact `2 / (n - 1)` Theorem for `(n - 3)`-Parallel-Step Lists

For EVERY `m ≥ 1` (`n = m + 3 ≥ 4`) and EVERY zero-sum planar step list `s : StepList (m + 3)`
in which `m` steps are positive scalar multiples of a single nonzero direction `u : Plane`
(in ANY index order `e`) and the remaining `3` steps are **completely arbitrary** vectors in `ℝ²`
(no half-plane assumption, no 3-ray assumption, no general position, no asymptotic threshold),
this module proves:
$$s.\mathrm{treatProb} \le \frac{2}{(m + 3 : ℝ) - 1}.$$

## Proof
1. Apply `L ∈ GL₂(ℝ)` sending `u ↦ (0, 1)` (specifically `(linearEquivOfDet2 (u.2, -u.1) u _).symm`,
   since `det2 (u.2, -u.1) u = u.1² + u.2² > 0`).
2. Examine the `y`-coordinates of the `3` remaining steps `d₀, d₁, d₂`:
   - If all three satisfy `y ≤ 0`, apply `Depth3ParallelU.treatProb_le_of_parallelU_depth3`.
   - If at least one satisfies `y > 0`, then at most `2` steps of `s` have `y ≤ 0`, so `s` has
     `HasClosedDepthTwo` (with `ℓ(x, y) = -y`), and `StepList.treatProb_le_of_closedDepthTwo`
     immediately yields `s.treatProb ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

/-- **Unconditional Exact `2 / (n - 1)` Theorem for `(n - 3)`-Parallel-Step Lists (All `n ≥ 4`)**:
If `s : StepList (m + 3)` (`m ≥ 1`) has `m` steps that are positive scalar multiples of a single
nonzero vector `u : Plane` (at positions `e ⟨3 + j, _⟩` for any permutation `e`) and `3`
completely arbitrary remaining steps, then `s.treatProb ≤ 2 / ((m + 3 : ℝ) - 1)`. -/
theorem treatProb_le_of_nSub3_parallel {m : ℕ} (hm : 1 ≤ m) (s : StepList (m + 3))
    (u : Plane) (hu : u ≠ 0) (e : Equiv.Perm (Fin (m + 3)))
    (α : Fin m → ℝ) (hα : ∀ j : Fin m, 0 < α j)
    (hpar : ∀ j : Fin m, s.steps (e ⟨3 + j.val, by omega⟩) = α j • u) :
    s.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
  let s1 := s.relabel e
  have hprob1 : s.treatProb = s1.treatProb := (s.treatProb_relabel e).symm
  -- Build `L ∈ GL₂(ℝ)` sending `u ↦ (0, 1)`
  let w₁ : Plane := (u.2, -u.1)
  have hdet : det2 w₁ u ≠ 0 := by
    have hsq : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := fun h0 =>
      hu (Prod.ext (by simp; nlinarith) (by simp; nlinarith))
    have hval : det2 w₁ u = u.1 ^ 2 + u.2 ^ 2 := by
      simp only [det2, w₁]; ring
    rw [hval]; exact hsq
  let L : Plane ≃ₗ[ℝ] Plane := (linearEquivOfDet2 w₁ u hdet).symm
  have hLu : L u = (0, 1) := by
    apply (linearEquivOfDet2 w₁ u hdet).injective
    rw [LinearEquiv.apply_symm_apply]
    simp [linearEquivOfDet2]
  let s2 := s1.mapLinear L
  have hprob2 : s.treatProb = s2.treatProb :=
    hprob1.trans (s1.treatProb_mapLinear L).symm
  have hUx : ∀ j : Fin m, (s2.steps ⟨3 + j.val, by omega⟩).1 = 0 := fun j => by
    change (L (s.steps (e ⟨3 + j.val, by omega⟩))).1 = 0
    rw [hpar j, map_smul, hLu]; simp
  have hUy : ∀ j : Fin m, 0 < (s2.steps ⟨3 + j.val, by omega⟩).2 := fun j => by
    change 0 < (L (s.steps (e ⟨3 + j.val, by omega⟩))).2
    rw [hpar j, map_smul, hLu]; simpa using hα j
  have hUy' : ∀ i : Fin (m + 3), 3 ≤ i.val → 0 < (s2.steps i).2 := fun i hi => by
    have heq : i = ⟨3 + (i.val - 3), by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hUy ⟨i.val - 3, by have := i.isLt; omega⟩
  -- Helper: if all indices outside `{a, b}` have `y > 0`, then `s2.HasClosedDepthTwo`
  have hdepth2_of_two : ∀ (a b : Fin (m + 3)),
      (∀ i : Fin (m + 3), i ≠ a → i ≠ b → 0 < (s2.steps i).2) →
      s2.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
    intro a b hall
    let ℓ : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun p => -p.2
        map_add' := fun p q => by simp; ring
        map_smul' := fun r p => by simp }
    have hpos_neg : ∃ i₀ : Fin (m + 3), 0 < ℓ (s2.steps i₀) := by
      by_contra hno; push Not at hno
      have hsum_pos : 0 < ∑ i : Fin (m + 3), (s2.steps i).2 := by
        refine Finset.sum_pos' (fun i _ => ?_)
          ⟨⟨3, by omega⟩, Finset.mem_univ _, hUy' ⟨3, by omega⟩ (by dsimp; omega)⟩
        have := hno i; dsimp [ℓ] at this; linarith
      have hsum_zero : ∑ i : Fin (m + 3), (s2.steps i).2 = 0 := by
        rw [← Prod.snd_sum, s2.sum_eq_zero]; rfl
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos_neg
    have hi_ab : i₀ = a ∨ i₀ = b := by
      by_contra hne; push Not at hne
      have := hall i₀ hne.1 hne.2
      dsimp [ℓ] at hi₀; linarith
    let j₀ : Fin (m + 3) := if i₀ = a then b else a
    have hd2 : s2.HasClosedDepthTwo := by
      refine ⟨i₀, j₀, ℓ, hi₀, fun j hj1 hj2 => ?_⟩
      have hj_ne : j ≠ a ∧ j ≠ b := by
        rcases hi_ab with hia | hib
        · have hj0 : j₀ = b := by dsimp [j₀]; rw [ite_eq_left hia]
          exact ⟨hia ▸ hj1, hj0 ▸ hj2⟩
        · by_cases hba : b = a
          · exact ⟨(hib.trans hba) ▸ hj1, hib ▸ hj1⟩
          · have hj0 : j₀ = a := by dsimp [j₀]; rw [ite_eq_right (by rwa [hib])]
            exact ⟨hj0 ▸ hj2, hib ▸ hj1⟩
      have := hall j hj_ne.1 hj_ne.2
      dsimp [ℓ]; linarith
    exact s2.treatProb_le_of_closedDepthTwo (by omega) hd2
  rw [hprob2]
  by_cases h0 : (s2.steps ⟨0, by omega⟩).2 ≤ 0
  · by_cases h1 : (s2.steps ⟨1, by omega⟩).2 ≤ 0
    · by_cases h2 : (s2.steps ⟨2, by omega⟩).2 ≤ 0
      · exact Depth3ParallelU.treatProb_le_of_parallelU_depth3 hm s2 h0 h1 h2 hUx hUy
      · push Not at h2
        refine hdepth2_of_two ⟨0, by omega⟩ ⟨1, by omega⟩ fun i hi0 hi1 => ?_
        by_cases hi2 : i.val = 2
        · have : i = ⟨2, by omega⟩ := Fin.ext hi2; rw [this]; exact h2
        · have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          exact hUy' i (by omega)
    · push Not at h1
      refine hdepth2_of_two ⟨0, by omega⟩ ⟨2, by omega⟩ fun i hi0 hi2 => ?_
      by_cases hi1 : i.val = 1
      · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]; exact h1
      · have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hne2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
        exact hUy' i (by omega)
  · push Not at h0
    refine hdepth2_of_two ⟨1, by omega⟩ ⟨2, by omega⟩ fun i hi1 hi2 => ?_
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; exact h0
    · have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
      have hne2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
      exact hUy' i (by omega)

end Rwd
