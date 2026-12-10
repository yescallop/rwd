/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Basic
public import Rwd.ThreeRay.RunSlot

/-!
# Exact Deletion-Fiber Identity & Multiplicity-Weighted Absorption Reduction

For any admissible planar step list `s : StepList (m + 1)` (`m ≥ 2`), any step `r : Fin (m + 1)`,
and any reduced `m`-step list `s_r : StepList m` (such as absorbing `v_r` into its angular
neighbors `v_L, v_R` to drop depth from `3` to `≤ 2`), this module partitions `Equiv.Perm (Fin m)`
into:
- **Surviving fibers** `survFibers`: `s_r.IsSimpleWalk σ ∧ 0 < f_r(σ)`,
- **Born fibers** `bornFibers`: `s_r.IsSimpleWalk σ ∧ f_r(σ) = 0`,
- **Orphan fibers** `orphFibers`: `¬ s_r.IsSimpleWalk σ ∧ 0 < f_r(σ)`,

and proves:
1. `fiber_delta_eq`: the exact integer Deletion-Fiber Identity
   $$(m + 1)(m - 1)\,|S(s_r)| - m\,|S(s)|
     = (m + 1)\Bigl((m - 1)\,|\mathrm{Born}_r|
       + \sum_{\sigma \in \mathrm{Surv}_r} (m - 1 - f_r(\sigma))
       - \sum_{\sigma \in \mathrm{Orph}_r} f_r(\sigma)\Bigr).$$
2. `treatProb_le_of_weighted_fiber_delta`: if a nonnegative weight vector `wt : Fin (m + 1) → ℕ`
   (such as minimum-marking multiplicity) satisfies `∑ r, wt r > 0`, `s_r.treatProb ≤ 2 / (m - 1)`
   whenever `wt r > 0`, and `∑ r, wt r * fiberDelta(s, r, s_r) ≥ 0`, then `s.treatProb ≤ 2 / m`.
3. `treatProb_le_of_zero_orphans` (Zero-Orphan / Tiny-Ray Theorem): if `orphFibers = ∅`,
   `f_r(σ) ≤ m - 1` on `survFibers` (e.g. via `Rwd.Fiber.fiber_card_le_and_dichotomy`), and
   `s_r.treatProb ≤ 2 / (m - 1)`, then `s.treatProb ≤ 2 / m`.
-/

@[expose] public section

namespace Rwd

namespace DepthThree

open ThreeRay

/-! ### Surviving, Born, and Orphan Fiber Partition -/

open Classical in
/-- Surviving fibers: `σ` is simple in `s_r` and admits at least one simple `r`-insertion in `s`. -/
noncomputable def survFibers {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (r : Fin (m + 1))
    (s_r : StepList m) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    s_r.IsSimpleWalk σ ∧ 0 < (fiberSimpleGaps s r hm σ).card

open Classical in
/-- Born fibers: `σ` is simple in `s_r` but admits no simple `r`-insertion in `s`. -/
noncomputable def bornFibers {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (r : Fin (m + 1))
    (s_r : StepList m) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    s_r.IsSimpleWalk σ ∧ (fiberSimpleGaps s r hm σ).card = 0

open Classical in
/-- Orphan fibers: `σ` is NOT simple in `s_r` yet admits
at least one simple `r`-insertion in `s`. -/
noncomputable def orphFibers {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (r : Fin (m + 1))
    (s_r : StepList m) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    ¬ s_r.IsSimpleWalk σ ∧ 0 < (fiberSimpleGaps s r hm σ).card

open Classical in
/-- Signed fiber surplus `Δ_fiber(s, r, s_r) ∈ ℤ` governing `(m - 1) p(s_r) - m p(s)`. -/
noncomputable def fiberDelta {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (r : Fin (m + 1))
    (s_r : StepList m) : ℤ :=
  ((m - 1 : ℕ) : ℤ) * ((bornFibers hm s r s_r).card : ℤ) +
  ∑ σ ∈ survFibers hm s r s_r, (((m - 1 : ℕ) : ℤ) - ((fiberSimpleGaps s r hm σ).card : ℤ)) -
  ∑ σ ∈ orphFibers hm s r s_r, ((fiberSimpleGaps s r hm σ).card : ℤ)

open Classical in
lemma simpleCount_eq_surv_add_born {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (r : Fin (m + 1))
    (s_r : StepList m) :
    simpleCount s_r = (survFibers hm s r s_r).card + (bornFibers hm s r s_r).card := by
  unfold simpleCount
  have hunion :
      Finset.univ.filter s_r.IsSimpleWalk = survFibers hm s r s_r ∪ bornFibers hm s r s_r := by
    ext σ
    simp only [survFibers, bornFibers, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro h
      by_cases h0 : (fiberSimpleGaps s r hm σ).card = 0
      · exact Or.inr ⟨h, h0⟩
      · exact Or.inl ⟨h, Nat.pos_of_ne_zero h0⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (survFibers hm s r s_r) (bornFibers hm s r s_r) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [survFibers, bornFibers, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

open Classical in
lemma sum_fiberSimpleGaps_eq_surv_add_orph {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (r : Fin (m + 1)) (s_r : StepList m) :
    ∑ σ : Equiv.Perm (Fin m), (fiberSimpleGaps s r hm σ).card =
      (∑ σ ∈ survFibers hm s r s_r, (fiberSimpleGaps s r hm σ).card) +
      (∑ σ ∈ orphFibers hm s r s_r, (fiberSimpleGaps s r hm σ).card) := by
  have hdisj : Disjoint (survFibers hm s r s_r) (orphFibers hm s r s_r) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [survFibers, orphFibers, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  rw [← Finset.sum_union hdisj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro σ _ hnot
  simp only [Finset.mem_union, survFibers, orphFibers, Finset.mem_filter, Finset.mem_univ,
    true_and] at hnot
  by_contra hne
  have hpos : 0 < (fiberSimpleGaps s r hm σ).card := Nat.pos_of_ne_zero hne
  by_cases hs : s_r.IsSimpleWalk σ
  · exact hnot (Or.inl ⟨hs, hpos⟩)
  · exact hnot (Or.inr ⟨hs, hpos⟩)

open Classical in
/-- **Exact Deletion-Fiber Identity**:
`(m + 1) * (m - 1) * simpleCount s_r - m * simpleCount s = (m + 1) * fiberDelta hm s r s_r`. -/
theorem fiber_delta_eq {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (r : Fin (m + 1))
    (s_r : StepList m) :
    ((m + 1 : ℕ) : ℤ) * (((m - 1 : ℕ) : ℤ) * (simpleCount s_r : ℤ)) -
        (m : ℤ) * (simpleCount s : ℤ) =
      ((m + 1 : ℕ) : ℤ) * fiberDelta hm s r s_r := by
  have hmul : (m : ℤ) * (simpleCount s : ℤ) =
      ((m + 1 : ℕ) : ℤ) *
        ((∑ σ : Equiv.Perm (Fin m), (fiberSimpleGaps s r hm σ).card : ℕ) : ℤ) := by
    exact_mod_cast mul_simpleCount_eq_fiber_sum hm s r
  have hsr : (simpleCount s_r : ℤ) =
      ((survFibers hm s r s_r).card : ℤ) + ((bornFibers hm s r s_r).card : ℤ) := by
    exact_mod_cast simpleCount_eq_surv_add_born hm s r s_r
  have hsum :
      ((∑ σ : Equiv.Perm (Fin m), (fiberSimpleGaps s r hm σ).card : ℕ) : ℤ) =
        (∑ σ ∈ survFibers hm s r s_r, ((fiberSimpleGaps s r hm σ).card : ℤ)) +
        (∑ σ ∈ orphFibers hm s r s_r, ((fiberSimpleGaps s r hm σ).card : ℤ)) := by
    have h := sum_fiberSimpleGaps_eq_surv_add_orph hm s r s_r
    exact_mod_cast h
  have hsurv_sub :
      ∑ σ ∈ survFibers hm s r s_r, (((m - 1 : ℕ) : ℤ) - ((fiberSimpleGaps s r hm σ).card : ℤ)) =
        ((m - 1 : ℕ) : ℤ) * ((survFibers hm s r s_r).card : ℤ) -
          ∑ σ ∈ survFibers hm s r s_r, ((fiberSimpleGaps s r hm σ).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hmul, hsr, hsum]
  unfold fiberDelta
  rw [hsurv_sub]
  ring

open Classical in
/-- **Multiplicity-Weighted Absorption Reduction (`R_mult ≥ 1 → treatProb ≤ 2 / m`)**:
given nonnegative weights `wt : Fin (m + 1) → ℕ` with `0 < ∑ r, wt r` and reduced `m`-step lists
`s_red r : StepList m` satisfying `(s_red r).treatProb ≤ 2 / (m - 1)` whenever `0 < wt r`, if
`0 ≤ ∑ r, (wt r : ℤ) * fiberDelta hm s r (s_red r)`, then `s.treatProb ≤ 2 / m`. -/
theorem treatProb_le_of_weighted_fiber_delta {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 1))
    (wt : Fin (m + 1) → ℕ) (hwt_pos : 0 < ∑ r : Fin (m + 1), wt r)
    (s_red : Fin (m + 1) → StepList m)
    (hIH : ∀ r : Fin (m + 1), 0 < wt r → (s_red r).treatProb ≤ 2 / ((m : ℝ) - 1))
    (hdelta : 0 ≤ ∑ r : Fin (m + 1), (wt r : ℤ) * fiberDelta (by omega : 0 < m) s r (s_red r)) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_fac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hm1_fac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  have hW_pos : (0 : ℝ) < ((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) := by exact_mod_cast hwt_pos
  -- Multiply `hdelta` by `(m + 1) : ℤ` and expand via `fiber_delta_eq`
  have hZ :
      0 ≤ ∑ r : Fin (m + 1),
        (wt r : ℤ) * (((m + 1 : ℕ) : ℤ) * (((m - 1 : ℕ) : ℤ) * (simpleCount (s_red r) : ℤ)) -
          (m : ℤ) * (simpleCount s : ℤ)) := by
    have hmul : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) *
        ∑ r : Fin (m + 1), (wt r : ℤ) * fiberDelta hm0 s r (s_red r) :=
      mul_nonneg (by positivity) hdelta
    rw [Finset.mul_sum] at hmul
    refine le_trans hmul (le_of_eq ?_)
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm, ← fiber_delta_eq hm0 s r (s_red r)]
  have hR :
      ((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) * ((m : ℝ) * (simpleCount s : ℝ)) ≤
        ((m : ℝ) + 1) * (((m : ℝ) - 1) *
          ∑ r : Fin (m + 1), (wt r : ℝ) * (simpleCount (s_red r) : ℝ)) := by
    have hZ_R : (0 : ℝ) ≤
        ((∑ r : Fin (m + 1),
          (wt r : ℤ) * (((m + 1 : ℕ) : ℤ) * (((m - 1 : ℕ) : ℤ) * (simpleCount (s_red r) : ℤ)) -
            (m : ℤ) * (simpleCount s : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hZ
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    push_cast at hZ_R
    rw [hm1_cast] at hZ_R
    have hexpand :
        ∑ r : Fin (m + 1),
          (wt r : ℝ) * (((m : ℝ) + 1) * (((m : ℝ) - 1) * (simpleCount (s_red r) : ℝ)) -
            (m : ℝ) * (simpleCount s : ℝ)) =
        ((m : ℝ) + 1) * (((m : ℝ) - 1) *
          ∑ r : Fin (m + 1), (wt r : ℝ) * (simpleCount (s_red r) : ℝ)) -
        (∑ r : Fin (m + 1), (wt r : ℝ)) * ((m : ℝ) * (simpleCount s : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hexpand] at hZ_R
    have hW_cast : ((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) = ∑ r : Fin (m + 1), (wt r : ℝ) := by
      push_cast; rfl
    rw [hW_cast]
    linarith
  have hIH_sum :
      ∑ r : Fin (m + 1), (wt r : ℝ) * (simpleCount (s_red r) : ℝ) ≤
        ((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) *
          (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)) := by
    have hW_cast : ((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) = ∑ r : Fin (m + 1), (wt r : ℝ) := by
      push_cast; rfl
    rw [hW_cast, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hwr : wt r = 0
    · simp [hwr]
    · have htp := hIH r (Nat.pos_of_ne_zero hwr)
      unfold StepList.treatProb at htp
      rw [div_le_iff₀ hm_fac_pos, ← simpleCount_eq_natCard] at htp
      exact mul_le_mul_of_nonneg_left htp (Nat.cast_nonneg _)
  have hfac : ((m : ℝ) + 1) * (Nat.factorial m : ℝ) = (Nat.factorial (m + 1) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hbound :
      ((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) * ((m : ℝ) * (simpleCount s : ℝ)) ≤
        ((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) * (2 * (Nat.factorial (m + 1) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hIH_sum hm1_pos.le) (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)
    have h2 :
        ((m : ℝ) + 1) * (((m : ℝ) - 1) *
          (((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) *
            (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)))) =
        ((∑ r : Fin (m + 1), wt r : ℕ) : ℝ) * (2 * (Nat.factorial (m + 1) : ℝ)) := by
      rw [← hfac]
      field_simp [hm1_pos.ne']
    linarith
  have hsimple : (m : ℝ) * (simpleCount s : ℝ) ≤ 2 * (Nat.factorial (m + 1) : ℝ) := by
    nlinarith
  unfold StepList.treatProb
  rw [div_le_div_iff₀ hm1_fac_pos hm_pos, ← simpleCount_eq_natCard]
  linarith

open Classical in
/-- **Zero-Orphan / Tiny-Ray Winning Theorem**: if a single step `r` has `orphFibers = ∅`,
satisfies `f_r(σ) ≤ m - 1` on every surviving fiber
(e.g. via `Rwd.Fiber.fiber_card_le_and_dichotomy`),
and `s_r.treatProb ≤ 2 / (m - 1)`, then `s.treatProb ≤ 2 / m`. -/
theorem treatProb_le_of_zero_orphans {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 1))
    (r₀ : Fin (m + 1)) (s_r : StepList m)
    (hIH : s_r.treatProb ≤ 2 / ((m : ℝ) - 1))
    (horph : orphFibers (by omega : 0 < m) s r₀ s_r = ∅)
    (hsurv : ∀ σ ∈ survFibers (by omega : 0 < m) s r₀ s_r,
      (fiberSimpleGaps s r₀ (by omega : 0 < m) σ).card ≤ m - 1) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  let wt : Fin (m + 1) → ℕ := fun r => if r = r₀ then 1 else 0
  have hwt_pos : 0 < ∑ r : Fin (m + 1), wt r := by
    simp [wt]
  refine treatProb_le_of_weighted_fiber_delta hm s wt hwt_pos (fun _ => s_r) ?_ ?_
  · intro r hr
    by_cases heq : r = r₀
    · exact hIH
    · simp [wt, heq] at hr
  · have hsum :
        ∑ r : Fin (m + 1), (wt r : ℤ) * fiberDelta (by omega : 0 < m) s r s_r =
          fiberDelta (by omega : 0 < m) s r₀ s_r := by
      rw [Finset.sum_eq_single r₀]
      · simp [wt]
      · intro r _ hne; simp [wt, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    unfold fiberDelta
    rw [horph, Finset.sum_empty, sub_zero]
    refine add_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun σ hσ => ?_
    have hle : ((fiberSimpleGaps s r₀ (by omega : 0 < m) σ).card : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by
      exact_mod_cast hsurv σ hσ
    linarith

end DepthThree

end Rwd
