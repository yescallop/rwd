/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.TwoThirds.HalfPlaneDepth

/-!
# Universal Scale-Free Whitened Drift Bound & Cut-Invariant Block Pigeonhole

This module formalizes the two deterministic structural ingredients of the Diffusive /
Small-Lyapunov Closure (Theorem 1) in `Rwd/TwoThirds/`:

1. **Universal Scale-Free Quadratic Form Lower Bound (`quadForm_ge_quarter_mul_card`)**:
   under the dyadic two-sided hypothesis relative to `u ≠ 0` (`|J_pos|, |J_neg| ≥ R`), for
   **every** planar direction `v : Plane`,
   $$\frac{R}{4}\,\langle v, u \rangle^2 \le \sum_{i : \mathrm{Fin}\;m} \langle v, s_i \rangle^2.$$
   Equivalently, in the whitened frame `T = Σ⁻¹/²` (`Σ = ∑ s_i s_iᵀ`), the drift vector `-u`
   satisfies `‖T(-u)‖₂ ≤ 2 / √R` unconditionally (scale-free and shear-invariant).
2. **Cut-Invariant Disjoint-Block Pigeonhole (`card_blocks_avoiding_cut_ge`)**:
   given `K` pairwise disjoint subsets `B 0, …, B (K - 1)` of `Fin m` and any single cut point
   `c : Fin m`, at least `K - 1` blocks avoid `c` (so cutting a cyclic walk at `v_{max, y}`
   destroys at most one contiguous block, leaving `K - 1` intact open sub-walks whose simplicity
   is `GL₂(ℝ)`-invariant).
-/

@[expose] public section

namespace Rwd

/-- **Universal Scale-Free Quadratic Form Lower Bound**: under the dyadic two-sided hypothesis
relative to `u ≠ 0` (`|J_pos|, |J_neg| ≥ R`), every planar vector `v : Plane` satisfies
`(R : ℝ) / 4 * (chordDot2 v u) ^ 2 ≤ ∑ i : Fin m, (chordDot2 v (s i)) ^ 2`. -/
theorem quadForm_ge_quarter_mul_card {m : ℕ} (s : Fin m → Plane)
    {u : Plane} (hu : u ≠ 0) (J_pos J_neg : Finset (Fin m)) (R : ℕ)
    (hpos_card : R ≤ J_pos.card) (hneg_card : R ≤ J_neg.card)
    (hpos : ∀ i ∈ J_pos, chordDot2 u u / 2 < chordDot2 u (s i) ∧ 0 < det2 u (s i))
    (hneg : ∀ i ∈ J_neg, chordDot2 u u / 2 < chordDot2 u (s i) ∧ det2 u (s i) < 0)
    (v : Plane) :
    (R : ℝ) / 4 * (chordDot2 v u) ^ 2 ≤ ∑ i : Fin m, (chordDot2 v (s i)) ^ 2 := by
  rcases lt_trichotomy (chordDot2 v u) 0 with hlt | heq | hgt
  · rcases exists_halfPlane_deep_subset_neg s hu hlt J_pos J_neg R hpos_card hneg_card hpos hneg
      with ⟨J, _, hJ_card, hJ⟩
    have hterm : ∀ i ∈ J, (chordDot2 v u) ^ 2 / 4 ≤ (chordDot2 v (s i)) ^ 2 := by
      intro i hi
      have h1 : chordDot2 v (s i) < chordDot2 v u / 2 := hJ i hi
      nlinarith
    have hsumJ : (J.card : ℝ) * ((chordDot2 v u) ^ 2 / 4) ≤
        ∑ i ∈ J, (chordDot2 v (s i)) ^ 2 := by
      calc (J.card : ℝ) * ((chordDot2 v u) ^ 2 / 4)
          = ∑ _i ∈ J, (chordDot2 v u) ^ 2 / 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ J, (chordDot2 v (s i)) ^ 2 := Finset.sum_le_sum hterm
    have hsub : ∑ i ∈ J, (chordDot2 v (s i)) ^ 2 ≤ ∑ i : Fin m, (chordDot2 v (s i)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
    have hR : (R : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ_card
    have hsq : 0 ≤ (chordDot2 v u) ^ 2 / 4 := by positivity
    nlinarith
  · rw [heq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · rcases exists_halfPlane_deep_subset_pos s hu hgt J_pos J_neg R hpos_card hneg_card hpos hneg
      with ⟨J, _, hJ_card, hJ⟩
    have hterm : ∀ i ∈ J, (chordDot2 v u) ^ 2 / 4 ≤ (chordDot2 v (s i)) ^ 2 := by
      intro i hi
      have h1 : chordDot2 v u / 2 < chordDot2 v (s i) := hJ i hi
      nlinarith
    have hsumJ : (J.card : ℝ) * ((chordDot2 v u) ^ 2 / 4) ≤
        ∑ i ∈ J, (chordDot2 v (s i)) ^ 2 := by
      calc (J.card : ℝ) * ((chordDot2 v u) ^ 2 / 4)
          = ∑ _i ∈ J, (chordDot2 v u) ^ 2 / 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ J, (chordDot2 v (s i)) ^ 2 := Finset.sum_le_sum hterm
    have hsub : ∑ i ∈ J, (chordDot2 v (s i)) ^ 2 ≤ ∑ i : Fin m, (chordDot2 v (s i)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
    have hR : (R : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ_card
    have hsq : 0 ≤ (chordDot2 v u) ^ 2 / 4 := by positivity
    nlinarith

open Classical in
/-- **Cut-Invariant Disjoint-Block Pigeonhole**: given `K` pairwise disjoint finite sets
`B 0, …, B (K - 1)` and any single cut element `c`, at most one block contains `c`, so at least
`K - 1` blocks avoid `c`. -/
theorem card_blocks_avoiding_cut_ge {α : Type*} {K : ℕ} (B : Fin K → Finset α)
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) (c : α) :
    K - 1 ≤ (Finset.univ.filter fun i : Fin K => c ∉ B i).card := by
  have hhit_le : (Finset.univ.filter fun i : Fin K => c ∈ B i).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hci : c ∈ B i := (Finset.mem_filter.mp hi).2
    have hcj : c ∈ B j := (Finset.mem_filter.mp hj).2
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hci hcj
  have hsum : (Finset.univ.filter fun i : Fin K => c ∈ B i).card +
      (Finset.univ.filter fun i : Fin K => c ∉ B i).card = K := by
    have hpart : (Finset.univ : Finset (Fin K)) =
        (Finset.univ.filter fun i : Fin K => c ∈ B i) ∪
        (Finset.univ.filter fun i : Fin K => c ∉ B i) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact Classical.em _
    have hd : Disjoint (Finset.univ.filter fun i : Fin K => c ∈ B i)
        (Finset.univ.filter fun i : Fin K => c ∉ B i) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hd, ← hpart, Finset.card_univ, Fintype.card_fin]
  omega

end Rwd
