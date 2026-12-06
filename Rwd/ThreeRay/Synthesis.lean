/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HighDepth
public import Rwd.DepthTwo
public import Rwd.ThreeRay.Unbalanced
public import Rwd.ThreeRay.GeneralKPoly
public import Rwd.ThreeRay.TripleSparsity
public import Rwd.ThreeRay.DominantPairGeneral
public import Rwd.ThreeRay.MultiTinyCGeneral

/-!
# Unified Exact `2 / (n - 1)` Theorem for Three-Ray Step Lists

This module unifies all exact `2 / (n - 1)` bounds for planar zero-sum step lists supported on
three positively spanning rays `(uA, uB, uC)` with ray counts `(nA, nB, nC)`:

1. **Exact Tukey Depth of Three-Ray Step Lists (`threeRay_not_hasClosedDepth`)**:
   Every three-ray step list `(nA, nB, nC)` with `det2 uB uC ≠ 0` and positive step lengths has
   Tukey depth at least `d = min nA (min nB nC)`, i.e., `¬ s.HasClosedDepth (d - 1)`.
2. **Exact Origin-Enclosing Triple Lower Bound (`threeRay_enclosingTripleCount_ge`)**:
   Every triple choosing one step from each of the three rays is origin-enclosing, so
   `nA * nB * nC ≤ s.enclosingTripleCount`.
3. **Triple-Rich Three-Ray Bound (`threeRay_stepList_treatProb_le_tripleRich`)**:
   Whenever `(162 / 65) · n · (n - 1) · log n ≤ nA · nB · nC` (in particular covering the entire
   balanced three-ray regime all the way down to `min(nA, nB, nC) = O(log n)`),
   `s.treatProb ≤ 2 / (n - 1)`.
4. **High-Depth Three-Ray Bound (`threeRay_stepList_treatProb_le_highDepth`)**:
   Whenever `4 √(n log n) ≤ min nA (min nB nC)`, `s.treatProb ≤ 2 / (n - 1)`.
5. **Master Three-Ray Theorem (`threeRay_stepList_treatProb_le_master`)**:
   For ANY zero-sum step list `s : StepList (nB + nC + nA)` supported on ANY three rays
   `uA, uB, uC` (`det2 uB uC ≠ 0`) with `nA ≥ 1, nB ≥ 1, nC ≥ 1` positive steps in ANY index
   order `e`, `s.treatProb ≤ 2 / (n - 1)` holds whenever ANY of the following holds:
   * `nA ≤ 3` or `nB ≤ 3` or `nC ≤ 3` (all depth-1, depth-2, and depth-3 three-ray step lists
     unconditionally, regardless of which ray has size `≤ 3`!),
   * `4 · nA² · nB ≤ nC` or `4 · nA² · nC ≤ nB` (general-`k` quadratic unbalanced),
   * `(162 / 65) · n · (n - 1) · log n ≤ nA · nB · nC` (triple-rich / balanced down to `O(log n)`),
   * `4 √(n log n) ≤ min nA (min nB nC)` (high-depth three-ray).
-/

@[expose] public section

namespace Rwd

/-- Every three-ray zero-sum step list `(nA, nB, nC)` with `det2 uB uC ≠ 0` and positive lengths
has closed Tukey depth at least `min nA (min nB nC)`. -/
theorem threeRay_not_hasClosedDepth {nA nB nC : ℕ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (_hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA)) :
    ¬ s.HasClosedDepth (min nA (min nB nC) - 1) := by
  rintro ⟨U, ℓ, hcard, ⟨x₀, _, hx₀⟩, hle⟩
  let d := min nA (min nB nC)
  have hd_pos : 1 ≤ d := by omega
  have hB_sub : 0 < ℓ uB → nB ≤ U.card := by
    intro hpos
    let fB : Fin nB → Fin (nB + nC + nA) := fun j => e ⟨j.val, by omega⟩
    have hfB_inj : Function.Injective fB := fun j₁ j₂ h =>
      Fin.ext (by have := congrArg Fin.val (e.injective h); simpa using this)
    have hfB_mem : ∀ j : Fin nB, fB j ∈ U := by
      intro j; by_contra hnot
      have hle_j := hle (fB j) hnot
      have hstep := hs ⟨j.val, by omega⟩
      rw [dite_eq_left j.isLt] at hstep
      have hpos_j : 0 < ℓ (s.steps (fB j)) := by
        change 0 < ℓ (s.steps (e ⟨j.val, by omega⟩))
        rw [hstep, map_smul, smul_eq_mul]
        exact mul_pos (hb j) hpos
      linarith
    have hcard_img : (Finset.univ.image fB).card = nB := by
      rw [Finset.card_image_of_injective _ hfB_inj, Finset.card_univ, Fintype.card_fin]
    exact hcard_img.symm.le.trans
      (Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hfB_mem j))
  have hC_sub : 0 < ℓ uC → nC ≤ U.card := by
    intro hpos
    let fC : Fin nC → Fin (nB + nC + nA) := fun r => e ⟨nB + r.val, by omega⟩
    have hfC_inj : Function.Injective fC := fun r₁ r₂ h =>
      Fin.ext (by have := congrArg Fin.val (e.injective h); dsimp at this; omega)
    have hfC_mem : ∀ r : Fin nC, fC r ∈ U := by
      intro r; by_contra hnot
      have hle_r := hle (fC r) hnot
      have hstep := hs ⟨nB + r.val, by omega⟩
      have hnot1 : ¬ nB + r.val < nB := by omega
      have h2 : nB + r.val < nB + nC := by omega
      rw [dite_eq_right hnot1, dite_eq_left h2] at hstep
      have hpos_r : 0 < ℓ (s.steps (fC r)) := by
        change 0 < ℓ (s.steps (e ⟨nB + r.val, by omega⟩))
        rw [hstep, map_smul, smul_eq_mul]
        exact mul_pos (hc ⟨nB + r.val - nB, by omega⟩) hpos
      linarith
    have hcard_img : (Finset.univ.image fC).card = nC := by
      rw [Finset.card_image_of_injective _ hfC_inj, Finset.card_univ, Fintype.card_fin]
    exact hcard_img.symm.le.trans
      (Finset.card_le_card (Finset.image_subset_iff.mpr fun r _ => hfC_mem r))
  have hA_sub : 0 < ℓ uA → nA ≤ U.card := by
    intro hpos
    let fA : Fin nA → Fin (nB + nC + nA) := fun i => e ⟨nB + nC + i.val, by omega⟩
    have hfA_inj : Function.Injective fA := fun i₁ i₂ h =>
      Fin.ext (by have := congrArg Fin.val (e.injective h); dsimp at this; omega)
    have hfA_mem : ∀ i : Fin nA, fA i ∈ U := by
      intro i; by_contra hnot
      have hle_i := hle (fA i) hnot
      have hstep := hs ⟨nB + nC + i.val, by omega⟩
      have hnot1 : ¬ nB + nC + i.val < nB := by omega
      have hnot2 : ¬ nB + nC + i.val < nB + nC := by omega
      rw [dite_eq_right hnot1, dite_eq_right hnot2] at hstep
      have hpos_i : 0 < ℓ (s.steps (fA i)) := by
        change 0 < ℓ (s.steps (e ⟨nB + nC + i.val, by omega⟩))
        rw [hstep, map_smul, smul_eq_mul]
        exact mul_pos (ha ⟨nB + nC + i.val - (nB + nC), by omega⟩) hpos
      linarith
    have hcard_img : (Finset.univ.image fA).card = nA := by
      rw [Finset.card_image_of_injective _ hfA_inj, Finset.card_univ, Fintype.card_fin]
    exact hcard_img.symm.le.trans
      (Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hfA_mem i))
  let i₀ := e.symm x₀
  have hx₀_eq : s.steps x₀ = s.steps (e i₀) := by simp [i₀]
  rw [hx₀_eq, hs i₀] at hx₀
  by_cases h1 : i₀.val < nB
  · rw [dite_eq_left h1, map_smul, smul_eq_mul] at hx₀
    have hpos : 0 < ℓ uB := (mul_pos_iff_of_pos_left (hb ⟨i₀.val, h1⟩)).mp hx₀
    have := hB_sub hpos; omega
  · by_cases h2 : i₀.val < nB + nC
    · rw [dite_eq_right h1, dite_eq_left h2, map_smul, smul_eq_mul] at hx₀
      have hpos : 0 < ℓ uC := (mul_pos_iff_of_pos_left (hc ⟨i₀.val - nB, by omega⟩)).mp hx₀
      have := hC_sub hpos; omega
    · rw [dite_eq_right h1, dite_eq_right h2, map_smul, smul_eq_mul] at hx₀
      have hpos : 0 < ℓ uA := (mul_pos_iff_of_pos_left (ha ⟨i₀.val - (nB + nC), by omega⟩)).mp hx₀
      have := hA_sub hpos; omega

/-- Helper: positive-weight ray balance `SB • uB + SC • uC + SA • uA = 0` for any three-ray
zero-sum step list. -/
private lemma threeRay_sum_rays {nA nB nC : ℕ}
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA)) :
    (∑ j : Fin nB, b j) • uB + (∑ r : Fin nC, c r) • uC + (∑ i : Fin nA, a i) • uA = 0 := by
  have h0 : ∑ i : Fin (nB + nC + nA), s.steps (e i) = 0 := by
    rw [Equiv.sum_comp e s.steps]; exact s.sum_eq_zero
  let fB := Finset.univ.filter fun i : Fin (nB + nC + nA) => i.val < nB
  let fC := Finset.univ.filter fun i : Fin (nB + nC + nA) => nB ≤ i.val ∧ i.val < nB + nC
  let fA := Finset.univ.filter fun i : Fin (nB + nC + nA) => nB + nC ≤ i.val
  have hunion : (Finset.univ : Finset (Fin (nB + nC + nA))) = (fB ∪ fC) ∪ fA := by
    ext i; simp only [fB, fC, fA, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]; omega
  have hd1 : Disjoint fB fC := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd2 : Disjoint (fB ∪ fC) fA := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hb' | hc'
    · have := (Finset.mem_filter.mp hb').2; omega
    · have := (Finset.mem_filter.mp hc').2; omega
  rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1] at h0
  have hsB : ∑ i ∈ fB, s.steps (e i) = (∑ j : Fin nB, b j) • uB := by
    rw [Finset.sum_smul]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by rw [hs i, dite_eq_left (Finset.mem_filter.mp hi).2])
  have hsC : ∑ i ∈ fC, s.steps (e i) = (∑ r : Fin nC, c r) • uC := by
    rw [Finset.sum_smul]
    refine Finset.sum_bij (fun i hi => ⟨i.val - nB, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun r _ => ⟨⟨nB + r.val, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        rw [hs i, dite_eq_right (show ¬ i.val < nB by omega), dite_eq_left h2])
  have hsA : ∑ i ∈ fA, s.steps (e i) = (∑ l : Fin nA, a l) • uA := by
    rw [Finset.sum_smul]
    refine Finset.sum_bij (fun i hi => ⟨i.val - (nB + nC), by
      have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun l _ => ⟨⟨nB + nC + l.val, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).2
        rw [hs i, dite_eq_right (show ¬ i.val < nB by omega),
          dite_eq_right (show ¬ i.val < nB + nC by omega)])
  rw [hsB, hsC, hsA] at h0; exact h0

/-- **Exact Origin-Enclosing Triple Lower Bound for Three-Ray Step Lists**:
every triple choosing one step from each of the three rays is origin-enclosing, so
`nA * nB * nC ≤ s.enclosingTripleCount`. -/
theorem threeRay_enclosingTripleCount_ge {nA nB nC : ℕ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA)) :
    nA * nB * nC ≤ s.enclosingTripleCount := by
  classical
  set SA : ℝ := ∑ i : Fin nA, a i
  set SB : ℝ := ∑ j : Fin nB, b j
  set SC : ℝ := ∑ r : Fin nC, c r
  have hSA : 0 < SA := Finset.sum_pos (fun i _ => ha i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSB : 0 < SB := Finset.sum_pos (fun j _ => hb j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSC : 0 < SC := Finset.sum_pos (fun r _ => hc r) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum := threeRay_sum_rays s uA uB uC e a b c hs
  have hA_eq : SA • uA = -(SB • uB + SC • uC) := eq_neg_of_add_eq_zero_right hsum
  have hdetAB : SA * det2 uA uB = SC * det2 uB uC := by
    have h1 : det2 (SA • uA) uB = SA * det2 uA uB := by
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have h2 : det2 (-(SB • uB + SC • uC)) uB = SC * det2 uB uC := by
      simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [← h1, hA_eq, h2]
  have hdetCA : SA * det2 uC uA = SB * det2 uB uC := by
    have h1 : det2 uC (SA • uA) = SA * det2 uC uA := by
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have h2 : det2 uC (-(SB • uB + SC • uC)) = SB * det2 uB uC := by
      simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [← h1, hA_eq, h2]
  let φ : (Fin nA × Fin nB) × Fin nC → Finset (Fin (nB + nC + nA)) := fun p =>
    {e ⟨nB + nC + p.1.1.val, by omega⟩, e ⟨p.1.2.val, by omega⟩, e ⟨nB + p.2.val, by omega⟩}
  have hcard_dom : ((Finset.univ : Finset ((Fin nA × Fin nB) × Fin nC)).card) = nA * nB * nC := by
    simp [Finset.card_univ]
  rw [← hcard_dom, StepList.enclosingTripleCount]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set idxA : Fin (nB + nC + nA) := e ⟨nB + nC + p.1.1.val, by omega⟩
    set idxB : Fin (nB + nC + nA) := e ⟨p.1.2.val, by omega⟩
    set idxC : Fin (nB + nC + nA) := e ⟨nB + p.2.val, by omega⟩
    have hAB_ne : idxA ≠ idxB := fun h => by
      have := congrArg Fin.val (e.injective h); dsimp at this; omega
    have hAC_ne : idxA ≠ idxC := fun h => by
      have := congrArg Fin.val (e.injective h); dsimp at this; omega
    have hBC_ne : idxB ≠ idxC := fun h => by
      have := congrArg Fin.val (e.injective h); dsimp at this; omega
    have hcard3 : ({idxA, idxB, idxC} : Finset (Fin (nB + nC + nA))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hAB_ne, hAC_ne]),
        Finset.card_pair hBC_ne]
    have hsA : s.steps idxA = a p.1.1 • uA := by
      change s.steps (e ⟨nB + nC + p.1.1.val, by omega⟩) = _
      rw [hs, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
      congr 2; ext; dsimp; omega
    have hsB : s.steps idxB = b p.1.2 • uB := by
      change s.steps (e ⟨p.1.2.val, by omega⟩) = _
      rw [hs, dite_eq_left p.1.2.isLt]
    have hsC : s.steps idxC = c p.2 • uC := by
      change s.steps (e ⟨nB + p.2.val, by omega⟩) = _
      rw [hs, dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
      congr 2; ext; dsimp; omega
    have hdet_scale : ∀ (r₁ r₂ : ℝ) (v₁ v₂ : Plane),
        det2 (r₁ • v₁) (r₂ • v₂) = r₁ * r₂ * det2 v₁ v₂ := fun r₁ r₂ v₁ v₂ => by
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · refine ⟨hcard3, idxC, idxB, idxA, ?_, ?_, ?_, ?_⟩
      · ext x; simp only [φ, idxA, idxB, idxC, Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hsC, hsB, hdet_scale, show det2 uC uB = -det2 uB uC by simp [det2]; ring]
        exact mul_pos (mul_pos (hc p.2) (hb p.1.2)) (neg_pos.mpr hneg)
      · rw [hsB, hsA, hdet_scale, show det2 uB uA = -det2 uA uB by simp [det2]; ring]
        have hAB_neg : det2 uA uB < 0 := by nlinarith
        exact mul_pos (mul_pos (hb p.1.2) (ha p.1.1)) (neg_pos.mpr hAB_neg)
      · rw [hsA, hsC, hdet_scale, show det2 uA uC = -det2 uC uA by simp [det2]; ring]
        have hCA_neg : det2 uC uA < 0 := by nlinarith
        exact mul_pos (mul_pos (ha p.1.1) (hc p.2)) (neg_pos.mpr hCA_neg)
    · refine ⟨hcard3, idxA, idxB, idxC, rfl, ?_, ?_, ?_⟩
      · rw [hsA, hsB, hdet_scale]
        have hAB_pos : 0 < det2 uA uB := by nlinarith
        exact mul_pos (mul_pos (ha p.1.1) (hb p.1.2)) hAB_pos
      · rw [hsB, hsC, hdet_scale]
        exact mul_pos (mul_pos (hb p.1.2) (hc p.2)) hpos
      · rw [hsC, hsA, hdet_scale]
        have hCA_pos : 0 < det2 uC uA := by nlinarith
        exact mul_pos (mul_pos (hc p.2) (ha p.1.1)) hCA_pos
  · intro p₁ _ p₂ _ heq
    have hmemA : e ⟨nB + nC + p₁.1.1.val, by omega⟩ ∈ φ p₂ := by
      rw [← heq]; simp [φ]
    have hmemB : e ⟨p₁.1.2.val, by omega⟩ ∈ φ p₂ := by
      rw [← heq]; simp [φ]
    have hmemC : e ⟨nB + p₁.2.val, by omega⟩ ∈ φ p₂ := by
      rw [← heq]; simp [φ]
    simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hmemA hmemB hmemC
    have hA_eq : p₁.1.1 = p₂.1.1 := by
      rcases hmemA with h | h | h
      · exact Fin.ext (by have := congrArg Fin.val (e.injective h); dsimp at this; omega)
      · exfalso; have := congrArg Fin.val (e.injective h); dsimp at this; omega
      · exfalso; have := congrArg Fin.val (e.injective h); dsimp at this; omega
    have hB_eq : p₁.1.2 = p₂.1.2 := by
      rcases hmemB with h | h | h
      · exfalso; have := congrArg Fin.val (e.injective h); dsimp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val (e.injective h); dsimp at this; omega)
      · exfalso; have := congrArg Fin.val (e.injective h); dsimp at this; omega
    have hC_eq : p₁.2 = p₂.2 := by
      rcases hmemC with h | h | h
      · exfalso; have := congrArg Fin.val (e.injective h); dsimp at this; omega
      · exfalso; have := congrArg Fin.val (e.injective h); dsimp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val (e.injective h); dsimp at this; omega)
    exact Prod.ext (Prod.ext hA_eq hB_eq) hC_eq

/-- **Triple-Rich Three-Ray Bound**:
for ANY three-ray zero-sum step list `(nA, nB, nC)` with `det2 uB uC ≠ 0`, whenever
`(162 / 65) * n * (n - 1) * log n ≤ nA * nB * nC` (where `n = nB + nC + nA`),
`s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1)`.
This covers the entire balanced three-ray regime down to `min(nA, nB, nC) = O(log n)`! -/
theorem threeRay_stepList_treatProb_le_tripleRich {nA nB nC : ℕ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (hrich : (162 : ℝ) / 65 * ((nB + nC + nA : ℕ) : ℝ) * (((nB + nC + nA : ℕ) : ℝ) - 1) *
        Real.log ((nB + nC + nA : ℕ) : ℝ) ≤ ((nA * nB * nC : ℕ) : ℝ))
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA)) :
    s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1) := by
  have hge4 : 4 ≤ nB + nC + nA := by
    by_contra hlt; push Not at hlt
    have h3 : nB + nC + nA = 3 := by omega
    have hprod1 : nA * nB * nC = 1 := by
      have : nA = 1 := by omega
      have : nB = 1 := by omega
      have : nC = 1 := by omega
      subst_vars; norm_num
    rw [h3, hprod1] at hrich
    have hlog : (2 / 3 : ℝ) ≤ Real.log (3 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    push_cast at hrich; nlinarith
  have htri : ((nA * nB * nC : ℕ) : ℝ) ≤ (s.enclosingTripleCount : ℝ) := by
    exact_mod_cast threeRay_enclosingTripleCount_ge hA hB hC s uA uB uC hdet e a b c ha hb hc hs
  have hres := s.treatProb_le_two_div_of_enclosingTripleCount hge4 (le_trans hrich htri)
  simpa [Nat.cast_add] using hres

/-- **High-Depth Three-Ray Bound**:
for any three-ray zero-sum step list `(nA, nB, nC)` with `det2 uB uC ≠ 0` and
`4 √(n log n) ≤ min nA (min nB nC)`, `s.treatProb ≤ 2 / (n - 1)`. -/
theorem threeRay_stepList_treatProb_le_highDepth {nA nB nC : ℕ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (hhigh : 4 * Real.sqrt (((nB + nC + nA : ℕ) : ℝ) * Real.log ((nB + nC + nA : ℕ) : ℝ)) ≤
      ((min nA (min nB nC) : ℕ) : ℝ))
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA)) :
    s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1) := by
  have hge4 : 4 ≤ nB + nC + nA := by
    by_contra hlt; push Not at hlt
    have h3 : nB + nC + nA = 3 := by omega
    have hmin1 : min nA (min nB nC) = 1 := by omega
    rw [h3, hmin1] at hhigh
    have hlog : (2 / 3 : ℝ) ≤ Real.log (3 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hsq : (1 : ℝ) ≤ Real.sqrt ((3 : ℝ) * Real.log 3) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    push_cast at hhigh; linarith
  have hnot := threeRay_not_hasClosedDepth hA hB hC s uA uB uC hdet e a b c ha hb hc hs
  have hres := s.treatProb_le_two_div_of_highDepth hge4 (by omega) hnot hhigh
  simpa [Nat.cast_add] using hres

/-- Helper: cyclic ray rotation `(nA, nB, nC) → (nB, nC, nA)` preserving `treatProb` and ray
non-collinearity. -/
private lemma threeRay_stepList_rotate_rays {nA nB nC : ℕ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (_hc : ∀ r, 0 < c r)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA)) :
    ∃ (s' : StepList (nC + nA + nB)) (e' : Equiv.Perm (Fin (nC + nA + nB))),
      s'.treatProb = s.treatProb ∧
      det2 uC uA ≠ 0 ∧
      ∀ i : Fin (nC + nA + nB),
        s'.steps (e' i) =
          if h1 : i.val < nC then (c ⟨i.val, h1⟩ • uC)
          else if h2 : i.val < nC + nA then (a ⟨i.val - nC, by omega⟩ • uA)
          else (b ⟨i.val - (nC + nA), by omega⟩ • uB) := by
  have hsum := threeRay_sum_rays s uA uB uC e a b c hs
  set SA : ℝ := ∑ i : Fin nA, a i
  set SB : ℝ := ∑ j : Fin nB, b j
  have hSA : 0 < SA := Finset.sum_pos (fun i _ => ha i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSB : 0 < SB := Finset.sum_pos (fun j _ => hb j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hdetCA : det2 uC uA ≠ 0 := by
    have hA_eq : SA • uA = -(SB • uB + (∑ r : Fin nC, c r) • uC) :=
      eq_neg_of_add_eq_zero_right hsum
    have hmul : SA * det2 uC uA = SB * det2 uB uC := by
      have h1 : det2 uC (SA • uA) = SA * det2 uC uA := by
        simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have h2 : det2 uC (-(SB • uB + (∑ r : Fin nC, c r) • uC)) = SB * det2 uB uC := by
        simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [← h1, hA_eq, h2]
    intro h0; rw [h0, mul_zero] at hmul
    exact (mul_ne_zero (ne_of_gt hSB) hdet) hmul.symm
  let rot : Fin (nC + nA + nB) ≃ Fin (nB + nC + nA) :=
    { toFun := fun i =>
        if h1 : i.val < nC + nA then ⟨nB + i.val, by omega⟩
        else ⟨i.val - (nC + nA), by have := i.isLt; omega⟩
      invFun := fun i =>
        if h1 : i.val < nB then ⟨nC + nA + i.val, by omega⟩
        else ⟨i.val - nB, by have := i.isLt; omega⟩
      left_inv := fun i => by
        have hi := i.isLt; ext; dsimp only
        by_cases h1 : i.val < nC + nA
        · have ha : ¬ nB + i.val < nB := by omega
          simp [h1, ha]
        · have ha : i.val - (nC + nA) < nB := by omega
          simp [h1, ha]; omega
      right_inv := fun i => by
        have hi := i.isLt; ext; dsimp only
        by_cases h1 : i.val < nB
        · have ha : ¬ nC + nA + i.val < nC + nA := by omega
          simp [h1, ha]
        · have ha : i.val - nB < nC + nA := by omega
          simp [h1, ha]; omega }
  let eCast : Fin (nC + nA + nB) ≃ Fin (nB + nC + nA) := finCongr (by omega)
  let s' : StepList (nC + nA + nB) :=
    { steps := fun i => s.steps (eCast i)
      nonzero := fun i => s.nonzero (eCast i)
      sum_eq_zero := by rw [Equiv.sum_comp eCast s.steps, s.sum_eq_zero] }
  have hprob : s'.treatProb = s.treatProb := by
    have haux : ∀ {n m : ℕ} (h : n = m) (t : StepList n),
        (StepList.mk (fun i : Fin m => t.steps (finCongr h.symm i))
          (fun i => t.nonzero _)
          (by rw [Equiv.sum_comp (finCongr h.symm) t.steps, t.sum_eq_zero])).treatProb =
        t.treatProb := by
      rintro n _ rfl t; rfl
    exact haux (by omega : nB + nC + nA = nC + nA + nB) s
  let e' : Equiv.Perm (Fin (nC + nA + nB)) := rot.trans (e.trans eCast.symm)
  refine ⟨s', e', hprob, hdetCA, fun i => ?_⟩
  change s.steps (e (rot i)) = _
  rw [hs (rot i)]
  by_cases h1 : i.val < nC
  · have h1' : i.val < nC + nA := by omega
    have hv : (rot i).val = nB + i.val := by simp [rot, h1']
    have ha : ¬ (rot i).val < nB := by omega
    have hb : (rot i).val < nB + nC := by omega
    rw [dite_eq_left h1, dite_eq_right ha, dite_eq_left hb]
    congr 2; ext; dsimp; omega
  · by_cases h2 : i.val < nC + nA
    · have hv : (rot i).val = nB + i.val := by simp [rot, h2]
      have ha : ¬ (rot i).val < nB := by omega
      have hb : ¬ (rot i).val < nB + nC := by omega
      rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right ha, dite_eq_right hb]
      congr 2; ext; dsimp; omega
    · have hv : (rot i).val = i.val - (nC + nA) := by simp [rot, h2]
      have ha : (rot i).val < nB := by have := i.isLt; omega
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left ha]
      congr 2; ext; dsimp; omega

/-- **Master Three-Ray Exact `2 / (n - 1)` Theorem**:
for ANY zero-sum step list `s : StepList (nB + nC + nA)` supported on ANY three rays
`uA, uB, uC : Plane` (`det2 uB uC ≠ 0`) with `nA, nB, nC ≥ 1` positive steps in ANY index order
`e`, `s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1)` holds whenever ANY of the following holds:
* `nA ≤ 3` or `nB ≤ 3` or `nC ≤ 3` (all depth-1, depth-2, and depth-3 three-ray step lists
  unconditionally, regardless of which ray has size `≤ 3`!), OR
* `4 * nA ^ 2 * nB ≤ nC` or `4 * nA ^ 2 * nC ≤ nB` (polynomial unbalanced), OR
* `(162 / 65) * n * (n - 1) * log n ≤ nA * nB * nC` (triple-rich / balanced down to `O(log n)`), OR
* `4 √(n log n) ≤ min nA (min nB nC)` (high-depth). -/
theorem threeRay_stepList_treatProb_le_master {nA nB nC : ℕ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (hregime : nA ≤ 3 ∨ nB ≤ 3 ∨ nC ≤ 3 ∨
      4 * nA ^ 2 * nB ≤ nC ∨
      4 * nA ^ 2 * nC ≤ nB ∨
      (162 : ℝ) / 65 * ((nB + nC + nA : ℕ) : ℝ) * (((nB + nC + nA : ℕ) : ℝ) - 1) *
          Real.log ((nB + nC + nA : ℕ) : ℝ) ≤ ((nA * nB * nC : ℕ) : ℝ) ∨
      4 * Real.sqrt (((nB + nC + nA : ℕ) : ℝ) * Real.log ((nB + nC + nA : ℕ) : ℝ)) ≤
        ((min nA (min nB nC) : ℕ) : ℝ))
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA)) :
    s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1) := by
  -- Helper for `nA ≤ 3` (handles `nA ∈ {1, 2, 3}`):
  have hle3 : ∀ {mA mB mC : ℕ}, 1 ≤ mA → 1 ≤ mB → 1 ≤ mC → mA ≤ 3 →
      ∀ (t : StepList (mB + mC + mA)) (vA vB vC : Plane), det2 vB vC ≠ 0 →
      ∀ (e' : Equiv.Perm (Fin (mB + mC + mA)))
        (a' : Fin mA → ℝ) (b' : Fin mB → ℝ) (c' : Fin mC → ℝ),
      (∀ i, 0 < a' i) → (∀ j, 0 < b' j) → (∀ r, 0 < c' r) →
      (∀ i : Fin (mB + mC + mA),
        t.steps (e' i) =
          if h1 : i.val < mB then (b' ⟨i.val, h1⟩ • vB)
          else if h2 : i.val < mB + mC then (c' ⟨i.val - mB, by omega⟩ • vC)
          else (a' ⟨i.val - (mB + mC), by omega⟩ • vA)) →
      t.treatProb ≤ 2 / ((mB + mC + mA : ℝ) - 1) := by
    intro mA mB mC hmA hmB hmC hmA3 t vA vB vC hdet' e' a' b' c' ha' hb' hc' ht
    by_cases hmA2 : mA ≤ 2
    · let D : ℝ := det2 vB vC
      let ℓ : Plane →ₗ[ℝ] ℝ :=
        { toFun := fun p => (det2 p vB + det2 vC p) / D
          map_add' := fun p q => by simp only [det2, Prod.fst_add, Prod.snd_add]; ring
          map_smul' := fun r p => by
            simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
      have hℓB : ℓ vB = -1 := by
        simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [div_eq_iff hdet']; simp only [det2]; ring
      have hℓC : ℓ vC = -1 := by
        simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [div_eq_iff hdet']; simp only [det2]; ring
      have hℓA : 0 < ℓ vA := by
        have hsum := threeRay_sum_rays t vA vB vC e' a' b' c' ht
        have h0 : ℓ ((∑ j : Fin mB, b' j) • vB + (∑ r : Fin mC, c' r) • vC +
            (∑ l : Fin mA, a' l) • vA) = 0 := by rw [hsum, map_zero]
        simp only [map_add, map_smul, smul_eq_mul, hℓB, hℓC] at h0
        have hSA : 0 < ∑ l : Fin mA, a' l := Finset.sum_pos (fun l _ => ha' l)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hSB : 0 < ∑ j : Fin mB, b' j := Finset.sum_pos (fun j _ => hb' j)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hSC : 0 < ∑ r : Fin mC, c' r := Finset.sum_pos (fun r _ => hc' r)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        nlinarith
      have hd2 : t.HasClosedDepthTwo := by
        refine ⟨e' ⟨mB + mC, by omega⟩, e' ⟨mB + mC + (mA - 1), by omega⟩, ℓ, ?_, ?_⟩
        · rw [ht ⟨mB + mC, by omega⟩, dite_eq_right (show ¬ mB + mC < mB by omega),
            dite_eq_right (show ¬ mB + mC < mB + mC by omega), map_smul, smul_eq_mul]
          exact mul_pos (ha' _) hℓA
        · intro j hj1 hj2
          let i := e'.symm j
          have hj_eq : j = e' i := (Equiv.apply_symm_apply e' j).symm
          have hi_lt : i.val < mB + mC := by
            by_contra hge; push Not at hge
            have h01 : i.val = mB + mC ∨ i.val = mB + mC + (mA - 1) := by have := i.isLt; omega
            rcases h01 with h0 | h1
            · exact hj1 (hj_eq.trans (congrArg e' (Fin.ext h0)))
            · exact hj2 (hj_eq.trans (congrArg e' (Fin.ext h1)))
          rw [hj_eq, ht i]
          by_cases h1 : i.val < mB
          · rw [dite_eq_left h1, map_smul, smul_eq_mul, hℓB]; linarith [hb' ⟨i.val, h1⟩]
          · rw [dite_eq_right h1, dite_eq_left hi_lt, map_smul, smul_eq_mul, hℓC]
            linarith [hc' ⟨i.val - mB, by omega⟩]
      simpa [Nat.cast_add] using t.treatProb_le_of_closedDepthTwo (by omega) hd2
    · have hmA_eq : mA = 3 := by omega
      subst hmA_eq
      exact threeRay_stepList_treatProb_le_all hmB hmC t vA vB vC hdet' e' a' b' c' ha' hb' hc' ht
  rcases hregime with hA3 | hB3 | hC3 | hCbig | hBbig | hrich | hhigh
  · exact hle3 hA hB hC hA3 s uA uB uC hdet e a b c ha hb hc hs
  · obtain ⟨s1, e1, hprob1, hdet1, hs1⟩ :=
      threeRay_stepList_rotate_rays hA hB hC s uA uB uC hdet e a b c ha hb hc hs
    rw [← hprob1, show ((nB + nC + nA : ℝ) - 1) = ((nC + nA + nB : ℝ) - 1) by ring]
    exact hle3 hB hC hA hB3 s1 uB uC uA hdet1 e1 b c a hb hc ha hs1
  · obtain ⟨s1, e1, hprob1, hdet1, hs1⟩ :=
      threeRay_stepList_rotate_rays hA hB hC s uA uB uC hdet e a b c ha hb hc hs
    obtain ⟨s2, e2, hprob2, hdet2, hs2⟩ :=
      threeRay_stepList_rotate_rays hB hC hA s1 uB uC uA hdet1 e1 b c a hb hc ha hs1
    rw [← hprob1, ← hprob2, show ((nB + nC + nA : ℝ) - 1) = ((nA + nB + nC : ℝ) - 1) by ring]
    exact hle3 hC hA hB hC3 s2 uC uA uB hdet2 e2 c a b hc ha hb hs2
  · by_cases hA3 : nA ≤ 3
    · exact hle3 hA hB hC hA3 s uA uB uC hdet e a b c ha hb hc hs
    · exact threeRay_generalK_poly_treatProb_le_symm (by omega) hB hC
        (Or.inr (by
          calc 4 * nA ^ 2 * min nB nC
              ≤ 4 * nA ^ 2 * nB := Nat.mul_le_mul_left _ (min_le_left _ _)
            _ ≤ nC := hCbig
            _ ≤ max nB nC := le_max_right _ _)) s uA uB uC hdet e a b c ha hb hc hs
  · by_cases hA3 : nA ≤ 3
    · exact hle3 hA hB hC hA3 s uA uB uC hdet e a b c ha hb hc hs
    · exact threeRay_generalK_poly_treatProb_le_symm (by omega) hB hC
        (Or.inr (by
          calc 4 * nA ^ 2 * min nB nC
              ≤ 4 * nA ^ 2 * nC := Nat.mul_le_mul_left _ (min_le_right _ _)
            _ ≤ nB := hBbig
            _ ≤ max nB nC := le_max_left _ _)) s uA uB uC hdet e a b c ha hb hc hs
  · exact threeRay_stepList_treatProb_le_tripleRich hA hB hC hrich s uA uB uC hdet e a b c
      ha hb hc hs
  · exact threeRay_stepList_treatProb_le_highDepth hA hB hC hhigh s uA uB uC hdet e a b c
      ha hb hc hs


/-- **Symmetric Dominant-Pair Three-Ray Exact `2 / (n - 1)` Theorem**:
For ANY zero-sum planar step list `s : StepList (nB + nC + nA)` supported on ANY three rays
`uA, uB, uC` (`det2 uB uC ≠ 0`) with `nA, nB, nC ≥ 1` positive steps in ANY index order `e`,
if ANY two of the three rays `{A, B, C}` each contain a dominant step whose normalized residual
mass is at most the normalized minimum step of the third ray, then
`s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1)`. -/
theorem threeRay_dominantPair_anyTwoRays_treatProb_le {nA nB nC : ℕ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA))
    (hdom :
      (∃ (i₀ : Fin nA) (j₀ : Fin nB),
        (∀ r : Fin nC, (∑ i, a i - a i₀) / (∑ i, a i) ≤ c r / (∑ r', c r')) ∧
        (∀ r : Fin nC, (∑ j, b j - b j₀) / (∑ j, b j) ≤ c r / (∑ r', c r'))) ∨
      (∃ (j₀ : Fin nB) (r₀ : Fin nC),
        (∀ i : Fin nA, (∑ j, b j - b j₀) / (∑ j, b j) ≤ a i / (∑ i', a i')) ∧
        (∀ i : Fin nA, (∑ r, c r - c r₀) / (∑ r, c r) ≤ a i / (∑ i', a i'))) ∨
      (∃ (r₀ : Fin nC) (i₀ : Fin nA),
        (∀ j : Fin nB, (∑ r, c r - c r₀) / (∑ r, c r) ≤ b j / (∑ j', b j')) ∧
        (∀ j : Fin nB, (∑ i, a i - a i₀) / (∑ i, a i) ≤ b j / (∑ j', b j')))) :
    s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1) := by
  rcases hdom with ⟨i₀, j₀, h1, h2⟩ | ⟨j₀, r₀, h1, h2⟩ | ⟨r₀, i₀, h1, h2⟩
  · exact threeRay_dominantPair_treatProb_le hA hB hC s uA uB uC hdet e a b c ha hb hc hs
      i₀ j₀ h1 h2
  · obtain ⟨s1, e1, hprob1, hdet1, hs1⟩ :=
      threeRay_stepList_rotate_rays hA hB hC s uA uB uC hdet e a b c ha hb hc hs
    rw [← hprob1, show ((nB + nC + nA : ℝ) - 1) = ((nC + nA + nB : ℝ) - 1) by ring]
    exact threeRay_dominantPair_treatProb_le hB hC hA s1 uB uC uA hdet1 e1 b c a hb hc ha hs1
      j₀ r₀ h1 h2
  · obtain ⟨s1, e1, hprob1, hdet1, hs1⟩ :=
      threeRay_stepList_rotate_rays hA hB hC s uA uB uC hdet e a b c ha hb hc hs
    obtain ⟨s2, e2, hprob2, hdet2, hs2⟩ :=
      threeRay_stepList_rotate_rays hB hC hA s1 uB uC uA hdet1 e1 b c a hb hc ha hs1
    rw [← hprob1, ← hprob2, show ((nB + nC + nA : ℝ) - 1) = ((nA + nB + nC : ℝ) - 1) by ring]
    exact threeRay_dominantPair_treatProb_le hC hA hB s2 uC uA uB hdet2 e2 c a b hc ha hb hs2
      r₀ i₀ h1 h2


/-- **Symmetric Multi-Tiny-`C` Generalized Dominant-Pair Three-Ray Exact `2 / (n - 1)` Theorem**:
For ANY zero-sum planar step list `s : StepList (nB + nC + nA)` supported on ANY three rays
`uA, uB, uC` (`det2 uB uC ≠ 0`) with `nA, nB, nC ≥ 1` positive steps in ANY index order `e`,
if ANY two of the three rays `{A, B, C}` satisfy the Multi-Tiny-3rd-Ray Generalized Dominant-Pair
condition with respect to a non-empty `Big` subset of the 3rd ray, then
`s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1)`. -/
theorem threeRay_multiTinyC_anyTwoRays_treatProb_le {nA nB nC : ℕ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (s : StepList (nB + nC + nA))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + nA)))
    (a : Fin nA → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (hs : ∀ i : Fin (nB + nC + nA),
      s.steps (e i) =
        if h1 : i.val < nB then (b ⟨i.val, h1⟩ • uB)
        else if h2 : i.val < nB + nC then (c ⟨i.val - nB, by omega⟩ • uC)
        else (a ⟨i.val - (nB + nC), by omega⟩ • uA))
    (hdom :
      (∃ (i₀ : Fin nA) (j₀ : Fin nB) (Cbig : Finset (Fin nC)), Cbig.Nonempty ∧
        (∑ i, a i - a i₀) / (∑ i, a i) + (∑ j, b j - b j₀) / (∑ j, b j) ≤ 1 ∧
        (∀ r ∈ Cbig, (∑ i, a i - a i₀) / (∑ i, a i) ≤ c r / (∑ r', c r')) ∧
        (∀ r ∈ Cbig, (∑ j, b j - b j₀) / (∑ j, b j) ≤ c r / (∑ r', c r')) ∧
        (∀ i : Fin nA, (∑ r ∈ Finset.univ \ Cbig, c r) / (∑ r', c r') < a i / (∑ i', a i')) ∧
        (∀ j : Fin nB, (∑ r ∈ Finset.univ \ Cbig, c r) / (∑ r', c r') < b j / (∑ j', b j'))) ∨
      (∃ (j₀ : Fin nB) (r₀ : Fin nC) (Abig : Finset (Fin nA)), Abig.Nonempty ∧
        (∑ j, b j - b j₀) / (∑ j, b j) + (∑ r, c r - c r₀) / (∑ r, c r) ≤ 1 ∧
        (∀ i ∈ Abig, (∑ j, b j - b j₀) / (∑ j, b j) ≤ a i / (∑ i', a i')) ∧
        (∀ i ∈ Abig, (∑ r, c r - c r₀) / (∑ r, c r) ≤ a i / (∑ i', a i')) ∧
        (∀ j : Fin nB, (∑ i ∈ Finset.univ \ Abig, a i) / (∑ i', a i') < b j / (∑ j', b j')) ∧
        (∀ r : Fin nC, (∑ i ∈ Finset.univ \ Abig, a i) / (∑ i', a i') < c r / (∑ r', c r'))) ∨
      (∃ (r₀ : Fin nC) (i₀ : Fin nA) (Bbig : Finset (Fin nB)), Bbig.Nonempty ∧
        (∑ r, c r - c r₀) / (∑ r, c r) + (∑ i, a i - a i₀) / (∑ i, a i) ≤ 1 ∧
        (∀ j ∈ Bbig, (∑ r, c r - c r₀) / (∑ r, c r) ≤ b j / (∑ j', b j')) ∧
        (∀ j ∈ Bbig, (∑ i, a i - a i₀) / (∑ i, a i) ≤ b j / (∑ j', b j')) ∧
        (∀ r : Fin nC, (∑ j ∈ Finset.univ \ Bbig, b j) / (∑ j', b j') < c r / (∑ r', c r')) ∧
        (∀ i : Fin nA, (∑ j ∈ Finset.univ \ Bbig, b j) / (∑ j', b j') < a i / (∑ i', a i')))) :
    s.treatProb ≤ 2 / ((nB + nC + nA : ℝ) - 1) := by
  rcases hdom with
    ⟨i₀, j₀, Cbig, hne, hres, h1, h2, h3, h4⟩ |
    ⟨j₀, r₀, Abig, hne, hres, h1, h2, h3, h4⟩ |
    ⟨r₀, i₀, Bbig, hne, hres, h1, h2, h3, h4⟩
  · exact threeRay_multiTinyC_treatProb_le hA hB hC s uA uB uC hdet e a b c ha hb hc hs
      i₀ j₀ Cbig hne hres h1 h2 h3 h4
  · obtain ⟨s1, e1, hprob1, hdet1, hs1⟩ :=
      threeRay_stepList_rotate_rays hA hB hC s uA uB uC hdet e a b c ha hb hc hs
    rw [← hprob1, show ((nB + nC + nA : ℝ) - 1) = ((nC + nA + nB : ℝ) - 1) by ring]
    exact threeRay_multiTinyC_treatProb_le hB hC hA s1 uB uC uA hdet1 e1 b c a hb hc ha hs1
      j₀ r₀ Abig hne hres h1 h2 h3 h4
  · obtain ⟨s1, e1, hprob1, hdet1, hs1⟩ :=
      threeRay_stepList_rotate_rays hA hB hC s uA uB uC hdet e a b c ha hb hc hs
    obtain ⟨s2, e2, hprob2, hdet2, hs2⟩ :=
      threeRay_stepList_rotate_rays hB hC hA s1 uB uC uA hdet1 e1 b c a hb hc ha hs1
    rw [← hprob1, ← hprob2, show ((nB + nC + nA : ℝ) - 1) = ((nA + nB + nC : ℝ) - 1) by ring]
    exact threeRay_multiTinyC_treatProb_le hC hA hB s2 uC uA uB hdet2 e2 c a b hc ha hb hs2
      r₀ i₀ Bbig hne hres h1 h2 h3 h4

end Rwd

end
