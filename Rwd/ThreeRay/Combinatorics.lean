/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Combinatorial and Algebraic Ingredients for the Three-Ray Bound

This module provides the self-contained combinatorial, algebraic, and perturbation ingredients
used in the compensated three-ray bound (Theorems B, D, and E of
`notes/2026-12-04/010-compensated-three-run-count.md`):

* Exact first and second factorial moments of the cyclic `B → C` run count `runCount nB nC σ`
  over `σ : Equiv.Perm (Fin (nB + nC))`, together with the exact count of unimodal (`k = 1`)
  permutations `card_runCount_eq_one`.
* Exact negativity of the compensated quadratic `compensatedQuad (nB + nC) (nB * nC)` for all
  `3 ≤ nB ≤ nC ≤ 7 * nB - 2` except `(3, 19)`, the exact `(3, 19)` unimodal correction, and
  negativity of the separated quadratic `separatedQuad` for `3 ≤ nB ≤ nC ≤ 7 * nB - 6`.
* The 10-interleaving rotation identity `interleaving_sum_eq_twelve` for three positive weights
  summing to `1` against three positive sub-block sums summing to `1`.
* Fixed-ray generic perturbation `exists_generic_threeRay_close` avoiding all finite subset-sum
  hyperplanes inside the product simplex `Δ₂ × Δ_{nB - 1} × Δ_{nC - 1}`.
-/

@[expose] public section

namespace Rwd

open Finset

/-! ### Section 1: Exact Run-Count Moments and Unimodal Count -/

/-- The number of cyclic `B → C` transitions (maximal `B`-runs) in a permutation `σ` of
`Fin (nB + nC)`, where indices `< nB` represent `B`-steps and indices `≥ nB` represent
`C`-steps. -/
def runCount (nB nC : ℕ) [NeZero (nB + nC)] (σ : Equiv.Perm (Fin (nB + nC))) : ℕ :=
  (Finset.univ.filter fun i : Fin (nB + nC) ↦
    (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val).card

/-- Helper: number of permutations `σ : Equiv.Perm (Fin m)` taking a fixed `i` to a fixed `a`
and a distinct fixed `j` to a distinct fixed `b` is `(m - 2)!`. -/
private lemma card_perm_two_fixed {m : ℕ} {i j a b : Fin m} (hij : i ≠ j) (hab : a ≠ b) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ σ i = a ∧ σ j = b).card =
      (m - 2).factorial := by
  classical
  have hm : 2 ≤ m := by
    have hcard : ({i, j} : Finset (Fin m)).card ≤ Fintype.card (Fin m) :=
      Finset.card_le_univ _
    rw [Finset.card_pair hij, Fintype.card_fin] at hcard
    exact hcard
  let S : Finset (Fin m) := {i, j}
  let T : Finset (Fin m) := {a, b}
  let eST : S ≃ T :=
    { toFun := fun x ↦ if x.val = i then ⟨a, by simp [T]⟩ else ⟨b, by simp [T]⟩
      invFun := fun y ↦ if y.val = a then ⟨i, by simp [S]⟩ else ⟨j, by simp [S]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [hij.symm, hab.symm]
      right_inv := fun ⟨y, hy⟩ ↦ by
        simp only [T, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · simp
        · simp [hij.symm, hab.symm] }
  let Sc : Finset (Fin m) := Finset.univ \ S
  let Tc : Finset (Fin m) := Finset.univ \ T
  have hSc_card : Sc.card = m - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
  have hTc_card : Tc.card = m - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  let e : {σ : Equiv.Perm (Fin m) // σ i = a ∧ σ j = b} ≃ (Sc ≃ Tc) :=
    { toFun := fun ⟨σ, h1, h2⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, by
            simp only [Tc, T, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
            simp only [Sc, S, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
              not_or] at hx
            exact ⟨fun h ↦ hx.1 (σ.injective (h.trans h1.symm)),
              fun h ↦ hx.2 (σ.injective (h.trans h2.symm))⟩⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨σ.symm y, by
            simp only [Sc, S, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
            simp only [Tc, T, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
              not_or] at hy
            exact ⟨fun h ↦ hy.1 (by rw [← h1, ← h, σ.apply_symm_apply]),
              fun h ↦ hy.2 (by rw [← h2, ← h, σ.apply_symm_apply])⟩⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (σ.apply_symm_apply y) }
      invFun := fun τ ↦
        ⟨{ toFun := fun x ↦
            if hx : x ∈ S then (eST ⟨x, hx⟩).val
            else (τ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val
           invFun := fun y ↦
            if hy : y ∈ T then (eST.symm ⟨y, hy⟩).val
            else (τ.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val
           left_inv := fun x ↦ by
            by_cases hx : x ∈ S
            · simp only [dite_eq_left hx, dite_eq_left (eST ⟨x, hx⟩).property, Subtype.coe_eta,
                Equiv.symm_apply_apply]
            · have hmem : (τ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val ∉ T :=
                (Finset.mem_sdiff.mp (τ ⟨x, _⟩).property).2
              simp only [dite_eq_right hx, dite_eq_right hmem, Subtype.coe_eta,
                Equiv.symm_apply_apply]
           right_inv := fun y ↦ by
            by_cases hy : y ∈ T
            · simp only [dite_eq_left hy, dite_eq_left (eST.symm ⟨y, hy⟩).property, Subtype.coe_eta,
                Equiv.apply_symm_apply]
            · have hmem : (τ.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val ∉ S :=
                (Finset.mem_sdiff.mp (τ.symm ⟨y, _⟩).property).2
              simp only [dite_eq_right hy, dite_eq_right hmem, Subtype.coe_eta,
                Equiv.apply_symm_apply] },
         ⟨by simp [S, eST], by simp [S, eST, hij.symm]⟩⟩
      left_inv := fun ⟨σ, h1, h2⟩ ↦ by
        apply Subtype.ext; ext x
        by_cases hx : x ∈ S
        · simp only [S, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp [S, eST, h1]
          · simp [S, eST, hij.symm, h2]
        · simp [hx]
      right_inv := fun τ ↦ by
        ext ⟨x, hx⟩
        have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
        simp [hnot] }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  have hcard : Fintype.card (Sc ≃ Tc) = (m - 2).factorial := by
    have h1 : Fintype.card Sc = m - 2 := by rw [Fintype.card_coe, hSc_card]
    have h2 : Fintype.card Tc = m - 2 := by rw [Fintype.card_coe, hTc_card]
    have e1 : Sc ≃ Fin (m - 2) := Fintype.equivFinOfCardEq h1
    have e2 : Tc ≃ Fin (m - 2) := Fintype.equivFinOfCardEq h2
    rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
  exact hcard

/-- Helper: number of permutations `σ : Equiv.Perm (Fin m)` prescribing values on four pairwise
distinct inputs `i₁, i₂, i₃, i₄` to four pairwise distinct outputs `a₁, a₂, a₃, a₄` is
`(m - 4)!`. -/
private lemma card_perm_four_fixed {m : ℕ} {i₁ i₂ i₃ i₄ a₁ a₂ a₃ a₄ : Fin m}
    (hi : [i₁, i₂, i₃, i₄].Nodup) (ha : [a₁, a₂, a₃, a₄].Nodup) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
      σ i₁ = a₁ ∧ σ i₂ = a₂ ∧ σ i₃ = a₃ ∧ σ i₄ = a₄).card = (m - 4).factorial := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi ha
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩ := hi
  obtain ⟨⟨b12, b13, b14⟩, ⟨b23, b24⟩, b34, _⟩ := ha
  let S : Finset (Fin m) := {i₁, i₂, i₃, i₄}
  let T : Finset (Fin m) := {a₁, a₂, a₃, a₄}
  have hS_card : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  have hT_card : T.card = 4 := by
    simp [T, Finset.card_insert_of_notMem, b12, b13, b14, b23, b24, b34]
  let eST : S ≃ T :=
    { toFun := fun x ↦
        if x.val = i₁ then ⟨a₁, by simp [T]⟩
        else if x.val = i₂ then ⟨a₂, by simp [T]⟩
        else if x.val = i₃ then ⟨a₃, by simp [T]⟩
        else ⟨a₄, by simp [T]⟩
      invFun := fun y ↦
        if y.val = a₁ then ⟨i₁, by simp [S]⟩
        else if y.val = a₂ then ⟨i₂, by simp [S]⟩
        else if y.val = a₃ then ⟨i₃, by simp [S]⟩
        else ⟨i₄, by simp [S]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · simp
        · simp [Ne.symm h12, Ne.symm b12]
        · simp [Ne.symm h13, Ne.symm h23, Ne.symm b13, Ne.symm b23]
        · simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, Ne.symm b14, Ne.symm b24, Ne.symm b34]
      right_inv := fun ⟨y, hy⟩ ↦ by
        simp only [T, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · simp
        · simp [Ne.symm h12, Ne.symm b12]
        · simp [Ne.symm h13, Ne.symm h23, Ne.symm b13, Ne.symm b23]
        · simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, Ne.symm b14, Ne.symm b24, Ne.symm b34] }
  let Sc : Finset (Fin m) := Finset.univ \ S
  let Tc : Finset (Fin m) := Finset.univ \ T
  have hSc_card : Sc.card = m - 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hS_card]
  have hTc_card : Tc.card = m - 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hT_card]
  let e : {σ : Equiv.Perm (Fin m) // σ i₁ = a₁ ∧ σ i₂ = a₂ ∧ σ i₃ = a₃ ∧ σ i₄ = a₄} ≃
      (Sc ≃ Tc) :=
    { toFun := fun ⟨σ, h1, h2, h3, h4⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, by
            simp only [Tc, T, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
            simp only [Sc, S, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
              not_or] at hx
            exact ⟨fun h ↦ hx.1 (σ.injective (h.trans h1.symm)),
              fun h ↦ hx.2.1 (σ.injective (h.trans h2.symm)),
              fun h ↦ hx.2.2.1 (σ.injective (h.trans h3.symm)),
              fun h ↦ hx.2.2.2 (σ.injective (h.trans h4.symm))⟩⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨σ.symm y, by
            simp only [Sc, S, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
            simp only [Tc, T, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
              not_or] at hy
            exact ⟨fun h ↦ hy.1 (by rw [← h1, ← h, σ.apply_symm_apply]),
              fun h ↦ hy.2.1 (by rw [← h2, ← h, σ.apply_symm_apply]),
              fun h ↦ hy.2.2.1 (by rw [← h3, ← h, σ.apply_symm_apply]),
              fun h ↦ hy.2.2.2 (by rw [← h4, ← h, σ.apply_symm_apply])⟩⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (σ.apply_symm_apply y) }
      invFun := fun τ ↦
        ⟨{ toFun := fun x ↦
            if hx : x ∈ S then (eST ⟨x, hx⟩).val
            else (τ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val
           invFun := fun y ↦
            if hy : y ∈ T then (eST.symm ⟨y, hy⟩).val
            else (τ.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val
           left_inv := fun x ↦ by
            by_cases hx : x ∈ S
            · simp only [dite_eq_left hx, dite_eq_left (eST ⟨x, hx⟩).property, Subtype.coe_eta,
                Equiv.symm_apply_apply]
            · have hmem : (τ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val ∉ T :=
                (Finset.mem_sdiff.mp (τ ⟨x, _⟩).property).2
              simp only [dite_eq_right hx, dite_eq_right hmem, Subtype.coe_eta,
                Equiv.symm_apply_apply]
           right_inv := fun y ↦ by
            by_cases hy : y ∈ T
            · simp only [dite_eq_left hy, dite_eq_left (eST.symm ⟨y, hy⟩).property, Subtype.coe_eta,
                Equiv.apply_symm_apply]
            · have hmem : (τ.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val ∉ S :=
                (Finset.mem_sdiff.mp (τ.symm ⟨y, _⟩).property).2
              simp only [dite_eq_right hy, dite_eq_right hmem, Subtype.coe_eta,
                Equiv.apply_symm_apply] },
         ⟨by simp [S, eST], by simp [S, eST, Ne.symm h12],
          by simp [S, eST, Ne.symm h13, Ne.symm h23],
          by simp [S, eST, Ne.symm h14, Ne.symm h24, Ne.symm h34]⟩⟩
      left_inv := fun ⟨σ, h1, h2, h3, h4⟩ ↦ by
        apply Subtype.ext; ext x
        by_cases hx : x ∈ S
        · simp only [S, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · simp [S, eST, h1]
          · simp [S, eST, Ne.symm h12, h2]
          · simp [S, eST, Ne.symm h13, Ne.symm h23, h3]
          · simp [S, eST, Ne.symm h14, Ne.symm h24, Ne.symm h34, h4]
        · simp [hx]
      right_inv := fun τ ↦ by
        ext ⟨x, hx⟩
        have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
        simp [hnot] }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  have h1 : Fintype.card Sc = m - 4 := by rw [Fintype.card_coe, hSc_card]
  have h2 : Fintype.card Tc = m - 4 := by rw [Fintype.card_coe, hTc_card]
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq h1)
    (Fintype.equivFinOfCardEq h2)), Fintype.card_perm, Fintype.card_fin]

/-- Exact first moment of the cyclic `B → C` run count over all permutations of `Fin (nB + nC)`. -/
theorem sum_runCount_eq {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC) [NeZero (nB + nC)] :
    ∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ =
      (nB + nC) * nB * nC * (nB + nC - 2).factorial := by
  classical
  have hm2 : 2 ≤ nB + nC := by omega
  simp only [runCount, Finset.card_filter]
  rw [Finset.sum_comm]
  have hfixed : ∀ i : Fin (nB + nC),
      (∑ σ : Equiv.Perm (Fin (nB + nC)),
        if (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val then 1 else 0) =
      nB * nC * (nB + nC - 2).factorial := by
    intro i
    have hi_ne : i ≠ i + 1 := by
      intro h
      have h0 : (1 : Fin (nB + nC)) = 0 := by simpa using congrArg (fun x ↦ x - i) h.symm
      have hval : (1 : Fin (nB + nC)).val = 0 := congrArg Fin.val h0
      have h1 : (1 : Fin (nB + nC)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      omega
    let Bset : Finset (Fin (nB + nC)) := Finset.univ.filter fun a ↦ a.val < nB
    let Cset : Finset (Fin (nB + nC)) := Finset.univ.filter fun b ↦ nB ≤ b.val
    have hB_card : Bset.card = nB := by
      let f : Fin nB ↪ Fin (nB + nC) := ⟨fun k ↦ ⟨k.val, by omega⟩, fun x y h ↦ by
        exact Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hEq : Bset = Finset.univ.map f := by
        ext x; simp only [Bset, mem_filter, mem_univ, true_and, mem_map, f]
        exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.isLt⟩
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hC_card : Cset.card = nC := by
      let f : Fin nC ↪ Fin (nB + nC) :=
        ⟨fun k ↦ ⟨nB + k.val, by omega⟩, fun x y h ↦ by
          apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      have hEq : Cset = Finset.univ.map f := by
        ext x; simp only [Cset, mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun hx ↦ ⟨⟨x.val - nB, by omega⟩,
            Fin.ext (by change nB + (x.val - nB) = x.val; omega)⟩,
          fun ⟨k, hk⟩ ↦ by rw [← hk]; change nB ≤ nB + k.val; omega⟩
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.card_filter]
    have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) ↦
        (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val).card =
      ∑ p ∈ Bset ×ˢ Cset,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) ↦
          σ i = p.1 ∧ σ (i + 1) = p.2).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_product, Bset, Cset]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(σ i, σ (i + 1)), ⟨h1, h2⟩, rfl, rfl⟩,
          fun ⟨⟨a, b⟩, ⟨h1, h2⟩, ha, hb⟩ ↦ ⟨ha ▸ h1, hb ▸ h2⟩⟩
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h₁ h₂
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))
    rw [hpart]
    have hconst : ∀ p ∈ Bset ×ˢ Cset,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) ↦
          σ i = p.1 ∧ σ (i + 1) = p.2).card = (nB + nC - 2).factorial := by
      intro p hp
      simp only [mem_product, Bset, Cset, mem_filter, mem_univ, true_and] at hp
      have hab : p.1 ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; omega
      exact card_perm_two_fixed hi_ne hab
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product, hB_card, hC_card,
      smul_eq_mul]
  simp_rw [hfixed]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Exact second factorial moment of `runCount nB nC σ` over all permutations of `Fin (nB + nC)`. -/
theorem sum_runCount_mul_sub_one_eq {nB nC : ℕ} (hB : 2 ≤ nB) (hC : 2 ≤ nC) [NeZero (nB + nC)] :
    ∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1) =
      (nB + nC) * (nB + nC - 3) * nB * (nB - 1) * nC * (nC - 1) *
        (nB + nC - 4).factorial := by
  classical
  set m := nB + nC
  have hm4 : 4 ≤ m := by omega
  have hpair_sum : ∀ σ : Equiv.Perm (Fin m),
      runCount nB nC σ * (runCount nB nC σ - 1) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        if ((σ i).val < nB ∧ nB ≤ (σ (i + 1)).val) ∧
           ((σ j).val < nB ∧ nB ≤ (σ (j + 1)).val) then 1 else 0 := by
    intro σ
    let S := Finset.univ.filter fun i : Fin m ↦ (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val
    have h1 : S.card * (S.card - 1) = (S.offDiag).card := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [show runCount nB nC σ = S.card from rfl, h1]
    rw [Finset.offDiag_card]
    trans (∑ i ∈ S, ∑ j ∈ S.erase i, 1)
    · simp only [Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : ∀ i ∈ S, (S.erase i).card = S.card - 1 := fun i hi ↦ Finset.card_erase_of_mem hi
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
        Nat.mul_sub_left_distrib, mul_one]
    · simp only [S, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val
      · simp only [ite_eq_left hi]
        have hEr : (Finset.univ.filter fun j : Fin m ↦
            (σ j).val < nB ∧ nB ≤ (σ (j + 1)).val).erase i =
            (Finset.univ.erase i).filter fun j : Fin m ↦ (σ j).val < nB ∧ nB ≤ (σ (j + 1)).val := by
          ext j; simp [and_comm]
        rw [hEr, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [hi]
      · simp [hi]
  simp_rw [hpair_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin m,
      (∑ σ : Equiv.Perm (Fin m), ∑ j ∈ Finset.univ.erase i,
        if ((σ i).val < nB ∧ nB ≤ (σ (i + 1)).val) ∧
           ((σ j).val < nB ∧ nB ≤ (σ (j + 1)).val) then 1 else 0) =
      (m - 3) * nB * (nB - 1) * nC * (nC - 1) * (m - 4).factorial := by
    intro i
    rw [Finset.sum_comm]
    let goodJ := (Finset.univ.erase i).filter fun j : Fin m ↦ j ≠ i + 1 ∧ i ≠ j + 1
    have hzero : ∀ j ∈ Finset.univ.erase i, j ∉ goodJ →
        (∑ σ : Equiv.Perm (Fin m),
          if ((σ i).val < nB ∧ nB ≤ (σ (i + 1)).val) ∧
             ((σ j).val < nB ∧ nB ≤ (σ (j + 1)).val) then 1 else 0) = 0 := by
      intro j hj hnot
      simp only [goodJ, mem_filter, hj, true_and, not_and_or, not_ne_iff] at hnot
      apply Finset.sum_eq_zero; intro σ _
      rcases hnot with rfl | rfl
      · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; omega
      · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; omega
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    have hgood_card : goodJ.card = m - 3 := by
      have hEq : goodJ = Finset.univ \ ({i, i + 1, i - 1} : Finset (Fin m)) := by
        ext j
        simp only [goodJ, mem_filter, mem_erase, mem_univ, and_true, mem_sdiff, true_and,
          mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨hji, hj1, hi1⟩
          exact ⟨hji, hj1, fun h ↦ hi1 (by rw [h]; abel)⟩
        · rintro ⟨hji, hj1, hjm1⟩
          exact ⟨hji, hj1, fun h ↦ hjm1 (by rw [h]; abel)⟩
      rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      have h1val : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have h1 : i ≠ i + 1 := by
        intro h
        have h0 : (1 : Fin m) = 0 := by simpa using congrArg (fun x ↦ x - i) h.symm
        have hv := congrArg Fin.val h0; rw [h1val] at hv; simp at hv
      have h2 : i ≠ i - 1 := by
        intro h
        have h0 : (1 : Fin m) = 0 := by simpa using congrArg (fun x ↦ i - x) h
        have hv := congrArg Fin.val h0; rw [h1val] at hv; simp at hv
      have h3 : i + 1 ≠ i - 1 := by
        intro h
        have h0 : (1 : Fin m) + 1 = 0 := by
          have := congrArg (fun x ↦ x - (i - 1)) h
          simpa [show (i + 1) - (i - 1) = (1 : Fin m) + 1 by abel] using this
        have hv := congrArg Fin.val h0
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hv
        simp at hv
      have htri : ({i, i + 1, i - 1} : Finset (Fin m)).card = 3 := by
        simp [Finset.card_insert_of_notMem, h1, h2, h3]
      rw [htri]
    have hgood_val : ∀ j ∈ goodJ,
        (∑ σ : Equiv.Perm (Fin m),
          if ((σ i).val < nB ∧ nB ≤ (σ (i + 1)).val) ∧
             ((σ j).val < nB ∧ nB ≤ (σ (j + 1)).val) then 1 else 0) =
        nB * (nB - 1) * nC * (nC - 1) * (m - 4).factorial := by
      intro j hj
      simp only [goodJ, mem_filter, mem_erase, mem_univ, and_true] at hj
      obtain ⟨hji, hj1, hi1⟩ := hj
      have h1val : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have h_i_ne_i1 : i ≠ i + 1 := by
        intro h
        have hv := congrArg Fin.val (show (1 : Fin m) = 0 by
          simpa using congrArg (fun x ↦ x - i) h.symm)
        rw [h1val] at hv; simp at hv
      have h_j_ne_j1 : j ≠ j + 1 := by
        intro h
        have hv := congrArg Fin.val (show (1 : Fin m) = 0 by
          simpa using congrArg (fun x ↦ x - j) h.symm)
        rw [h1val] at hv; simp at hv
      have h_i1_ne_j1 : i + 1 ≠ j + 1 := fun h ↦ hji (add_right_cancel h).symm
      have hnodup : [i, i + 1, j, j + 1].Nodup := by
        simp [h_i_ne_i1, hji.symm, hi1, hj1.symm, h_i1_ne_j1, h_j_ne_j1]
      let Bset : Finset (Fin m) := Finset.univ.filter fun a ↦ a.val < nB
      let Cset : Finset (Fin m) := Finset.univ.filter fun b ↦ nB ≤ b.val
      have hB_card : Bset.card = nB := by
        let f : Fin nB ↪ Fin m := ⟨fun k ↦ ⟨k.val, by omega⟩, fun x y h ↦
          Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hEq : Bset = Finset.univ.map f := by
          ext x; simp only [Bset, mem_filter, mem_univ, true_and, mem_map, f]
          exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.isLt⟩
        rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hC_card : Cset.card = nC := by
        let f : Fin nC ↪ Fin m :=
          ⟨fun k ↦ ⟨nB + k.val, by omega⟩, fun x y h ↦ by
            apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        have hEq : Cset = Finset.univ.map f := by
          ext x; simp only [Cset, mem_filter, mem_univ, true_and, mem_map]
          exact ⟨fun hx ↦ ⟨⟨x.val - nB, by omega⟩,
              Fin.ext (by change nB + (x.val - nB) = x.val; omega)⟩,
            fun ⟨k, hk⟩ ↦ by rw [← hk]; change nB ≤ nB + k.val; omega⟩
        rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.card_filter]
      let Pset := Bset.offDiag ×ˢ Cset.offDiag
      have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
          ((σ i).val < nB ∧ nB ≤ (σ (i + 1)).val) ∧
          ((σ j).val < nB ∧ nB ≤ (σ (j + 1)).val)).card =
        ∑ p ∈ Pset,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
            σ i = p.1.1 ∧ σ (i + 1) = p.2.1 ∧ σ j = p.1.2 ∧ σ (j + 1) = p.2.2).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext σ
          simp only [mem_filter, mem_univ, true_and, mem_biUnion, Pset, mem_product,
            mem_offDiag, Bset, Cset]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
            exact ⟨((σ i, σ j), (σ (i + 1), σ (j + 1))),
              ⟨⟨h1, h3, fun h ↦ hji (σ.injective h).symm⟩,
               ⟨h2, h4, fun h ↦ h_i1_ne_j1 (σ.injective h)⟩⟩, rfl, rfl, rfl, rfl⟩
          · rintro ⟨⟨⟨b1, b2⟩, ⟨c1, c2⟩⟩, ⟨⟨hb1, hb2, _⟩, ⟨hc1, hc2, _⟩⟩, rfl, rfl, rfl, rfl⟩
            exact ⟨⟨hb1, hc1⟩, ⟨hb2, hc2⟩⟩
        · intro p₁ _ p₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro σ h₁ h₂
          simp only [mem_filter, mem_univ, true_and] at h₁ h₂
          exact hne (Prod.ext (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.2.1.symm.trans h₂.2.2.1))
            (Prod.ext (h₁.2.1.symm.trans h₂.2.1) (h₁.2.2.2.symm.trans h₂.2.2.2)))
      rw [hpart]
      have hconst : ∀ p ∈ Pset,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
            σ i = p.1.1 ∧ σ (i + 1) = p.2.1 ∧ σ j = p.1.2 ∧ σ (j + 1) = p.2.2).card =
          (m - 4).factorial := by
        intro ⟨⟨b1, b2⟩, ⟨c1, c2⟩⟩ hp
        simp only [Pset, mem_product, mem_offDiag, Bset, Cset, mem_filter, mem_univ, true_and] at hp
        obtain ⟨⟨hb1, hb2, hbne⟩, ⟨hc1, hc2, hcne⟩⟩ := hp
        have ha_nodup : [b1, c1, b2, c2].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true]
          refine ⟨⟨?_, hbne, ?_⟩, ⟨?_, hcne⟩, ?_⟩ <;>
            intro h <;> have := congrArg Fin.val h <;> omega
        exact card_perm_four_fixed hnodup ha_nodup
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hP_card : Pset.card = nB * (nB - 1) * (nC * (nC - 1)) := by
        simp only [Pset, Finset.card_product, Finset.offDiag_card, hB_card, hC_card]
        rw [Nat.mul_sub_left_distrib nB nB 1, mul_one, Nat.mul_sub_left_distrib nC nC 1, mul_one]
      rw [hP_card]; ring
    rw [Finset.sum_congr rfl hgood_val, Finset.sum_const, hgood_card, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Cyclic interval of length `nB` starting at `start : Fin (nB + nC)`. -/
def cyclicBInterval (nB nC : ℕ) [NeZero (nB + nC)] (start : Fin (nB + nC)) :
    Finset (Fin (nB + nC)) :=
  Finset.univ.filter fun i : Fin (nB + nC) ↦ (i - start).val < nB

/-- Exact count of unimodal (`runCount = 1`) permutations of `Fin (nB + nC)`. -/
theorem card_runCount_eq_one {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC) [NeZero (nB + nC)] :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (nB + nC)) ↦ runCount nB nC σ = 1).card =
      (nB + nC) * nB.factorial * nC.factorial := by
  classical
  set m := nB + nC
  have hm : 2 ≤ m := by omega
  let Bset : Finset (Fin m) := Finset.univ.filter fun a ↦ a.val < nB
  let Cset : Finset (Fin m) := Finset.univ.filter fun b ↦ nB ≤ b.val
  have hB_card : Bset.card = nB := by
    let f : Fin nB ↪ Fin m := ⟨fun k ↦ ⟨k.val, by omega⟩, fun x y h ↦
      Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hEq : Bset = Finset.univ.map f := by
      ext x; simp only [Bset, mem_filter, mem_univ, true_and, mem_map, f]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.isLt⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hC_card : Cset.card = nC := by
    let f : Fin nC ↪ Fin m :=
      ⟨fun k ↦ ⟨nB + k.val, by omega⟩, fun x y h ↦ by
        apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    have hEq : Cset = Finset.univ.map f := by
      ext x; simp only [Cset, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun hx ↦ ⟨⟨x.val - nB, by omega⟩,
          Fin.ext (by change nB + (x.val - nB) = x.val; omega)⟩,
        fun ⟨k, hk⟩ ↦ by rw [← hk]; change nB ≤ nB + k.val; omega⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  -- A permutation has `runCount σ = 1` iff `σ⁻¹(Bset)` is a cyclic interval of length `nB`.
  have hchar : ∀ σ : Equiv.Perm (Fin m),
      runCount nB nC σ = 1 ↔
        ∃ start : Fin m, ∀ i : Fin m, (σ i).val < nB ↔ (i - start).val < nB := by
    intro σ
    constructor
    · intro h1
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin m ↦
          (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val := by
        rw [hi₀]; exact Finset.mem_singleton_self i₀
      simp only [mem_filter, mem_univ, true_and] at hi₀_mem
      have hunique : ∀ j : Fin m, (σ j).val < nB ∧ nB ≤ (σ (j + 1)).val → j = i₀ := by
        intro j hj
        have : j ∈ ({i₀} : Finset (Fin m)) := by
          rw [← hi₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact Finset.mem_singleton.mp this
      -- Walking forward from `i₀ + 1`, once we hit a `B`, we must stay in `B` until `i₀`.
      -- First show the set of `k < m` with `(σ (i₀ + 1 + k)).val ≥ nB` is `[0, nC)`.
      have h1val : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hmono : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < m),
          (σ (i₀ + 1 + ⟨a, lt_of_le_of_lt hab hb⟩)).val < nB →
          (σ (i₀ + 1 + ⟨b, hb⟩)).val < nB := by
        intro a b hab hb ha
        induction b, hab using Nat.le_induction with
        | base => exact ha
        | succ k hak ih =>
          have hk : (σ (i₀ + 1 + ⟨k, by omega⟩)).val < nB := ih (by omega) ha
          by_contra hnot
          push Not at hnot
          have h1k : (1 : Fin m) + ⟨k, by omega⟩ = ⟨k + 1, hb⟩ := by
            apply Fin.ext; rw [Fin.val_add, h1val]
            change (1 + k) % m = k + 1
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hstep : (i₀ + 1 + ⟨k, by omega⟩ : Fin m) + 1 = i₀ + 1 + ⟨k + 1, hb⟩ := by
            calc (i₀ + 1 + ⟨k, by omega⟩ : Fin m) + 1 = i₀ + 1 + (1 + ⟨k, by omega⟩) := by abel
              _ = i₀ + 1 + ⟨k + 1, hb⟩ := by rw [h1k]
          have htrans := hunique (i₀ + 1 + ⟨k, by omega⟩) ⟨hk, hstep ▸ hnot⟩
          have hsub : (⟨k + 1, hb⟩ : Fin m) = 0 := by
            have h0 := congrArg (fun x ↦ x - i₀) htrans
            rw [add_assoc, h1k, add_sub_cancel_left, sub_self] at h0
            exact h0
          have hv := congrArg Fin.val hsub
          simp at hv
      -- Count how many `k < m` have `B` at `i₀ + 1 + k`: there are exactly `nB` of them!
      let S_B : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
        (σ (i₀ + 1 + k)).val < nB
      have hSB_card : S_B.card = nB := by
        let e : Fin m ≃ Fin m := (Equiv.addLeft (i₀ + 1)).trans σ
        have hEq : S_B = Bset.map e.symm.toEmbedding := by
          ext k; simp only [S_B, Bset, mem_filter, mem_univ, true_and, mem_map,
            Equiv.coe_toEmbedding]
          exact ⟨fun hk ↦ ⟨e k, hk, e.symm_apply_apply k⟩,
            fun ⟨a, ha, hka⟩ ↦ by
              have h1 : e k = a := by rw [← hka, e.apply_symm_apply]
              rw [← h1] at ha; exact ha⟩
        rw [hEq, Finset.card_map, hB_card]
      -- Since `S_B` is upward-closed and has cardinality `nB`, it must be `{k | nC ≤ k.val}`!
      have hSB_eq : ∀ k : Fin m, (σ (i₀ + 1 + k)).val < nB ↔ nC ≤ k.val := by
        intro k
        constructor
        · intro hk
          by_contra hlt
          push Not at hlt
          -- Then all `l ≥ k` are in `S_B`, giving `m - k.val > nB` elements in `S_B`!
          have hsub : (Finset.univ.filter fun l : Fin m ↦ k.val ≤ l.val) ⊆ S_B := by
            intro l hl
            simp only [mem_filter, mem_univ, true_and] at hl
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono k.val l.val hl l.isLt hk⟩
          have hcard_ge := Finset.card_le_card hsub
          rw [hSB_card] at hcard_ge
          have htail : (Finset.univ.filter fun l : Fin m ↦ k.val ≤ l.val).card = m - k.val := by
            let f : Fin (m - k.val) ↪ Fin m :=
              ⟨fun r ↦ ⟨k.val + r.val, by omega⟩, fun x y h ↦ by
                apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
            have hE : (Finset.univ.filter fun l : Fin m ↦ k.val ≤ l.val) = Finset.univ.map f := by
              ext l; simp only [mem_filter, mem_univ, true_and, mem_map]
              exact ⟨fun hl ↦ ⟨⟨l.val - k.val, by omega⟩,
                  Fin.ext (by change k.val + (l.val - k.val) = l.val; omega)⟩,
                fun ⟨r, hr⟩ ↦ by rw [← hr]; change k.val ≤ k.val + r.val; omega⟩
            rw [hE, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          omega
        · intro hge
          by_contra hnot
          -- Then `S_B ⊆ {l | k.val < l.val}`, which has `< nB` elements!
          have hsub : S_B ⊆ Finset.univ.filter fun l : Fin m ↦ k.val < l.val := by
            intro l hl
            simp only [S_B, mem_filter, mem_univ, true_and] at hl
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hle; push Not at hle
            exact hnot (hmono l.val k.val hle k.isLt hl)
          have hcard_le := Finset.card_le_card hsub
          rw [hSB_card] at hcard_le
          have htail : (Finset.univ.filter fun l : Fin m ↦ k.val < l.val).card = m - 1 - k.val := by
            let f : Fin (m - 1 - k.val) ↪ Fin m :=
              ⟨fun r ↦ ⟨k.val + 1 + r.val, by omega⟩, fun x y h ↦ by
                apply Fin.ext; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
            have hE : (Finset.univ.filter fun l : Fin m ↦ k.val < l.val) = Finset.univ.map f := by
              ext l; simp only [mem_filter, mem_univ, true_and, mem_map]
              exact ⟨fun hl ↦ ⟨⟨l.val - k.val - 1, by omega⟩,
                  Fin.ext (by change k.val + 1 + (l.val - k.val - 1) = l.val; omega)⟩,
                fun ⟨r, hr⟩ ↦ by rw [← hr]; change k.val < k.val + 1 + r.val; omega⟩
            rw [hE, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          omega
      refine ⟨i₀ + 1 + ⟨nC, by omega⟩, fun i ↦ ?_⟩
      let k : Fin m := i - (i₀ + 1)
      have hik : i = i₀ + 1 + k := by simp [k]
      rw [hik, hSB_eq k]
      have hdiff : i₀ + 1 + k - (i₀ + 1 + ⟨nC, by omega⟩) = k - ⟨nC, by omega⟩ := by abel
      rw [hdiff]
      have hval : (k - ⟨nC, by omega⟩ : Fin m).val =
          if nC ≤ k.val then k.val - nC else k.val + nB := by
        rw [Fin.val_sub]
        split_ifs with h
        · have : (m - nC + k.val) % m = k.val - nC := by
            have h1 : m - nC + k.val = m + (k.val - nC) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simpa using this
        · have : (m - nC + k.val) % m = k.val + nB := by
            have h1 : m - nC + k.val = k.val + nB := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          simpa using this
      rw [hval]
      split_ifs with h <;> omega
    · rintro ⟨start, hstart⟩
      have hEq : (Finset.univ.filter fun i : Fin m ↦ (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val) =
          {start + ⟨nB - 1, by omega⟩} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, hstart, not_lt.symm]
        have hstep : (i + 1 - start).val =
            if (i - start).val + 1 < m then (i - start).val + 1 else 0 := by
          have h1 : i + 1 - start = (i - start) + 1 := by abel
          have h1val : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          rw [h1, Fin.val_add, h1val]
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : (i - start).val + 1 = m := by omega
            rw [this, Nat.mod_self]
        rw [hstep]
        constructor
        · rintro ⟨h1, h2⟩
          have hlt : (i - start).val + 1 < m := by omega
          rw [ite_eq_left hlt] at h2
          have hval : (i - start).val = nB - 1 := by omega
          have hfin : i - start = ⟨nB - 1, by omega⟩ := Fin.ext hval
          calc i = start + (i - start) := by abel
            _ = start + ⟨nB - 1, by omega⟩ := by rw [hfin]
        · rintro rfl
          have hsub : start + ⟨nB - 1, by omega⟩ - start = ⟨nB - 1, by omega⟩ := by abel
          rw [hsub]
          simp only [show nB - 1 < nB by omega, true_and]
          split_ifs with h <;> omega
      rw [runCount, hEq, Finset.card_singleton]
  -- Partition unimodal permutations by `start : Fin m`.
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ runCount nB nC σ = 1).card =
      ∑ start : Fin m, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
        ∀ i : Fin m, (σ i).val < nB ↔ (i - start).val < nB).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, hchar]
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      have heq : ∀ i : Fin m, (i - s₁).val < nB ↔ (i - s₂).val < nB :=
        fun i ↦ (h₁ i).symm.trans (h₂ i)
      -- At `i = s₁`, `(s₁ - s₂).val < nB`, and at `i = s₁ - 1`, `¬ (s₁ - 1 - s₂).val < nB`.
      have h0 : (s₁ - s₂).val < nB := (heq s₁).mp (by simp; omega)
      have hm1 : ¬ (s₁ - 1 - s₂).val < nB := by
        rw [← heq (s₁ - 1)]
        have hsub : s₁ - 1 - s₁ = (-1 : Fin m) := by abel
        rw [hsub]
        have h1val : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have hv : (-1 : Fin m).val = m - 1 := by
          rw [Fin.val_neg, h1val]; simp [show m ≠ 1 by omega]
        rw [hv]; omega
      have hstep : (s₁ - 1 - s₂).val =
          if (s₁ - s₂).val = 0 then m - 1 else (s₁ - s₂).val - 1 := by
        have h1val : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have hsub : s₁ - 1 - s₂ = (s₁ - s₂) - 1 := by abel
        rw [hsub, Fin.val_sub, h1val]
        split_ifs with hz
        · rw [hz, add_zero, Nat.mod_eq_of_lt (by omega)]
        · have : m - 1 + (s₁ - s₂).val = m + ((s₁ - s₂).val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hstep] at hm1
      by_cases hz : (s₁ - s₂).val = 0
      · exact hne (sub_eq_zero.mp (Fin.ext hz))
      · rw [ite_eq_right hz] at hm1; omega
  rw [hpart]
  have hconst : ∀ start : Fin m,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
        ∀ i : Fin m, (σ i).val < nB ↔ (i - start).val < nB).card =
      nB.factorial * nC.factorial := by
    intro start
    let S := cyclicBInterval nB nC start
    let Sc := Finset.univ \ S
    have hS_card : S.card = nB := by
      let f : Fin nB ↪ Fin m :=
        ⟨fun k ↦ start + (⟨k.val, by omega⟩ : Fin m), fun x y h ↦ by
          have h1 : (⟨x.val, by omega⟩ : Fin m) = ⟨y.val, by omega⟩ := add_left_cancel h
          exact Fin.ext (by simpa using congrArg Fin.val h1)⟩
      have hEq : S = Finset.univ.map f := by
        ext i; simp only [S, cyclicBInterval, mem_filter, mem_univ, true_and, mem_map, f]
        constructor
        · intro hi
          refine ⟨⟨(i - start).val, hi⟩, ?_⟩
          change start + (⟨(i - start).val, by omega⟩ : Fin m) = i
          have hfin : (⟨(i - start).val, by omega⟩ : Fin m) = i - start := Fin.ext rfl
          rw [hfin]; abel
        · rintro ⟨k, rfl⟩
          change (start + (⟨k.val, by omega⟩ : Fin m) - start).val < nB
          have : start + ⟨k.val, by omega⟩ - start = ⟨k.val, by omega⟩ := by abel
          rw [this]; exact k.isLt
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hSc_card : Sc.card = nC := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hS_card]
      omega
    let e : {σ : Equiv.Perm (Fin m) // ∀ i : Fin m, (σ i).val < nB ↔ (i - start).val < nB} ≃
        ((S ≃ Bset) × (Sc ≃ Cset)) :=
      { toFun := fun ⟨σ, hσ⟩ ↦
          ({ toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hσ i).mpr (Finset.mem_filter.mp hi).2⟩⟩
             invFun := fun ⟨a, ha⟩ ↦ ⟨σ.symm a, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hσ (σ.symm a)).mp (by
                rw [σ.apply_symm_apply]; exact (Finset.mem_filter.mp ha).2)⟩⟩
             left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.symm_apply_apply i)
             right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (σ.apply_symm_apply a) },
           { toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hnot : ¬ (i - start).val < nB := by
                have := (Finset.mem_sdiff.mp hi).2
                simpa [S, cyclicBInterval] using this
              have := mt (hσ i).mp hnot; omega⟩⟩
             invFun := fun ⟨b, hb⟩ ↦ ⟨σ.symm b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp only [S, cyclicBInterval, mem_filter, mem_univ, true_and]
              intro hlt
              have h1 := (hσ (σ.symm b)).mpr hlt
              rw [σ.apply_symm_apply] at h1
              have h2 := (Finset.mem_filter.mp hb).2; omega⟩⟩
             left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.symm_apply_apply i)
             right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (σ.apply_symm_apply b) })
        invFun := fun ⟨τB, τC⟩ ↦
          ⟨{ toFun := fun i ↦
              if hi : i ∈ S then (τB ⟨i, hi⟩).val
              else (τC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).val
             invFun := fun a ↦
              if ha : a ∈ Bset then (τB.symm ⟨a, ha⟩).val
              else (τC.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp only [Bset, mem_filter, mem_univ, true_and, not_lt] at ha; exact ha⟩⟩).val
             left_inv := fun i ↦ by
              by_cases hi : i ∈ S
              · simp only [dite_eq_left hi, dite_eq_left (τB ⟨i, hi⟩).property, Subtype.coe_eta,
                  Equiv.symm_apply_apply]
              · have hmem : (τC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).val ∉ Bset := by
                  have hc := (Finset.mem_filter.mp
                    (τC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).property).2
                  simp only [Bset, mem_filter, mem_univ, true_and, not_lt]; exact hc
                simp only [dite_eq_right hi, dite_eq_right hmem, Subtype.coe_eta,
                  Equiv.symm_apply_apply]
             right_inv := fun a ↦ by
              by_cases ha : a ∈ Bset
              · simp only [dite_eq_left ha, dite_eq_left (τB.symm ⟨a, ha⟩).property,
                  Subtype.coe_eta,
                  Equiv.apply_symm_apply]
              · have haC : a ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp only [Bset, mem_filter, mem_univ, true_and, not_lt] at ha; exact ha⟩
                have hmem : (τC.symm ⟨a, haC⟩).val ∉ S :=
                  (Finset.mem_sdiff.mp (τC.symm ⟨a, haC⟩).property).2
                simp only [dite_eq_right ha, dite_eq_right hmem, Subtype.coe_eta,
                  Equiv.apply_symm_apply] },
           fun i ↦ by
            by_cases hi : i ∈ S
            · simp only [Equiv.coe_fn_mk, dite_eq_left hi]
              exact ⟨fun _ ↦ (Finset.mem_filter.mp hi).2,
                fun _ ↦ (Finset.mem_filter.mp (τB ⟨i, hi⟩).property).2⟩
            · simp only [Equiv.coe_fn_mk, dite_eq_right hi]
              have hc := (Finset.mem_filter.mp
                (τC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).property).2
              have hnot : ¬ (i - start).val < nB := by simpa [S, cyclicBInterval] using hi
              exact ⟨fun h ↦ absurd h (not_lt.mpr hc), fun h ↦ absurd h hnot⟩⟩
        left_inv := fun ⟨σ, _⟩ ↦ by
          apply Subtype.ext; ext i
          by_cases hi : i ∈ S <;> simp
        right_inv := fun ⟨τB, τC⟩ ↦ by
          ext ⟨i, hi⟩
          · simp
          · have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
            simp [hnot] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod]
    have h1 : Fintype.card (S ≃ Bset) = nB.factorial := by
      rw [Fintype.card_congr (Equiv.equivCongr
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card]))
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB_card]))),
        Fintype.card_perm, Fintype.card_fin]
    have h2 : Fintype.card (Sc ≃ Cset) = nC.factorial := by
      rw [Fintype.card_congr (Equiv.equivCongr
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc_card]))
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card]))),
        Fintype.card_perm, Fintype.card_fin]
    rw [h1, h2]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### Section 2: Compensated and Separated Quadratic Inequalities -/

/-- The compensated numerator quadratic `Q(m, t)` from Theorem E(1). -/
def compensatedQuad (m t : ℤ) : ℤ :=
  24 * t ^ 2 - 12 * (m ^ 2 + 2 * m - 6) * t + (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)

/-- The separated three-run numerator quadratic `Q_sep(m, t)` from Theorem E(2). -/
def separatedQuad (m t : ℤ) : ℤ :=
  24 * t ^ 2 - 12 * (m ^ 2 - 2) * t + (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6)

/-- For all `3 ≤ nB ≤ nC ≤ 7 * nB - 2` except `(3, 19)`,
`compensatedQuad (nB + nC) (nB * nC) < 0`. -/
theorem compensatedQuad_neg {nB nC : ℕ} (hB : 3 ≤ nB) (hBC : nB ≤ nC)
    (hupper : nC ≤ 7 * nB - 2) (hne : ¬ (nB = 3 ∧ nC = 19)) :
    compensatedQuad (nB + nC : ℤ) ((nB : ℤ) * nC) < 0 := by
  unfold compensatedQuad
  set a : ℤ := (nB : ℤ)
  set b : ℤ := (nC : ℤ)
  have ha : 3 ≤ a := Int.ofNat_le.mpr hB
  have hab : a ≤ b := Int.ofNat_le.mpr hBC
  have hbu : b ≤ 7 * a - 2 := by omega
  by_cases ha3 : a = 3
  · have hb_le : b ≤ 18 := by
      have : b ≠ 19 := fun h ↦ hne ⟨by omega, by omega⟩
      omega
    have hb_ge : 3 ≤ b := by omega
    rw [ha3]
    interval_cases b <;> norm_num
  · -- `a ≥ 4`, write `a = u + 4` (`u ≥ 0`) and `b = 7a - 2 - v` (`0 ≤ v ≤ 6a - 2`)
    have ha4 : 4 ≤ a := by omega
    have hm6 : 6 ≤ a + b := by omega
    -- Convexity in `t = a * b`: `t_min ≤ t ≤ (a + b)^2 / 4`.
    -- Actually, we can expand directly in `u = a - 4 ≥ 0`, `w = b - a ≥ 0`, `v = 7a - 2 - b ≥ 0`!
    -- Even better: `compensatedQuad (a + b) (a * b)` is a convex quadratic in `t = a * b`
    -- for fixed `m = a + b`, and `4 * t ≤ m^2`, `64 * t ≥ (m + 2) * (7 * m - 2)`?
    -- Wait: let's check directly by setting `t_L = (7*a - 2)*a`? No, fix `m = a + b`!
    -- Since `a ≤ b ≤ 7a - 2`, we have `8a ≥ m + 2`, so `t = a(m - a) ≥ ((m + 2)/8)(7m - 2)/8`
    -- when `a ≥ 4` (so `m ≥ 8`).
    -- Let's check `512 * Q(m, t)` directly using `t_0` at `a = (m + 2) / 8` vs `t = m^2 / 4`!
    set m : ℤ := a + b
    set t : ℤ := a * b
    have h4t : 4 * t ≤ m ^ 2 := by nlinarith [sq_nonneg (b - a)]
    -- Check `64 * t ≥ (m + 2) * (7 * m - 2)`!
    -- `64 a b - (a + b + 2)(7a + 7b - 2) = (b - a)(7a - 2 - b) ...`
    -- Wait: `8a ≥ m + 2` and `8a ≤ 4m` gives `(8a - (m + 2)) * (7m - 2 - 8a) ≥ 0`!
    -- Check: `8a * (8m - 8a) - (m + 2)(7m - 2) = (8a - (m + 2)) * (7m - 2 - 8a)`!
    have ht_lo : (m + 2) * (7 * m - 2) ≤ 64 * t := by
      have h1 : 0 ≤ 8 * a - (m + 2) := by omega
      have h2 : 0 ≤ 7 * m - 2 - 8 * a := by omega
      have hid : 64 * t - (m + 2) * (7 * m - 2) =
          (8 * a - (m + 2)) * (7 * m - 2 - 8 * a) := by
        simp only [m, t]; ring
      nlinarith
    -- Check `m ≥ 30` (where `(m + 2)(7m - 2)/64` works) vs `8 ≤ m ≤ 29`!
    by_cases hm30 : 30 ≤ m
    · -- At `t_lo = (m+2)(7m-2)/64`, `512 * Q(m, t_lo)` is negative for `m ≥ 30`,
      -- and at `t_hi = m^2/4`, `2 * Q(m, m^2/4) < 0` for `m ≥ 6`!
      -- By convexity of `f(t) = 24 t^2 - 12(m^2 + 2m - 6)t + C` (leading coeff `24 > 0`),
      -- if `f(t_1) < 0` and `f(t_2) < 0` and `t_1 ≤ t ≤ t_2`, then `f(t) < 0`!
      have hQ_hi : 2 * (24 * (m ^ 2) ^ 2 - 48 * (m ^ 2 + 2 * m - 6) * m ^ 2 +
          16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) < 0 := by
        have hv : 0 ≤ m - 6 := by omega
        have hexp : 2 * (24 * (m ^ 2) ^ 2 - 48 * (m ^ 2 + 2 * m - 6) * m ^ 2 +
            16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) =
            -(16 * (m - 6) ^ 4 + 448 * (m - 6) ^ 3 + 3680 * (m - 6) ^ 2 +
              12032 * (m - 6) + 13824) := by ring
        rw [hexp]
        nlinarith [sq_nonneg (m - 6), mul_nonneg (sq_nonneg (m - 6)) hv,
          mul_nonneg (sq_nonneg (m - 6)) (sq_nonneg (m - 6))]
      have hQ_lo : 24 * ((m + 2) * (7 * m - 2)) ^ 2 -
          12 * 64 * (m ^ 2 + 2 * m - 6) * ((m + 2) * (7 * m - 2)) +
          64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30) < 0 := by
        set u : ℤ := m - 30
        have hu : 0 ≤ u := by omega
        have hm_eq : m = u + 30 := by omega
        rw [hm_eq]
        have hexp : 24 * ((u + 30 + 2) * (7 * (u + 30) - 2)) ^ 2 -
            12 * 64 * ((u + 30) ^ 2 + 2 * (u + 30) - 6) *
              ((u + 30 + 2) * (7 * (u + 30) - 2)) +
            64 ^ 2 * (u + 30 - 1) * (u + 30 - 2) * ((u + 30) ^ 2 + 7 * (u + 30) + 30) =
            -(104 * u ^ 4 + 12032 * u ^ 3 + 457216 * u ^ 2 + 6430720 * u + 21823488) := by ring
        rw [hexp]
        nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) hu, mul_nonneg (sq_nonneg u) (sq_nonneg u)]
      -- Convex combination: `64 * t` is between `L = (m+2)(7m-2)` and `R = 16 * m^2`.
      set L : ℤ := (m + 2) * (7 * m - 2)
      set R : ℤ := 16 * m ^ 2
      have hLR : L < R := by
        have : R - L = 9 * m ^ 2 - 12 * m + 4 := by simp only [L, R]; ring
        nlinarith
      have hcomb : (R - 64 * t) * (24 * L ^ 2 - 12 * 64 * (m ^ 2 + 2 * m - 6) * L +
            64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) +
          (64 * t - L) * (24 * R ^ 2 - 12 * 64 * (m ^ 2 + 2 * m - 6) * R +
            64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) =
          (R - L) * (64 ^ 2 * (24 * t ^ 2 - 12 * (m ^ 2 + 2 * m - 6) * t +
            (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30))) +
          24 * (R - 64 * t) * (64 * t - L) * (R - L) := by ring
      have hQR : 24 * R ^ 2 - 12 * 64 * (m ^ 2 + 2 * m - 6) * R +
          64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30) < 0 := by
        have : 24 * R ^ 2 - 12 * 64 * (m ^ 2 + 2 * m - 6) * R +
            64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30) =
            128 * (2 * (24 * (m ^ 2) ^ 2 - 48 * (m ^ 2 + 2 * m - 6) * m ^ 2 +
              16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30))) := by
          simp only [R]; ring
        omega
      have hge1 : 0 ≤ R - 64 * t := by omega
      have hge2 : 0 ≤ 64 * t - L := by omega
      have hneg_sum : (R - 64 * t) * (24 * L ^ 2 - 12 * 64 * (m ^ 2 + 2 * m - 6) * L +
            64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) +
          (64 * t - L) * (24 * R ^ 2 - 12 * 64 * (m ^ 2 + 2 * m - 6) * R +
            64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) < 0 := by
        have hpos_sum : 0 < (R - 64 * t) + (64 * t - L) := by omega
        nlinarith
      nlinarith
    · -- `8 ≤ m ≤ 29` and `4 ≤ a ≤ b`, `b ≤ 7a - 2`: `4 ≤ a ≤ 14` and `a ≤ b ≤ 29 - a`.
      have ha_le : a ≤ 14 := by omega
      have hb_le : b ≤ 25 := by omega
      -- Use convexity between `4 * (m - 4)` and `m^2 / 4`!
      have ht_lo4 : 4 * (m - 4) ≤ t := by
        have : t - 4 * (m - 4) = (a - 4) * (b - 4) := by simp only [m, t]; ring
        nlinarith
      have hQ4 : 24 * (4 * (m - 4)) ^ 2 - 12 * (m ^ 2 + 2 * m - 6) * (4 * (m - 4)) +
          (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30) < 0 := by
        have hm8 : 8 ≤ m := by omega
        have hm29 : m ≤ 29 := by omega
        interval_cases m <;> norm_num
      have hQm : 24 * (m ^ 2) ^ 2 - 48 * (m ^ 2 + 2 * m - 6) * m ^ 2 +
          16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30) < 0 := by
        have hm8 : 8 ≤ m := by omega
        have hm29 : m ≤ 29 := by omega
        interval_cases m <;> norm_num
      set L : ℤ := 16 * (m - 4)
      set R : ℤ := m ^ 2
      have hLR : L ≤ R := by
        have : R - L = (m - 8) ^ 2 := by simp only [L, R]; ring
        nlinarith [sq_nonneg (m - 8)]
      by_cases hEq : L = R
      · have hm8 : m = 8 := by nlinarith [show R - L = (m - 8) ^ 2 by simp only [L, R]; ring]
        have ht16 : t = 16 := by omega
        have hR64 : R = 64 := by simp only [R, hm8]; norm_num
        rw [hm8, ht16, hR64]; norm_num
      · have hLR' : L < R := lt_of_le_of_ne hLR hEq
        have hcomb : (R - 4 * t) * (24 * L ^ 2 - 48 * (m ^ 2 + 2 * m - 6) * L +
              16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) +
            (4 * t - L) * (24 * R ^ 2 - 48 * (m ^ 2 + 2 * m - 6) * R +
              16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30)) =
            (R - L) * (16 * (24 * t ^ 2 - 12 * (m ^ 2 + 2 * m - 6) * t +
              (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30))) +
            24 * (R - 4 * t) * (4 * t - L) * (R - L) := by ring
        have hQL : 24 * L ^ 2 - 48 * (m ^ 2 + 2 * m - 6) * L +
            16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30) < 0 := by
          have : 24 * L ^ 2 - 48 * (m ^ 2 + 2 * m - 6) * L +
              16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 30) =
              16 * (24 * (4 * (m - 4)) ^ 2 - 12 * (R + 2 * m - 6) * (4 * (m - 4)) +
                (m - 1) * (m - 2) * (R + 7 * m + 30)) := by
            simp only [L, R]; ring
          linarith
        nlinarith

/-- Exact `(3, 19)` compensated value with the `k = 1` unimodal subtraction. -/
theorem compensatedQuad_3_19_corrected :
    compensatedQuad 22 57 - 6 * (2 * 1 + 18 * 17) = -360 := by
  unfold compensatedQuad; norm_num

/-- For all `3 ≤ nB ≤ nC ≤ 7 * nB - 6`, `separatedQuad (nB + nC) (nB * nC) < 0`. -/
theorem separatedQuad_neg {nB nC : ℕ} (hB : 3 ≤ nB) (hBC : nB ≤ nC)
    (hupper : nC ≤ 7 * nB - 6) :
    separatedQuad (nB + nC : ℤ) ((nB : ℤ) * nC) < 0 := by
  unfold separatedQuad
  set a : ℤ := (nB : ℤ)
  set b : ℤ := (nC : ℤ)
  set m : ℤ := a + b
  set t : ℤ := a * b
  have ha : 3 ≤ a := Int.ofNat_le.mpr hB
  have hab : a ≤ b := Int.ofNat_le.mpr hBC
  have hbu : b ≤ 7 * a - 6 := by omega
  have h4t : 4 * t ≤ m ^ 2 := by nlinarith [sq_nonneg (b - a)]
  by_cases hm18 : 18 ≤ m
  · have ht_lo : (m + 6) * (7 * m - 6) ≤ 64 * t := by
      have h1 : 0 ≤ 8 * a - (m + 6) := by omega
      have h2 : 0 ≤ 7 * m - 6 - 8 * a := by omega
      have hid : 64 * t - (m + 6) * (7 * m - 6) =
          (8 * a - (m + 6)) * (7 * m - 6 - 8 * a) := by
        simp only [m, t]; ring
      nlinarith
    set L : ℤ := (m + 6) * (7 * m - 6)
    set R : ℤ := 16 * m ^ 2
    have hLR : L < R := by
      have : R - L = 9 * m ^ 2 - 36 * m + 36 := by simp only [L, R]; ring
      nlinarith [sq_nonneg (m - 2)]
    have hQL : 24 * L ^ 2 - 12 * 64 * (m ^ 2 - 2) * L +
        64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6) < 0 := by
      set v : ℤ := m - 18
      have hv : 0 ≤ v := by omega
      have hm_eq : m = v + 18 := by omega
      have hexp : 24 * ((v + 18 + 6) * (7 * (v + 18) - 6)) ^ 2 -
          12 * 64 * ((v + 18) ^ 2 - 2) * ((v + 18 + 6) * (7 * (v + 18) - 6)) +
          64 ^ 2 * (v + 18 - 1) * (v + 18 - 2) * ((v + 18) ^ 2 + 7 * (v + 18) + 6) =
          -(104 * v ^ 4 + 6656 * v ^ 3 + 153088 * v ^ 2 + 1490944 * v + 5111808) := by ring
      simp only [L, hm_eq]
      rw [hexp]
      nlinarith [sq_nonneg v, mul_nonneg (sq_nonneg v) hv, mul_nonneg (sq_nonneg v) (sq_nonneg v)]
    have hQR : 24 * R ^ 2 - 12 * 64 * (m ^ 2 - 2) * R +
        64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6) < 0 := by
      set v : ℤ := m - 6
      have hv : 0 ≤ v := by omega
      have hm_eq : m = v + 6 := by omega
      simp only [R, hm_eq]
      have hexp : 24 * (16 * (v + 6) ^ 2) ^ 2 -
          12 * 64 * ((v + 6) ^ 2 - 2) * (16 * (v + 6) ^ 2) +
          64 ^ 2 * (v + 6 - 1) * (v + 6 - 2) * ((v + 6) ^ 2 + 7 * (v + 6) + 6) =
          -(2048 * v ^ 4 + 32768 * v ^ 3 + 176128 * v ^ 2 + 360448 * v + 196608) := by ring
      rw [hexp]
      nlinarith [sq_nonneg v, mul_nonneg (sq_nonneg v) hv, mul_nonneg (sq_nonneg v) (sq_nonneg v)]
    have hcomb : (R - 64 * t) * (24 * L ^ 2 - 12 * 64 * (m ^ 2 - 2) * L +
          64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6)) +
        (64 * t - L) * (24 * R ^ 2 - 12 * 64 * (m ^ 2 - 2) * R +
          64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6)) =
        (R - L) * (64 ^ 2 * (24 * t ^ 2 - 12 * (m ^ 2 - 2) * t +
          (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6))) +
        24 * (R - 64 * t) * (64 * t - L) * (R - L) := by ring
    have hge1 : 0 ≤ R - 64 * t := by simp only [R]; omega
    have hge2 : 0 ≤ 64 * t - L := by omega
    have hneg_sum : (R - 64 * t) * (24 * L ^ 2 - 12 * 64 * (m ^ 2 - 2) * L +
          64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6)) +
        (64 * t - L) * (24 * R ^ 2 - 12 * 64 * (m ^ 2 - 2) * R +
          64 ^ 2 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6)) < 0 := by
      have hpos : 0 < (R - 64 * t) + (64 * t - L) := by omega
      nlinarith
    have hprod_nonneg : 0 ≤ 24 * (R - 64 * t) * (64 * t - L) * (R - L) := by
      have h1 : 0 ≤ (R - 64 * t) * (64 * t - L) := mul_nonneg hge1 hge2
      nlinarith
    nlinarith
  · have ht_lo3 : 3 * (m - 3) ≤ t := by
      have : t - 3 * (m - 3) = (a - 3) * (b - 3) := by simp only [m, t]; ring
      nlinarith
    have hm6 : 6 ≤ m := by omega
    have hm17 : m ≤ 17 := by omega
    have hQ3 : 24 * (3 * (m - 3)) ^ 2 - 12 * (m ^ 2 - 2) * (3 * (m - 3)) +
        (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6) < 0 := by
      interval_cases m <;> norm_num
    have hQm : 24 * (m ^ 2) ^ 2 - 48 * (m ^ 2 - 2) * m ^ 2 +
        16 * (m - 1) * (m - 2) * (m ^ 2 + 7 * m + 6) < 0 := by
      interval_cases m <;> norm_num
    set L : ℤ := 12 * (m - 3)
    set R : ℤ := m ^ 2
    have hLR : L ≤ R := by
      have : R - L = (m - 6) ^ 2 := by simp only [L, R]; ring
      nlinarith [sq_nonneg (m - 6)]
    by_cases hEq : L = R
    · have hm6' : m = 6 := by nlinarith [show R - L = (m - 6) ^ 2 by simp only [L, R]; ring]
      have ht9 : t = 9 := by omega
      have hR36 : R = 36 := by simp only [R, hm6']; norm_num
      rw [hm6', ht9, hR36]; norm_num
    · have hLR' : L < R := lt_of_le_of_ne hLR hEq
      have hQL : 24 * L ^ 2 - 48 * (R - 2) * L +
          16 * (m - 1) * (m - 2) * (R + 7 * m + 6) < 0 := by
        have : 24 * L ^ 2 - 48 * (R - 2) * L +
            16 * (m - 1) * (m - 2) * (R + 7 * m + 6) =
            16 * (24 * (3 * (m - 3)) ^ 2 - 12 * (R - 2) * (3 * (m - 3)) +
              (m - 1) * (m - 2) * (R + 7 * m + 6)) := by
          simp only [L]; ring
        linarith
      have hcomb : (R - 4 * t) * (24 * L ^ 2 - 48 * (R - 2) * L +
            16 * (m - 1) * (m - 2) * (R + 7 * m + 6)) +
          (4 * t - L) * (24 * R ^ 2 - 48 * (R - 2) * R +
            16 * (m - 1) * (m - 2) * (R + 7 * m + 6)) =
          (R - L) * (16 * (24 * t ^ 2 - 12 * (R - 2) * t +
            (m - 1) * (m - 2) * (R + 7 * m + 6))) +
          24 * (R - 4 * t) * (4 * t - L) * (R - L) := by ring
      have hge1 : 0 ≤ R - 4 * t := by omega
      have hge2 : 0 ≤ 4 * t - L := by simp only [L]; omega
      have hneg_sum : (R - 4 * t) * (24 * L ^ 2 - 48 * (R - 2) * L +
            16 * (m - 1) * (m - 2) * (R + 7 * m + 6)) +
          (4 * t - L) * (24 * R ^ 2 - 48 * (R - 2) * R +
            16 * (m - 1) * (m - 2) * (R + 7 * m + 6)) < 0 := by
        have hpos : 0 < (R - 4 * t) + (4 * t - L) := by omega
        nlinarith
      have hprod_nonneg : 0 ≤ 24 * (R - 4 * t) * (4 * t - L) * (R - L) := by
        have h1 : 0 ≤ (R - 4 * t) * (4 * t - L) := mul_nonneg hge1 hge2
        nlinarith
      nlinarith

/-! ### Section 3: The 10-Interleaving Rotation Identity (Theorem D) -/

/-- Helper: sort a 3-element tuple into strictly increasing order. -/
private lemma exists_perm_strictMono_fin3 (f : Fin 3 → ℝ) (hinj : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin 3), StrictMono (f ∘ σ) := by
  let s : Finset ℝ := Finset.univ.image f
  have hs : s.card = 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let e : Fin 3 ≃o s := s.orderIsoOfFin hs
  have hmem : ∀ i : Fin 3, ∃ j : Fin 3, f j = (e i).val := fun i ↦
    Finset.mem_image.mp (e i).property |> fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩
  choose g hg using hmem
  have hginj : Function.Injective g := fun i₁ i₂ h ↦ by
    apply e.injective; apply Subtype.ext
    rw [← hg i₁, ← hg i₂, h]
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨σ, fun i₁ i₂ hlt ↦ ?_⟩
  change f (g i₁) < f (g i₂)
  rw [hg i₁, hg i₂]
  exact e.strictMono hlt

/-- The 10-interleaving rotation identity from Theorem D: for any two triples of positive reals
`a, x : Fin 3 → ℝ` summing to `1` with all 6 values distinct, the double sum
`∑_{i ≠ j} ∑_{p ≠ q} 1_{a j < x p ∧ x q < a i}` equals `12` identically. -/
theorem interleaving_sum_eq_twelve (a x : Fin 3 → ℝ)
    (ha_sum : ∑ i, a i = 1) (hx_sum : ∑ p, x p = 1)
    (ha_inj : Function.Injective a) (hx_inj : Function.Injective x)
    (hdisj : ∀ i p, a i ≠ x p) :
    ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      ∑ p : Fin 3, ∑ q ∈ Finset.univ.erase p,
        (if a j < x p ∧ x q < a i then (1 : ℕ) else 0) = 12 := by
  classical
  -- Reduce to strictly increasing `a` and `x` via permutations.
  obtain ⟨σa, hσa⟩ := exists_perm_strictMono_fin3 a ha_inj
  obtain ⟨σx, hσx⟩ := exists_perm_strictMono_fin3 x hx_inj
  let a' := a ∘ σa
  let x' := x ∘ σx
  have hreidx :
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        ∑ p : Fin 3, ∑ q ∈ Finset.univ.erase p,
          (if a j < x p ∧ x q < a i then (1 : ℕ) else 0)) =
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        ∑ p : Fin 3, ∑ q ∈ Finset.univ.erase p,
          (if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0)) := by
    rw [← Equiv.sum_comp σa]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (Finset.univ.erase (σa i)) = (Finset.univ.erase i).map σa.toEmbedding := by
      ext y; simp
    rw [h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Equiv.sum_comp σx]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2 : (Finset.univ.erase (σx p)) = (Finset.univ.erase p).map σx.toEmbedding := by
      ext y; simp
    rw [h2, Finset.sum_map]
    rfl
  rw [hreidx]
  have ha'_sum : a' 0 + a' 1 + a' 2 = 1 := by
    have := Equiv.sum_comp σa a; rw [ha_sum] at this
    simpa [Fin.sum_univ_three, a'] using this
  have hx'_sum : x' 0 + x' 1 + x' 2 = 1 := by
    have := Equiv.sum_comp σx x; rw [hx_sum] at this
    simpa [Fin.sum_univ_three, x'] using this
  have hdisj' : ∀ i p, a' i ≠ x' p := fun i p ↦ hdisj (σa i) (σx p)
  -- Define `c i = |{p | x' p < a' i}| ∈ {0, 1, 2, 3}`.
  let c : Fin 3 → ℕ := fun i ↦ (Finset.univ.filter fun p : Fin 3 ↦ x' p < a' i).card
  -- Express the inner `(p, q)` sum in terms of `c i` and `c j`!
  have hinner : ∀ i j : Fin 3,
      (∑ p : Fin 3, ∑ q ∈ Finset.univ.erase p,
        if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0) =
      (3 - c j) * c i - (c i - c j) := by
    intro i j
    let P : Finset (Fin 3) := Finset.univ.filter fun p ↦ a' j < x' p
    let Q : Finset (Fin 3) := Finset.univ.filter fun q ↦ x' q < a' i
    have hQ : Q.card = c i := rfl
    have hP : P.card = 3 - c j := by
      have hcompl : P = Finset.univ \ (Finset.univ.filter fun p ↦ x' p < a' j) := by
        ext p
        simp only [P, mem_filter, mem_univ, true_and, mem_sdiff]
        exact ⟨fun h ↦ not_lt.mpr (le_of_lt h),
          fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hdisj' j p)⟩
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    have hPQ : (P ∩ Q).card = c i - c j := by
      by_cases hij : a' j ≤ a' i
      · have hsub : (Finset.univ.filter fun p ↦ x' p < a' j) ⊆ Q := by
          intro p hp; simp only [Q, mem_filter, mem_univ, true_and] at hp ⊢; linarith
        have hEq : P ∩ Q = Q \ (Finset.univ.filter fun p ↦ x' p < a' j) := by
          ext p
          simp only [P, Q, mem_inter, mem_filter, mem_univ, true_and, mem_sdiff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, not_lt.mpr (le_of_lt h1)⟩,
            fun ⟨h2, h1⟩ ↦ ⟨lt_of_le_of_ne (not_lt.mp h1) (hdisj' j p), h2⟩⟩
        rw [hEq, Finset.card_sdiff_of_subset hsub]
      · push Not at hij
        have hEmpty : P ∩ Q = ∅ := by
          ext p; simp only [P, Q, mem_inter, mem_filter, mem_univ, true_and, notMem_empty,
            iff_false, not_and]
          intro h1 h2; linarith
        have hle : c i ≤ c j := by
          apply Finset.card_le_card; intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢; linarith
        rw [hEmpty, Finset.card_empty, Nat.sub_eq_zero_of_le hle]
    have hsum_eq : (∑ p : Fin 3, ∑ q ∈ Finset.univ.erase p,
        if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0) =
        P.card * Q.card - (P ∩ Q).card := by
      have h1 : (∑ p : Fin 3, ∑ q ∈ Finset.univ.erase p,
          if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0) +
          (P ∩ Q).card = P.card * Q.card := by
        have hdiag : (P ∩ Q).card = ∑ p : Fin 3, if a' j < x' p ∧ x' p < a' i then 1 else 0 := by
          rw [← Finset.card_filter]
          congr 1; ext p; simp [P, Q]
        rw [hdiag, ← Finset.sum_add_distrib]
        have hfull : ∀ p : Fin 3,
            (∑ q ∈ Finset.univ.erase p, if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0) +
              (if a' j < x' p ∧ x' p < a' i then 1 else 0) =
            ∑ q : Fin 3, if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0 := by
          intro p
          rw [add_comm]
          exact Finset.add_sum_erase Finset.univ
            (fun q ↦ if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0) (Finset.mem_univ p)
        simp_rw [hfull]
        have hprod : (∑ p : Fin 3, ∑ q : Fin 3,
            if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0) =
            ∑ p : Fin 3, (if a' j < x' p then 1 else 0) *
              (∑ q : Fin 3, if x' q < a' i then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : a' j < x' p <;> simp [hp]
        rw [hprod, ← Finset.sum_mul]
        simp only [P, Q, Finset.card_filter]
      omega
    rw [hsum_eq, hP, hQ, hPQ]
  -- Evaluate the outer sum in terms of `c 0, c 1, c 2`.
  have houter : (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      ∑ p : Fin 3, ∑ q ∈ Finset.univ.erase p,
        if a' j < x' p ∧ x' q < a' i then (1 : ℕ) else 0) =
      ((3 - c 1) * c 0 - (c 0 - c 1)) + ((3 - c 2) * c 0 - (c 0 - c 2)) +
      ((3 - c 0) * c 1 - (c 1 - c 0)) + ((3 - c 2) * c 1 - (c 1 - c 2)) +
      ((3 - c 0) * c 2 - (c 2 - c 0)) + ((3 - c 1) * c 2 - (c 2 - c 1)) := by
    simp_rw [hinner]
    rw [Fin.sum_univ_three]
    have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [he0, he1, he2]
    simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    ring
  rw [houter]
  have hc01 : c 0 ≤ c 1 := Finset.card_le_card fun p hp ↦ by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact lt_trans hp (hσa (by decide : (0 : Fin 3) < 1))
  have hc12 : c 1 ≤ c 2 := Finset.card_le_card fun p hp ↦ by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact lt_trans hp (hσa (by decide : (1 : Fin 3) < 2))
  have hc23 : c 2 ≤ 3 := by
    have := Finset.card_le_univ (Finset.univ.filter fun p : Fin 3 ↦ x' p < a' 2)
    simpa [c] using this
  -- Relate `c i` to `x' p < a' i` using `StrictMono x'`.
  have hx_lt_of_c : ∀ (i : Fin 3) (p : Fin 3), p.val < c i → x' p < a' i := by
    intro i p hp
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ.filter fun q : Fin 3 ↦ x' q < a' i) ⊆
        Finset.univ.filter fun q : Fin 3 ↦ q.val < p.val := by
      intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      by_contra hge; push Not at hge
      have hle : x' p ≤ x' q := hσx.monotone hge
      linarith
    have hle : c i ≤ (Finset.univ.filter fun q : Fin 3 ↦ q.val < p.val).card :=
      Finset.card_le_card hsub
    have hcard_lt : (Finset.univ.filter fun q : Fin 3 ↦ q.val < p.val).card = p.val := by
      fin_cases p <;> decide
    omega
  have ha_lt_of_c : ∀ (i : Fin 3) (p : Fin 3), c i ≤ p.val → a' i < x' p := by
    intro i p hp
    by_contra hnot
    push Not at hnot
    have hlt : x' p < a' i := lt_of_le_of_ne hnot (hdisj' i p).symm
    have hsub : (Finset.univ.filter fun q : Fin 3 ↦ q.val ≤ p.val) ⊆
        Finset.univ.filter fun q : Fin 3 ↦ x' q < a' i := by
      intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      exact lt_of_le_of_lt (hσx.monotone hq) hlt
    have hle : (Finset.univ.filter fun q : Fin 3 ↦ q.val ≤ p.val).card ≤ c i :=
      Finset.card_le_card hsub
    have hcard_le : (Finset.univ.filter fun q : Fin 3 ↦ q.val ≤ p.val).card = p.val + 1 := by
      fin_cases p <;> decide
    omega
  have hnot_all_gt : ¬ (1 ≤ c 0 ∧ 2 ≤ c 1 ∧ 3 ≤ c 2) := by
    rintro ⟨h0, h1, h2⟩
    have hx0 := hx_lt_of_c 0 0 (by omega)
    have hx1 := hx_lt_of_c 1 1 (by omega)
    have hx2 := hx_lt_of_c 2 2 (by omega)
    linarith
  have hnot_all_lt : ¬ (c 0 = 0 ∧ c 1 ≤ 1 ∧ c 2 ≤ 2) := by
    rintro ⟨h0, h1, h2⟩
    have ha0 := ha_lt_of_c 0 0 (by omega)
    have ha1 := ha_lt_of_c 1 1 (by omega)
    have ha2 := ha_lt_of_c 2 2 (by omega)
    linarith
  set c0 := c 0; set c1 := c 1; set c2 := c 2
  have hc03 : c0 ≤ 3 := by omega
  have hc13 : c1 ≤ 3 := by omega
  interval_cases c0 <;> interval_cases c1 <;> interval_cases c2 <;> omega

/-! ### Section 4: Fixed-Ray Generic Perturbation -/

/-- Generic weight condition for a normalized three-ray list `(a, b, c)`:
all subset sums on each ray are distinct, no nontrivial `(B, C)` subset pair has equal sum
(which implies distinct gap heights for every residual cyclic order), and no nonempty proper
subset of `A` has the same sum as a nonempty proper subset of `B` or `C`. -/
structure IsGenericThreeRay {nB nC : ℕ}
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ) : Prop where
  bc_ne : ∀ (S : Finset (Fin nB)) (T : Finset (Fin nC)),
    (S ≠ ∅ ∨ T ≠ ∅) → (S ≠ Finset.univ ∨ T ≠ Finset.univ) →
    ∑ j ∈ S, b j ≠ ∑ k ∈ T, c k
  b_ne : ∀ (S₁ S₂ : Finset (Fin nB)), S₁ ≠ S₂ → ∑ j ∈ S₁, b j ≠ ∑ j ∈ S₂, b j
  c_ne : ∀ (T₁ T₂ : Finset (Fin nC)), T₁ ≠ T₂ → ∑ k ∈ T₁, c k ≠ ∑ k ∈ T₂, c k
  a_ne : ∀ (R₁ R₂ : Finset (Fin 3)), R₁ ≠ R₂ → ∑ i ∈ R₁, a i ≠ ∑ i ∈ R₂, a i
  ab_ne : ∀ (R : Finset (Fin 3)) (S : Finset (Fin nB)),
    R.Nonempty → R ≠ Finset.univ → S.Nonempty → S ≠ Finset.univ →
    ∑ i ∈ R, a i ≠ ∑ j ∈ S, b j
  ac_ne : ∀ (R : Finset (Fin 3)) (T : Finset (Fin nC)),
    R.Nonempty → R ≠ Finset.univ → T.Nonempty → T ≠ Finset.univ →
    ∑ i ∈ R, a i ≠ ∑ k ∈ T, c k

/-- Helper: a single-variable polynomial with nonzero coefficient at index `k` is nonzero. -/
private lemma poly_ne_zero_of_coeff_ne_zero (p : Polynomial ℝ) {k : ℕ}
    (hk : p.coeff k ≠ 0) : p ≠ 0 :=
  fun h ↦ hk (by rw [h, Polynomial.coeff_zero])

/-- Fixed-ray generic perturbation: arbitrarily close to any positive normalized weights
`(a, b, c)` (`nB, nC ≥ 2`), there exist positive normalized weights `(a', b', c')` satisfying
`IsGenericThreeRay a' b' c'`. -/
theorem exists_generic_threeRay_close {nB nC : ℕ} (hB : 2 ≤ nB) (hC : 2 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a' : Fin 3 → ℝ) (b' : Fin nB → ℝ) (c' : Fin nC → ℝ),
      (∀ i, 0 < a' i) ∧ (∀ j, 0 < b' j) ∧ (∀ k, 0 < c' k) ∧
      (∑ i, a' i = 1) ∧ (∑ j, b' j = 1) ∧ (∑ k, c' k = 1) ∧
      (∀ i, |a' i - a i| < δ) ∧ (∀ j, |b' j - b j| < δ) ∧ (∀ k, |c' k - c k| < δ) ∧
      IsGenericThreeRay a' b' c' := by
  classical
  -- Construct zero-sum tangent perturbations `(γA t, γB t, γC t)` with disjoint powers of `t`:
  -- `γA t` uses `t^1, t^2`; `γB t` uses `t^3..t^(nB+1)`; `γC t` uses `t^(nB+2)..t^(nB+nC)`.
  let γA : ℝ → Fin 3 → ℝ := fun t i ↦
    if i.val = 0 then -(∑ r ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0), t ^ r.val)
    else t ^ i.val
  let γB : ℝ → Fin nB → ℝ := fun t j ↦
    if j.val = 0 then -(∑ r ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0), t ^ (2 + r.val))
    else t ^ (2 + j.val)
  let γC : ℝ → Fin nC → ℝ := fun t k ↦
    if k.val = 0 then
      -(∑ r ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0), t ^ (nB + 1 + r.val))
    else t ^ (nB + 1 + k.val)
  have hγA_sum : ∀ t, ∑ i : Fin 3, γA t i = 0 := by
    intro t
    have h0 : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have heq : (Finset.univ.erase (0 : Fin 3)) =
        Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0) := by
      ext x; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq,
        Fin.ext_iff, Fin.val_zero]
    rw [heq]
    have hrest : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0), γA t x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0), t ^ x.val := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x.val ≠ 0 := (Finset.mem_filter.mp hx).2
      simp only [γA, ite_eq_right hx0]
    rw [hrest]; simp [γA]
  have hγB_sum : ∀ t, ∑ j : Fin nB, γB t j = 0 := by
    intro t
    let z : Fin nB := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have heq : (Finset.univ.erase z) = Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0) := by
      ext x; simp [z, Fin.ext_iff]
    rw [heq]
    have hrest : ∑ x ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0), γB t x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0), t ^ (2 + x.val) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [γB, (Finset.mem_filter.mp hx).2]
    rw [hrest]; simp [γB, z]
  have hγC_sum : ∀ t, ∑ k : Fin nC, γC t k = 0 := by
    intro t
    let z : Fin nC := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have heq : (Finset.univ.erase z) = Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0) := by
      ext x; simp [z, Fin.ext_iff]
    rw [heq]
    have hrest : ∑ x ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0), γC t x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0), t ^ (nB + 1 + x.val) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [γC, (Finset.mem_filter.mp hx).2]
    rw [hrest]; simp [γC, z]
  -- Linear functional on tangent space: `wA, wB, wC` gives polynomial
  -- `P(t)` collects `(wA i - wA 0) t^i`, `(wB j - wB 0) t^(2+j)`, `(wC k - wC 0) t^(nB+1+k)`.
  let polyOf : (Fin 3 → ℝ) → (Fin nB → ℝ) → (Fin nC → ℝ) → Polynomial ℝ := fun wA wB wC ↦
    (∑ i ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0),
      Polynomial.C (wA i - wA 0) * Polynomial.X ^ i.val) +
    (∑ j ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0),
      Polynomial.C (wB j - wB ⟨0, by omega⟩) * Polynomial.X ^ (2 + j.val)) +
    (∑ k ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0),
      Polynomial.C (wC k - wC ⟨0, by omega⟩) * Polynomial.X ^ (nB + 1 + k.val))
  have heval_polyOf : ∀ wA wB wC t,
      (polyOf wA wB wC).eval t =
      (∑ i : Fin 3, wA i * γA t i) + (∑ j : Fin nB, wB j * γB t j) +
      (∑ k : Fin nC, wC k * γC t k) := by
    intro wA wB wC t
    have hA : ∑ i : Fin 3, wA i * γA t i =
        ∑ i ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0), (wA i - wA 0) * t ^ i.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3))]
      have heq : (Finset.univ.erase (0 : Fin 3)) =
          Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0) := by
        ext x; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq,
          Fin.ext_iff, Fin.val_zero]
      rw [heq]
      have hrest : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0), wA x * γA t x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0), wA x * t ^ x.val :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hx0 : x.val ≠ 0 := (Finset.mem_filter.mp hx).2
          simp only [γA, ite_eq_right hx0]
      rw [hrest]; simp only [γA, Fin.val_zero, ↓reduceIte, mul_neg, Finset.mul_sum]
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hB_ev : ∑ j : Fin nB, wB j * γB t j =
        ∑ j ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0),
          (wB j - wB ⟨0, by omega⟩) * t ^ (2 + j.val) := by
      let z : Fin nB := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have heq : (Finset.univ.erase z) =
          Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0) := by ext x; simp [z, Fin.ext_iff]
      rw [heq]
      have hrest : ∑ x ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0), wB x * γB t x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0), wB x * t ^ (2 + x.val) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [γB, (Finset.mem_filter.mp hx).2]
      rw [hrest]; simp only [γB, z, ↓reduceIte, mul_neg, Finset.mul_sum]
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hC_ev : ∑ k : Fin nC, wC k * γC t k =
        ∑ k ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0),
          (wC k - wC ⟨0, by omega⟩) * t ^ (nB + 1 + k.val) := by
      let z : Fin nC := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have heq : (Finset.univ.erase z) =
          Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0) := by ext x; simp [z, Fin.ext_iff]
      rw [heq]
      have hrest : ∑ x ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0), wC x * γC t x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0), wC x * t ^ (nB + 1 + x.val) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [γC, (Finset.mem_filter.mp hx).2]
      rw [hrest]; simp only [γC, z, ↓reduceIte, mul_neg, Finset.mul_sum]
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hA, hB_ev, hC_ev]
    have hev_sum : ∀ {α : Type} (S : Finset α) (f : α → ℝ) (e : α → ℕ),
        (∑ x ∈ S, Polynomial.C (f x) * Polynomial.X ^ e x).eval t =
        ∑ x ∈ S, f x * t ^ e x := by
      intro α S f e
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simp only [polyOf, Polynomial.eval_add, hev_sum]
  -- Nonzero criterion for `polyOf`: if any `wA i ≠ wA 0`, `wB j ≠ wB 0`, or `wC k ≠ wC 0`,
  -- then `polyOf wA wB wC ≠ 0`.
  have hpoly_ne : ∀ wA wB wC,
      ((∃ i : Fin 3, wA i ≠ wA 0) ∨ (∃ j : Fin nB, wB j ≠ wB ⟨0, by omega⟩) ∨
       (∃ k : Fin nC, wC k ≠ wC ⟨0, by omega⟩)) → polyOf wA wB wC ≠ 0 := by
    intro wA wB wC hne
    have hcoeff_sum : ∀ {α : Type} (S : Finset α) (f : α → ℝ) (e : α → ℕ) (d : ℕ),
        (∑ x ∈ S, Polynomial.C (f x) * Polynomial.X ^ e x).coeff d =
        ∑ x ∈ S, if e x = d then f x else 0 := by
      intro α S f e d
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : e a = d
        · simp [h]
        · simp [h, Ne.symm h]
    rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨k, hk⟩
    · have hi0 : i.val ≠ 0 := fun h ↦ hi (by congr; exact Fin.ext h)
      apply poly_ne_zero_of_coeff_ne_zero _ (k := i.val)
      simp only [polyOf, Polynomial.coeff_add]
      rw [hcoeff_sum, hcoeff_sum, hcoeff_sum]
      have h1 : (∑ x ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0),
          if x.val = i.val then wA x - wA 0 else 0) = wA i - wA 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [show x.val ≠ i.val from fun h ↦ hxi (Fin.ext h)]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩) hnot
      have h2 : (∑ x ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0),
          if 2 + x.val = i.val then wB x - wB ⟨0, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := (Finset.mem_filter.mp hx).2; have := i.isLt
          simp [show 2 + x.val ≠ i.val by omega]
      have h3 : (∑ x ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0),
          if nB + 1 + x.val = i.val then wC x - wC ⟨0, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := (Finset.mem_filter.mp hx).2; have := i.isLt
          simp [show nB + 1 + x.val ≠ i.val by omega]
      rw [h1, h2, h3]; intro heq; apply hi; linarith
    · have hj0 : j.val ≠ 0 := fun h ↦ hj (by congr; exact Fin.ext h)
      apply poly_ne_zero_of_coeff_ne_zero _ (k := 2 + j.val)
      simp only [polyOf, Polynomial.coeff_add]
      rw [hcoeff_sum, hcoeff_sum, hcoeff_sum]
      have h1 : (∑ x ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0),
          if x.val = 2 + j.val then wA x - wA 0 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by have := x.isLt; simp [show x.val ≠ 2 + j.val by omega]
      have h2 : (∑ x ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0),
          if 2 + x.val = 2 + j.val then wB x - wB ⟨0, by omega⟩ else 0) =
          wB j - wB ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj
          have hne' : 2 + x.val ≠ 2 + j.val := fun h ↦ hxj (Fin.ext (by omega))
          simp only [ite_eq_right hne']
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩) hnot
      have h3 : (∑ x ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0),
          if nB + 1 + x.val = 2 + j.val then wC x - wC ⟨0, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := (Finset.mem_filter.mp hx).2; have := j.isLt
          simp [show nB + 1 + x.val ≠ 2 + j.val by omega]
      rw [h1, h2, h3]; intro heq; apply hj; linarith
    · have hk0 : k.val ≠ 0 := fun h ↦ hk (by congr; exact Fin.ext h)
      apply poly_ne_zero_of_coeff_ne_zero _ (k := nB + 1 + k.val)
      simp only [polyOf, Polynomial.coeff_add]
      rw [hcoeff_sum, hcoeff_sum, hcoeff_sum]
      have h1 : (∑ x ∈ Finset.univ.filter (fun x : Fin 3 ↦ x.val ≠ 0),
          if x.val = nB + 1 + k.val then wA x - wA 0 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have := x.isLt; simp [show x.val ≠ nB + 1 + k.val by omega]
      have h2 : (∑ x ∈ Finset.univ.filter (fun x : Fin nB ↦ x.val ≠ 0),
          if 2 + x.val = nB + 1 + k.val then wB x - wB ⟨0, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have := x.isLt; simp [show 2 + x.val ≠ nB + 1 + k.val by omega]
      have h3 : (∑ x ∈ Finset.univ.filter (fun x : Fin nC ↦ x.val ≠ 0),
          if nB + 1 + x.val = nB + 1 + k.val then wC x - wC ⟨0, by omega⟩ else 0) =
          wC k - wC ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hxk
          have hne' : nB + 1 + x.val ≠ nB + 1 + k.val := fun h ↦ hxk (Fin.ext (by omega))
          simp only [ite_eq_right hne']
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩) hnot
      rw [h1, h2, h3]; intro heq; apply hk; linarith
  -- Collect all linear functionals `(wA, wB, wC)` with entries in `{-1, 0, 1}`!
  -- Every single condition in `IsGenericThreeRay` is of the form
  -- `∑ wA_i a'_i + ∑ wB_j b'_j + ∑ wC_k c'_k ≠ 0` with `wA, wB, wC` taking values in `{-1, 0, 1}`!
  let coef : Fin 3 → ℝ := fun idx ↦ if idx = 0 then 0 else if idx = 1 then 1 else -1
  let allW : Finset ((Fin 3 → Fin 3) × (Fin nB → Fin 3) × (Fin nC → Fin 3)) := Finset.univ
  let polys : Finset (Polynomial ℝ) :=
    (allW.image fun ⟨fA, fB, fC⟩ ↦
      polyOf (coef ∘ fA) (coef ∘ fB) (coef ∘ fC)).filter (· ≠ 0)
  let badT : Finset ℝ := polys.biUnion fun p ↦ p.roots.toFinset
  obtain ⟨t₀, ht₀⟩ := Set.infinite_univ.exists_notMem_finset badT
  have ht₀_ne : ∀ (wA : Fin 3 → ℝ) (wB : Fin nB → ℝ) (wC : Fin nC → ℝ),
      (∀ i, wA i = 0 ∨ wA i = 1 ∨ wA i = -1) →
      (∀ j, wB j = 0 ∨ wB j = 1 ∨ wB j = -1) →
      (∀ k, wC k = 0 ∨ wC k = 1 ∨ wC k = -1) →
      ((∃ i : Fin 3, wA i ≠ wA 0) ∨ (∃ j : Fin nB, wB j ≠ wB ⟨0, by omega⟩) ∨
       (∃ k : Fin nC, wC k ≠ wC ⟨0, by omega⟩)) →
      (∑ i : Fin 3, wA i * γA t₀ i) + (∑ j : Fin nB, wB j * γB t₀ j) +
      (∑ k : Fin nC, wC k * γC t₀ k) ≠ 0 := by
    intro wA wB wC hA hB' hC' hnc
    let fA : Fin 3 → Fin 3 := fun i ↦ if wA i = 0 then 0 else if wA i = 1 then 1 else 2
    let fB : Fin nB → Fin 3 := fun j ↦ if wB j = 0 then 0 else if wB j = 1 then 1 else 2
    let fC : Fin nC → Fin 3 := fun k ↦ if wC k = 0 then 0 else if wC k = 1 then 1 else 2
    have hfA : coef ∘ fA = wA := by
      ext i; rcases hA i with h | h | h
      · simp [coef, fA, h]
      · simp [coef, fA, h]
      · simp [coef, fA, h]; norm_num
    have hfB : coef ∘ fB = wB := by
      ext j; rcases hB' j with h | h | h
      · simp [coef, fB, h]
      · simp [coef, fB, h]
      · simp [coef, fB, h]; norm_num
    have hfC : coef ∘ fC = wC := by
      ext k; rcases hC' k with h | h | h
      · simp [coef, fC, h]
      · simp [coef, fC, h]
      · simp [coef, fC, h]; norm_num
    rw [← heval_polyOf]
    have hp_ne : polyOf wA wB wC ≠ 0 := hpoly_ne wA wB wC hnc
    have hp_mem : polyOf wA wB wC ∈ polys := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(fA, fB, fC), Finset.mem_univ _, ?_⟩, hp_ne⟩
      dsimp only; rw [hfA, hfB, hfC]
    intro hev
    have hroot : t₀ ∈ (polyOf wA wB wC).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      exact hev
    exact ht₀.2 (Finset.mem_biUnion.mpr ⟨polyOf wA wB wC, hp_mem, hroot⟩)
  -- Now choose `s > 0` small enough to preserve positivity and `< δ`, while avoiding the finitely
  -- many roots of `s ↦ L(a,b,c) + s * L(γA t₀, γB t₀, γC t₀) = 0`.
  let M : ℝ := max 1 (max
    (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i : Fin 3 ↦ |γA t₀ i|)
    (max (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin nB ↦ |γB t₀ j|)
         (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k : Fin nC ↦ |γC t₀ k|)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let mMin : ℝ := min
    (Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ a)
    (min (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ b)
         (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ c))
  have hmMin_pos : 0 < mMin := by
    simp only [mMin, lt_min_iff]
    exact ⟨(Finset.lt_inf'_iff _).mpr fun i _ ↦ ha i,
      (Finset.lt_inf'_iff _).mpr fun j _ ↦ hb j,
      (Finset.lt_inf'_iff _).mpr fun k _ ↦ hc k⟩
  let sMax : ℝ := min (δ / M) (mMin / M)
  have hsMax_pos : 0 < sMax := lt_min (div_pos hδ hM_pos) (div_pos hmMin_pos hM_pos)
  let badS : Finset ℝ := allW.image fun ⟨fA, fB, fC⟩ ↦
    -((∑ i : Fin 3, coef (fA i) * a i) + (∑ j : Fin nB, coef (fB j) * b j) +
      (∑ k : Fin nC, coef (fC k) * c k)) /
    ((∑ i : Fin 3, coef (fA i) * γA t₀ i) + (∑ j : Fin nB, coef (fB j) * γB t₀ j) +
     (∑ k : Fin nC, coef (fC k) * γC t₀ k))
  have hIoo_inf : (Set.Ioo (0 : ℝ) sMax).Infinite := Set.Ioo_infinite hsMax_pos
  obtain ⟨s, hs_mem, hs_not⟩ := hIoo_inf.exists_notMem_finset badS
  have hs_pos : 0 < s := hs_mem.1
  have hs_lt_δ : s * M < δ := by
    have h1 : s < δ / M := lt_of_lt_of_le hs_mem.2 (min_le_left _ _)
    exact (lt_div_iff₀ hM_pos).mp h1
  have hs_lt_min : s * M < mMin := by
    have h1 : s < mMin / M := lt_of_lt_of_le hs_mem.2 (min_le_right _ _)
    exact (lt_div_iff₀ hM_pos).mp h1
  let a' : Fin 3 → ℝ := fun i ↦ a i + s * γA t₀ i
  let b' : Fin nB → ℝ := fun j ↦ b j + s * γB t₀ j
  let c' : Fin nC → ℝ := fun k ↦ c k + s * γC t₀ k
  have hγA_le : ∀ i, |γA t₀ i| ≤ M := fun i ↦
    le_trans (Finset.le_sup' (f := fun i : Fin 3 ↦ |γA t₀ i|) (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hγB_le : ∀ j, |γB t₀ j| ≤ M := fun j ↦
    le_trans (Finset.le_sup' (f := fun j : Fin nB ↦ |γB t₀ j|) (Finset.mem_univ j))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hγC_le : ∀ k, |γC t₀ k| ≤ M := fun k ↦
    le_trans (Finset.le_sup' (f := fun k : Fin nC ↦ |γC t₀ k|) (Finset.mem_univ k))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hlin_ne : ∀ (wA : Fin 3 → ℝ) (wB : Fin nB → ℝ) (wC : Fin nC → ℝ),
      (∀ i, wA i = 0 ∨ wA i = 1 ∨ wA i = -1) →
      (∀ j, wB j = 0 ∨ wB j = 1 ∨ wB j = -1) →
      (∀ k, wC k = 0 ∨ wC k = 1 ∨ wC k = -1) →
      ((∃ i : Fin 3, wA i ≠ wA 0) ∨ (∃ j : Fin nB, wB j ≠ wB ⟨0, by omega⟩) ∨
       (∃ k : Fin nC, wC k ≠ wC ⟨0, by omega⟩)) →
      (∑ i : Fin 3, wA i * a' i) + (∑ j : Fin nB, wB j * b' j) +
      (∑ k : Fin nC, wC k * c' k) ≠ 0 := by
    intro wA wB wC hA hB' hC' hnc
    have hdenom := ht₀_ne wA wB wC hA hB' hC' hnc
    let fA : Fin 3 → Fin 3 := fun i ↦ if wA i = 0 then 0 else if wA i = 1 then 1 else 2
    let fB : Fin nB → Fin 3 := fun j ↦ if wB j = 0 then 0 else if wB j = 1 then 1 else 2
    let fC : Fin nC → Fin 3 := fun k ↦ if wC k = 0 then 0 else if wC k = 1 then 1 else 2
    have hfA : ∀ i, coef (fA i) = wA i := fun i ↦ by
      rcases hA i with h | h | h
      · simp [coef, fA, h]
      · simp [coef, fA, h]
      · simp [coef, fA, h]; norm_num
    have hfB : ∀ j, coef (fB j) = wB j := fun j ↦ by
      rcases hB' j with h | h | h
      · simp [coef, fB, h]
      · simp [coef, fB, h]
      · simp [coef, fB, h]; norm_num
    have hfC : ∀ k, coef (fC k) = wC k := fun k ↦ by
      rcases hC' k with h | h | h
      · simp [coef, fC, h]
      · simp [coef, fC, h]
      · simp [coef, fC, h]; norm_num
    intro hzero
    have hexp : ((∑ i : Fin 3, wA i * a i) + (∑ j : Fin nB, wB j * b j) +
        (∑ k : Fin nC, wC k * c k)) +
        s * ((∑ i : Fin 3, wA i * γA t₀ i) + (∑ j : Fin nB, wB j * γB t₀ j) +
        (∑ k : Fin nC, wC k * γC t₀ k)) = 0 := by
      rw [← hzero]
      simp only [a', b', c', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h1 : ∀ i, wA i * (s * γA t₀ i) = s * (wA i * γA t₀ i) := fun _ ↦ by ring
      have h2 : ∀ j, wB j * (s * γB t₀ j) = s * (wB j * γB t₀ j) := fun _ ↦ by ring
      have h3 : ∀ k, wC k * (s * γC t₀ k) = s * (wC k * γC t₀ k) := fun _ ↦ by ring
      simp_rw [h1, h2, h3]; ring
    have hs_eq : s = -((∑ i : Fin 3, coef (fA i) * a i) + (∑ j : Fin nB, coef (fB j) * b j) +
        (∑ k : Fin nC, coef (fC k) * c k)) /
        ((∑ i : Fin 3, coef (fA i) * γA t₀ i) + (∑ j : Fin nB, coef (fB j) * γB t₀ j) +
         (∑ k : Fin nC, coef (fC k) * γC t₀ k)) := by
      simp_rw [hfA, hfB, hfC]
      rw [eq_div_iff hdenom]; linarith
    exact hs_not (Finset.mem_image.mpr ⟨(fA, fB, fC), Finset.mem_univ _, hs_eq.symm⟩)
  refine ⟨a', b', c', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : mMin ≤ a i := le_trans (min_le_left _ _) (Finset.inf'_le a (Finset.mem_univ i))
    have h2 : |s * γA t₀ i| < mMin := by
      rw [abs_mul, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hγA_le i) (le_of_lt hs_pos)) hs_lt_min
    have := neg_abs_le (s * γA t₀ i)
    simp only [a']; linarith
  · intro j
    have h1 : mMin ≤ b j :=
      le_trans (min_le_right _ _)
        (le_trans (min_le_left _ _) (Finset.inf'_le b (Finset.mem_univ j)))
    have h2 : |s * γB t₀ j| < mMin := by
      rw [abs_mul, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hγB_le j) (le_of_lt hs_pos)) hs_lt_min
    have := neg_abs_le (s * γB t₀ j)
    simp only [b']; linarith
  · intro k
    have h1 : mMin ≤ c k :=
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (Finset.inf'_le c (Finset.mem_univ k)))
    have h2 : |s * γC t₀ k| < mMin := by
      rw [abs_mul, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hγC_le k) (le_of_lt hs_pos)) hs_lt_min
    have := neg_abs_le (s * γC t₀ k)
    simp only [c']; linarith
  · simp only [a', Finset.sum_add_distrib, ← Finset.mul_sum, hγA_sum, mul_zero, add_zero, ha_sum]
  · simp only [b', Finset.sum_add_distrib, ← Finset.mul_sum, hγB_sum, mul_zero, add_zero, hb_sum]
  · simp only [c', Finset.sum_add_distrib, ← Finset.mul_sum, hγC_sum, mul_zero, add_zero, hc_sum]
  · intro i
    simp only [a', add_sub_cancel_left, abs_mul, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hγA_le i) (le_of_lt hs_pos)) hs_lt_δ
  · intro j
    simp only [b', add_sub_cancel_left, abs_mul, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hγB_le j) (le_of_lt hs_pos)) hs_lt_δ
  · intro k
    simp only [c', add_sub_cancel_left, abs_mul, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hγC_le k) (le_of_lt hs_pos)) hs_lt_δ
  · have ha'_sum : ∑ i, a' i = 1 := by
      simp only [a', Finset.sum_add_distrib, ← Finset.mul_sum, hγA_sum, mul_zero, add_zero, ha_sum]
    have hb'_sum : ∑ j, b' j = 1 := by
      simp only [b', Finset.sum_add_distrib, ← Finset.mul_sum, hγB_sum, mul_zero, add_zero, hb_sum]
    have hc'_sum : ∑ k, c' k = 1 := by
      simp only [c', Finset.sum_add_distrib, ← Finset.mul_sum, hγC_sum, mul_zero, add_zero, hc_sum]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro S T hne_e hne_u heq
      by_cases hS : S ≠ ∅ ∧ S ≠ Finset.univ
      · obtain ⟨j₁, hj₁⟩ := Finset.ne_empty_iff_nonempty.mp hS.1
        obtain ⟨j₂, hj₂⟩ : ∃ j₂, j₂ ∉ S := by
          by_contra hall; push Not at hall
          exact hS.2 (Finset.eq_univ_iff_forall.mpr hall)
        let wB : Fin nB → ℝ := fun j ↦ if j ∈ S then 1 else 0
        let wC : Fin nC → ℝ := fun k ↦ if k ∈ T then -1 else 0
        have hnc : ∃ j : Fin nB, wB j ≠ wB ⟨0, by omega⟩ := by
          by_cases h0 : (⟨0, by omega⟩ : Fin nB) ∈ S
          · exact ⟨j₂, by simp [wB, hj₂, h0]⟩
          · exact ⟨j₁, by simp [wB, hj₁, h0]⟩
        have hne := hlin_ne (fun _ ↦ 0) wB wC (fun _ ↦ Or.inl rfl)
          (fun j ↦ by by_cases hj : j ∈ S <;> simp [wB, hj])
          (fun k ↦ by by_cases hk : k ∈ T <;> simp [wC, hk]) (Or.inr (Or.inl hnc))
        apply hne
        simp only [zero_mul, Finset.sum_const_zero, zero_add, wB, wC, ite_mul, one_mul, neg_mul,
          zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]
        linarith
      · by_cases hT : T ≠ ∅ ∧ T ≠ Finset.univ
        · obtain ⟨k₁, hk₁⟩ := Finset.ne_empty_iff_nonempty.mp hT.1
          obtain ⟨k₂, hk₂⟩ : ∃ k₂, k₂ ∉ T := by
            by_contra hall; push Not at hall
            exact hT.2 (Finset.eq_univ_iff_forall.mpr hall)
          let wB : Fin nB → ℝ := fun j ↦ if j ∈ S then 1 else 0
          let wC : Fin nC → ℝ := fun k ↦ if k ∈ T then -1 else 0
          have hnc : ∃ k : Fin nC, wC k ≠ wC ⟨0, by omega⟩ := by
            by_cases h0 : (⟨0, by omega⟩ : Fin nC) ∈ T
            · exact ⟨k₂, by simp [wC, hk₂, h0]⟩
            · exact ⟨k₁, by simp [wC, hk₁, h0]⟩
          have hne := hlin_ne (fun _ ↦ 0) wB wC (fun _ ↦ Or.inl rfl)
            (fun j ↦ by by_cases hj : j ∈ S <;> simp [wB, hj])
            (fun k ↦ by by_cases hk : k ∈ T <;> simp [wC, hk]) (Or.inr (Or.inr hnc))
          apply hne
          simp only [zero_mul, Finset.sum_const_zero, zero_add, wB, wC, ite_mul, one_mul, neg_mul,
            zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]
          linarith
        · push Not at hS hT
          by_cases hSe : S = ∅
          · subst hSe
            have hTu : T = Finset.univ := by
              rcases hne_e with h | h
              · exact absurd rfl h
              · exact hT (Finset.ne_empty_iff_nonempty.mp h)
            subst hTu; simp [hc'_sum] at heq
          · have hSu : S = Finset.univ := hS (Finset.ne_empty_iff_nonempty.mp hSe)
            subst hSu
            have hTe : T = ∅ := by
              by_contra hTne
              have hTu := hT (Finset.ne_empty_iff_nonempty.mp hTne)
              exact hne_u.elim (fun h ↦ h rfl) (fun h ↦ h hTu)
            subst hTe; simp [hb'_sum] at heq
    · intro S₁ S₂ hne heq
      let wB : Fin nB → ℝ := fun j ↦ (if j ∈ S₁ then 1 else 0) - (if j ∈ S₂ then 1 else 0)
      by_cases hconst : ∀ j : Fin nB, wB j = wB ⟨0, by omega⟩
      · have hval := hconst ⟨0, by omega⟩
        by_cases h0 : wB ⟨0, by omega⟩ = 0
        · apply hne; ext j
          have hj := hconst j; rw [h0] at hj
          by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [wB, h1, h2] at hj ⊢
        · have hsum_wB : ∑ j : Fin nB, wB j * b' j = wB ⟨0, by omega⟩ * ∑ j : Fin nB, b' j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hconst j]
          rw [hb'_sum, mul_one] at hsum_wB
          have hzero : ∑ j : Fin nB, wB j * b' j = 0 := by
            simp only [wB, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
              Finset.sum_ite_mem, Finset.univ_inter]; linarith
          exact h0 (hsum_wB.symm.trans hzero)
      · push Not at hconst
        have hne' := hlin_ne (fun _ ↦ 0) wB (fun _ ↦ 0) (fun _ ↦ Or.inl rfl)
          (fun j ↦ by by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [wB, h1, h2])
          (fun _ ↦ Or.inl rfl) (Or.inr (Or.inl hconst))
        apply hne'
        simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero, wB, sub_mul, ite_mul,
          one_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]; linarith
    · intro T₁ T₂ hne heq
      let wC : Fin nC → ℝ := fun k ↦ (if k ∈ T₁ then 1 else 0) - (if k ∈ T₂ then 1 else 0)
      by_cases hconst : ∀ k : Fin nC, wC k = wC ⟨0, by omega⟩
      · by_cases h0 : wC ⟨0, by omega⟩ = 0
        · apply hne; ext k
          have hk := hconst k; rw [h0] at hk
          by_cases h1 : k ∈ T₁ <;> by_cases h2 : k ∈ T₂ <;> simp [wC, h1, h2] at hk ⊢
        · have hsum_wC : ∑ k : Fin nC, wC k * c' k = wC ⟨0, by omega⟩ * ∑ k : Fin nC, c' k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hconst k]
          rw [hc'_sum, mul_one] at hsum_wC
          have hzero : ∑ k : Fin nC, wC k * c' k = 0 := by
            simp only [wC, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
              Finset.sum_ite_mem, Finset.univ_inter]; linarith
          exact h0 (hsum_wC.symm.trans hzero)
      · push Not at hconst
        have hne' := hlin_ne (fun _ ↦ 0) (fun _ ↦ 0) wC (fun _ ↦ Or.inl rfl)
          (fun _ ↦ Or.inl rfl)
          (fun k ↦ by by_cases h1 : k ∈ T₁ <;> by_cases h2 : k ∈ T₂ <;> simp [wC, h1, h2])
          (Or.inr (Or.inr hconst))
        apply hne'
        simp only [zero_mul, Finset.sum_const_zero, zero_add, wC, sub_mul, ite_mul,
          one_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]; linarith
    · intro R₁ R₂ hne heq
      let wA : Fin 3 → ℝ := fun i ↦ (if i ∈ R₁ then 1 else 0) - (if i ∈ R₂ then 1 else 0)
      by_cases hconst : ∀ i : Fin 3, wA i = wA 0
      · by_cases h0 : wA 0 = 0
        · apply hne; ext i
          have hi := hconst i; rw [h0] at hi
          by_cases h1 : i ∈ R₁ <;> by_cases h2 : i ∈ R₂ <;> simp [wA, h1, h2] at hi ⊢
        · have hsum_wA : ∑ i : Fin 3, wA i * a' i = wA 0 * ∑ i : Fin 3, a' i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]
          rw [ha'_sum, mul_one] at hsum_wA
          have hzero : ∑ i : Fin 3, wA i * a' i = 0 := by
            simp only [wA, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
              Finset.sum_ite_mem, Finset.univ_inter]; linarith
          exact h0 (hsum_wA.symm.trans hzero)
      · push Not at hconst
        have hne' := hlin_ne wA (fun _ ↦ 0) (fun _ ↦ 0)
          (fun i ↦ by by_cases h1 : i ∈ R₁ <;> by_cases h2 : i ∈ R₂ <;> simp [wA, h1, h2])
          (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl) (Or.inl hconst)
        apply hne'
        simp only [zero_mul, Finset.sum_const_zero, add_zero, wA, sub_mul, ite_mul,
          one_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]; linarith
    · intro R S hRne hRu _ _ heq
      obtain ⟨i₁, hi₁⟩ := hRne
      obtain ⟨i₂, hi₂⟩ : ∃ i₂, i₂ ∉ R := by
        by_contra hall; push Not at hall; exact hRu (Finset.eq_univ_iff_forall.mpr hall)
      let wA : Fin 3 → ℝ := fun i ↦ if i ∈ R then 1 else 0
      let wB : Fin nB → ℝ := fun j ↦ if j ∈ S then -1 else 0
      have hnc : ∃ i : Fin 3, wA i ≠ wA 0 := by
        by_cases h0 : (0 : Fin 3) ∈ R
        · exact ⟨i₂, by simp [wA, hi₂, h0]⟩
        · exact ⟨i₁, by simp [wA, hi₁, h0]⟩
      have hne' := hlin_ne wA wB (fun _ ↦ 0)
        (fun i ↦ by by_cases hi : i ∈ R <;> simp [wA, hi])
        (fun j ↦ by by_cases hj : j ∈ S <;> simp [wB, hj])
        (fun _ ↦ Or.inl rfl) (Or.inl hnc)
      apply hne'
      simp only [zero_mul, Finset.sum_const_zero, add_zero, wA, wB, ite_mul, one_mul, neg_mul,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]; linarith
    · intro R T hRne hRu _ _ heq
      obtain ⟨i₁, hi₁⟩ := hRne
      obtain ⟨i₂, hi₂⟩ : ∃ i₂, i₂ ∉ R := by
        by_contra hall; push Not at hall; exact hRu (Finset.eq_univ_iff_forall.mpr hall)
      let wA : Fin 3 → ℝ := fun i ↦ if i ∈ R then 1 else 0
      let wC : Fin nC → ℝ := fun k ↦ if k ∈ T then -1 else 0
      have hnc : ∃ i : Fin 3, wA i ≠ wA 0 := by
        by_cases h0 : (0 : Fin 3) ∈ R
        · exact ⟨i₂, by simp [wA, hi₂, h0]⟩
        · exact ⟨i₁, by simp [wA, hi₁, h0]⟩
      have hne' := hlin_ne wA (fun _ ↦ 0) wC
        (fun i ↦ by by_cases hi : i ∈ R <;> simp [wA, hi])
        (fun _ ↦ Or.inl rfl)
        (fun k ↦ by by_cases hk : k ∈ T <;> simp [wC, hk]) (Or.inl hnc)
      apply hne'
      simp only [zero_mul, Finset.sum_const_zero, add_zero, wA, wC, ite_mul, one_mul, neg_mul,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]; linarith

end Rwd
