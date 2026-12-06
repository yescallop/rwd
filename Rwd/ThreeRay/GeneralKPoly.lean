/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.GeneralK

/-!
# Polynomial-Threshold General-`k` Three-Ray Theorem (`4 · k² · nB ≤ nC`)

Using monotonicity of the shifted gap-number tuple `i ↦ gapOfAK π i - 1` (`Fin k → Fin (nB + nC)`),
the `k!` factor from `upperSubPerm π` cancels against the `1 / (k - 2)!` (resp. `1 / (k - 3)!`)
multiset denominator, eliminating **both** `k!` and `2^k` from `Rwd.ThreeRayGeneralK` and proving
the exact conjecture `s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)` under the purely polynomial
threshold **`4 · k² · nB ≤ nC`** for all `k ≥ 3` and `nB ≥ 2`
(`Rwd.threeRay_generalK_poly_treatProb_le`).
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

/-- Two monotone functions `f₁, f₂ : Fin k → Fin m` with identical fiber cardinalities are equal. -/
lemma monotone_eq_of_card_eq {k m : ℕ} {f₁ f₂ : Fin k → Fin m}
    (hm₁ : Monotone f₁) (hm₂ : Monotone f₂)
    (hcnt : ∀ x : Fin m,
      (Finset.univ.filter fun i : Fin k => f₁ i = x).card =
      (Finset.univ.filter fun i : Fin k => f₂ i = x).card) :
    f₁ = f₂ := by
  classical
  have hle_cnt : ∀ x : Fin m,
      (Finset.univ.filter fun i : Fin k => f₁ i ≤ x).card =
      (Finset.univ.filter fun i : Fin k => f₂ i ≤ x).card := by
    intro x
    have hsum : ∀ f : Fin k → Fin m,
        (Finset.univ.filter fun i : Fin k => f i ≤ x).card =
        ∑ y ∈ Finset.univ.filter (· ≤ x), (Finset.univ.filter fun i : Fin k => f i = y).card := by
      intro f
      have hbi : (Finset.univ.filter fun i : Fin k => f i ≤ x) =
          (Finset.univ.filter (· ≤ x)).biUnion fun y =>
            Finset.univ.filter fun i : Fin k => f i = y := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨f i, h, rfl⟩, fun ⟨y, hy, heq⟩ => heq ▸ hy⟩
      rw [hbi, Finset.card_biUnion]
      intro y₁ _ y₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum f₁, hsum f₂]; exact Finset.sum_congr rfl fun y _ => hcnt y
  have hiff : ∀ (f : Fin k → Fin m) (hm : Monotone f) (i : Fin k) (x : Fin m),
      f i ≤ x ↔ i.val < (Finset.univ.filter fun j : Fin k => f j ≤ x).card := by
    intro f hm i x
    constructor
    · intro hle
      have hsub : Finset.univ.filter (fun j : Fin k => j.val ≤ i.val) ⊆
          Finset.univ.filter (fun j : Fin k => f j ≤ x) := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm (Finset.mem_filter.mp hj).2).trans hle⟩
      have hcard_le : (Finset.univ.filter fun j : Fin k => j.val ≤ i.val).card = i.val + 1 := by
        have hbij : (Finset.univ.filter fun j : Fin k => j.val ≤ i.val).card =
            (Finset.range (i.val + 1)).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
            (fun _ _ _ _ h => Fin.ext h)
            (fun t ht => ⟨⟨t, by rw [Finset.mem_range] at ht; have := i.isLt; omega⟩,
              Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by rw [Finset.mem_range] at ht; dsimp; omega⟩,
              rfl⟩)
        simpa using hbij
      have := Finset.card_le_card hsub; omega
    · intro hlt
      by_contra hgt; push Not at hgt
      have hsub : Finset.univ.filter (fun j : Fin k => f j ≤ x) ⊆
          Finset.univ.filter (fun j : Fin k => j.val < i.val) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        have hfi : f i ≤ f j := hm hge
        have hfj : f j ≤ x := (Finset.mem_filter.mp hj).2
        exact not_lt.mpr (hfi.trans hfj) hgt
      have hcard_lt : (Finset.univ.filter fun j : Fin k => j.val < i.val).card = i.val := by
        have hbij : (Finset.univ.filter fun j : Fin k => j.val < i.val).card =
            (Finset.range i.val).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun t ht => ⟨⟨t, by rw [Finset.mem_range] at ht; have := i.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
        simpa using hbij
      have := Finset.card_le_card hsub; omega
  ext i
  exact congrArg Fin.val (le_antisymm
    ((hiff f₁ hm₁ i (f₂ i)).mpr (by rw [hle_cnt]; exact (hiff f₂ hm₂ i (f₂ i)).mp le_rfl))
    ((hiff f₂ hm₂ i (f₁ i)).mpr (by rw [← hle_cnt]; exact (hiff f₁ hm₁ i (f₁ i)).mp le_rfl)))

/-- `r! * |{f : Fin r → Fin m | Monotone f}| ≤ (m + r) ^ r`. -/
lemma factorial_mul_card_monotone_le (r m : ℕ) :
    r.factorial * (Finset.univ.filter fun f : Fin r → Fin m => Monotone f).card ≤
      (m + r) ^ r := by
  classical
  have hinj : (Finset.univ.filter fun f : Fin r → Fin m => Monotone f).card ≤
      ((Finset.univ : Finset (Fin (m + r))).powersetCard r).card := by
    refine Finset.card_le_card_of_injOn
      (fun f => Finset.univ.image fun i : Fin r => (⟨(f i).val + i.val, by omega⟩ : Fin (m + r)))
      ?_ ?_
    · intro f hf
      have hm : Monotone f := (Finset.mem_filter.mp hf).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ heq
        have hv : (f i₁).val + i₁.val = (f i₂).val + i₂.val := by
          simpa using congrArg Fin.val heq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have : (f i₁).val ≤ (f i₂).val := hm (le_of_lt hlt); omega
        · have : (f i₂).val ≤ (f i₁).val := hm (le_of_lt hgt); omega
    · intro f₁ hf₁ f₂ hf₂ heq
      have hm₁ : Monotone f₁ := (Finset.mem_filter.mp hf₁).2
      have hm₂ : Monotone f₂ := (Finset.mem_filter.mp hf₂).2
      let g₁ : Fin r ↪o Fin (m + r) :=
        ⟨⟨fun i => ⟨(f₁ i).val + i.val, by omega⟩, fun i₁ i₂ h => by
          have hv : (f₁ i₁).val + i₁.val = (f₁ i₂).val + i₂.val := by
            simpa using congrArg Fin.val h
          by_contra hne
          rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
          · have : (f₁ i₁).val ≤ (f₁ i₂).val := hm₁ (le_of_lt hlt); omega
          · have : (f₁ i₂).val ≤ (f₁ i₁).val := hm₁ (le_of_lt hgt); omega⟩,
         fun {a b} => by
          change (f₁ a).val + a.val ≤ (f₁ b).val + b.val ↔ a.val ≤ b.val
          constructor
          · intro hle; by_contra hgt; push Not at hgt
            have : (f₁ b).val ≤ (f₁ a).val := hm₁ (le_of_lt hgt); omega
          · intro hle; have : (f₁ a).val ≤ (f₁ b).val := hm₁ hle; omega⟩
      let g₂ : Fin r ↪o Fin (m + r) :=
        ⟨⟨fun i => ⟨(f₂ i).val + i.val, by omega⟩, fun i₁ i₂ h => by
          have hv : (f₂ i₁).val + i₁.val = (f₂ i₂).val + i₂.val := by
            simpa using congrArg Fin.val h
          by_contra hne
          rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
          · have : (f₂ i₁).val ≤ (f₂ i₂).val := hm₂ (le_of_lt hlt); omega
          · have : (f₂ i₂).val ≤ (f₂ i₁).val := hm₂ (le_of_lt hgt); omega⟩,
         fun {a b} => by
          change (f₂ a).val + a.val ≤ (f₂ b).val + b.val ↔ a.val ≤ b.val
          constructor
          · intro hle; by_contra hgt; push Not at hgt
            have : (f₂ b).val ≤ (f₂ a).val := hm₂ (le_of_lt hgt); omega
          · intro hle; have : (f₂ a).val ≤ (f₂ b).val := hm₂ hle; omega⟩
      have hrange : Set.range g₁ = Set.range g₂ := by
        ext x
        have h1 : x ∈ Set.range g₁ ↔
            ∃ a : Fin r, (⟨(f₁ a).val + a.val, by omega⟩ : Fin (m + r)) = x := Iff.rfl
        have h2 : x ∈ Set.range g₂ ↔
            ∃ a : Fin r, (⟨(f₂ a).val + a.val, by omega⟩ : Fin (m + r)) = x := Iff.rfl
        rw [h1, h2]
        have := Finset.ext_iff.mp heq x
        simpa [Finset.mem_image] using this
      have hg_eq : g₁ = g₂ := OrderEmbedding.eq_of_range_eq hrange
      ext i
      have hv : (f₁ i).val + i.val = (f₂ i).val + i.val :=
        congrArg (fun g : Fin r ↪o Fin (m + r) => (g i).val) hg_eq
      omega
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hinj
  calc r.factorial * (Finset.univ.filter fun f : Fin r → Fin m => Monotone f).card
      ≤ r.factorial * Nat.choose (m + r) r := Nat.mul_le_mul_left _ hinj
    _ = Nat.descFactorial (m + r) r := (Nat.descFactorial_eq_factorial_mul_choose (m + r) r).symm
    _ ≤ (m + r) ^ r := Nat.descFactorial_le_pow (m + r) r

/-- Monotone functions `f : Fin k → Fin m` hitting `g₀` and `S` (with `g₀ ∉ S`) satisfy:
`k! · |T₁_mono| ≤ k · (k - 1) · |S| · (m + k)^(k - 2)`. -/
lemma factorial_mul_card_monotone_hit_two {k m : ℕ} (hk : 2 ≤ k) (g₀ : Fin m)
    (S : Finset (Fin m)) (hg₀ : g₀ ∉ S) :
    k.factorial * (Finset.univ.filter fun f : Fin k → Fin m =>
      Monotone f ∧ (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S)).card ≤
      k * (k - 1) * S.card * (m + k) ^ (k - 2) := by
  classical
  let M := Finset.univ.filter fun g : Fin (k - 2) → Fin m => Monotone g
  have hinj : (Finset.univ.filter fun f : Fin k → Fin m =>
      Monotone f ∧ (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S)).card ≤ (S ×ˢ M).card := by
    let mapF (f : Fin k → Fin m) : Fin m × (Fin (k - 2) → Fin m) :=
      if h : (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S) then
        let i₁ := Classical.choose h.1
        let i₂ := Classical.choose h.2
        have hne : i₁ ≠ i₂ := fun heq => hg₀ (by
          have h1 : f i₁ = g₀ := Classical.choose_spec h.1
          have h2 : f i₂ ∈ S := Classical.choose_spec h.2
          rw [← h1, heq]; exact h2)
        let rest : Finset (Fin k) := (Finset.univ.erase i₁).erase i₂
        have hrest : rest.card = k - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        (f i₂, fun j => f (rest.orderEmbOfFin hrest j))
      else (g₀, fun _ => g₀)
    refine Finset.card_le_card_of_injOn mapF ?_ ?_
    · intro f hf
      have ⟨hm, h1, h2⟩ := (Finset.mem_filter.mp hf).2
      have h12 : (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S) := ⟨h1, h2⟩
      simp only [mapF, dite_eq_left h12]
      refine Finset.mem_product.mpr ⟨Classical.choose_spec h2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a b hab => hm (OrderEmbedding.monotone _ hab)⟩⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have ⟨hm₁, h1₁, h2₁⟩ := (Finset.mem_filter.mp hf₁).2
      have ⟨hm₂, h1₂, h2₂⟩ := (Finset.mem_filter.mp hf₂).2
      have h12₁ : (∃ i₁, f₁ i₁ = g₀) ∧ (∃ i₂, f₁ i₂ ∈ S) := ⟨h1₁, h2₁⟩
      have h12₂ : (∃ i₁, f₂ i₁ = g₀) ∧ (∃ i₂, f₂ i₂ ∈ S) := ⟨h1₂, h2₂⟩
      simp only [mapF, dite_eq_left h12₁, dite_eq_left h12₂, Prod.mk.injEq] at heq
      obtain ⟨hg_eq, hrest_eq⟩ := heq
      refine monotone_eq_of_card_eq hm₁ hm₂ fun x => ?_
      have hcnt_split : ∀ (f : Fin k → Fin m) (h1 : ∃ i, f i = g₀) (h2 : ∃ i, f i ∈ S),
          let i₁ := Classical.choose h1
          let i₂ := Classical.choose h2
          have hne : i₁ ≠ i₂ := fun he => hg₀ (by
            have ha : f i₁ = g₀ := Classical.choose_spec h1
            have hb : f i₂ ∈ S := Classical.choose_spec h2
            rw [← ha, he]; exact hb)
          let rest : Finset (Fin k) := (Finset.univ.erase i₁).erase i₂
          have hrest : rest.card = k - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          (Finset.univ.filter fun i : Fin k => f i = x).card =
            (if g₀ = x then 1 else 0) + (if f i₂ = x then 1 else 0) +
            (Finset.univ.filter fun j : Fin (k - 2) =>
              f (rest.orderEmbOfFin hrest j) = x).card := by
        intro f h1 h2 i₁ i₂ hne rest hrest
        have hpart : (Finset.univ.filter fun i : Fin k => f i = x) =
            (({i₁, i₂} : Finset (Fin k)).filter fun i => f i = x) ∪
            (rest.filter fun i => f i = x) := by
          ext i; simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          tauto
        have hdisj : Disjoint (({i₁, i₂} : Finset (Fin k)).filter fun i => f i = x)
            (rest.filter fun i => f i = x) := by
          rw [Finset.disjoint_left]; intro i ha hb
          have := (Finset.mem_filter.mp ha).1; have := (Finset.mem_filter.mp hb).1
          simp only [rest, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at *
          tauto
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        have hpair : (({i₁, i₂} : Finset (Fin k)).filter fun i => f i = x).card =
            (if g₀ = x then 1 else 0) + (if f i₂ = x then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton, Classical.choose_spec h1]
          by_cases hx1 : g₀ = x <;> by_cases hx2 : f i₂ = x <;>
            simp [hx1, hx2, hne]
        have hrest_bij : (rest.filter fun i => f i = x).card =
            (Finset.univ.filter fun j : Fin (k - 2) =>
              f (rest.orderEmbOfFin hrest j) = x).card := by
          symm
          refine Finset.card_bij (fun j _ => rest.orderEmbOfFin hrest j) ?_
            (fun _ _ _ _ h => (rest.orderEmbOfFin hrest).injective h) ?_
          · intro j hj
            exact Finset.mem_filter.mpr
              ⟨rest.orderEmbOfFin_mem hrest j, (Finset.mem_filter.mp hj).2⟩
          · intro i hi
            have ⟨hir, hfx⟩ := Finset.mem_filter.mp hi
            obtain ⟨j, hj⟩ : i ∈ Set.range (rest.orderEmbOfFin hrest) := by
              rw [Finset.range_orderEmbOfFin]; exact hir
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ hfx⟩, hj⟩
        rw [hpair, hrest_bij]
      rw [hcnt_split f₁ h1₁ h2₁, hcnt_split f₂ h1₂ h2₂]
      congr 1
      · congr 1; rw [hg_eq]
      · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := congrFun hrest_eq j; rw [this]
  have hfac_k : k.factorial = k * (k - 1) * (k - 2).factorial := by
    have h1 := (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have h2 := (Nat.mul_factorial_pred (by omega : k - 1 ≠ 0)).symm
    have e : k - 1 - 1 = k - 2 := by omega
    rw [e] at h2; rw [h1, h2, mul_assoc]
  have hM_le := factorial_mul_card_monotone_le (k - 2) m
  have hpow_le : (m + (k - 2)) ^ (k - 2) ≤ (m + k) ^ (k - 2) :=
    Nat.pow_le_pow_left (by omega) _
  calc k.factorial * (Finset.univ.filter fun f : Fin k → Fin m =>
        Monotone f ∧ (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S)).card
      ≤ k.factorial * (S ×ˢ M).card := Nat.mul_le_mul_left _ hinj
    _ = k * (k - 1) * S.card * ((k - 2).factorial * M.card) := by
        rw [hfac_k, Finset.card_product]; ring
    _ ≤ k * (k - 1) * S.card * (m + (k - 2)) ^ (k - 2) := Nat.mul_le_mul_left _ hM_le
    _ ≤ k * (k - 1) * S.card * (m + k) ^ (k - 2) := Nat.mul_le_mul_left _ hpow_le

/-- Monotone functions `f : Fin k → Fin m` hitting `g₀`, `S₁`, and `S₂` (pairwise disjoint) satisfy:
`k! · |T₂_mono| ≤ k · (k - 1) · (k - 2) · |S₁| · |S₂| · (m + k)^(k - 3)`. -/
lemma factorial_mul_card_monotone_hit_three {k m : ℕ} (hk : 3 ≤ k) (g₀ : Fin m)
    (S₁ S₂ : Finset (Fin m)) (hg1 : g₀ ∉ S₁) (hg2 : g₀ ∉ S₂) (hdisj12 : Disjoint S₁ S₂) :
    k.factorial * (Finset.univ.filter fun f : Fin k → Fin m =>
      Monotone f ∧ (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S₁) ∧ (∃ i₃, f i₃ ∈ S₂)).card ≤
      k * (k - 1) * (k - 2) * S₁.card * S₂.card * (m + k) ^ (k - 3) := by
  classical
  let M := Finset.univ.filter fun g : Fin (k - 3) → Fin m => Monotone g
  have hinj : (Finset.univ.filter fun f : Fin k → Fin m =>
      Monotone f ∧ (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S₁) ∧ (∃ i₃, f i₃ ∈ S₂)).card ≤
      ((S₁ ×ˢ S₂) ×ˢ M).card := by
    let mapF (f : Fin k → Fin m) : (Fin m × Fin m) × (Fin (k - 3) → Fin m) :=
      if h : (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S₁) ∧ (∃ i₃, f i₃ ∈ S₂) then
        let i₁ := Classical.choose h.1
        let i₂ := Classical.choose h.2.1
        let i₃ := Classical.choose h.2.2
        have h12 : i₁ ≠ i₂ := fun he => hg1 (by
          have ha : f i₁ = g₀ := Classical.choose_spec h.1
          have hb : f i₂ ∈ S₁ := Classical.choose_spec h.2.1
          rw [← ha, he]; exact hb)
        have h13 : i₁ ≠ i₃ := fun he => hg2 (by
          have ha : f i₁ = g₀ := Classical.choose_spec h.1
          have hc : f i₃ ∈ S₂ := Classical.choose_spec h.2.2
          rw [← ha, he]; exact hc)
        have h23 : i₂ ≠ i₃ := fun he => by
          have hb : f i₂ ∈ S₁ := Classical.choose_spec h.2.1
          have hc : f i₃ ∈ S₂ := Classical.choose_spec h.2.2
          rw [← he] at hc; exact Finset.disjoint_left.mp hdisj12 hb hc
        let rest : Finset (Fin k) := ((Finset.univ.erase i₁).erase i₂).erase i₃
        have hrest : rest.card = k - 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm,
              Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        ((f i₂, f i₃), fun j => f (rest.orderEmbOfFin hrest j))
      else ((g₀, g₀), fun _ => g₀)
    refine Finset.card_le_card_of_injOn mapF ?_ ?_
    · intro f hf
      have ⟨hm, h1, h2, h3⟩ := (Finset.mem_filter.mp hf).2
      have h123 : (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S₁) ∧ (∃ i₃, f i₃ ∈ S₂) := ⟨h1, h2, h3⟩
      simp only [mapF, dite_eq_left h123]
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Classical.choose_spec h2, Classical.choose_spec h3⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a b hab => hm (OrderEmbedding.monotone _ hab)⟩⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have ⟨hm₁, h1₁, h2₁, h3₁⟩ := (Finset.mem_filter.mp hf₁).2
      have ⟨hm₂, h1₂, h2₂, h3₂⟩ := (Finset.mem_filter.mp hf₂).2
      have h123₁ : (∃ i₁, f₁ i₁ = g₀) ∧ (∃ i₂, f₁ i₂ ∈ S₁) ∧ (∃ i₃, f₁ i₃ ∈ S₂) := ⟨h1₁, h2₁, h3₁⟩
      have h123₂ : (∃ i₁, f₂ i₁ = g₀) ∧ (∃ i₂, f₂ i₂ ∈ S₁) ∧ (∃ i₃, f₂ i₃ ∈ S₂) := ⟨h1₂, h2₂, h3₂⟩
      simp only [mapF, dite_eq_left h123₁, dite_eq_left h123₂, Prod.mk.injEq] at heq
      obtain ⟨⟨hg2_eq, hg3_eq⟩, hrest_eq⟩ := heq
      refine monotone_eq_of_card_eq hm₁ hm₂ fun x => ?_
      have hcnt_split : ∀ (f : Fin k → Fin m)
          (h1 : ∃ i, f i = g₀) (h2 : ∃ i, f i ∈ S₁) (h3 : ∃ i, f i ∈ S₂),
          let i₁ := Classical.choose h1
          let i₂ := Classical.choose h2
          let i₃ := Classical.choose h3
          have h12 : i₁ ≠ i₂ := fun he => hg1 (by
            have ha : f i₁ = g₀ := Classical.choose_spec h1
            have hb : f i₂ ∈ S₁ := Classical.choose_spec h2
            rw [← ha, he]; exact hb)
          have h13 : i₁ ≠ i₃ := fun he => hg2 (by
            have ha : f i₁ = g₀ := Classical.choose_spec h1
            have hc : f i₃ ∈ S₂ := Classical.choose_spec h3
            rw [← ha, he]; exact hc)
          have h23 : i₂ ≠ i₃ := fun he => by
            have hb : f i₂ ∈ S₁ := Classical.choose_spec h2
            have hc : f i₃ ∈ S₂ := Classical.choose_spec h3
            rw [← he] at hc; exact Finset.disjoint_left.mp hdisj12 hb hc
          let rest : Finset (Fin k) := ((Finset.univ.erase i₁).erase i₂).erase i₃
          have hrest : rest.card = k - 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          (Finset.univ.filter fun i : Fin k => f i = x).card =
            (if g₀ = x then 1 else 0) + (if f i₂ = x then 1 else 0) + (if f i₃ = x then 1 else 0) +
            (Finset.univ.filter fun j : Fin (k - 3) =>
              f (rest.orderEmbOfFin hrest j) = x).card := by
        intro f h1 h2 h3 i₁ i₂ i₃ h12 h13 h23 rest hrest
        have hpart : (Finset.univ.filter fun i : Fin k => f i = x) =
            (({i₁, i₂, i₃} : Finset (Fin k)).filter fun i => f i = x) ∪
            (rest.filter fun i => f i = x) := by
          ext i; simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          tauto
        have hdisj : Disjoint (({i₁, i₂, i₃} : Finset (Fin k)).filter fun i => f i = x)
            (rest.filter fun i => f i = x) := by
          rw [Finset.disjoint_left]; intro i ha hb
          have := (Finset.mem_filter.mp ha).1; have := (Finset.mem_filter.mp hb).1
          simp only [rest, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at *
          tauto
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        have htri : (({i₁, i₂, i₃} : Finset (Fin k)).filter fun i => f i = x).card =
            (if g₀ = x then 1 else 0) + (if f i₂ = x then 1 else 0) +
            (if f i₃ = x then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
            Classical.choose_spec h1]
          by_cases hx1 : g₀ = x <;> by_cases hx2 : f i₂ = x <;> by_cases hx3 : f i₃ = x <;>
            simp [hx1, hx2, hx3, h12, h13, h23]
        have hrest_bij : (rest.filter fun i => f i = x).card =
            (Finset.univ.filter fun j : Fin (k - 3) =>
              f (rest.orderEmbOfFin hrest j) = x).card := by
          symm
          refine Finset.card_bij (fun j _ => rest.orderEmbOfFin hrest j) ?_
            (fun _ _ _ _ h => (rest.orderEmbOfFin hrest).injective h) ?_
          · intro j hj
            exact Finset.mem_filter.mpr
              ⟨rest.orderEmbOfFin_mem hrest j, (Finset.mem_filter.mp hj).2⟩
          · intro i hi
            have ⟨hir, hfx⟩ := Finset.mem_filter.mp hi
            obtain ⟨j, hj⟩ : i ∈ Set.range (rest.orderEmbOfFin hrest) := by
              rw [Finset.range_orderEmbOfFin]; exact hir
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ hfx⟩, hj⟩
        rw [htri, hrest_bij]
      rw [hcnt_split f₁ h1₁ h2₁ h3₁, hcnt_split f₂ h1₂ h2₂ h3₂]
      congr 1
      · congr 1
        · congr 1; rw [hg2_eq]
        · rw [hg3_eq]
      · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := congrFun hrest_eq j; rw [this]
  have hfac_k : k.factorial = k * (k - 1) * (k - 2) * (k - 3).factorial := by
    have h1 := (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have h2 := (Nat.mul_factorial_pred (by omega : k - 1 ≠ 0)).symm
    have h3 := (Nat.mul_factorial_pred (by omega : k - 2 ≠ 0)).symm
    have e1 : k - 1 - 1 = k - 2 := by omega
    have e2 : k - 2 - 1 = k - 3 := by omega
    rw [e1] at h2; rw [e2] at h3; rw [h1, h2, h3]; ring
  have hM_le := factorial_mul_card_monotone_le (k - 3) m
  have hpow_le : (m + (k - 3)) ^ (k - 3) ≤ (m + k) ^ (k - 3) :=
    Nat.pow_le_pow_left (by omega) _
  calc k.factorial * (Finset.univ.filter fun f : Fin k → Fin m =>
        Monotone f ∧ (∃ i₁, f i₁ = g₀) ∧ (∃ i₂, f i₂ ∈ S₁) ∧ (∃ i₃, f i₃ ∈ S₂)).card
      ≤ k.factorial * ((S₁ ×ˢ S₂) ×ˢ M).card := Nat.mul_le_mul_left _ hinj
    _ = k * (k - 1) * (k - 2) * S₁.card * S₂.card * ((k - 3).factorial * M.card) := by
        rw [hfac_k, Finset.card_product, Finset.card_product]; ring
    _ ≤ k * (k - 1) * (k - 2) * S₁.card * S₂.card * (m + (k - 3)) ^ (k - 3) :=
        Nat.mul_le_mul_left _ hM_le
    _ ≤ k * (k - 1) * (k - 2) * S₁.card * S₂.card * (m + k) ^ (k - 3) :=
        Nat.mul_le_mul_left _ hpow_le

/-- Elementary `ℕ` inequality `(2k + 1)^t ≤ 2 * (2k)^t` for all `t ≤ k` (`1 ≤ k`). -/
lemma pow_two_mul_add_one_le {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k) :
    (2 * k + 1) ^ t ≤ 2 * (2 * k) ^ t := by
  have haux : ∀ s : ℕ, s ≤ k → (2 * k + 1) ^ s * (2 * k - s) ≤ 2 * k * (2 * k) ^ s := by
    intro s; induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hih := ih (by omega)
      have h1 : (2 * k + 1) ^ (s + 1) * (2 * k - (s + 1)) * (2 * k - s) ≤
          (2 * k * (2 * k) ^ (s + 1)) * (2 * k - s) := by
        have hstep : (2 * k + 1) * (2 * k - (s + 1)) ≤ 2 * k * (2 * k - s) := by
          have e1 : 2 * k - s = (2 * k - (s + 1)) + 1 := by omega
          have hle2 : 2 * k - (s + 1) ≤ 2 * k := Nat.sub_le _ _
          rw [e1]; nlinarith
        calc (2 * k + 1) ^ (s + 1) * (2 * k - (s + 1)) * (2 * k - s)
            = ((2 * k + 1) ^ s * (2 * k - s)) * ((2 * k + 1) * (2 * k - (s + 1))) := by
                rw [pow_succ]; ring
          _ ≤ (2 * k * (2 * k) ^ s) * (2 * k * (2 * k - s)) := Nat.mul_le_mul hih hstep
          _ = (2 * k * (2 * k) ^ (s + 1)) * (2 * k - s) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_right h1 (by omega : 0 < 2 * k - s)
  have h := haux t ht
  have hle : k * (2 * k + 1) ^ t ≤ k * (2 * (2 * k) ^ t) := by
    calc k * (2 * k + 1) ^ t ≤ (2 * k - t) * (2 * k + 1) ^ t := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * k + 1) ^ t * (2 * k - t) := mul_comm _ _
      _ ≤ 2 * k * (2 * k) ^ t := h
      _ = k * (2 * (2 * k) ^ t) := by ring
  exact Nat.le_of_mul_le_mul_left hle (by omega : 0 < k)

/-- **Polynomial Per-Fiber `E₂` Bound (No `k!`)**:
for generic `(a, b, c)` (`3 ≤ k`, `1 ≤ nB`, `1 ≤ nC`) and `σ : Equiv.Perm (Fin (nB + nC))`,
with `r = runCount nB nC σ` and `m = nB + nC`:
`|e2FiberK hk s σ| ≤ k · (k - 1) · (nB - r) · (m + k)^(k - 2)
                   + k · (k - 1) · (k - 2) · r · (r - 1) · (m + k)^(k - 3)`. -/
theorem card_e2FiberK_le_poly {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    (hk : 3 ≤ k) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c)
    (σ : Equiv.Perm (Fin (nB + nC))) :
    let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
    let r := runCount nB nC σ
    (e2FiberK hk s σ).card ≤
      k * (k - 1) * (nB - r) * (nB + nC + k) ^ (k - 2) +
      k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC + k) ^ (k - 3) := by
  classical
  intro s r
  let BB : Finset (Fin (nB + nC)) :=
    Finset.univ.filter fun g => (σ (g - 1)).val < nB ∧ (σ g).val < nB
  let BC : Finset (Fin (nB + nC)) := Finset.univ.filter (isBCGap σ)
  let CB : Finset (Fin (nB + nC)) := Finset.univ.filter (isCBGap σ)
  have hBC_card : BC.card = r := by
    unfold BC r runCount isBCGap
    refine Finset.card_bij (fun g _ => g - 1) ?_ (fun _ _ _ _ h => sub_left_inj.mp h) ?_
    · intro g hg
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by rw [sub_add_cancel]; exact h2⟩
    · intro g hg
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
      exact ⟨g + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [add_sub_cancel_right]; exact h1, h2⟩,
        add_sub_cancel_right g 1⟩
  have hBB_card : BB.card = nB - r := by
    let Bset : Finset (Fin (nB + nC)) := Finset.univ.filter fun g => (σ (g - 1)).val < nB
    have hBset : Bset.card = nB := by
      have hbij : Bset.card = (Finset.univ : Finset (Fin nB)).card := by
        refine Finset.card_bij (fun g hg => ⟨(σ (g - 1)).val, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun g₁ _ g₂ _ h =>
            sub_left_inj.mp (σ.injective (Fin.ext (by simpa using congrArg Fin.val h))))
          (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩ + 1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    have hpart : Bset = BB ∪ BC := by
      ext g; simp only [Bset, BB, BC, isBCGap, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      omega
    have hdisj : Disjoint BB BC := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    have hsum : BB.card + BC.card = nB := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hBset]
    omega
  have hCB_card : CB.card = r := by
    let Bset2 : Finset (Fin (nB + nC)) := Finset.univ.filter fun g => (σ g).val < nB
    have hBset2 : Bset2.card = nB := by
      have hbij : Bset2.card = (Finset.univ : Finset (Fin nB)).card := by
        refine Finset.card_bij (fun g hg => ⟨(σ g).val, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun g₁ _ g₂ _ h => σ.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
      simpa using hbij
    have hpart : Bset2 = BB ∪ CB := by
      ext g; simp only [Bset2, BB, CB, isCBGap, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      omega
    have hdisj : Disjoint BB CB := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hsum : BB.card + CB.card = nB := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hBset2]
    have hr_le : r ≤ nB := by
      have hsub : BC ⊆ Finset.univ.filter fun g : Fin (nB + nC) => (σ (g - 1)).val < nB :=
        fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.1⟩
      have hBset :
          (Finset.univ.filter fun g : Fin (nB + nC) => (σ (g - 1)).val < nB).card = nB := by
        have hbij : (Finset.univ.filter fun g : Fin (nB + nC) => (σ (g - 1)).val < nB).card =
            (Finset.univ : Finset (Fin nB)).card := by
          refine Finset.card_bij (fun g hg => ⟨(σ (g - 1)).val, (Finset.mem_filter.mp hg).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun g₁ _ g₂ _ h =>
              sub_left_inj.mp (σ.injective (Fin.ext (by simpa using congrArg Fin.val h))))
            (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩ + 1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
        simpa using hbij
      rw [← hBC_card]; exact (Finset.card_le_card hsub).trans_eq hBset
    omega
  obtain ⟨g_min, _, hmin⟩ := Finset.exists_min_image Finset.univ (gapHeight (residualSteps b c σ))
    ⟨0, Finset.mem_univ 0⟩
  have hgmin_CB : g_min ∈ CB :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isCBGap_of_min_gapHeight hb hc hb_sum hc_sum σ g_min (fun g => hmin g (Finset.mem_univ g))⟩
  let sh (g : Fin (nB + nC)) : Fin (nB + nC) := g - 1
  let BB' := BB.image sh
  let BC' := BC.image sh
  let CB' := (CB.erase g_min).image sh
  have hsh_inj : Function.Injective sh := fun _ _ h => sub_left_inj.mp h
  have hBB'_card : BB'.card = nB - r := (Finset.card_image_of_injective _ hsh_inj).trans hBB_card
  have hBC'_card : BC'.card = r := (Finset.card_image_of_injective _ hsh_inj).trans hBC_card
  have hCB'_card : CB'.card = r - 1 := by
    rw [Finset.card_image_of_injective _ hsh_inj, Finset.card_erase_of_mem hgmin_CB, hCB_card]
  have hgmin_not_BB' : sh g_min ∉ BB' := by
    intro hm; obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hm
    have := hsh_inj heq; rw [← this] at hgmin_CB
    have := (Finset.mem_filter.mp hgmin_CB).2.1; have := (Finset.mem_filter.mp hg).2.1; omega
  have hgmin_not_CB' : sh g_min ∉ CB' := by
    intro hm; obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_erase.mp hg).1 (hsh_inj heq)
  have hgmin_not_BC' : sh g_min ∉ BC' := by
    intro hm; obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hm
    have := hsh_inj heq; rw [← this] at hgmin_CB
    have := (Finset.mem_filter.mp hgmin_CB).2.1; have := (Finset.mem_filter.mp hg).2.1; omega
  have hdisj_CB'_BC' : Disjoint CB' BC' := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨g₂, hg₂, heq⟩ := Finset.mem_image.mp h2
    have := hsh_inj heq; subst this
    have := (Finset.mem_filter.mp (Finset.mem_erase.mp hg₁).2).2.1
    have := (Finset.mem_filter.mp hg₂).2.1; omega
  have hmono_gap : ∀ (π : Equiv.Perm (Fin (nB + nC + k))), (π 0).val < nB + nC →
      Monotone (fun i : Fin k => sh (gapOfAK π i)) := by
    intro π h0 i₁ i₂ hle
    have hval : ∀ i : Fin k,
        (sh (gapOfAK π i)).val = ((bcPosSetK π).filter (· < aPosK π i)).card - 1 := by
      intro i
      let t := aPosK π i
      have htA : t ∈ aPosSetK π := (aPosSetK π).orderEmbOfFin_mem (card_aPosSetK π) i
      have ht_pos : 0 < t.val := by
        by_contra hle0; have ht0 : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        have hge := (Finset.mem_filter.mp htA).2; rw [ht0] at hge; omega
      let c := ((bcPosSetK π).filter (· < t)).card
      have hc_pos : 1 ≤ c := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, ht_pos⟩⟩
      have hc_le : c ≤ nB + nC := (Finset.card_filter_le _ _).trans_eq (card_bcPosSetK π)
      by_cases hfull : c = nB + nC
      · have hg0 : gapOfAK π i = 0 := by
          ext; simp only [gapOfAK, Fin.val_ofNat, Fin.val_zero]
          change c % (nB + nC) = 0; rw [hfull, Nat.mod_self]
        change (gapOfAK π i - 1).val = c - 1
        have hneg1 : (-1 : Fin (nB + nC)).val = nB + nC - 1 := by
          by_cases h1 : nB + nC = 1
          · have hlt := (-1 : Fin (nB + nC)).isLt; omega
          · rw [Fin.val_neg]
            have h1v : (1 : Fin (nB + nC)).val = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
            rw [h1v]
            have hne : (1 : Fin (nB + nC)) ≠ 0 := fun h => by
              have := congrArg Fin.val h; rw [h1v] at this; simp at this
            simp [hne]
        rw [hg0, zero_sub, hneg1, hfull]
      · have hlt : c < nB + nC := by omega
        have hgv : (gapOfAK π i).val = c := by
          simp only [gapOfAK, Fin.val_ofNat]
          change c % (nB + nC) = c; exact Nat.mod_eq_of_lt hlt
        change (gapOfAK π i - 1).val = c - 1
        have h1v : (1 : Fin (nB + nC)).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Fin.sub_def, hgv, h1v]; dsimp
        have : nB + nC - 1 + c = (nB + nC) + (c - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    change (sh (gapOfAK π i₁)).val ≤ (sh (gapOfAK π i₂)).val
    rw [hval i₁, hval i₂]
    have hsub : (bcPosSetK π).filter (· < aPosK π i₁) ⊆ (bcPosSetK π).filter (· < aPosK π i₂) :=
      fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
        lt_of_lt_of_le (Finset.mem_filter.mp hu).2 ((aPosK π).monotone hle)⟩
    exact Nat.sub_le_sub_right (Finset.card_le_card hsub) 1
  let T1 : Finset (Fin k → Fin (nB + nC)) := Finset.univ.filter fun f =>
    Monotone f ∧ (∃ i₁, f i₁ = sh g_min) ∧ (∃ i₂, f i₂ ∈ BB')
  let T2 : Finset (Fin k → Fin (nB + nC)) := Finset.univ.filter fun f =>
    Monotone f ∧ (∃ i₁, f i₁ = sh g_min) ∧ (∃ i₂, f i₂ ∈ CB') ∧ (∃ i₃, f i₃ ∈ BC')
  have hinj : (e2FiberK hk s σ).card ≤
      ((T1 ∪ T2) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card := by
    refine Finset.card_le_card_of_injOn
      (fun π => (fun i => sh (gapOfAK π i), upperSubPerm (p := nB + nC) (q := k) π)) ?_ ?_
    · intro π hπ
      have ⟨h0, hσ, hE2⟩ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_union.mpr ?_, Finset.mem_univ _⟩
      let U := Finset.univ.image (gapOfAK π)
      have hgmin_U : g_min ∈ U :=
        min_gapHeight_mem_usedGapsK hk a b c ha hb hc ha_sum hb_sum hc_sum hgen σ g_min
          (fun g => hmin g (Finset.mem_univ g)) hπ
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hgmin_U
      have hnAB : threeRayTransCountK k nB nC π 2 0 = (U ∩ BB).card + (U ∩ CB).card := by
        rw [transCountK_AB_eq_card_usedGaps_B π h0, hσ]
        have hpart : U.filter (fun g => (σ g).val < nB) = (U ∩ BB) ∪ (U ∩ CB) := by
          ext g; simp only [BB, CB, isCBGap, Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hgU, hgB⟩
            by_cases hprev : (σ (g - 1)).val < nB
            · exact Or.inl ⟨hgU, hprev, hgB⟩
            · exact Or.inr ⟨hgU, Nat.le_of_not_lt hprev, hgB⟩
          · rintro (⟨hgU, _, hgB⟩ | ⟨hgU, _, hgB⟩) <;> exact ⟨hgU, hgB⟩
        have hdisj : Disjoint (U ∩ BB) (U ∩ CB) := by
          rw [Finset.disjoint_left]; intro g h1 h2
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.1
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1; omega
        rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hnBA : threeRayTransCountK k nB nC π 0 2 = (U ∩ BB).card + (U ∩ BC).card := by
        rw [transCountK_BA_eq_card_usedGaps_B π h0, hσ]
        have hpart : U.filter (fun g => (σ (g - 1)).val < nB) = (U ∩ BB) ∪ (U ∩ BC) := by
          ext g; simp only [BB, BC, isBCGap, Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hgU, hgB⟩
            by_cases hcur : (σ g).val < nB
            · exact Or.inl ⟨hgU, hgB, hcur⟩
            · exact Or.inr ⟨hgU, hgB, Nat.le_of_not_lt hcur⟩
          · rintro (⟨hgU, hgB, _⟩ | ⟨hgU, hgB, _⟩) <;> exact ⟨hgU, hgB⟩
        have hdisj : Disjoint (U ∩ BB) (U ∩ BC) := by
          rw [Finset.disjoint_left]; intro g h1 h2
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.2
          have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.2; omega
        rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hdiff :=
        transCountK_AB_sub_BA_eq_one (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hE2.1
      have hCB_BC : (U ∩ CB).card = (U ∩ BC).card + 1 := by omega
      have hAB_ge2 : 2 ≤ (U ∩ BB).card + (U ∩ CB).card := hnAB ▸ hE2.2
      by_cases hBB_ne : (U ∩ BB).Nonempty
      · left
        obtain ⟨g₂, hg₂⟩ := hBB_ne
        have ⟨hg₂U, hg₂BB⟩ := Finset.mem_inter.mp hg₂
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hg₂U
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono_gap π h0,
          ⟨i₁, by dsimp only; rw [hi₁]⟩,
          ⟨i₂, by dsimp only; rw [hi₂]; exact Finset.mem_image_of_mem sh hg₂BB⟩⟩
      · right
        have hBB0 : (U ∩ BB).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hBB_ne)
        have hCB_ge2 : 2 ≤ (U ∩ CB).card := by omega
        have hBC_ge1 : 1 ≤ (U ∩ BC).card := by omega
        have hgmin_UCB : g_min ∈ U ∩ CB := Finset.mem_inter.mpr ⟨hgmin_U, hgmin_CB⟩
        have herase_pos : 0 < ((U ∩ CB).erase g_min).card := by
          rw [Finset.card_erase_of_mem hgmin_UCB]; omega
        obtain ⟨g₂, hg₂⟩ := Finset.card_pos.mp herase_pos
        have ⟨hg₂_ne, hg₂_in⟩ := Finset.mem_erase.mp hg₂
        have ⟨hg₂U, hg₂CB⟩ := Finset.mem_inter.mp hg₂_in
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hg₂U
        obtain ⟨g₃, hg₃⟩ := Finset.card_pos.mp hBC_ge1
        have ⟨hg₃U, hg₃BC⟩ := Finset.mem_inter.mp hg₃
        obtain ⟨i₃, _, hi₃⟩ := Finset.mem_image.mp hg₃U
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono_gap π h0,
          ⟨i₁, by dsimp only; rw [hi₁]⟩, ?_, ?_⟩
        · exact ⟨i₂, by
            dsimp only; rw [hi₂]
            exact Finset.mem_image_of_mem sh (Finset.mem_erase.mpr ⟨hg₂_ne, hg₂CB⟩)⟩
        · exact ⟨i₃, by dsimp only; rw [hi₃]; exact Finset.mem_image_of_mem sh hg₃BC⟩
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have ⟨h0₁, hσ₁, _⟩ := (Finset.mem_filter.mp hπ₁).2
      have ⟨h0₂, hσ₂, _⟩ := (Finset.mem_filter.mp hπ₂).2
      have hgap_eq : gapOfAK π₁ = gapOfAK π₂ := by
        ext i; exact congrArg Fin.val (hsh_inj (congrFun (congrArg Prod.fst heq) i))
      exact rooted_permK_eq_of_data h0₁ h0₂ (hσ₁.trans hσ₂.symm) hgap_eq (congrArg Prod.snd heq)
  have hT1 : k.factorial * T1.card ≤ k * (k - 1) * (nB - r) * (nB + nC + k) ^ (k - 2) := by
    have := factorial_mul_card_monotone_hit_two (k := k) (by omega) (sh g_min) BB' hgmin_not_BB'
    rwa [hBB'_card] at this
  have hT2 : k.factorial * T2.card ≤
      k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC + k) ^ (k - 3) := by
    have := factorial_mul_card_monotone_hit_three hk (sh g_min) CB' BC'
      hgmin_not_CB' hgmin_not_BC' hdisj_CB'_BC'
    rw [hCB'_card, hBC'_card] at this
    calc k.factorial * T2.card
        ≤ k * (k - 1) * (k - 2) * (r - 1) * r * (nB + nC + k) ^ (k - 3) := this
      _ = k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC + k) ^ (k - 3) := by ring
  calc (e2FiberK hk s σ).card
      ≤ ((T1 ∪ T2) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card := hinj
    _ = k.factorial * (T1 ∪ T2).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm]
    _ ≤ k.factorial * (T1.card + T2.card) := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
    _ = k.factorial * T1.card + k.factorial * T2.card := mul_add _ _ _
    _ ≤ k * (k - 1) * (nB - r) * (nB + nC + k) ^ (k - 2) +
        k * (k - 1) * (k - 2) * r * (r - 1) * (nB + nC + k) ^ (k - 3) :=
        Nat.add_le_add hT1 hT2

/-- **Polynomial `|E₂|` Bound**:
for generic `(a, b, c)` (`3 ≤ k`, `2 ≤ nB`, `k ≤ nB + nC`, `2 ≤ nC`),
`|E₂| ≤ (m + k) · (k + 2) · k · (k - 1) · nB · (nB - 1) · (m - 1)! · (m + k)^(k - 3)`. -/
theorem card_E2K_le_poly {k nB nC : ℕ} [NeZero (nB + nC)] [NeZero (nB + nC + k)]
    (hk : 3 ≤ k) (hB : 2 ≤ nB) (hC : 2 ≤ nC) (hk_le : k ≤ nB + nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c) :
    let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
    letI := Classical.decPred (IsE2K (k := k) (nB := nB) (nC := nC) hk s)
    (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card ≤
      (nB + nC + k) * ((k + 2) * k * (k - 1) * nB * (nB - 1) *
        (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) := by
  classical
  intro s
  have hm_pos : 0 < nB + nC := by omega
  have hsum_BB : ∑ σ : Equiv.Perm (Fin (nB + nC)), (nB - runCount nB nC σ) =
      (nB + nC) * nB * (nB - 1) * (nB + nC - 2).factorial := by
    have hle : ∀ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ ≤ nB := by
      intro σ; unfold runCount
      have hsub : (Finset.univ.filter fun i : Fin (nB + nC) =>
          (σ i).val < nB ∧ nB ≤ (σ (i + 1)).val) ⊆
          (Finset.univ.filter fun i : Fin (nB + nC) => (σ i).val < nB) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
      have hcardB : (Finset.univ.filter fun i : Fin (nB + nC) => (σ i).val < nB).card = nB := by
        have hbij : (Finset.univ.filter fun i : Fin (nB + nC) => (σ i).val < nB).card =
            (Finset.univ : Finset (Fin nB)).card := by
          refine Finset.card_bij (fun i hi => ⟨(σ i).val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => σ.injective (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun l _ => ⟨σ.symm ⟨l.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)
        simpa using hbij
      exact (Finset.card_le_card hsub).trans_eq hcardB
    have hadd : (∑ σ : Equiv.Perm (Fin (nB + nC)), (nB - runCount nB nC σ)) +
        (∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ) =
        ∑ _σ : Equiv.Perm (Fin (nB + nC)), nB := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => Nat.sub_add_cancel (hle σ)
    rw [sum_runCount_eq (by omega) (by omega), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hadd
    have hfac2 : (nB + nC).factorial =
        (nB + nC) * (nB + nC - 1) * (nB + nC - 2).factorial := by
      have h1 := (Nat.mul_factorial_pred (by omega : nB + nC ≠ 0)).symm
      have h2 := (Nat.mul_factorial_pred (by omega : nB + nC - 1 ≠ 0)).symm
      have h3 : nB + nC - 1 - 1 = nB + nC - 2 := by omega
      rw [h3] at h2; rw [h1, h2, mul_assoc]
    rw [hfac2] at hadd
    have hdiff : (nB + nC - 1) = (nB - 1) + nC := by omega
    have hrhs : (nB + nC) * (nB + nC - 1) * (nB + nC - 2).factorial * nB =
        (nB + nC) * nB * (nB - 1) * (nB + nC - 2).factorial +
        (nB + nC) * nB * nC * (nB + nC - 2).factorial := by rw [hdiff]; ring
    omega
  have hsum_rr : ∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1) ≤
      (nB + nC) * nB * (nB - 1) * (nB + nC - 1).factorial := by
    rw [sum_runCount_mul_sub_one_eq hB hC]
    have hfac3 : (nB + nC - 1).factorial =
        (nB + nC - 1) * (nB + nC - 2) * (nB + nC - 3) * (nB + nC - 4).factorial := by
      have h1 := (Nat.mul_factorial_pred (by omega : nB + nC - 1 ≠ 0)).symm
      have h2 := (Nat.mul_factorial_pred (by omega : nB + nC - 2 ≠ 0)).symm
      have h3 := (Nat.mul_factorial_pred (by omega : nB + nC - 3 ≠ 0)).symm
      have e1 : nB + nC - 1 - 1 = nB + nC - 2 := by omega
      have e2 : nB + nC - 2 - 1 = nB + nC - 3 := by omega
      have e3 : nB + nC - 3 - 1 = nB + nC - 4 := by omega
      rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [h1, h2, h3]; ring
    rw [hfac3]
    have hleC : nC * (nC - 1) ≤ (nB + nC - 1) * (nB + nC - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc (nB + nC) * (nB + nC - 3) * nB * (nB - 1) * nC * (nC - 1) *
          (nB + nC - 4).factorial
        = (nB + nC) * nB * (nB - 1) * (nC * (nC - 1)) * (nB + nC - 3) *
            (nB + nC - 4).factorial := by ring
      _ ≤ (nB + nC) * nB * (nB - 1) * ((nB + nC - 1) * (nB + nC - 2)) *
            (nB + nC - 3) * (nB + nC - 4).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hleC))
      _ = (nB + nC) * nB * (nB - 1) *
            ((nB + nC - 1) * (nB + nC - 2) * (nB + nC - 3) * (nB + nC - 4).factorial) := by ring
  have hsum_fib : ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card ≤
      (nB + nC) * ((k + 2) * k * (k - 1) * nB * (nB - 1) *
        (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) := by
    have h1 : ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card ≤
        ∑ σ : Equiv.Perm (Fin (nB + nC)),
          (k * (k - 1) * (nB - runCount nB nC σ) * (nB + nC + k) ^ (k - 2) +
           k * (k - 1) * (k - 2) *
             runCount nB nC σ * (runCount nB nC σ - 1) * (nB + nC + k) ^ (k - 3)) :=
      Finset.sum_le_sum fun σ _ =>
        card_e2FiberK_le_poly hk (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen σ
    rw [Finset.sum_add_distrib] at h1
    have hs1 : ∑ σ : Equiv.Perm (Fin (nB + nC)),
        k * (k - 1) * (nB - runCount nB nC σ) * (nB + nC + k) ^ (k - 2) =
        k * (k - 1) * (nB + nC + k) ^ (k - 2) *
          ∑ σ : Equiv.Perm (Fin (nB + nC)), (nB - runCount nB nC σ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    have hs2 : ∑ σ : Equiv.Perm (Fin (nB + nC)),
        k * (k - 1) * (k - 2) *
          runCount nB nC σ * (runCount nB nC σ - 1) * (nB + nC + k) ^ (k - 3) =
        k * (k - 1) * (k - 2) * (nB + nC + k) ^ (k - 3) *
          ∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hs1, hs2, hsum_BB] at h1
    have hfac_le : (nB + nC + k) * (nB + nC - 2).factorial ≤ 4 * (nB + nC - 1).factorial := by
      have hfac1 : (nB + nC - 1).factorial = (nB + nC - 1) * (nB + nC - 2).factorial := by
        have := (Nat.mul_factorial_pred (by omega : nB + nC - 1 ≠ 0)).symm
        have e : nB + nC - 1 - 1 = nB + nC - 2 := by omega
        rwa [e] at this
      rw [hfac1, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hpow_eq : (nB + nC + k) ^ (k - 2) = (nB + nC + k) * (nB + nC + k) ^ (k - 3) := by
      conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
    have hterm1 : k * (k - 1) * (nB + nC + k) ^ (k - 2) *
        ((nB + nC) * nB * (nB - 1) * (nB + nC - 2).factorial) ≤
        4 * (nB + nC) * (k * (k - 1) * nB * (nB - 1) *
          (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) := by
      rw [hpow_eq]
      calc k * (k - 1) * ((nB + nC + k) * (nB + nC + k) ^ (k - 3)) *
            ((nB + nC) * nB * (nB - 1) * (nB + nC - 2).factorial)
          = (nB + nC) * (k * (k - 1) * nB * (nB - 1) * (nB + nC + k) ^ (k - 3)) *
              ((nB + nC + k) * (nB + nC - 2).factorial) := by ring
        _ ≤ (nB + nC) * (k * (k - 1) * nB * (nB - 1) * (nB + nC + k) ^ (k - 3)) *
              (4 * (nB + nC - 1).factorial) := Nat.mul_le_mul_left _ hfac_le
        _ = 4 * (nB + nC) * (k * (k - 1) * nB * (nB - 1) *
              (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) := by ring
    have hterm2 : k * (k - 1) * (k - 2) * (nB + nC + k) ^ (k - 3) *
        (∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1)) ≤
        (k - 2) * (nB + nC) * (k * (k - 1) * nB * (nB - 1) *
          (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) := by
      calc k * (k - 1) * (k - 2) * (nB + nC + k) ^ (k - 3) *
            (∑ σ : Equiv.Perm (Fin (nB + nC)), runCount nB nC σ * (runCount nB nC σ - 1))
          ≤ k * (k - 1) * (k - 2) * (nB + nC + k) ^ (k - 3) *
              ((nB + nC) * nB * (nB - 1) * (nB + nC - 1).factorial) :=
              Nat.mul_le_mul_left _ hsum_rr
        _ = (k - 2) * (nB + nC) * (k * (k - 1) * nB * (nB - 1) *
              (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) := by ring
    have h4k : 4 + (k - 2) = k + 2 := by omega
    calc ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card
        ≤ 4 * (nB + nC) * (k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) +
          (k - 2) * (nB + nC) * (k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) :=
          le_trans h1 (Nat.add_le_add hterm1 hterm2)
      _ = (4 + (k - 2)) * (nB + nC) * (k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) := by ring
      _ = (nB + nC) * ((k + 2) * k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3)) := by rw [h4k]; ring
  have hmul := mul_card_E2K_eq_sum_e2FiberK hk s
  have hle_mul : (nB + nC) * (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card ≤
      (nB + nC) * ((nB + nC + k) * ((k + 2) * k * (k - 1) * nB * (nB - 1) *
        (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3))) := by
    rw [hmul]
    calc (nB + nC + k) * ∑ σ : Equiv.Perm (Fin (nB + nC)), (e2FiberK hk s σ).card
        ≤ (nB + nC + k) * ((nB + nC) * ((k + 2) * k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3))) := Nat.mul_le_mul_left _ hsum_fib
      _ = (nB + nC) * ((nB + nC + k) * ((k + 2) * k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3))) := by ring
  exact Nat.le_of_mul_le_mul_left hle_mul hm_pos

/-- **Polynomial-Threshold General-`k` Three-Ray Bound (Normalized Generic)**:
for all `3 ≤ k`, `2 ≤ nB`, **`4 * k ^ 2 * nB ≤ nC`**,
`(threeRayStepListK a b c ...).treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`. -/
theorem threeRay_treatProb_le_generalK_poly_generic {k nB nC : ℕ}
    (hk : 3 ≤ k) (hB : 2 ≤ nB) (hC : 4 * k ^ 2 * nB ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1)
    (hgen : IsGenericThreeRayK a b c) :
    (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + k : ℝ) - 1) := by
  classical
  have : NeZero (nB + nC) := ⟨by omega⟩
  have : NeZero (nB + nC + k) := ⟨by omega⟩
  have hC2 : 2 ≤ nC := by nlinarith
  have hk_le : k ≤ nB + nC := by nlinarith
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  have hcw_le : (Finset.univ.filter (IsCwSimple (by omega) s)).card ≤
      (Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card +
      (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card := by
    have hsub : Finset.univ.filter (IsCwSimple (by omega) s) ⊆
        Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s) ∪
        Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s) := by
      intro π hπ
      have hcw := (Finset.mem_filter.mp hπ).2
      have hdiff := transCountK_AB_sub_BA_eq_one (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hcw
      have hge1 : 1 ≤ threeRayTransCountK k nB nC π 2 0 := by omega
      rw [Finset.mem_union]
      by_cases h1 : threeRayTransCountK k nB nC π 2 0 = 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hE1 := card_E1K_le hk (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen
  have hE2 := card_E2K_le_poly hk hB hC2 hk_le a b c ha hb hc ha_sum hb_sum hc_sum hgen
  have hpow_le : (nB + nC + k) ^ (k - 3) ≤ 2 * nC ^ (k - 3) := by
    have hlin : 2 * k * (nB + nC + k) ≤ (2 * k + 1) * nC := by
      have h1 : 2 * k * nB ≤ 2 * k ^ 2 * nB :=
        Nat.mul_le_mul_right nB (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by omega) k))
      have h2 : 2 * k ^ 2 ≤ 2 * k ^ 2 * nB := Nat.le_mul_of_pos_right _ (by omega)
      have : 2 * k * (nB + k) ≤ 4 * k ^ 2 * nB := by nlinarith
      linarith
    have hpow1 : (2 * k) ^ (k - 3) * (nB + nC + k) ^ (k - 3) ≤
        (2 * k + 1) ^ (k - 3) * nC ^ (k - 3) := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hlin (k - 3)
    have hpow2 : (2 * k + 1) ^ (k - 3) ≤ 2 * (2 * k) ^ (k - 3) :=
      pow_two_mul_add_one_le (by omega) (by omega)
    have hmul : (2 * k) ^ (k - 3) * (nB + nC + k) ^ (k - 3) ≤
        (2 * k) ^ (k - 3) * (2 * nC ^ (k - 3)) := by
      calc (2 * k) ^ (k - 3) * (nB + nC + k) ^ (k - 3)
          ≤ (2 * k + 1) ^ (k - 3) * nC ^ (k - 3) := hpow1
        _ ≤ (2 * (2 * k) ^ (k - 3)) * nC ^ (k - 3) := Nat.mul_le_mul_right _ hpow2
        _ = (2 * k) ^ (k - 3) * (2 * nC ^ (k - 3)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hE2_vs_gap : (k + 2) * k * (k - 1) * nB * (nB - 1) * (nB + nC + k) ^ (k - 3) ≤
      (k - 1) * (nB - 1) * nC ^ (k - 2) := by
    have hpow_split : nC ^ (k - 2) = nC * nC ^ (k - 3) := by
      conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
    have h2k2 : 2 * ((k + 2) * k) ≤ 4 * k ^ 2 := by nlinarith
    have hcoef : 2 * ((k + 2) * k) * nB ≤ nC := le_trans (Nat.mul_le_mul_right nB h2k2) hC
    rw [hpow_split]
    calc (k + 2) * k * (k - 1) * nB * (nB - 1) * (nB + nC + k) ^ (k - 3)
        ≤ (k + 2) * k * (k - 1) * nB * (nB - 1) * (2 * nC ^ (k - 3)) :=
          Nat.mul_le_mul_left _ hpow_le
      _ = (k - 1) * (nB - 1) * (2 * ((k + 2) * k) * nB) * nC ^ (k - 3) := by ring
      _ ≤ (k - 1) * (nB - 1) * nC * nC ^ (k - 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcoef)
      _ = (k - 1) * (nB - 1) * (nC * nC ^ (k - 3)) := by ring
  have hgap := prod_diff_generalK hk hB (by omega : 1 ≤ nC)
  have hcw_mul : nC.factorial * (Finset.univ.filter (IsCwSimple (by omega) s)).card ≤
      nC.factorial * ((nB + nC + k) * (nB + nC + k - 2).factorial) := by
    calc nC.factorial * (Finset.univ.filter (IsCwSimple (by omega) s)).card
        ≤ nC.factorial * ((Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card +
            (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card) :=
          Nat.mul_le_mul_left _ hcw_le
      _ = nC.factorial * (Finset.univ.filter (IsE1K (k := k) (nB := nB) (nC := nC) hk s)).card +
          nC.factorial * (Finset.univ.filter (IsE2K (k := k) (nB := nB) (nC := nC) hk s)).card :=
          mul_add _ _ _
      _ ≤ (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial) +
          nC.factorial * ((nB + nC + k) * ((k + 2) * k * (k - 1) * nB * (nB - 1) *
            (nB + nC - 1).factorial * (nB + nC + k) ^ (k - 3))) :=
          Nat.add_le_add hE1 (Nat.mul_le_mul_left _ hE2)
      _ = (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial +
            nC.factorial * ((k + 2) * k * (k - 1) * nB * (nB - 1) * (nB + nC + k) ^ (k - 3)) *
              (nB + nC - 1).factorial) := by ring
      _ ≤ (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial +
            nC.factorial * ((k - 1) * (nB - 1) * nC ^ (k - 2)) * (nB + nC - 1).factorial) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE2_vs_gap)) _)
      _ = (nB + nC + k) * ((nC + k - 1).factorial * (nB + nC - 1).factorial +
            nC.factorial * (k - 1) * (nB - 1) * nC ^ (k - 2) * (nB + nC - 1).factorial) := by ring
      _ ≤ (nB + nC + k) * (nC.factorial * (nB + nC + k - 2).factorial) :=
          Nat.mul_le_mul_left _ hgap
      _ = nC.factorial * ((nB + nC + k) * (nB + nC + k - 2).factorial) := by ring
  have hcw_final : (Finset.univ.filter (IsCwSimple (by omega) s)).card ≤
      (nB + nC + k) * (nB + nC + k - 2).factorial :=
    Nat.le_of_mul_le_mul_left hcw_mul (Nat.factorial_pos nC)
  have hsimp_le : (Finset.univ.filter s.IsSimpleWalk).card ≤
      2 * ((nB + nC + k) * (nB + nC + k - 2).factorial) := by
    rw [card_isSimpleWalk_eq_two_mul_isCwSimple (by omega) s]
    exact Nat.mul_le_mul_left 2 hcw_final
  unfold StepList.treatProb
  have hfac_n : ((nB + nC + k).factorial : ℝ) =
      ((nB + nC + k : ℕ) : ℝ) * ((nB + nC + k - 1 : ℕ) : ℝ) *
        ((nB + nC + k - 2).factorial : ℝ) := by
    have h1 := (Nat.mul_factorial_pred (by omega : nB + nC + k ≠ 0)).symm
    have h2 := (Nat.mul_factorial_pred (by omega : nB + nC + k - 1 ≠ 0)).symm
    have e : nB + nC + k - 1 - 1 = nB + nC + k - 2 := by omega
    rw [e] at h2
    have hnat : (nB + nC + k).factorial =
        (nB + nC + k) * (nB + nC + k - 1) * (nB + nC + k - 2).factorial := by
      rw [h1, h2, mul_assoc]
    exact_mod_cast hnat
  have hpos_den : (0 : ℝ) < ((nB + nC + k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos_nm1 : (0 : ℝ) < ((nB + nC + k : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (nB + nC + k : ℝ) := by exact_mod_cast (by omega : 3 ≤ nB + nC + k)
    linarith
  rw [div_le_div_iff₀ hpos_den hpos_nm1]
  have hcast_le : ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
      2 * (((nB + nC + k : ℕ) : ℝ) * ((nB + nC + k - 2).factorial : ℝ)) := by
    exact_mod_cast hsimp_le
  have hnm1_eq : ((nB + nC + k - 1 : ℕ) : ℝ) = (nB + nC + k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ nB + nC + k)]; push_cast; ring
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfac_n, hnm1_eq]
  nlinarith

/-- **Polynomial-Threshold General-`k` Three-Ray Bound (Arbitrary Positive Normalized Lengths)**:
for all `3 ≤ k`, `2 ≤ nB`, **`4 * k ^ 2 * nB ≤ nC`**,
`(threeRayStepListK a b c ...).treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`. -/
theorem threeRay_treatProb_le_generalK_poly {k nB nC : ℕ}
    (hk : 3 ≤ k) (hB : 2 ≤ nB) (hC : 4 * k ^ 2 * nB ≤ nC)
    (a : Fin k → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ r, 0 < c r)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ r, c r = 1) :
    (threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum).treatProb ≤
      2 / ((nB + nC + k : ℝ) - 1) := by
  let s := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  obtain ⟨δ, hδ, hclose⟩ := s.exists_pos_treatProb_le_of_close (by omega)
  obtain ⟨a', b', ha', hb', ha'_sum, hb'_sum, hca, hcb, hgen⟩ :=
    exists_generic_threeRayK_close (by omega) hB a b c ha hb hc ha_sum hb_sum hc_sum
      (by linarith : 0 < δ / 3)
  let s' := threeRayStepListK a' b' c ha' hb' hc ha'_sum hb'_sum hc_sum
  have hle : s.treatProb ≤ s'.treatProb := by
    refine hclose s' fun i => ?_
    by_cases h1 : i.val < nB
    · have h2 : i.val < nB + nC := by omega
      simp only [s, s', threeRayStepListK, bcSteps, h1, h2, ↓reduceDIte]
      have hb' := hcb ⟨i.val, h1⟩; exact ⟨by linarith, by linarith⟩
    · by_cases h2 : i.val < nB + nC
      · simp only [s, s', threeRayStepListK, bcSteps, h1, h2, ↓reduceDIte]
        exact ⟨by simp [hδ], by simp [hδ]⟩
      · simp only [s, s', threeRayStepListK, h2, ↓reduceDIte]
        have ha' := hca ⟨i.val - (nB + nC), by have := i.isLt; omega⟩
        refine ⟨?_, by simp [hδ]⟩
        rw [show -2 * a' ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ -
            -2 * a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ =
          -(2 * (a' ⟨i.val - (nB + nC), by have := i.isLt; omega⟩ -
            a ⟨i.val - (nB + nC), by have := i.isLt; omega⟩)) by ring,
          abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
  exact hle.trans (threeRay_treatProb_le_generalK_poly_generic hk hB hC a' b' c ha' hb' hc
    ha'_sum hb'_sum hc_sum hgen)

/-- **Polynomial-Threshold General-`k` Three-Ray Theorem** (`threeRay_generalK_poly_treatProb_le`):
for **any** Tukey depth `k ≥ 3`, `nB ≥ 2`, **`nC ≥ 4 · k² · nB`**, and **any** zero-sum step list
`s : StepList (nB + nC + k)` supported on three rays `uA, uB, uC` (`det2 uB uC ≠ 0`) with
`k` positive steps on `uA`, `nB` on `uB`, and `nC` on `uC` (in any index order `e`),
`s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`. -/
theorem threeRay_generalK_poly_treatProb_le {k nB nC : ℕ}
    (hk : 3 ≤ k) (hB : 2 ≤ nB) (hC : 4 * k ^ 2 * nB ≤ nC)
    (s : StepList (nB + nC + k))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + k)))
    (α : Fin k → ℝ) (β : Fin nB → ℝ) (γ : Fin nC → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : ∀ r, 0 < γ r)
    (hsteps : ∀ i : Fin (nB + nC + k),
      s.steps (e i) =
        if h1 : i.val < nB then β ⟨i.val, h1⟩ • uB
        else if h2 : i.val < nB + nC then γ ⟨i.val - nB, by omega⟩ • uC
        else α ⟨i.val - (nB + nC), by omega⟩ • uA) :
    s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1) := by
  have hC1 : 1 ≤ nC := by nlinarith
  let s1 := s.relabel e
  have hprob1 : s.treatProb = s1.treatProb := (s.treatProb_relabel e).symm
  set SA : ℝ := ∑ i : Fin k, α i
  set SB : ℝ := ∑ j : Fin nB, β j
  set SC : ℝ := ∑ r : Fin nC, γ r
  have hSA : 0 < SA := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSB : 0 < SB := Finset.sum_pos (fun j _ => hβ j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSC : 0 < SC := Finset.sum_pos (fun r _ => hγ r) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_rays : SB • uB + SC • uC + SA • uA = 0 := by
    have h0 := s1.sum_eq_zero
    have hU : (Finset.univ : Finset (Fin (nB + nC + k))) =
        (Finset.univ.filter fun i : Fin (nB + nC + k) => i.val < nB) ∪
        ((Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC) ∪
         (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hd1 : Disjoint
        (Finset.univ.filter fun i : Fin (nB + nC + k) => i.val < nB)
        ((Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC) ∪
         (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hd2 : Disjoint
        (Finset.univ.filter fun i : Fin (nB + nC + k) => nB ≤ i.val ∧ i.val < nB + nC)
        (Finset.univ.filter fun i : Fin (nB + nC + k) => nB + nC ≤ i.val) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hpart : (∑ i : Fin (nB + nC + k), s1.steps i) =
        (∑ j : Fin nB, β j • uB) + (∑ r : Fin nC, γ r • uC) + (∑ i : Fin k, α i • uA) := by
      rw [hU, Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
      congr 1
      · congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun i hi => by
              have h1 := (Finset.mem_filter.mp hi).2
              change s.steps (e i) = _; rw [hsteps i, dite_eq_left h1])
        · refine Finset.sum_bij (fun i hi => ⟨i.val - nB, by
              have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h1 i₂ h2 h => by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun r _ => ⟨⟨nB + r.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
              change s.steps (e i) = _
              rw [hsteps i, dite_eq_right (by omega : ¬ i.val < nB), dite_eq_left h2])
      · refine Finset.sum_bij (fun i hi => ⟨i.val - (nB + nC), by
            have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ h1 i₂ h2 h => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun l _ => ⟨⟨nB + nC + l.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            have h2 := (Finset.mem_filter.mp hi).2
            change s.steps (e i) = _
            rw [hsteps i, dite_eq_right (by omega : ¬ i.val < nB),
              dite_eq_right (by omega : ¬ i.val < nB + nC)])
    rw [hpart, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul] at h0
    exact h0
  set vB : Plane := SB • uB
  set vC : Plane := SC • uC
  have hdet_v : det2 vB vC ≠ 0 := by
    have : det2 vB vC = SB * SC * det2 uB uC := by simp [vB, vC, det2]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero (ne_of_gt hSB) (ne_of_gt hSC)) hdet
  let fL : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p =>
        (((vC.2 - vB.2) * p.1 + (vB.1 - vC.1) * p.2) / det2 vB vC,
         ((vC.2 + vB.2) * p.1 - (vB.1 + vC.1) * p.2) / det2 vB vC)
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp; ring) }
  let gL : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => ((q.1 + q.2) / 2) • vB + ((q.1 - q.2) / 2) • vC
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp; ring) }
  let L : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofLinearMap fL gL
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, fL, gL, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hdet_v] <;> simp only [det2] <;> ring)
    (by
      ext <;> simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, fL, gL, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hdet_v] <;> simp only [det2] <;> ring)
  have hLvB : L vB = (1, 1) := by
    ext <;> simp only [L, LinearEquiv.coe_ofLinearMap, fL, LinearMap.coe_mk, AddHom.coe_mk] <;>
      field_simp [hdet_v] <;> simp only [det2] <;> ring
  have hLvC : L vC = (1, -1) := by
    ext <;> simp only [L, LinearEquiv.coe_ofLinearMap, fL, LinearMap.coe_mk, AddHom.coe_mk] <;>
      field_simp [hdet_v] <;> simp only [det2] <;> ring
  have hLvA : L (SA • uA) = (-2, 0) := by
    have hA_eq : SA • uA = -(vB + vC) :=
      eq_neg_of_add_eq_zero_right (by simpa [vB, vC] using hsum_rays)
    rw [hA_eq, map_neg, map_add, hLvB, hLvC]
    ext <;> norm_num
  let a : Fin k → ℝ := fun i => α i / SA
  let b : Fin nB → ℝ := fun j => β j / SB
  let c : Fin nC → ℝ := fun r => γ r / SC
  have ha : ∀ i, 0 < a i := fun i => div_pos (hα i) hSA
  have hb : ∀ j, 0 < b j := fun j => div_pos (hβ j) hSB
  have hc : ∀ r, 0 < c r := fun r => div_pos (hγ r) hSC
  have ha_sum : ∑ i, a i = 1 := by simp only [a, ← Finset.sum_div]; exact div_self (ne_of_gt hSA)
  have hb_sum : ∑ j, b j = 1 := by simp only [b, ← Finset.sum_div]; exact div_self (ne_of_gt hSB)
  have hc_sum : ∑ r, c r = 1 := by simp only [c, ← Finset.sum_div]; exact div_self (ne_of_gt hSC)
  let sN := threeRayStepListK a b c ha hb hc ha_sum hb_sum hc_sum
  have hsN_steps : ∀ i : Fin (nB + nC + k), (s1.mapLinear L).steps i = sN.steps i := by
    intro i; change L (s.steps (e i)) = sN.steps i; rw [hsteps i]
    by_cases h1 : i.val < nB
    · have h2 : i.val < nB + nC := by omega
      simp only [sN, threeRayStepListK, bcSteps, h1, h2, ↓reduceDIte]
      have hscal : β ⟨i.val, h1⟩ • uB = b ⟨i.val, h1⟩ • vB := by
        simp [b, vB, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSB)]
      rw [hscal, map_smul, hLvB]; ext <;> simp
    · by_cases h2 : i.val < nB + nC
      · simp only [sN, threeRayStepListK, bcSteps, h1, h2, ↓reduceDIte]
        have hscal : γ ⟨i.val - nB, by omega⟩ • uC = c ⟨i.val - nB, by omega⟩ • vC := by
          simp [c, vC, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSC)]
        rw [hscal, map_smul, hLvC]; ext <;> simp
      · simp only [sN, threeRayStepListK, h1, h2, ↓reduceDIte]
        have hscal : α ⟨i.val - (nB + nC), by omega⟩ • uA =
            a ⟨i.val - (nB + nC), by omega⟩ • (SA • uA) := by
          simp [a, smul_smul, div_mul_cancel₀ _ (ne_of_gt hSA)]
        rw [hscal, map_smul, hLvA]; ext
        · simp; ring
        · simp
  have hmap_eq : s1.mapLinear L = sN := by
    cases h1 : s1.mapLinear L; cases h2 : sN; congr
    funext i; simpa [h1, h2] using hsN_steps i
  rw [hprob1, ← s1.treatProb_mapLinear L, hmap_eq]
  exact threeRay_treatProb_le_generalK_poly hk hB hC a b c ha hb hc ha_sum hb_sum hc_sum


/-- **Symmetric Polynomial-Threshold General-`k` Three-Ray Theorem**:
for any `k ≥ 3`, `1 ≤ nB`, `1 ≤ nC` with
`min nB nC ≤ 2 ∨ 4 * k ^ 2 * min nB nC ≤ max nB nC`, and any zero-sum step list `s`
supported on three rays `uA, uB, uC` (`det2 uB uC ≠ 0`) with `k` steps on `uA`, `nB` on `uB`,
and `nC` on `uC` (in any index order `e`), `s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1)`. -/
theorem threeRay_generalK_poly_treatProb_le_symm {k nB nC : ℕ}
    (hk : 3 ≤ k) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (hregime : min nB nC ≤ 2 ∨ 4 * k ^ 2 * min nB nC ≤ max nB nC)
    (s : StepList (nB + nC + k))
    (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (e : Equiv.Perm (Fin (nB + nC + k)))
    (α : Fin k → ℝ) (β : Fin nB → ℝ) (γ : Fin nC → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : ∀ r, 0 < γ r)
    (hsteps : ∀ i : Fin (nB + nC + k),
      s.steps (e i) =
        if h1 : i.val < nB then β ⟨i.val, h1⟩ • uB
        else if h2 : i.val < nB + nC then γ ⟨i.val - nB, by omega⟩ • uC
        else α ⟨i.val - (nB + nC), by omega⟩ • uA) :
    s.treatProb ≤ 2 / ((nB + nC + k : ℝ) - 1) := by
  by_cases hsmall : min nB nC ≤ 2
  · exact threeRay_generalK_stepList_treatProb_le_symm hk hB hC (Or.inl hsmall)
      s uA uB uC hdet e α β γ hα hβ hγ hsteps
  · have hB2 : 2 ≤ nB := by omega
    have hC2 : 2 ≤ nC := by omega
    have hbig : 4 * k ^ 2 * min nB nC ≤ max nB nC := hregime.resolve_left hsmall
    by_cases hle : nB ≤ nC
    · rw [min_eq_left hle, max_eq_right hle] at hbig
      exact threeRay_generalK_poly_treatProb_le hk hB2 hbig s uA uB uC hdet e α β γ hα hβ hγ hsteps
    · have hlt : nC ≤ nB := by omega
      rw [min_eq_right hlt, max_eq_left hlt] at hbig
      have hdet' : det2 uC uB ≠ 0 := by
        intro h; apply hdet; simp only [det2] at h ⊢; linarith
      let swapBC : Fin (nC + nB + k) ≃ Fin (nB + nC + k) :=
        { toFun := fun i =>
            if h1 : i.val < nC then ⟨nB + i.val, by omega⟩
            else if h2 : i.val < nC + nB then ⟨i.val - nC, by omega⟩
            else ⟨i.val, by omega⟩
          invFun := fun i =>
            if h1 : i.val < nB then ⟨nC + i.val, by omega⟩
            else if h2 : i.val < nB + nC then ⟨i.val - nB, by omega⟩
            else ⟨i.val, by omega⟩
          left_inv := fun i => by
            ext; dsimp
            by_cases h1 : i.val < nC
            · have ha : ¬ nB + i.val < nB := by omega
              have hb : nB + i.val < nB + nC := by omega
              simp [h1, ha, hb]
            · by_cases h2 : i.val < nC + nB
              · have ha : i.val - nC < nB := by omega
                simp [h1, h2, ha]; omega
              · have ha : ¬ i.val < nB := by omega
                have hb : ¬ i.val < nB + nC := by omega
                simp [h1, h2, ha, hb]
          right_inv := fun i => by
            ext; dsimp
            by_cases h1 : i.val < nB
            · have ha : ¬ nC + i.val < nC := by omega
              have hb : nC + i.val < nC + nB := by omega
              simp [h1, ha, hb]
            · by_cases h2 : i.val < nB + nC
              · have ha : i.val - nB < nC := by omega
                simp [h1, h2, ha]; omega
              · have ha : ¬ i.val < nC := by omega
                have hb : ¬ i.val < nC + nB := by omega
                simp [h1, h2, ha, hb] }
      let eCast : Fin (nC + nB + k) ≃ Fin (nB + nC + k) := finCongr (by omega)
      let s' : StepList (nC + nB + k) :=
        { steps := fun i => s.steps (eCast i)
          nonzero := fun i => s.nonzero (eCast i)
          sum_eq_zero := by rw [Equiv.sum_comp eCast s.steps, s.sum_eq_zero] }
      have hprob_eq : s.treatProb = s'.treatProb := by
        have haux : ∀ {n m : ℕ} (h : n = m) (t : StepList n),
            t.treatProb = (StepList.mk (fun i : Fin m => t.steps (finCongr h.symm i))
              (fun i => t.nonzero _)
              (by rw [Equiv.sum_comp (finCongr h.symm) t.steps, t.sum_eq_zero])).treatProb := by
          rintro n _ rfl t; rfl
        exact haux (by omega : nB + nC + k = nC + nB + k) s
      let e' : Equiv.Perm (Fin (nC + nB + k)) := swapBC.trans (e.trans eCast.symm)
      have hsteps' : ∀ i : Fin (nC + nB + k),
          s'.steps (e' i) =
            if h1 : i.val < nC then γ ⟨i.val, h1⟩ • uC
            else if h2 : i.val < nC + nB then β ⟨i.val - nC, by omega⟩ • uB
            else α ⟨i.val - (nC + nB), by omega⟩ • uA := by
        intro i; change s.steps (e (swapBC i)) = _; rw [hsteps (swapBC i)]
        by_cases h1 : i.val < nC
        · have hv : (swapBC i).val = nB + i.val := by simp [swapBC, h1]
          have ha : ¬ (swapBC i).val < nB := by omega
          have hb : (swapBC i).val < nB + nC := by omega
          rw [dite_eq_left h1, dite_eq_right ha, dite_eq_left hb]
          congr 2; ext; dsimp; omega
        · by_cases h2 : i.val < nC + nB
          · have hv : (swapBC i).val = i.val - nC := by simp [swapBC, h1, h2]
            have ha : (swapBC i).val < nB := by omega
            rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left ha]
            congr 2; ext; dsimp; omega
          · have hv : (swapBC i).val = i.val := by simp [swapBC, h1, h2]
            have ha : ¬ (swapBC i).val < nB := by omega
            have hb : ¬ (swapBC i).val < nB + nC := by omega
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right ha, dite_eq_right hb]
            congr 2; ext; dsimp; omega
      have hden : ((nC + nB + k : ℝ) - 1) = ((nB + nC + k : ℝ) - 1) := by ring
      rw [hprob_eq, ← hden]
      exact threeRay_generalK_poly_treatProb_le hk hC2 hbig s' uA uC uB hdet' e'
        α γ β hα hγ hβ hsteps'


end Rwd
