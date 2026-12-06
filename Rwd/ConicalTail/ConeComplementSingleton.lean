/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.ConeComplementCore

/-!
# Unconditional Closed-Form Cone-Complement Core Bound for Small Dust Steps (`L₀ = 1`)

Combines `ConeComplementCore` and `ConeGapComposition` via the exact bijection between
`m`-subsets of `Fin n` and weak compositions `L : Fin (m + 1) → Fin (N + 1)` of `N = n - m`:

1. `card_perm_corePositions_eq`: for every `m`-subset `P ⊆ Fin n`, exactly `m! * (n - m)!`
   permutations `π : Equiv.Perm (Fin n)` satisfy `corePositions H π = P`.
2. `subsetToComp`: explicit injection mapping each `m`-subset `P ⊆ Fin n` to its `(m + 1)`-tuple
   of linear gap lengths `(L_0, ..., L_m)` summing to `N = n - m`.
3. `treatProb_le_coneComplement_singleton`: for ANY `s : StepList n`, core `H ⊆ Fin n` of size
   `m ≥ 4`, `N = n - m ≥ 1`, disjoint flanking sets `B, C ⊆ H` (`y ≥ y₀`, `x > α y` on `B`,
   `x < -α y` on `C`), and narrow-cone dust `Hᶜ` with `0 < -(s.steps a).2 ≤ y₀`: for any `k`
   with `2 * k ≤ min B.card C.card` and any `δ ≥ 0` with `2 * k + 2 ≤ (1 - δ) * (m + 1) * ρ`
   (where `p = (m + 1) / (n + 1)` and `ρ = p * (1 - p)`):
   $$s.\mathrm{treatProb}
     \le (n + 1)(n + 2) \exp\!\left(-\frac{\delta^2 (m + 1) \rho}{2}\right)
       + \left(1 - \frac{2(|B| - 2k)(|C| - 2k)}{m(m - 1)}\right)^k.$$
-/

@[expose] public section

namespace Rwd

namespace ConeComplementSingleton

open StepList ConeGapComposition ConeComplementCore

/-- Exact fiber size: for any `H, P : Finset (Fin n)` with `H.card = m` and `P.card = m`,
the number of permutations `π : Equiv.Perm (Fin n)` with `corePositions H π = P` is
`m! * (n - m)!`. -/
lemma card_perm_corePositions_eq {n m : ℕ} (H P : Finset (Fin n))
    (hH : H.card = m) (hP : P.card = m) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => corePositions H π = P).card =
      m.factorial * (n - m).factorial := by
  let Hc : Finset (Fin n) := Hᶜ
  let Pc : Finset (Fin n) := Pᶜ
  have hHc : Hc.card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, hH]
  have hPc : Pc.card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, hP]
  let e : ((P ≃ H) × (Pc ≃ Hc)) ≃
      {π : Equiv.Perm (Fin n) // corePositions H π = P} :=
    { toFun := fun ⟨f, g⟩ =>
        ⟨Equiv.ofBijective
          (fun i : Fin n =>
            if h : i ∈ P then (f ⟨i, h⟩).val else (g ⟨i, Finset.mem_compl.mpr h⟩).val)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ hEq => by
            by_cases h1 : i₁ ∈ P <;> by_cases h2 : i₂ ∈ P
            · simp only [h1, h2, ↓reduceDIte] at hEq
              exact congrArg Subtype.val (f.injective (Subtype.ext hEq))
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have hmem1 : (f ⟨i₁, h1⟩).val ∈ H := (f ⟨i₁, h1⟩).property
              have hmem2 : (g ⟨i₂, Finset.mem_compl.mpr h2⟩).val ∉ H :=
                Finset.mem_compl.mp (g ⟨i₂, Finset.mem_compl.mpr h2⟩).property
              exact absurd (hEq ▸ hmem1) hmem2
            · simp only [h1, h2, ↓reduceDIte] at hEq
              have hmem2 : (f ⟨i₂, h2⟩).val ∈ H := (f ⟨i₂, h2⟩).property
              have hmem1 : (g ⟨i₁, Finset.mem_compl.mpr h1⟩).val ∉ H :=
                Finset.mem_compl.mp (g ⟨i₁, Finset.mem_compl.mpr h1⟩).property
              exact absurd (hEq.symm ▸ hmem2) hmem1
            · simp only [h1, h2, ↓reduceDIte] at hEq
              exact congrArg Subtype.val (g.injective (Subtype.ext hEq)), rfl⟩),
         by
          ext i
          simp only [corePositions, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.ofBijective_apply]
          by_cases h : i ∈ P
          · simp [h, (f ⟨i, h⟩).property]
          · simp [h, Finset.mem_compl.mp (g ⟨i, Finset.mem_compl.mpr h⟩).property]⟩
      invFun := fun ⟨π, hπ⟩ =>
        (Equiv.ofBijective
          (fun x : P => ⟨π x.val, by
            have hx : x.val ∈ corePositions H π := hπ.symm ▸ x.property
            exact (Finset.mem_filter.mp hx).2⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ h =>
            Subtype.ext (π.injective (congrArg Subtype.val h)),
            by rw [Fintype.card_coe, Fintype.card_coe, hP, hH]⟩),
         Equiv.ofBijective
          (fun x : Pc => ⟨π x.val, Finset.mem_compl.mpr (fun hmem => by
            have hx : x.val ∈ corePositions H π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hπ] at hx
            exact Finset.mem_compl.mp x.property hx)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ h =>
            Subtype.ext (π.injective (congrArg Subtype.val h)),
            by rw [Fintype.card_coe, Fintype.card_coe, hPc, hHc]⟩))
      left_inv := fun ⟨f, g⟩ => by
        apply Prod.ext <;> ext x
        · simp
        · simp [Finset.mem_compl.mp x.property]
      right_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; ext i
        simp only [Equiv.ofBijective_apply]
        by_cases h : i ∈ P <;> simp [h] }
  have hcard_sub : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => corePositions H π = P).card =
      Fintype.card {π : Equiv.Perm (Fin n) // corePositions H π = P} :=
    (Fintype.card_subtype _).symm
  rw [hcard_sub, ← Fintype.card_congr e, Fintype.card_prod]
  have hf1 : Fintype.card (P ≃ H) = m.factorial := by
    have e1 : (P ≃ H) ≃ Equiv.Perm (Fin m) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP]))
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hH]))
    rw [Fintype.card_congr e1, Fintype.card_perm, Fintype.card_fin]
  have hf2 : Fintype.card (Pc ≃ Hc) = (n - m).factorial := by
    have e2 : (Pc ≃ Hc) ≃ Equiv.Perm (Fin (n - m)) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPc]))
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hHc]))
    rw [Fintype.card_congr e2, Fintype.card_perm, Fintype.card_fin]
  rw [hf1, hf2]

/-- Strictly increasing `Fin m → Fin n` jumps by at least `k₂ - k₁` between indices `k₁ ≤ k₂`. -/
private lemma strictMono_fin_add_le {n m : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
    {a b : ℕ} (hab : a ≤ b) (hbm : b < m) :
    (f ⟨a, by omega⟩).val + (b - a) ≤ (f ⟨b, hbm⟩).val := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have hlt : (f ⟨a + d, by omega⟩).val < (f ⟨a + d + 1, by omega⟩).val :=
      hf (Fin.mk_lt_mk.mpr (by omega))
    have hcast : (⟨a + (d + 1), hbm⟩ : Fin m) = ⟨a + d + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hcast]
    omega

/-- Gap-length value at index `r : Fin (m + 1)` for an `m`-subset `P ⊆ Fin n`. -/
def subsetGapVal {n m : ℕ} (hm : 1 ≤ m) (P : Finset (Fin n)) (hP : P.card = m)
    (r : Fin (m + 1)) : ℕ :=
  if hr0 : r.val = 0 then
    (P.orderIsoOfFin hP ⟨0, by omega⟩).val.val
  else if hrm : r.val = m then
    n - 1 - (P.orderIsoOfFin hP ⟨m - 1, by omega⟩).val.val
  else
    (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val -
      (P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val - 1

lemma subsetGapVal_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (P : Finset (Fin n)) (hP : P.card = m) (r : Fin (m + 1)) :
    subsetGapVal hm P hP r < n - m + 1 := by
  let f : Fin m → Fin n := fun j => (P.orderIsoOfFin hP j).val
  have hf : StrictMono f := fun _ _ h => (P.orderIsoOfFin hP).strictMono h
  unfold subsetGapVal
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceDIte]
    have h1 := strictMono_fin_add_le f hf (show 0 ≤ m - 1 by omega) (by omega)
    have hlt := (f ⟨m - 1, by omega⟩).isLt
    change (f ⟨0, by omega⟩).val < n - m + 1
    omega
  · by_cases hrm : r.val = m
    · have hm0 : m ≠ 0 := by omega
      simp only [hrm, hm0, ↓reduceDIte]
      have h1 := strictMono_fin_add_le f hf (show 0 ≤ m - 1 by omega) (by omega)
      change n - 1 - (f ⟨m - 1, by omega⟩).val < n - m + 1
      omega
    · simp only [hr0, hrm, ↓reduceDIte]
      have h1 := strictMono_fin_add_le f hf (show 0 ≤ r.val - 1 by omega) (by omega)
      have h2 := strictMono_fin_add_le f hf (show r.val ≤ m - 1 by omega) (by omega)
      have hlt := (f ⟨m - 1, by omega⟩).isLt
      change (f ⟨r.val, by omega⟩).val - (f ⟨r.val - 1, by omega⟩).val - 1 < n - m + 1
      omega

/-- Map an `m`-subset `P ⊆ Fin n` (`P.card = m`) to its `(m + 1)`-tuple of linear gap lengths
in `Fin (n - m + 1)`. -/
def subsetToComp {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (P : Finset (Fin n)) (hP : P.card = m) : Fin (m + 1) → Fin (n - m + 1) :=
  fun r => ⟨subsetGapVal hm P hP r, subsetGapVal_lt hm hmn P hP r⟩

lemma subsetToComp_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (P : Finset (Fin n)) (hP : P.card = m) :
    (subsetToComp hm hmn P hP ⟨0, by omega⟩).val =
      (P.orderIsoOfFin hP ⟨0, by omega⟩).val.val := by
  simp [subsetToComp, subsetGapVal]

lemma subsetToComp_last {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (P : Finset (Fin n)) (hP : P.card = m) :
    (subsetToComp hm hmn P hP ⟨m, by omega⟩).val =
      n - 1 - (P.orderIsoOfFin hP ⟨m - 1, by omega⟩).val.val := by
  have hm0 : m ≠ 0 := by omega
  simp [subsetToComp, subsetGapVal, hm0]

lemma subsetToComp_mid {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (P : Finset (Fin n)) (hP : P.card = m) {r : Fin (m + 1)} (hr0 : r.val ≠ 0) (hrm : r.val ≠ m) :
    (subsetToComp hm hmn P hP r).val =
      (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val -
        (P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val - 1 := by
  simp [subsetToComp, subsetGapVal, hr0, hrm]

/-- Telescoping sum of `subsetToComp` equals `n - m`. -/
lemma sum_subsetToComp {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (P : Finset (Fin n)) (hP : P.card = m) :
    ∑ r : Fin (m + 1), (subsetToComp hm hmn P hP r).val = n - m := by
  let f : Fin m → Fin n := fun j => (P.orderIsoOfFin hP j).val
  have hf : StrictMono f := fun _ _ h => (P.orderIsoOfFin hP).strictMono h
  have hprefix : ∀ k : ℕ, (hk : k < m) →
      ∑ r ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val ≤ k),
        (subsetToComp hm hmn P hP r).val = (f ⟨k, hk⟩).val - k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hset : (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val ≤ 0) =
          {⟨0, by omega⟩} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_singleton, subsetToComp_zero]
      simp [f]
    | succ k ih =>
      intro hk
      have hset : (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val ≤ k + 1) =
          insert ⟨k + 1, by omega⟩
            ((Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val ≤ k)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k + 1, by omega⟩ : Fin (m + 1)) ∉
          (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val ≤ k) := by
        simp
      rw [hset, Finset.sum_insert hnot, ih (by omega),
        subsetToComp_mid hm hmn P hP (by simp) (by simp; omega)]
      have hlt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val :=
        hf (Fin.mk_lt_mk.mpr (by omega))
      have hge := strictMono_fin_add_le f hf (show 0 ≤ k by omega) (by omega)
      change (f ⟨k + 1, hk⟩).val - (f ⟨k, by omega⟩).val - 1 + ((f ⟨k, by omega⟩).val - k) =
        (f ⟨k + 1, hk⟩).val - (k + 1)
      omega
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert ⟨m, by omega⟩
        ((Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val ≤ m - 1)) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]
    have := r.isLt; omega
  have hnot : (⟨m, by omega⟩ : Fin (m + 1)) ∉
      (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val ≤ m - 1) := by
    simp; omega
  rw [huniv, Finset.sum_insert hnot, hprefix (m - 1) (by omega), subsetToComp_last]
  have hlt := (f ⟨m - 1, by omega⟩).isLt
  have hge := strictMono_fin_add_le f hf (show 0 ≤ m - 1 by omega) (by omega)
  change n - 1 - (f ⟨m - 1, by omega⟩).val + ((f ⟨m - 1, by omega⟩).val - (m - 1)) = n - m
  omega

/-- `subsetToComp` is injective on `m`-subsets of `Fin n`. -/
lemma subsetToComp_injective {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {P₁ P₂ : Finset (Fin n)} (hP₁ : P₁.card = m) (hP₂ : P₂.card = m)
    (hEq : subsetToComp hm hmn P₁ hP₁ = subsetToComp hm hmn P₂ hP₂) : P₁ = P₂ := by
  have hpos : ∀ k : ℕ, (hk : k < m) →
      (P₁.orderIsoOfFin hP₁ ⟨k, hk⟩).val = (P₂.orderIsoOfFin hP₂ ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := congrArg (fun f => (f ⟨0, by omega⟩).val) hEq
      rw [subsetToComp_zero, subsetToComp_zero] at h0
      exact Fin.ext h0
    | succ k ih =>
      intro hk
      have hr := congrArg (fun f => (f ⟨k + 1, by omega⟩).val) hEq
      rw [subsetToComp_mid hm hmn P₁ hP₁ (by simp) (by simp; omega),
          subsetToComp_mid hm hmn P₂ hP₂ (by simp) (by simp; omega)] at hr
      dsimp only at hr
      have hsub : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hsub] at hr
      have hlt1 : (P₁.orderIsoOfFin hP₁ ⟨k, by omega⟩).val.val <
          (P₁.orderIsoOfFin hP₁ ⟨k + 1, hk⟩).val.val :=
        (P₁.orderIsoOfFin hP₁).strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlt2 : (P₂.orderIsoOfFin hP₂ ⟨k, by omega⟩).val.val <
          (P₂.orderIsoOfFin hP₂ ⟨k + 1, hk⟩).val.val :=
        (P₂.orderIsoOfFin hP₂).strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hih : (P₁.orderIsoOfFin hP₁ ⟨k, by omega⟩).val.val =
          (P₂.orderIsoOfFin hP₂ ⟨k, by omega⟩).val.val := congrArg Fin.val (ih (by omega))
      exact Fin.ext (by omega)
  ext x
  constructor
  · intro hx
    let r := (P₁.orderIsoOfFin hP₁).symm ⟨x, hx⟩
    have hx1 : (P₁.orderIsoOfFin hP₁ ⟨r.val, r.isLt⟩).val = x := by simp [r]
    rw [← hx1, hpos r.val r.isLt]
    exact (P₂.orderIsoOfFin hP₂ ⟨r.val, r.isLt⟩).property
  · intro hx
    let r := (P₂.orderIsoOfFin hP₂).symm ⟨x, hx⟩
    have hx2 : (P₂.orderIsoOfFin hP₂ ⟨r.val, r.isLt⟩).val = x := by simp [r]
    rw [← hx2, ← hpos r.val r.isLt]
    exact (P₁.orderIsoOfFin hP₁ ⟨r.val, r.isLt⟩).property

/-- **Unconditional Closed-Form Cone-Complement Core Bound (`L₀ = 1`)**:
When every dust step `a ∉ H` satisfies `0 < -(s.steps a).2 ≤ y₀` and
`|(s.steps a).1| ≤ α * -(s.steps a).2`, every interior singleton gap (`L_r = 1`) is
deterministically a good linear gap, yielding the closed-form bound directly on `s.treatProb`. -/
theorem treatProb_le_coneComplement_singleton {n m k : ℕ} (s : StepList n)
    (H B C : Finset (Fin n)) (hH : H.card = m) (hm : 4 ≤ m) (hmn : m < n) [NeZero m]
    (hBH : B ⊆ H) (hCH : C ⊆ H) (hBC : Disjoint B C)
    (hBk : 2 * k ≤ B.card) (hCk : 2 * k ≤ C.card)
    {α y₀ δ : ℝ} (hα : 0 ≤ α) (hy₀ : 0 < y₀) (hδ : 0 ≤ δ)
    (hB : ∀ x ∈ B, y₀ ≤ (s.steps x).2 ∧ α * (s.steps x).2 < (s.steps x).1)
    (hC : ∀ x ∈ C, y₀ ≤ (s.steps x).2 ∧ (s.steps x).1 < -(α * (s.steps x).2))
    (hcone : ∀ a : Fin n, a ∉ H →
      (s.steps a).2 < 0 ∧ -(s.steps a).2 ≤ y₀ ∧ |(s.steps a).1| ≤ α * -(s.steps a).2)
    (hthresh : (2 * k + 2 : ℝ) ≤
      (1 - δ) * ((m + 1 : ℕ) : ℝ) *
        (((m + 1 : ℕ) : ℝ) / (n + 1 : ℝ) * (1 - ((m + 1 : ℕ) : ℝ) / (n + 1 : ℝ)))) :
    let p : ℝ := ((m + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
    s.treatProb ≤
      (n + 1 : ℝ) * (n + 2 : ℝ) *
        Real.exp (-(δ ^ 2 * (((m + 1 : ℕ) : ℝ) * (p * (1 - p)))) / 2) +
      (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
        ((m * (m - 1) : ℕ) : ℝ)) ^ k := by
  intro p
  have hmain := treatProb_le_coneComplement s H B C hH hm hBH hCH hBC hBk hCk hα hy₀ hB hC
    (fun a ha => ⟨(hcone a ha).1, (hcone a ha).2.2⟩)
  refine hmain.trans (add_le_add ?_ le_rfl)
  set N : ℕ := n - m
  have hN : 1 ≤ N := by omega
  have hn_eq : N + (m + 1) = n + 1 := by omega
  let BadP : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard m).filter fun P =>
      ∃ hP : P.card = m,
        ((Finset.univ.filter fun r : Fin (m + 1) =>
          (subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hP r).val = 1).card) ≤ 2 * k + 2
  have hbad_perm_sub :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (goodLinearGaps s H hH y₀ π).card < 2 * k + 1) ⊆
        BadP.biUnion fun P =>
          Finset.univ.filter fun π : Equiv.Perm (Fin n) => corePositions H π = P := by
    intro π hπ
    have hlt : (goodLinearGaps s H hH y₀ π).card < 2 * k + 1 := (Finset.mem_filter.mp hπ).2
    let P := corePositions H π
    have hP : P.card = m := card_corePositions H hH π
    refine Finset.mem_biUnion.mpr ⟨P, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hP⟩, hP, ?_⟩
    let S1 := Finset.univ.filter fun r : Fin (m + 1) =>
      (subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hP r).val = 1
    let S1_int := S1.filter fun r : Fin (m + 1) => r.val ≠ 0 ∧ r.val ≠ m
    have hS1_le : S1.card ≤ S1_int.card + 2 := by
      have hsub : S1 \ S1_int ⊆ {⟨0, by omega⟩, ⟨m, by omega⟩} := by
        intro r hr
        have hnot := (Finset.mem_sdiff.mp hr).2
        have hmem := (Finset.mem_sdiff.mp hr).1
        simp only [S1_int, Finset.mem_filter, hmem, true_and, not_and_or, not_not] at hnot
        rcases hnot with h0 | hm'
        · exact Finset.mem_insert_self _ _ |> fun h => by
            convert h using 1; exact Fin.ext h0
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hm'))
      have h2 : (S1 \ S1_int).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      have hcard_le : S1_int.card ≤ S1.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hpart : S1_int.card + (S1 \ S1_int).card = S1.card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        change S1_int.card + (S1.card - S1_int.card) = S1.card
        omega
      omega
    have hint_le : S1_int.card ≤ (goodLinearGaps s H hH y₀ π).card := by
      refine Finset.card_le_card_of_injOn
        (fun r : Fin (m + 1) => ⟨r.val - 1, by have := r.isLt; omega⟩) ?_ ?_
      · intro r hr
        have hr_mem := Finset.mem_coe.mp hr
        have hrS1 := (Finset.mem_filter.mp hr_mem).1
        have hr0 : r.val ≠ 0 := (Finset.mem_filter.mp hr_mem).2.1
        have hrm : r.val ≠ m := (Finset.mem_filter.mp hr_mem).2.2
        have hL1 : (subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hP r).val = 1 :=
          (Finset.mem_filter.mp hrS1).2
        rw [subsetToComp_mid (by omega) (by omega) P hP hr0 hrm] at hL1
        have hj_lt : (r.val - 1) + 1 < m := by have := r.isLt; omega
        refine Finset.mem_coe.mpr ((mem_goodLinearGaps_iff s H hH y₀ π _).mpr ⟨hj_lt, ?_, ?_⟩)
        · have hcast1 : (⟨r.val - 1 + 1, hj_lt⟩ : Fin m) = ⟨r.val, by omega⟩ := by
            ext; change r.val - 1 + 1 = r.val; omega
          change (corePos H hH π ⟨r.val - 1, by omega⟩).val + 1 <
            (corePos H hH π ⟨r.val - 1 + 1, hj_lt⟩).val
          rw [hcast1]
          change (P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val + 1 <
            (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val
          omega
        · have hcast1 : (⟨r.val - 1 + 1, hj_lt⟩ : Fin m) = ⟨r.val, by omega⟩ := by
            ext; change r.val - 1 + 1 = r.val; omega
          change -(s.waypoint π (corePos H hH π ⟨r.val - 1 + 1, hj_lt⟩).val -
            s.waypoint π ((corePos H hH π ⟨r.val - 1, by omega⟩).val + 1)).2 ≤ y₀
          rw [hcast1]
          have heq_pos : (corePos H hH π ⟨r.val, by omega⟩).val =
              (corePos H hH π ⟨r.val - 1, by omega⟩).val + 1 + 1 := by
            change (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val =
              (P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val + 1 + 1
            have hlt_ord : (P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val <
                (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val :=
              (P.orderIsoOfFin hP).strictMono (Fin.mk_lt_mk.mpr (by omega))
            omega
          let mid : Fin n := ⟨(corePos H hH π ⟨r.val - 1, by omega⟩).val + 1, by
            have := (corePos H hH π ⟨r.val, by omega⟩).isLt; omega⟩
          rw [heq_pos, s.waypoint_succ_sub π mid]
          have hmid_notH : π mid ∉ H :=
            notMem_H_between_corePos H hH π (j := ⟨r.val - 1, by omega⟩) hj_lt
              (by dsimp only [mid]; omega)
              (by dsimp only [mid]; rw [hcast1]; omega)
          exact (hcone (π mid) hmid_notH).2.1
      · intro r₁ hr₁ r₂ hr₂ hEq
        have hr1_0 : r₁.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2.1
        have hr2_0 : r₂.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2.1
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        exact Fin.ext (by omega)
    change S1.card ≤ 2 * k + 2
    omega
  have hcard_bad_perm :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card ≤
        BadP.card * (m.factorial * N.factorial) := by
    calc (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card
        ≤ (BadP.biUnion fun P =>
            Finset.univ.filter fun π : Equiv.Perm (Fin n) => corePositions H π = P).card :=
          Finset.card_le_card hbad_perm_sub
      _ ≤ ∑ P ∈ BadP,
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) => corePositions H π = P).card :=
          Finset.card_biUnion_le
      _ = ∑ _P ∈ BadP, (m.factorial * N.factorial) := by
          refine Finset.sum_congr rfl fun P hP => ?_
          have hPcard : P.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
          exact card_perm_corePositions_eq H P hH hPcard
      _ = BadP.card * (m.factorial * N.factorial) := by simp
  have hcomp_bound := card_weakComp_smallGaps_le (m := m + 1) (N := N) (L₀ := 1) (by omega) hN hδ
  have hρ_eq :
      (∑ ℓ ∈ Finset.Icc 1 1,
        (((m + 1 : ℕ) : ℝ) / (N + (m + 1 : ℕ) : ℝ)) *
          (1 - ((m + 1 : ℕ) : ℝ) / (N + (m + 1 : ℕ) : ℝ)) ^ ℓ) =
        p * (1 - p) := by
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, p]
    have hcast : (N + ((m + 1 : ℕ) : ℝ)) = (n + 1 : ℝ) := by
      have : (N + (m + 1) : ℕ) = n + 1 := hn_eq
      exact_mod_cast this
    rw [hcast]
  have hBadP_le_comp :
      BadP.card ≤
        (Finset.univ.filter fun L : Fin (m + 1) → Fin (N + 1) =>
          (∑ j : Fin (m + 1), (L j).val) = N ∧
          (((Finset.univ.filter fun j : Fin (m + 1) => 1 ≤ (L j).val ∧ (L j).val ≤ 1).card : ℝ) ≤
            (1 - δ) * ((m + 1 : ℕ) : ℝ) * (p * (1 - p)))).card := by
    let fComp : Finset (Fin n) → (Fin (m + 1) → Fin (N + 1)) := fun P =>
      if h : P.card = m then subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P h
      else fun _ => ⟨0, by omega⟩
    refine Finset.card_le_card_of_injOn fComp ?_ ?_
    · intro P hP
      obtain ⟨hPpow, hPcard, hPcnt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hP)
      have hfP : fComp P = subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hPcard := by
        simp only [fComp, hPcard, ↓reduceDIte]
      rw [hfP]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        sum_subsetToComp (by omega) (by omega) P hPcard, ?_⟩)
      have hfilt_eq :
          (Finset.univ.filter fun j : Fin (m + 1) =>
              1 ≤ (subsetToComp (by omega) (by omega) P hPcard j).val ∧
              (subsetToComp (by omega) (by omega) P hPcard j).val ≤ 1) =
            Finset.univ.filter fun j : Fin (m + 1) =>
              (subsetToComp (by omega) (by omega) P hPcard j).val = 1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt_eq]
      have hPcntR :
          ((Finset.univ.filter fun r : Fin (m + 1) =>
            (subsetToComp (by omega) (by omega) P hPcard r).val = 1).card : ℝ) ≤
              (2 * k + 2 : ℝ) := by exact_mod_cast hPcnt
      exact hPcntR.trans hthresh
    · intro P₁ hP₁ P₂ hP₂ hEq
      have hP₁c : P₁.card = m :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hP₁)).1).2
      have hP₂c : P₂.card = m :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hP₂)).1).2
      simp only [fComp, hP₁c, hP₂c, ↓reduceDIte] at hEq
      exact subsetToComp_injective (by omega) (by omega) hP₁c hP₂c hEq
  have hchoose_fact : (n.choose m : ℝ) * ((m.factorial * N.factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) := by
    have hN' : n.choose m * (m.factorial * (n - m).factorial) = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
      linarith
    exact_mod_cast hN'
  have hsub_choose : N + (m + 1) - 1 = n := by omega
  have hsub_m : m + 1 - 1 = m := by omega
  have hcast_n1 : (N + ((m + 1 : ℕ) : ℝ)) = (n + 1 : ℝ) := by
    have : (N + (m + 1) : ℕ) = n + 1 := hn_eq
    exact_mod_cast this
  dsimp only at hcomp_bound
  rw [hρ_eq, hsub_choose, hsub_m, hcast_n1] at hcomp_bound
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hn_pos]
  calc ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card : ℝ)
      ≤ (BadP.card : ℝ) * ((m.factorial * N.factorial : ℕ) : ℝ) := by exact_mod_cast hcard_bad_perm
    _ ≤ ((n + 1 : ℝ) * (n + 1 + 1 : ℝ) * ((n.choose m : ℕ) : ℝ) *
          Real.exp (-(δ ^ 2 * (((m + 1 : ℕ) : ℝ) * (p * (1 - p)))) / 2)) *
          ((m.factorial * N.factorial : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact (Nat.cast_le.mpr hBadP_le_comp).trans hcomp_bound
    _ = (n + 1 : ℝ) * (n + 2 : ℝ) *
          Real.exp (-(δ ^ 2 * (((m + 1 : ℕ) : ℝ) * (p * (1 - p)))) / 2) *
          ((n.choose m : ℝ) * ((m.factorial * N.factorial : ℕ) : ℝ)) := by ring
    _ = (n + 1 : ℝ) * (n + 2 : ℝ) *
          Real.exp (-(δ ^ 2 * (((m + 1 : ℕ) : ℝ) * (p * (1 - p)))) / 2) *
          (n.factorial : ℝ) := by rw [hchoose_fact]

end ConeComplementSingleton

end Rwd
