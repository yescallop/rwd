/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Basic

/-!
# Zero-Log Universal 1D Ballot Bound (Exchangeable Swap + Raney Cyclic Shift)

This module proves the **Zero-Log Universal 1D Ballot Bound** used in the `TwoThirds`
two-sided persistence proof:

Given any real weight vector `w : Fin K → ℝ` with total sum `S = ∑ i, w i` satisfying
`S ≤ m` and a subset `D : Finset (Fin K)` of size `R = D.card` on which every
element satisfies `w i ≤ -m`, the number of permutations `σ : Equiv.Perm (Fin K)` whose proper
prefix sums are all strictly positive (`∀ t, 1 ≤ t → t ≤ K → 0 < ∑_{r < t} w (σ r)`) is at most
`K! / (R + 1)`:
$$(R + 1) \cdot |\{\sigma \in S_K : \forall 1 \le t \le K,\; \sum_{r < t} w(\sigma(r)) > 0\}|
  \le K!.$$

The proof augments `w` with a dummy `(K + 1)`-th element of weight `-S` (making the total sum
exact zero), injects `Good_K × (D ∪ {dummy})` into strictly positive zero-sum `(K + 1)`-walks by
swapping `dummy` with any `d ∈ D` (which only increases prefix sums since `-S ≥ -m ≥ w d`), and
applies 3-line cyclic-shift disjointness (Raney's Lemma) on `Equiv.Perm (Fin (K + 1))`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Prefix Sums and Cyclic-Shift Disjointness (Raney's Lemma) -/

/-- Prefix sum `∑_{r < t} w (τ r)` of a permuted weight vector `w : Fin n → ℝ`. -/
def ballotPrefixSum {n : ℕ} (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (t : ℕ) : ℝ :=
  ∑ r : Fin n with r.val < t, w (τ r)

/-- All proper prefix sums (`1 ≤ t < n`) of `w ∘ τ` are strictly positive. -/
def IsStrictPosWalk {n : ℕ} (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t < n → 0 < ballotPrefixSum w τ t

private lemma ballotPrefixSum_add_tail {n : ℕ} (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (a : ℕ) :
    ballotPrefixSum w τ a +
      ∑ r : Fin n with a ≤ r.val, w (τ r) = ∑ i : Fin n, w i := by
  unfold ballotPrefixSum
  have hpart : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter fun r : Fin n => r.val < a) ∪
      (Finset.univ.filter fun r : Fin n => a ≤ r.val) := by
    ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun r : Fin n => r.val < a)
      (Finset.univ.filter fun r : Fin n => a ≤ r.val) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hsum : ∑ r : Fin n, w (τ r) = ∑ i : Fin n, w i :=
    Equiv.sum_comp τ w
  rw [← hsum, ← Finset.sum_union hdisj, ← hpart]

private lemma ballotPrefixSum_addRight_complement {n : ℕ} [NeZero n] (w : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (hzero : ∑ i : Fin n, w i = 0)
    (a : Fin n) :
    ballotPrefixSum w (τ * Equiv.addRight a) (n - a.val) = -ballotPrefixSum w τ a.val := by
  have hcomp := ballotPrefixSum_add_tail w τ a.val
  rw [hzero] at hcomp
  suffices h : ballotPrefixSum w (τ * Equiv.addRight a) (n - a.val) =
      ∑ r : Fin n with a.val ≤ r.val, w (τ r) by linarith
  unfold ballotPrefixSum
  refine Finset.sum_bij (fun r _ => r + a) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro r₁ _ r₂ _ h
    exact add_right_cancel h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨⟨s.val - a.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · apply Fin.ext
      rw [Fin.val_add]
      have hlt : s.val - a.val + a.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  · intro r _
    rfl

open Classical in
/-- **Raney Cyclic-Shift Bound**: for any zero-sum weight vector `w : Fin (K + 1) → ℝ`,
`(K + 1) * |{τ ∈ S_{K+1} : IsStrictPosWalk w τ}| ≤ (K + 1)!`, i.e.,
`|{τ ∈ S_{K+1} : IsStrictPosWalk w τ}| ≤ K!`. -/
theorem card_isStrictPosWalk_le_factorial {K : ℕ} (w : Fin (K + 1) → ℝ)
    (hzero : ∑ i : Fin (K + 1), w i = 0) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin (K + 1)) => IsStrictPosWalk w τ).card ≤
      Nat.factorial K := by
  let Good := Finset.univ.filter fun τ : Equiv.Perm (Fin (K + 1)) => IsStrictPosWalk w τ
  let f : Equiv.Perm (Fin (K + 1)) × Fin (K + 1) → Equiv.Perm (Fin (K + 1)) :=
    fun p => p.1 * Equiv.addRight p.2
  have hinj : Set.InjOn f ((Good ×ˢ (Finset.univ : Finset (Fin (K + 1)))) : Finset _) := by
    rintro ⟨τ₁, a₁⟩ h1 ⟨τ₂, a₂⟩ h2 heq
    have hG1 : IsStrictPosWalk w τ₁ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1).2
    have hG2 : IsStrictPosWalk w τ₂ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1).2
    dsimp only [f] at heq
    have hrel : τ₂ = τ₁ * Equiv.addRight (a₁ - a₂) := by
      have h1' : τ₂ * Equiv.addRight a₂ * (Equiv.addRight a₂)⁻¹ =
          τ₁ * Equiv.addRight a₁ * (Equiv.addRight a₂)⁻¹ := by rw [← heq]
      rw [mul_inv_cancel_right] at h1'
      rw [h1', mul_assoc]
      congr 1
      apply Equiv.ext
      intro x
      have hinv : ((Equiv.addRight a₂)⁻¹ : Equiv.Perm (Fin (K + 1))) x = x - a₂ := by
        apply (Equiv.addRight a₂).injective
        change ((Equiv.addRight a₂ * (Equiv.addRight a₂)⁻¹) x) = (x - a₂) + a₂
        rw [mul_inv_cancel, Equiv.Perm.one_apply, sub_add_cancel]
      change ((((Equiv.addRight a₂)⁻¹ : Equiv.Perm (Fin (K + 1))) x) + a₁) = x + (a₁ - a₂)
      rw [hinv]
      abel
    by_cases hda : a₁ - a₂ = 0
    · have ha : a₁ = a₂ := sub_eq_zero.mp hda
      subst ha
      have hτ : τ₁ = τ₂ := mul_right_cancel heq
      exact Prod.ext hτ rfl
    · let d : Fin (K + 1) := a₁ - a₂
      have hd0 : 0 < d.val := Nat.pos_of_ne_zero fun h => hda (Fin.ext h)
      have hpos1 : 0 < ballotPrefixSum w τ₁ d.val := hG1 d.val hd0 d.isLt
      have hcomp := ballotPrefixSum_addRight_complement w τ₁ hzero d
      rw [← hrel] at hcomp
      have hpos2 : 0 < ballotPrefixSum w τ₂ (K + 1 - d.val) :=
        hG2 (K + 1 - d.val) (by omega) (by omega)
      linarith
  have hcard : (Good ×ˢ (Finset.univ : Finset (Fin (K + 1)))).card ≤
      (Finset.univ : Finset (Equiv.Perm (Fin (K + 1)))).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ] at hcard
  have hmul : (K + 1) * Good.card ≤ (K + 1) * Nat.factorial K := by linarith
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos K)

/-! ### Section 2: Zero-Log Universal 1D Ballot Bound -/

/-- Extend a permutation `σ : Equiv.Perm (Fin K)` to `Fin (K + 1)` fixing `Fin.last K`. -/
def extendLast {K : ℕ} (σ : Equiv.Perm (Fin K)) : Equiv.Perm (Fin (K + 1)) where
  toFun := Fin.lastCases (Fin.last K) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last K) (fun i => (σ.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp

@[simp]
private lemma extendLast_castSucc {K : ℕ} (σ : Equiv.Perm (Fin K)) (i : Fin K) :
    extendLast σ i.castSucc = (σ i).castSucc := by
  simp [extendLast]

@[simp]
private lemma extendLast_last {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    extendLast σ (Fin.last K) = Fin.last K := by
  simp [extendLast]

private lemma extendLast_injective {K : ℕ} : Function.Injective (extendLast (K := K)) := by
  intro σ₁ σ₂ h
  ext i
  have h1 := congrArg (fun τ : Equiv.Perm (Fin (K + 1)) => (τ i.castSucc).val) h
  simpa using h1

open Classical in
/-- **Zero-Log Universal 1D Ballot Bound (Lemma 3a)**:
for any real weights `w : Fin K → ℝ` with `∑ i, w i ≤ m` and any subset
`D : Finset (Fin K)` on which `∀ i ∈ D, w i ≤ -m`,
`(D.card + 1) * |{σ ∈ S_K : ∀ 1 ≤ t ≤ K, 0 < ∑_{r < t} w (σ r)}| ≤ K!`. -/
theorem card_strictPosPrefix_le_factorial_div {K : ℕ} (w : Fin K → ℝ) (D : Finset (Fin K))
    {m : ℝ} (hSm : ∑ i : Fin K, w i ≤ m) (hD : ∀ i ∈ D, w i ≤ -m) :
    (D.card + 1) *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin K) =>
        ∀ t : ℕ, 1 ≤ t → t ≤ K → 0 < ballotPrefixSum w σ t).card ≤
      Nat.factorial K := by
  let S : ℝ := ∑ i : Fin K, w i
  let w' : Fin (K + 1) → ℝ := Fin.lastCases (-S) w
  have hw'_cast : ∀ i : Fin K, w' i.castSucc = w i := fun i => Fin.lastCases_castSucc i
  have hw'_last : w' (Fin.last K) = -S := Fin.lastCases_last
  have hzero : ∑ i : Fin (K + 1), w' i = 0 := by
    rw [Fin.sum_univ_castSucc, hw'_last]
    have hsum : ∑ i : Fin K, w' i.castSucc = S := by
      dsimp only [S]
      exact Finset.sum_congr rfl fun i _ => hw'_cast i
    linarith
  let GoodK := Finset.univ.filter fun σ : Equiv.Perm (Fin K) =>
    ∀ t : ℕ, 1 ≤ t → t ≤ K → 0 < ballotPrefixSum w σ t
  let D' : Finset (Fin (K + 1)) := insert (Fin.last K) (D.map Fin.castSuccEmb)
  have hD'_card : D'.card = D.card + 1 := by
    have hnot : Fin.last K ∉ D.map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  have hw'_le : ∀ d ∈ D', w' d ≤ w' (Fin.last K) := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hmap
    · exact le_rfl
    · rcases Finset.mem_map.mp hmap with ⟨i, hiD, rfl⟩
      rw [Fin.castSuccEmb_apply, hw'_cast, hw'_last]
      have hdi := hD i hiD
      dsimp only [S] at *
      linarith
  let GoodK1 := Finset.univ.filter fun τ : Equiv.Perm (Fin (K + 1)) => IsStrictPosWalk w' τ
  let Φ : Equiv.Perm (Fin K) × Fin (K + 1) → Equiv.Perm (Fin (K + 1)) :=
    fun p => Equiv.swap (Fin.last K) p.2 * extendLast p.1
  have hmaps : Set.MapsTo Φ ((GoodK ×ˢ D') : Finset _) GoodK1 := by
    rintro ⟨σ, d⟩ hmem
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hmem) with ⟨hσ, hd⟩
    have hσ_pos : ∀ t : ℕ, 1 ≤ t → t ≤ K → 0 < ballotPrefixSum w σ t :=
      (Finset.mem_filter.mp hσ).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    intro t ht1 htlt
    have htK : t ≤ K := by omega
    have hbase : 0 < ballotPrefixSum w σ t := hσ_pos t ht1 htK
    have hle : ballotPrefixSum w σ t ≤ ballotPrefixSum w' (Φ (σ, d)) t := by
      unfold ballotPrefixSum
      have heq_sum :
          ∑ r : Fin K with r.val < t, w (σ r) =
            ∑ r : Fin (K + 1) with r.val < t, w' (extendLast σ r) := by
        refine Finset.sum_bij (fun r _ => r.castSucc) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact hr
        · intro r₁ _ r₂ _ h
          exact Fin.castSucc_inj.mp h
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨⟨s.val, by omega⟩, ?_, by apply Fin.ext; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hs
        · intro r _
          rw [extendLast_castSucc, hw'_cast]
      rw [heq_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hne_last : r ≠ Fin.last K := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        intro h; rw [h, Fin.val_last] at hr; omega
      have hval_ne : extendLast σ r ≠ Fin.last K := by
        intro h
        exact hne_last ((extendLast σ).injective (h.trans (extendLast_last σ).symm))
      dsimp only [Φ]
      rw [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hval_d : extendLast σ r = d
      · rw [hval_d, Equiv.swap_apply_right]
        exact hw'_le d hd
      · rw [Equiv.swap_apply_of_ne_of_ne hval_ne hval_d]
    linarith
  have hinj : Set.InjOn Φ ((GoodK ×ˢ D') : Finset _) := by
    rintro ⟨σ₁, d₁⟩ _ ⟨σ₂, d₂⟩ _ heq
    dsimp only [Φ] at heq
    have hd_eq : d₁ = d₂ := by
      have h1 := congrArg (fun τ : Equiv.Perm (Fin (K + 1)) => τ (Fin.last K)) heq
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, extendLast_last,
        Equiv.swap_apply_left] at h1
      exact h1
    subst hd_eq
    have hσ_eq : σ₁ = σ₂ := extendLast_injective (mul_left_cancel heq)
    exact Prod.ext hσ_eq rfl
  have hcard : (GoodK ×ˢ D').card ≤ GoodK1.card :=
    Finset.card_le_card_of_injOn Φ hmaps hinj
  rw [Finset.card_product, hD'_card, mul_comm] at hcard
  exact le_trans hcard (card_isStrictPosWalk_le_factorial w' hzero)

end Rwd
