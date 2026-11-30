/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.CyclicMaxima

/-!
# Sharp spacing bound for cyclic shifts of a permuted real list

The maximum includes both the empty and full prefix. No zero-sum hypothesis
or distinctness hypothesis is needed. The integer lift connects finite prefix
sums to strict maxima on periodic windows.
-/

@[expose] public section

namespace Rwd

/-- The finite cyclic-shift formula is the difference of two lifted heights. -/
lemma prefixSum_shift_eq_periodicHeight {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (τ : Equiv.Perm (Fin m)) (r : Fin m) (j : ℕ) (hj : j ≤ m) :
    prefixSum z (τ * Equiv.addRight r) j =
      periodicHeight m (prefixSum z τ) (∑ i : Fin m, z (τ i)) (r.val + j) -
      periodicHeight m (prefixSum z τ) (∑ i : Fin m, z (τ i)) r.val := by
  have hm : 0 < m := NeZero.pos m
  rw [prefixSum_shift z τ r j hj]
  rw [periodicHeight_nat_lt r.isLt]
  have hseg := periodicHeight_nat_segment hm (show r.val + j < 2 * m by omega)
    (prefixSum z τ) (∑ i : Fin m, z (τ i)) (prefixSum_zero z τ) (prefixSum_self z τ)
  rw [Nat.cast_add] at hseg
  rw [hseg]
  split_ifs <;> rfl

/-- A strict maximum of the shifted finite word is a strict maximum of its lifted window. -/
lemma isWindowPeak_of_shifted_prefix_max {m k : ℕ} [NeZero m] (hk : k ≤ m)
    (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (r : Fin m)
    (hmax : ∀ j : ℕ, j ≤ m → j ≠ k →
      prefixSum z (τ * Equiv.addRight r) j < prefixSum z (τ * Equiv.addRight r) k) :
    IsWindowPeak m k
      (periodicHeight m (prefixSum z τ) (∑ i : Fin m, z (τ i))) (r.val + k) := by
  intro t ht₁ ht₂ htq
  let j := (t - (r.val : ℤ)).toNat
  have hj : j ≤ m := by dsimp [j]; omega
  have hjeq : (j : ℤ) + r.val = t := by dsimp [j]; omega
  have hjne : j ≠ k := by omega
  have h := hmax j hj hjne
  rw [prefixSum_shift_eq_periodicHeight z τ r j hj,
    prefixSum_shift_eq_periodicHeight z τ r k hk] at h
  have hcast : (r.val : ℤ) + j = t := by omega
  rw [hcast] at h
  linarith

/-- At most `floor(m/(1+min(k,m-k)))` cyclic shifts have their unique maximum at `k`. -/
theorem card_cyclic_prefix_max_mul_le {m k : ℕ} [NeZero m] (hk : k < m)
    (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun r : Fin m ↦ ∀ j : ℕ, j ≤ m → j ≠ k →
      prefixSum z (τ * Equiv.addRight r) j <
        prefixSum z (τ * Equiv.addRight r) k).card * (min k (m - k) + 1) ≤ m := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun r ↦ ∀ j : ℕ, j ≤ m → j ≠ k →
    prefixSum z (τ * Equiv.addRight r) j < prefixSum z (τ * Equiv.addRight r) k
  let f : Fin m → Fin m := fun r ↦ r + (⟨k, hk⟩ : Fin m)
  have hf : Function.Injective f := fun a b h ↦ add_right_cancel h
  have himage : ∀ q ∈ S.image f, IsWindowPeak m k
      (periodicHeight m (prefixSum z τ) (∑ i : Fin m, z (τ i))) q.val := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    have hp := isWindowPeak_of_shifted_prefix_max hk.le z τ r (Finset.mem_filter.mp hr).2
    have hv : (f r).val = (r.val + k) % m := by
      dsimp [f]
      rw [Fin.val_add]
    rw [hv]
    by_cases h : r.val + k < m
    · simpa only [Nat.mod_eq_of_lt h, Nat.cast_add] using hp
    · have heq : (r.val + k) % m = r.val + k - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [heq]
      have hp' := (isWindowPeak_add_period (k := k)
        (periodicHeight_add (NeZero.pos m) (prefixSum z τ) (∑ i : Fin m, z (τ i)))
        (((r.val + k - m : ℕ) : ℤ))).mp
      apply hp'
      have he : ((r.val + k - m : ℕ) : ℤ) + m = (r.val : ℤ) + k := by omega
      rwa [he]
  have hc := card_windowPeaks_mul_le (NeZero.pos m) hk
    (periodicHeight m (prefixSum z τ) (∑ i : Fin m, z (τ i))) _
    (periodicHeight_add (NeZero.pos m) _ _) (S.image f) himage
  rw [Finset.card_image_of_injective S hf] at hc
  exact hc

open Classical in
/-- Double counting cyclic roots transfers any uniform root bound to all permutations. -/
lemma card_permutations_le_of_cyclic_bound {m B : ℕ} [NeZero m]
    (P : Equiv.Perm (Fin m) → Prop)
    (hP : ∀ τ : Equiv.Perm (Fin m),
      (Finset.univ.filter fun r : Fin m ↦ P (τ * Equiv.addRight r)).card ≤ B) :
    m * Nat.card {τ : Equiv.Perm (Fin m) // P τ} ≤ B * Nat.factorial m := by
  classical
  have hdouble :
      m * Nat.card {τ : Equiv.Perm (Fin m) // P τ} =
        ∑ τ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m ↦ P (τ * Equiv.addRight r)).card := by
    have hsum :
        (∑ τ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun r : Fin m ↦ P (τ * Equiv.addRight r)).card) =
        ∑ r : Fin m, ∑ τ : Equiv.Perm (Fin m),
          if P (τ * Equiv.addRight r) then 1 else 0 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsum]
    have hinner : ∀ r : Fin m,
        (∑ τ : Equiv.Perm (Fin m), if P (τ * Equiv.addRight r) then 1 else 0) =
          Nat.card {τ : Equiv.Perm (Fin m) // P τ} := by
      intro r
      have hcomp := Equiv.sum_comp (Equiv.mulRight (Equiv.addRight r))
        (fun τ : Equiv.Perm (Fin m) ↦ if P τ then 1 else 0)
      change (∑ τ : Equiv.Perm (Fin m),
        if P ((Equiv.mulRight (Equiv.addRight r)) τ) then 1 else 0) = _
      rw [hcomp, ← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hdouble]
  calc
    _ ≤ ∑ _τ : Equiv.Perm (Fin m), B := Finset.sum_le_sum fun τ _ ↦ hP τ
    _ = B * Nat.factorial m := by simp [Fintype.card_perm, Nat.mul_comm]

/-- The exact spacing ceiling for strict maxima at a specified interior time. -/
theorem card_prefix_max_spacing_le {m k : ℕ} [NeZero m] (hk : k < m)
    (z : Fin m → ℝ) :
    m * Nat.card {τ : Equiv.Perm (Fin m) // ∀ j : ℕ, j ≤ m → j ≠ k →
      prefixSum z τ j < prefixSum z τ k} ≤
      (m / (min k (m - k) + 1)) * Nat.factorial m := by
  classical
  apply card_permutations_le_of_cyclic_bound
  intro τ
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  convert card_cyclic_prefix_max_mul_le hk z τ using 1
  congr 1
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- In a zero-sum cycle, any shifted prefix height is the difference of two cyclic heights. -/
lemma prefixSum_shift_zero {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) (r j : Fin m) :
    prefixSum z (τ * Equiv.addRight r) j.val =
      prefixSum z τ (j + r).val - prefixSum z τ r.val := by
  have hT : ∑ i : Fin m, z (τ i) = 0 := (Equiv.sum_comp τ z).trans hz
  have h := prefixSum_shift_eq_periodicHeight z τ r j.val j.isLt.le
  rw [hT] at h
  have hadd : ((r.val : ℤ) + j.val) = ((r.val + j.val : ℕ) : ℤ) := by omega
  rw [hadd, periodicHeight_zero_nat, periodicHeight_zero_nat] at h
  rw [Nat.mod_eq_of_lt r.isLt, Nat.add_comm r.val j.val] at h
  simpa only [Fin.val_add] using h

/-- A negative cyclic root is exactly the unique maximum among the distinct cyclic vertices. -/
lemma negative_root_iff_strict_max {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) (r : Fin m) :
    (∀ j : ℕ, 0 < j → j < m → prefixSum z (τ * Equiv.addRight r) j < 0) ↔
      (∀ a : Fin m, a ≠ r → prefixSum z τ a.val < prefixSum z τ r.val) := by
  constructor
  · intro h a har
    let j : Fin m := a - r
    have hjne : j ≠ 0 := by
      intro heq
      have : a = r := sub_eq_zero.mp heq
      exact har this
    have hjpos : 0 < j.val := by
      have : j.val ≠ 0 := fun heq ↦ hjne (Fin.ext heq)
      omega
    have hlt := h j.val hjpos j.isLt
    rw [prefixSum_shift_zero z hz τ r j, sub_add_cancel] at hlt
    linarith
  · intro h j hj0 hjm
    let a : Fin m := ⟨j, hjm⟩ + r
    have har : a ≠ r := by
      intro heq
      have hadd : (⟨j, hjm⟩ : Fin m) + r = 0 + r := by
        simpa only [a, zero_add] using heq
      have hzero : (⟨j, hjm⟩ : Fin m) = 0 := add_right_cancel hadd
      have hv := congrArg Fin.val hzero
      simp only [Fin.val_zero] at hv
      omega
    have hlt := h a har
    have hshift := prefixSum_shift_zero z hz τ r (⟨j, hjm⟩ : Fin m)
    dsimp only at hshift
    rw [hshift]
    linarith

/-- Two negative roots of the same zero-sum cycle are equal, without a genericity assumption. -/
lemma negative_cyclic_root_unique {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) (a b : Fin m)
    (ha : ∀ j : ℕ, 0 < j → j < m → prefixSum z (τ * Equiv.addRight a) j < 0)
    (hb : ∀ j : ℕ, 0 < j → j < m → prefixSum z (τ * Equiv.addRight b) j < 0) : a = b := by
  by_contra hab
  have hA := (negative_root_iff_strict_max z hz τ a).mp ha
  have hB := (negative_root_iff_strict_max z hz τ b).mp hb
  have h₁ := hA b (Ne.symm hab)
  have h₂ := hB a hab
  linarith

open Classical in
/-- A zero-sum cyclic word has at most one root with all proper heights strictly negative. -/
theorem card_negative_cyclic_roots_le_one {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun r : Fin m ↦ ∀ j : ℕ, 0 < j → j < m →
      prefixSum z (τ * Equiv.addRight r) j < 0).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  exact negative_cyclic_root_unique z hz τ a b
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

open Classical in
/-- Distinct cyclic vertex heights give exactly one negative root; ties require no choice rule. -/
theorem card_negative_cyclic_roots_eq_one {m : ℕ} [NeZero m] (z : Fin m → ℝ)
    (hz : ∑ i : Fin m, z i = 0) (τ : Equiv.Perm (Fin m))
    (hdist : Function.Injective (fun a : Fin m ↦ prefixSum z τ a.val)) :
    (Finset.univ.filter fun r : Fin m ↦ ∀ j : ℕ, 0 < j → j < m →
      prefixSum z (τ * Equiv.addRight r) j < 0).card = 1 := by
  classical
  apply Nat.le_antisymm (card_negative_cyclic_roots_le_one z hz τ)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun a : Fin m ↦ prefixSum z τ a.val) hne
  apply Finset.one_le_card.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩⟩
  apply (negative_root_iff_strict_max z hz τ r).mpr
  intro a har
  exact lt_of_le_of_ne (hmax a (Finset.mem_univ _)) (fun heq ↦ har (hdist heq))

open Classical in
/-- Two fixed zero-sum cycles admit at most one ordered pair of strictly negative roots. -/
theorem card_two_arc_negative_roots_le_one {k l : ℕ} [NeZero k] [NeZero l]
    (z : Fin k → ℝ) (u : Fin l → ℝ) (hz : ∑ i : Fin k, z i = 0)
    (hu : ∑ i : Fin l, u i = 0) (τ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin l)) :
    (Finset.univ.filter fun r : Fin k × Fin l ↦
      (∀ j : ℕ, 0 < j → j < k → prefixSum z (τ * Equiv.addRight r.1) j < 0) ∧
      (∀ j : ℕ, 0 < j → j < l → prefixSum u (σ * Equiv.addRight r.2) j < 0)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨ha₁, ha₂⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := (Finset.mem_filter.mp hb).2
  exact Prod.ext (negative_cyclic_root_unique z hz τ a.1 b.1 ha₁ hb₁)
    (negative_cyclic_root_unique u hu σ a.2 b.2 ha₂ hb₂)

open Classical in
/-- The uniform independent-root probability is at most `1/(k*l)`, including singleton arcs. -/
theorem two_arc_negative_root_fraction_le {k l : ℕ} [NeZero k] [NeZero l]
    (z : Fin k → ℝ) (u : Fin l → ℝ) (hz : ∑ i : Fin k, z i = 0)
    (hu : ∑ i : Fin l, u i = 0) (τ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin l)) :
    ((Finset.univ.filter fun r : Fin k × Fin l ↦
      (∀ j : ℕ, 0 < j → j < k → prefixSum z (τ * Equiv.addRight r.1) j < 0) ∧
      (∀ j : ℕ, 0 < j → j < l → prefixSum u (σ * Equiv.addRight r.2) j < 0)).card : ℝ) /
        ((k : ℝ) * l) ≤ 1 / ((k : ℝ) * l) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_two_arc_negative_roots_le_one z u hz hu τ σ

end Rwd
