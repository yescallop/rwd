/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Certificates

/-!
# Spacing of strict maxima in translated windows

A strict peak in a window of length `m` excludes every other such peak within
`min k (m - k)` integer positions. For a quasi-periodic height function this
gives the sharp spacing bound on one period, including nonzero total drift.
-/

@[expose] public section

namespace Rwd

/-! ### Finite prefix sums and cyclic shifts -/

/-- Partial sum `∑_{i < j} z (τ i)` for a permutation `τ : Equiv.Perm (Fin m)`. -/
def prefixSum {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (j : ℕ) : ℝ :=
  ∑ i : Fin m with i.val < j, z (τ i)

lemma prefixSum_zero {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    prefixSum z τ 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_self {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    prefixSum z τ m = ∑ i : Fin m, z (τ i) := by
  unfold prefixSum
  congr 1
  ext i
  simp

lemma prefixSum_succ {m : ℕ} (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m))
    {j : ℕ} (hj : j < m) :
    prefixSum z τ (j + 1) = prefixSum z τ j + z (τ ⟨j, hj⟩) := by
  unfold prefixSum
  have hset : (Finset.univ.filter fun i : Fin m => i.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin m => i.val < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨j, hj⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.val < j) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

/-- Cyclic-shift formula for `prefixSum`: shifting `τ` by `Equiv.addRight r` shifts prefix sums
modulo `m` (picking up the total sum `∑ i, z (τ i)` when wrapping past `m`). -/
lemma prefixSum_shift {m : ℕ} [NeZero m] (z : Fin m → ℝ) (τ : Equiv.Perm (Fin m))
    (r : Fin m) :
    ∀ j : ℕ, j ≤ m →
      prefixSum z (τ * Equiv.addRight r) j =
        if r.val + j ≤ m then
          prefixSum z τ (r.val + j) - prefixSum z τ r.val
        else
          (∑ i : Fin m, z (τ i)) + prefixSum z τ (r.val + j - m) - prefixSum z τ r.val := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [prefixSum_zero, r.isLt.le]
  | succ j ih =>
    intro hj
    have hjlt : j < m := by omega
    rw [prefixSum_succ z (τ * Equiv.addRight r) hjlt, ih (by omega)]
    change (if r.val + j ≤ m then prefixSum z τ (r.val + j) - prefixSum z τ r.val
      else (∑ i : Fin m, z (τ i)) + prefixSum z τ (r.val + j - m) - prefixSum z τ r.val) +
      z (τ (⟨j, hjlt⟩ + r)) = _
    by_cases h1 : r.val + (j + 1) ≤ m
    · have h0 : r.val + j ≤ m := by omega
      have hadd : (⟨j, hjlt⟩ : Fin m) + r = ⟨r.val + j, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_add]
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [h0, h1, ↓reduceIte, hadd]
      have hps := prefixSum_succ z τ (show r.val + j < m by omega)
      rw [show r.val + (j + 1) = r.val + j + 1 by omega, hps]
      ring
    · by_cases h0 : r.val + j ≤ m
      · have heq : r.val + j = m := by omega
        have hsub : r.val + (j + 1) - m = 1 := by omega
        have hadd : (⟨j, hjlt⟩ : Fin m) + r = ⟨0, by omega⟩ := by
          apply Fin.ext
          rw [Fin.val_add]
          dsimp only
          rw [show j + r.val = m by omega, Nat.mod_self]
        simp only [h1, ↓reduceIte, heq, hsub, hadd, prefixSum_self,
          prefixSum_succ z τ (show 0 < m by omega), prefixSum_zero, le_rfl]
        ring
      · have hsub : r.val + (j + 1) - m = (r.val + j - m) + 1 := by omega
        have hlt : r.val + j - m < m := by omega
        have hadd : (⟨j, hjlt⟩ : Fin m) + r = ⟨r.val + j - m, hlt⟩ := by
          apply Fin.ext
          rw [Fin.val_add]
          dsimp only
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [h0, h1, ↓reduceIte, hsub, hadd, prefixSum_succ z τ hlt]
        ring


/-! ### Strict peaks and periodic lifts -/

/-- A strict maximum at `q`, with `k` positions before and `m-k` after it. -/
def IsWindowPeak (m k : ℕ) (F : ℤ → ℝ) (q : ℤ) : Prop :=
  ∀ t : ℤ, q - k ≤ t → t ≤ q + m - k → t ≠ q → F t < F q

/-- Two strict window maxima cannot occur at distance at most either window radius. -/
lemma not_isWindowPeak_of_close {m k : ℕ} {F : ℤ → ℝ} {p q : ℤ}
    (hp : IsWindowPeak m k F p) (hq : IsWindowPeak m k F q)
    (hpq : p < q) (hleft : q - p ≤ k) (hright : q - p ≤ (m : ℤ) - k) : False := by
  have h₁ := hp q (by omega) (by omega) (by omega)
  have h₂ := hq p (by omega) (by omega) (by omega)
  linarith

/-- The peak property is invariant under a period even when heights have nonzero drift. -/
lemma isWindowPeak_add_period {m k : ℕ} {F : ℤ → ℝ} {T : ℝ}
    (hperiod : ∀ t : ℤ, F (t + m) = F t + T) (q : ℤ) :
    IsWindowPeak m k F (q + m) ↔ IsWindowPeak m k F q := by
  constructor
  · intro h t ht₁ ht₂ htq
    have hp := h (t + m) (by omega) (by omega) (by omega)
    rw [hperiod, hperiod] at hp
    linarith
  · intro h t ht₁ ht₂ htq
    have hp := h (t - m) (by omega) (by omega) (by omega)
    have hpt := hperiod (t - m)
    have heq : t - (m : ℤ) + m = t := by omega
    rw [heq] at hpt
    rw [hperiod]
    linarith

/-- Disjoint short forward blocks give the sharp bound on the number of peaks per period. -/
theorem card_windowPeaks_mul_le {m k : ℕ} (hm : 0 < m) (hk : k < m)
    (F : ℤ → ℝ) (T : ℝ) (hperiod : ∀ t : ℤ, F (t + m) = F t + T)
    (S : Finset (Fin m)) (hS : ∀ q ∈ S, IsWindowPeak m k F q.val) :
    S.card * (min k (m - k) + 1) ≤ m := by
  classical
  let l := min k (m - k)
  have hlk : l ≤ k := min_le_left _ _
  have hlmk : l ≤ m - k := min_le_right _ _
  have hlm : l < m := lt_of_le_of_lt hlk hk
  have mod_small (x : ℕ) (hx : x < 2 * m) :
      x % m = if x < m then x else x - m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  let f : S × Fin (l + 1) → Fin m := fun a ↦
    ⟨(a.1.val.val + a.2.val) % m, Nat.mod_lt _ hm⟩
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨⟨p, hp⟩, u⟩ := a
    obtain ⟨⟨q, hq⟩, v⟩ := b
    have hmod : (p.val + u.val) % m = (q.val + v.val) % m :=
      congrArg Fin.val hab
    have hpu := u.isLt
    have hqv := v.isLt
    have hp0 := p.isLt
    have hq0 := q.isLt
    have hP := hS p hp
    have hQ := hS q hq
    have hPe := (isWindowPeak_add_period hperiod (p.val : ℤ)).mpr hP
    have hQe := (isWindowPeak_add_period hperiod (q.val : ℤ)).mpr hQ
    have heq : p = q := by
      by_contra hne
      have hvne : p.val ≠ q.val := fun h ↦ hne (Fin.ext h)
      have hcases : p.val + u.val = q.val + v.val ∨
          p.val + u.val = q.val + v.val + m ∨
          q.val + v.val = p.val + u.val + m := by
        rw [mod_small _ (by omega), mod_small _ (by omega)] at hmod
        split_ifs at hmod <;> omega
      rcases hcases with h | h | h
      · rcases lt_or_gt_of_ne hvne with hlt | hlt
        · exact not_isWindowPeak_of_close hP hQ (by omega) (by omega) (by omega)
        · exact not_isWindowPeak_of_close hQ hP (by omega) (by omega) (by omega)
      · exact not_isWindowPeak_of_close hP hQe (by omega) (by omega) (by omega)
      · exact not_isWindowPeak_of_close hQ hPe (by omega) (by omega) (by omega)
    subst q
    have huv : u = v := by
      apply Fin.ext
      rw [mod_small _ (by omega), mod_small _ (by omega)] at hmod
      split_ifs at hmod <;> omega
    subst v
    rfl
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using hcard

/-- Extend one period of heights to integer times, adding the drift at each period. -/
def periodicHeight (m : ℕ) (P : ℕ → ℝ) (T : ℝ) (q : ℤ) : ℝ :=
  (q / (m : ℤ) : ℤ) * T + P (q % (m : ℤ)).toNat

/-- The integer lift has the prescribed period and drift. -/
lemma periodicHeight_add {m : ℕ} (hm : 0 < m) (P : ℕ → ℝ) (T : ℝ) (q : ℤ) :
    periodicHeight m P T (q + m) = periodicHeight m P T q + T := by
  have hmz : (m : ℤ) ≠ 0 := by omega
  unfold periodicHeight
  rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl (m : ℤ)),
    Int.ediv_self hmz]
  push_cast
  ring

/-- Below the period length, the lift agrees with the original height. -/
lemma periodicHeight_nat_lt {m q : ℕ} (hq : q < m) (P : ℕ → ℝ) (T : ℝ) :
    periodicHeight m P T q = P q := by
  have hqz : (q : ℤ) < m := by omega
  simp [periodicHeight, Int.ediv_eq_zero_of_lt (by omega) hqz,
    Int.emod_eq_of_lt (by omega) hqz]

/-- Including the final endpoint is consistent when the endpoint equals the total drift. -/
lemma periodicHeight_nat_le {m q : ℕ} (hm : 0 < m) (hq : q ≤ m)
    (P : ℕ → ℝ) (T : ℝ) (hP0 : P 0 = 0) (hPm : P m = T) :
    periodicHeight m P T q = P q := by
  rcases lt_or_eq_of_le hq with h | rfl
  · exact periodicHeight_nat_lt h P T
  · have hp := periodicHeight_add hm P T 0
    simpa [periodicHeight, hP0, hPm] using hp

/-- On the next period, subtract one period and add its drift. -/
lemma periodicHeight_nat_segment {m q : ℕ} (hm : 0 < m) (hq : q < 2 * m)
    (P : ℕ → ℝ) (T : ℝ) (hP0 : P 0 = 0) (hPm : P m = T) :
    periodicHeight m P T q = if q ≤ m then P q else T + P (q - m) := by
  split_ifs with h
  · exact periodicHeight_nat_le hm h P T hP0 hPm
  · have hcast : (q : ℤ) = ((q - m : ℕ) : ℤ) + m := by omega
    rw [hcast, periodicHeight_add hm, periodicHeight_nat_lt (by omega)]
    exact add_comm _ _

/-- With zero drift, the lift is just the cyclic height at the reduced index. -/
lemma periodicHeight_zero_nat (m q : ℕ) (P : ℕ → ℝ) :
    periodicHeight m P 0 q = P (q % m) := by
  simp only [periodicHeight, mul_zero, zero_add]
  rw [Int.toNat_emod (by omega) (by omega)]
  simp

end Rwd
