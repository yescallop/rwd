/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GPT-6.2 Astra
-/
module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Newton coefficients for short-cloud count comparisons

This module is algebraic. A histogram of an `r`-step core is supported on blocked
corner counts `1 ≤ b < r`: there is at least one blocked and one usable gap.
Its count formula and Newton coefficients are integer-valued at natural cloud
sizes. No existence of a cloud realizing a given histogram is asserted.
-/

@[expose] public section

namespace Rwd.ShortCloudNewton

open Finset

/-- Corner counts by number of blocked corners. Nonzero bins have a usable gap. -/
structure Histogram (r : ℕ) where
  count : ℕ → ℕ
  bounds : ∀ b, count b ≠ 0 → 1 ≤ b ∧ b < r

/-- Number of admissible gap occupancies, summed with histogram multiplicities.
The exponent `r - b - 1` is the number of usable gaps minus one on every nonzero bin. -/
def value {r : ℕ} (H : Histogram r) (q : ℕ) : ℤ :=
  ∑ b ∈ range r, (H.count b : ℤ) * (q + (r - b - 1)).choose (r - b - 1)

/-- Newton coefficient at index `l`, defined even outside the support. -/
def coeff {r : ℕ} (H : Histogram r) (l : ℕ) : ℤ :=
  ∑ b ∈ range r, (H.count b : ℤ) * (r - b - 1).choose l

/-- Sum of multiplicities (unexpanded core count). -/
def mass {r : ℕ} (H : Histogram r) : ℤ := ∑ b ∈ range r, (H.count b : ℤ)

/-- At cloud size zero the constant Newton coefficient counts the core. -/
theorem coeff_zero {r : ℕ} (H : Histogram r) : coeff H 0 = mass H := by
  simp [coeff, mass]

/-- A histogram of length `r` has no coefficients above `r - 2`. -/
theorem coeff_eq_zero {r l : ℕ} (H : Histogram r) (hl : r - 2 < l) :
    coeff H l = 0 := by
  apply sum_eq_zero
  intro b _
  by_cases h : H.count b = 0
  · simp [h]
  · have hb := (H.bounds b h).1
    simp [Nat.choose_eq_zero_of_lt (show r - b - 1 < l by omega)]

/-- Only the bin with exactly one blocked corner can contribute at the top index. -/
theorem coeff_top {r : ℕ} (H : Histogram r) (hr : 2 ≤ r) :
    coeff H (r - 2) = (H.count 1 : ℤ) := by
  unfold coeff
  rw [sum_eq_single 1]
  · simp [show r - 1 - 1 = r - 2 by omega]
  · intro b _ hne
    by_cases h : H.count b = 0
    · simp [h]
    · obtain ⟨hb, hbr⟩ := H.bounds b h
      simp [Nat.choose_eq_zero_of_lt (show r - b - 1 < r - 2 by omega)]
  · simp [show 1 < r by omega]

private theorem vandermonde_range (q e D : ℕ) (he : e ≤ D) :
    ((q + e).choose e : ℤ) =
      ∑ l ∈ range (D + 1), (e.choose l : ℤ) * q.choose l := by
  have hn : (q + e).choose e = ∑ l ∈ range (D + 1), e.choose l * q.choose l := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => q.choose i * e.choose j)]
    calc
      _ = ∑ l ∈ range (e + 1), e.choose l * q.choose l := by
        apply sum_congr rfl
        intro l hl
        rw [Nat.choose_symm (mem_range_succ_iff.mp hl), Nat.mul_comm]
      _ = _ := by
        apply sum_subset (range_mono (by omega))
        intro l _ hl
        simp [Nat.choose_eq_zero_of_lt (show e < l by simpa using hl)]
  exact_mod_cast hn

/-- Vandermonde expansion, optionally padded to any larger degree. -/
theorem value_eq_sum {r D : ℕ} (H : Histogram r) (hD : r - 2 ≤ D) (q : ℕ) :
    value H q = ∑ l ∈ range (D + 1), coeff H l * q.choose l := by
  unfold value coeff
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases h : H.count b = 0
  · simp [h]
  · have hb := (H.bounds b h).1
    rw [vandermonde_range q _ D (by omega), mul_sum]
    simp only [mul_assoc]

/-- The (normalized) target-minus-source gain. All signed arithmetic is in `ℤ`. -/
def gain {m : ℕ} (S : Histogram m) (T : Histogram (m - 1)) (q : ℕ) : ℤ :=
  ((m : ℤ) + q - 2) * value T q - value S q

/-- Signed coefficient. At zero the predecessor term is zero by its factor `l`,
irrespective of natural truncated subtraction in the index. -/
def gainCoeff {m : ℕ} (S : Histogram m) (T : Histogram (m - 1)) (l : ℕ) : ℤ :=
  ((m : ℤ) - 2 + l) * coeff T l + l * coeff T (l - 1) - coeff S l

/-- Constant coefficient, including the zero-predecessor convention. -/
theorem gainCoeff_zero {m : ℕ} (S : Histogram m) (T : Histogram (m - 1)) :
    gainCoeff S T 0 = ((m : ℤ) - 2) * mass T - mass S := by
  simp [gainCoeff, coeff_zero]

/-- Zero extension above the source degree, including the shifted target term. -/
theorem gainCoeff_eq_zero {m l : ℕ} (hm : 3 ≤ m) (S : Histogram m)
    (T : Histogram (m - 1)) (hl : m - 2 < l) : gainCoeff S T l = 0 := by
  simp [gainCoeff, coeff_eq_zero S hl, coeff_eq_zero T (show m - 1 - 2 < l by omega),
    coeff_eq_zero T (show m - 1 - 2 < l - 1 by omega)]

/-- The highest *possible* coefficient. It need not be nonzero. -/
theorem gainCoeff_top {m : ℕ} (hm : 3 ≤ m) (S : Histogram m) (T : Histogram (m - 1)) :
    gainCoeff S T (m - 2) = ((m : ℤ) - 2) * T.count 1 - S.count 1 := by
  rw [gainCoeff, coeff_eq_zero T (by omega), coeff_top S (by omega),
    show m - 2 - 1 = m - 1 - 2 by omega, coeff_top T (by omega)]
  simp [Nat.cast_sub (show 2 ≤ m by omega)]

private theorem choose_step (q l : ℕ) :
    (q : ℤ) * q.choose l = l * (q.choose l : ℤ) + (l + 1 : ℤ) * q.choose (l + 1) := by
  by_cases h : l ≤ q
  · have hs := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_succ_right_eq q l)
    push_cast [Nat.cast_sub h] at hs
    linarith only [hs]
  · simp [Nat.choose_eq_zero_of_lt (show q < l by omega),
      Nat.choose_eq_zero_of_lt (show q < l + 1 by omega)]

private theorem mul_expansion (a : ℕ → ℤ) (c : ℤ) (q D : ℕ) :
    (c + q) * (∑ l ∈ range D, a l * q.choose l) =
      (∑ l ∈ range D, ((c + l) * a l + l * a (l - 1)) * q.choose l) +
        D * a (D - 1) * q.choose D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    push_cast
    have hs := congrArg (a D * ·) (choose_step q D)
    linear_combination hs

/-- Full gain expansion. The target's padded coefficient at `m - 2` vanishes, so
multiplication by the cloud size does not leave a term above the source degree. -/
theorem gain_eq_sum {m : ℕ} (hm : 3 ≤ m) (S : Histogram m) (T : Histogram (m - 1))
    (q : ℕ) : gain S T q = ∑ l ∈ range (m - 2 + 1), gainCoeff S T l * q.choose l := by
  let d := m - 2
  have ht : coeff T d = 0 := coeff_eq_zero T (by dsimp [d]; omega)
  have e := mul_expansion (coeff T) ((m : ℤ) - 2) q (d + 1)
  simp only [Nat.add_one_sub_one, ht, mul_zero, zero_mul, add_zero] at e
  rw [gain, value_eq_sum T (D := d) (by dsimp [d]; omega),
    value_eq_sum S (D := d) (by rfl), show (m : ℤ) + q - 2 = m - 2 + (q : ℤ) by ring,
    e, ← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  simp [gainCoeff, sub_mul]

/-- One common vector of nonnegative rational weights certifies a nonnegative gain
at each cloud size. Normalization is unnecessary: one weight must be positive.
The winning target may depend on the cloud size. -/
theorem exists_nonneg_gain {ι : Type*} {m : ℕ} (hm : 3 ≤ m) (K : Finset ι)
    (S : Histogram m) (T : ι → Histogram (m - 1)) (w : ι → ℚ)
    (hw : ∀ k ∈ K, 0 ≤ w k) (hpos : ∃ k ∈ K, 0 < w k)
    (hcols : ∀ l ≤ m - 2, 0 ≤ ∑ k ∈ K, w k * (gainCoeff S (T k) l : ℚ))
    (q : ℕ) : ∃ k ∈ K, 0 ≤ gain S (T k) q := by
  have htotal : 0 ≤ ∑ k ∈ K, w k * (gain S (T k) q : ℚ) := by
    calc
      0 ≤ ∑ l ∈ range (m - 2 + 1),
          (∑ k ∈ K, w k * (gainCoeff S (T k) l : ℚ)) * (q.choose l : ℚ) :=
        sum_nonneg fun l hl => mul_nonneg (hcols l (mem_range_succ_iff.mp hl)) (Nat.cast_nonneg _)
      _ = _ := by
        simp_rw [gain_eq_sum hm, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum,
          sum_mul, mul_assoc]
        rw [sum_comm]
  by_contra! hbad
  obtain ⟨k, hk, hkw⟩ := hpos
  apply (not_lt_of_ge htotal)
  apply sum_neg'
  · intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (by exact_mod_cast (hbad i hi).le)
  · exact ⟨k, hk, mul_neg_of_pos_of_neg hkw (by exact_mod_cast hbad k hk)⟩

/-- A named interface to an external cycle count at one cloud size; it asserts only
the displayed equality, not the existence, general position or geometry of any realization. -/
def RealizesAt {r : ℕ} (H : Histogram r) (q C : ℕ) : Prop :=
  (C : ℤ) = (q.factorial : ℤ) * value H q

/-- Transfer of the algebraic gain to actual counts requires *both* count identities. -/
theorem realized_gain {m q C C' : ℕ} (S : Histogram m) (T : Histogram (m - 1))
    (hS : RealizesAt S q C) (hT : RealizesAt T q C') :
    ((m : ℤ) + q - 2) * C' - C = (q.factorial : ℤ) * gain S T q := by
  rw [hS, hT, gain]
  ring

end Rwd.ShortCloudNewton
