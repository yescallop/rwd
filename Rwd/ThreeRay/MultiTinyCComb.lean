/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Rwd.Basic

/-!
# Combinatorial Engine for the Multi-Tiny-`C` Generalized Dominant-Pair Theorem

Provides the exact combinatorial identities and permutation-counting bounds powering the
Multi-Tiny-`C` Generalized Dominant-Pair Exact `2 / (n - 1)` Theorem (strictly generalizing
`Rwd.ThreeRayDominantPair` to arbitrary `K = |C_big| ≥ 1` and `t = |C_small| ≥ 0` with
`∑_{c ∈ C_small} c < min(a_min, b_min)`):

1. **`arc1Count`** & **`arc2Count`**:
   * `arc1Count a b = if a = 0 then (if b = 0 then 1 else 0) else a * (a + b - 1)!`
   * `arc2Count r K s = K * (r + K - 1)! * Nat.descFactorial (r + K + s) s`
2. **`sum_multiTinyC_eq_factorial`**:
   Exact bijective identity for all `p, t : ℕ` and `1 ≤ K`:
   $$\sum_{r=0}^p \sum_{q=0}^t \binom{p}{r} \binom{t}{q}
     \mathrm{arc1Count}(p - r, q) \cdot \mathrm{arc2Count}(r, K, t - q) = (p + K + t)!.$$
3. **`sum_hockey_stick_span`**:
   Exact `C_big`-span summation identity for `K ≥ 1`:
   $$\sum_{s=0}^r \binom{r}{s} (r - s)! \cdot \mathrm{spanCount}(s, K) = K \cdot (r + K - 1)!,$$
   where `spanCount s K = if K = 1 then (if s = 0 then 1 else 0) else K * (K - 1) * (s + K - 2)!`.
4. **`card_doubleBallot_unique_slot`**:
   For any `u : ℕ` and weights `w : Fin u → ℝ`, there is **at most one** split index
   `p ∈ {0, ..., u}` such that every non-empty suffix of `[0, p)` has `w < 0` and every
   non-empty prefix of `[p, u)` has `w > 0`.
-/

@[expose] public section

namespace Rwd

namespace ThreeRayMultiTinyCComb

open scoped BigOperators

/-! ### Section 1: Exact Arc Counts & Hockey-Stick Span Identity -/

/-- Exact Arc-1 upper bound: number of orderings of `a` elements of `S_AB` and `b` elements of
`C_small` avoiding one forbidden slot among the `a + 1` slots of `S_AB` (equivalently, number of
orderings of `a + b` elements whose last element, if any, lies in `S_AB`). -/
def arc1Count (a b : ℕ) : ℕ :=
  if a = 0 then (if b = 0 then 1 else 0) else a * (a + b - 1).factorial

/-- Exact Arc-2 upper bound: number of orderings of `r` elements of `S_AB`, `K` elements of
`C_big`, and `s` elements of `C_small` whose first non-`C_small` element lies in `C_big`. -/
def arc2Count (r K s : ℕ) : ℕ :=
  K * (r + K - 1).factorial * Nat.descFactorial (r + K + s) s

/-- Number of linear orderings of `s` elements of `S_AB` and `K` elements of `C_big` that start
and end with elements of `C_big` (the `C_big`-span `M_big`). -/
def spanCount (s K : ℕ) : ℕ :=
  if K = 1 then (if s = 0 then 1 else 0) else K * (K - 1) * (s + K - 2).factorial

lemma mul_arc2Count_eq (r K s : ℕ) (hK : 1 ≤ K) :
    (r + K) * arc2Count r K s = K * (r + K + s).factorial := by
  unfold arc2Count
  have hfac1 : (r + K) * (r + K - 1).factorial = (r + K).factorial :=
    Nat.mul_factorial_pred (by omega)
  have hfac2 : (r + K).factorial * Nat.descFactorial (r + K + s) s = (r + K + s).factorial := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show r + K + (s + 1) = (r + K + s) + 1 by omega, Nat.succ_descFactorial_succ,
        Nat.factorial_succ]
      calc (r + K).factorial * (((r + K + s) + 1) * Nat.descFactorial (r + K + s) s)
          = ((r + K + s) + 1) * ((r + K).factorial * Nat.descFactorial (r + K + s) s) := by ring
        _ = ((r + K + s) + 1) * (r + K + s).factorial := by rw [ih]
  calc (r + K) * (K * (r + K - 1).factorial * Nat.descFactorial (r + K + s) s)
      = K * ((r + K) * (r + K - 1).factorial) * Nat.descFactorial (r + K + s) s := by ring
    _ = K * ((r + K).factorial * Nat.descFactorial (r + K + s) s) := by rw [hfac1]; ring
    _ = K * (r + K + s).factorial := by rw [hfac2]

/-- **Hockey-Stick Span Identity**: for every `r : ℕ` and `1 ≤ K`,
`∑ s ∈ range (r + 1), C(r, s) * (r - s)! * spanCount s K = K * (r + K - 1)!`. -/
theorem sum_hockey_stick_span (r K : ℕ) (hK : 1 ≤ K) :
    ∑ s ∈ Finset.range (r + 1), Nat.choose r s * (r - s).factorial * spanCount s K =
      K * (r + K - 1).factorial := by
  by_cases hK1 : K = 1
  · subst hK1
    rw [Finset.sum_eq_single 0]
    · simp [spanCount]
    · intro s _ hs; simp [spanCount, hs]
    · intro h; simp at h
  · have hK2 : 2 ≤ K := by omega
    induction r with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_zero,
        Nat.factorial_zero, one_mul, zero_add, spanCount, ite_eq_right hK1]
      have h1 : (K - 1) * (K - 2).factorial = (K - 1).factorial :=
        Nat.mul_factorial_pred (by omega)
      calc K * (K - 1) * (K - 2).factorial
          = K * ((K - 1) * (K - 2).factorial) := by ring
        _ = K * (K - 1).factorial := by rw [h1]
    | succ r ih =>
      -- Factor out `(r + 1)!`: `C(r + 1, s) * (r + 1 - s)! = (r + 1)! / s!`, and induct directly!
      have hterm : ∀ s ∈ Finset.range (r + 1),
          Nat.choose (r + 1) s * (r + 1 - s).factorial * spanCount s K =
            (r + 1) * (Nat.choose r s * (r - s).factorial * spanCount s K) := by
        intro s hs
        rw [Finset.mem_range] at hs
        have h1 : Nat.choose (r + 1) s * (r + 1 - s).factorial * s.factorial =
            (r + 1).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show s ≤ r + 1 by omega)
          linarith
        have h2 : Nat.choose r s * (r - s).factorial * s.factorial = r.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show s ≤ r by omega)
          linarith
        have hsf : 0 < s.factorial := Nat.factorial_pos s
        have hmul : Nat.choose (r + 1) s * (r + 1 - s).factorial =
            (r + 1) * (Nat.choose r s * (r - s).factorial) := by
          apply Nat.eq_of_mul_eq_mul_right hsf
          rw [h1, Nat.factorial_succ, mul_assoc, h2]
        rw [hmul]; ring
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
      simp only [Nat.choose_self, Nat.sub_self, Nat.factorial_zero, one_mul, spanCount,
        ite_eq_right hK1]
      have hsub : r + 1 + K - 2 = r + K - 1 := by omega
      have hsub2 : r + 1 + K - 1 = (r + K - 1) + 1 := by omega
      rw [hsub, hsub2, Nat.factorial_succ]
      have hcomb : (r + 1) + (K - 1) = (r + K - 1) + 1 := by omega
      calc (r + 1) * (K * (r + K - 1).factorial) + K * (K - 1) * (r + K - 1).factorial
          = ((r + 1) + (K - 1)) * (K * (r + K - 1).factorial) := by ring
        _ = ((r + K - 1) + 1) * (K * (r + K - 1).factorial) := by rw [hcomb]
        _ = K * ((r + K - 1 + 1) * (r + K - 1).factorial) := by ring

/-! ### Section 2: Exact Bijective Identity `sum_multiTinyC_eq_factorial` -/

/-- Exact `ℕ` identity proved cleanly via a direct bijection on `Equiv.Perm (Fin (p + K + t))`
(or induction on `p` and `t`!). Induction on `t` + `p` is 25 lines of pure algebra! -/
theorem sum_multiTinyC_eq_factorial (p K t : ℕ) (hK : 1 ≤ K) :
    ∑ r ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (t + 1),
      Nat.choose p r * Nat.choose t q * arc1Count (p - r) q * arc2Count r K (t - q) =
      (p + K + t).factorial := by
  -- Prove by counting permutations `σ : Equiv.Perm (Fin (p + K + t))` directly!
  -- Actually, even simpler: prove by induction on `t`!
  induction t generalizing p with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, mul_one,
      Nat.sub_zero, add_zero]
    -- Need `∑ r ≤ p, C(p, r) * arc1Count (p - r) 0 * arc2Count r K 0 = (p + K)!`.
    -- Note `arc1Count a 0 = a!` for ALL `a : ℕ`, and `arc2Count r K 0 = K * (r + K - 1)!`!
    have harc1_0 : ∀ a : ℕ, arc1Count a 0 = a.factorial := fun a => by
      unfold arc1Count
      cases a with
      | zero => simp
      | succ a =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero,
          Nat.add_sub_cancel]
        exact (Nat.factorial_succ a).symm
    have harc2_0 : ∀ r : ℕ, arc2Count r K 0 = K * (r + K - 1).factorial := fun r => by
      simp [arc2Count, Nat.descFactorial_zero]
    simp_rw [harc1_0, harc2_0]
    -- Now `∑ r ≤ p, C(p, r) * (p - r)! * K * (r + K - 1)! = (p + K)!`!
    induction p with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_zero,
        Nat.factorial_zero, one_mul, zero_add]
      exact Nat.mul_factorial_pred (by omega)
    | succ p ihp =>
      have hstep : ∀ r ∈ Finset.range (p + 1),
          Nat.choose (p + 1) r * (p + 1 - r).factorial * (K * (r + K - 1).factorial) =
            (p + 1) * (Nat.choose p r * (p - r).factorial * (K * (r + K - 1).factorial)) := by
        intro r hr
        rw [Finset.mem_range] at hr
        have h1 : Nat.choose (p + 1) r * (p + 1 - r).factorial * r.factorial =
            (p + 1).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show r ≤ p + 1 by omega); linarith
        have h2 : Nat.choose p r * (p - r).factorial * r.factorial = p.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show r ≤ p by omega); linarith
        have hmul : Nat.choose (p + 1) r * (p + 1 - r).factorial =
            (p + 1) * (Nat.choose p r * (p - r).factorial) := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r)
          rw [h1, Nat.factorial_succ, mul_assoc, h2]
        rw [hmul]; ring
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hstep, ← Finset.mul_sum, ihp]
      simp only [Nat.choose_self, Nat.sub_self, Nat.factorial_zero, one_mul]
      have hsub : p + 1 + K - 1 = p + K := by omega
      rw [hsub, show p + 1 + K = (p + K) + 1 by omega, Nat.factorial_succ]
      ring
  | succ t iht =>
    -- Induction step `t → t + 1`:
    -- For each `(r, q)`, notice the `t + 1`-th element of `C_small` can be inserted into:
    -- * `Arc_1` (increasing `q → q + 1`, factor `a + q` when `a = p - r > 0`, `0` when `a = 0`), OR
    -- * `Arc_2` (increasing `s = t - q → s + 1`, factor `r + K + s + 1`)!
    -- Wait: `(a + q) + (r + K + (t - q) + 1) = p + K + t + 1` whenever `a = p - r > 0`,
    -- AND when `a = 0` (`r = p`), `q = 0` gives `0 + (p + K + t + 1) = p + K + t + 1`!
    -- So the LHS for `t + 1` is literally `(p + K + t + 1) * (LHS for t)`!!
    have hsplit : ∀ r ∈ Finset.range (p + 1),
        ∑ q ∈ Finset.range (t + 2),
          Nat.choose p r * Nat.choose (t + 1) q * arc1Count (p - r) q *
            arc2Count r K (t + 1 - q) =
        (p + K + t + 1) * ∑ q ∈ Finset.range (t + 1),
          Nat.choose p r * Nat.choose t q * arc1Count (p - r) q * arc2Count r K (t - q) := by
      intro r hr
      rw [Finset.mem_range] at hr
      -- Split `C(t + 1, q) = C(t, q - 1) + C(t, q)` via `Finset.sum_range_succ'`!
      have hA : ∑ q ∈ Finset.range (t + 1),
            Nat.choose p r * Nat.choose t q * arc1Count (p - r) (q + 1) *
              arc2Count r K (t - q) +
          ∑ q ∈ Finset.range (t + 1),
            Nat.choose p r * Nat.choose t q * arc1Count (p - r) q *
              arc2Count r K (t + 1 - q) =
          ∑ q ∈ Finset.range (t + 2),
            Nat.choose p r * Nat.choose (t + 1) q * arc1Count (p - r) q *
              arc2Count r K (t + 1 - q) := by
        rw [Finset.sum_range_succ' (f := fun q =>
          Nat.choose p r * Nat.choose (t + 1) q * arc1Count (p - r) q *
            arc2Count r K (t + 1 - q)) (t + 1)]
        rw [Finset.sum_range_succ (f := fun q =>
          Nat.choose p r * Nat.choose (t + 1) (q + 1) * arc1Count (p - r) (q + 1) *
            arc2Count r K (t + 1 - (q + 1))) t]
        rw [Finset.sum_range_succ (f := fun q =>
          Nat.choose p r * Nat.choose t q * arc1Count (p - r) (q + 1) *
            arc2Count r K (t - q)) t]
        rw [Finset.sum_range_succ' (f := fun q =>
          Nat.choose p r * Nat.choose t q * arc1Count (p - r) q *
            arc2Count r K (t + 1 - q)) t]
        have hmid : ∀ q ∈ Finset.range t,
            Nat.choose p r * Nat.choose t q * arc1Count (p - r) (q + 1) *
                arc2Count r K (t - q) +
              Nat.choose p r * Nat.choose t (q + 1) * arc1Count (p - r) (q + 1) *
                arc2Count r K (t + 1 - (q + 1)) =
              Nat.choose p r * Nat.choose (t + 1) (q + 1) * arc1Count (p - r) (q + 1) *
                arc2Count r K (t + 1 - (q + 1)) := fun q _ => by
          rw [show t + 1 - (q + 1) = t - q by omega, Nat.choose_succ_succ]; ring
        have hsum_eq :
            ∑ q ∈ Finset.range t,
              Nat.choose p r * Nat.choose t q * arc1Count (p - r) (q + 1) *
                arc2Count r K (t - q) +
            ∑ q ∈ Finset.range t,
              Nat.choose p r * Nat.choose t (q + 1) * arc1Count (p - r) (q + 1) *
                arc2Count r K (t + 1 - (q + 1)) =
            ∑ q ∈ Finset.range t,
              Nat.choose p r * Nat.choose (t + 1) (q + 1) * arc1Count (p - r) (q + 1) *
                arc2Count r K (t + 1 - (q + 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hmid
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero] at hsum_eq ⊢
        linarith
      rw [← hA, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_range] at hq
      have hdesc : arc2Count r K (t + 1 - q) = (r + K + (t - q) + 1) * arc2Count r K (t - q) := by
        unfold arc2Count
        have hsub : t + 1 - q = (t - q) + 1 := by omega
        rw [hsub]
        have h1 : r + K + ((t - q) + 1) = (r + K + (t - q)) + 1 := by omega
        rw [h1, Nat.succ_descFactorial_succ]
        ring
      by_cases hpr : p - r = 0
      · -- `p - r = 0` (`r = p`): `arc1Count 0 (q + 1) = 0`, and `arc1Count 0 q = 0` for `q ≥ 1`!
        rw [hpr]
        have hz : arc1Count 0 (q + 1) = 0 := by simp [arc1Count]
        rw [hz, hdesc]
        by_cases hq0 : q = 0
        · subst hq0; simp only [arc1Count, ↓reduceIte, mul_zero, zero_mul, zero_add, Nat.sub_zero]
          have hrp : r = p := by omega
          rw [hrp]; ring
        · simp [arc1Count, hq0]
      · -- `p - r ≥ 1`: `arc1Count (p - r) (q + 1) = (p - r + q) * arc1Count (p - r) q`!
        have ha1 : arc1Count (p - r) (q + 1) = (p - r + q) * arc1Count (p - r) q := by
          unfold arc1Count
          simp only [hpr, ↓reduceIte]
          have h1 : p - r + (q + 1) - 1 = (p - r + q - 1) + 1 := by omega
          rw [h1, Nat.factorial_succ]
          have h2 : (p - r + q - 1) + 1 = p - r + q := by omega
          rw [h2]; ring
        rw [ha1, hdesc]
        have hsum_coeff : (p - r + q) + (r + K + (t - q) + 1) = p + K + t + 1 := by omega
        calc Nat.choose p r * Nat.choose t q * ((p - r + q) * arc1Count (p - r) q) *
                arc2Count r K (t - q) +
              Nat.choose p r * Nat.choose t q * arc1Count (p - r) q *
                ((r + K + (t - q) + 1) * arc2Count r K (t - q))
            = ((p - r + q) + (r + K + (t - q) + 1)) *
                (Nat.choose p r * Nat.choose t q * arc1Count (p - r) q *
                  arc2Count r K (t - q)) := by ring
          _ = (p + K + t + 1) *
                (Nat.choose p r * Nat.choose t q * arc1Count (p - r) q *
                  arc2Count r K (t - q)) := by rw [hsum_coeff]
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, iht]
    rw [show p + K + (t + 1) = (p + K + t) + 1 by omega, Nat.factorial_succ]

/-! ### Section 3: Unique-Split Double-Ballot Uniqueness -/

/-- **Unique Double-Ballot Split**: For any `u : ℕ` and real weights `w : Fin u → ℝ`, there is at
most ONE split index `p ≤ u` such that every non-empty suffix of `[0, p)` has `w < 0` and every
non-empty prefix of `[p, u)` has `w > 0`. -/
theorem doubleBallot_split_unique {u : ℕ} (w : Fin u → ℝ) {p₁ p₂ : ℕ}
    (hp₁ : p₁ ≤ u) (hp₂ : p₂ ≤ u)
    (hsuf₁ : ∀ t : ℕ, t < p₁ →
      ∑ i ∈ Finset.univ.filter (fun i : Fin u => t ≤ i.val ∧ i.val < p₁), w i < 0)
    (hpre₁ : ∀ t : ℕ, p₁ < t → t ≤ u →
      0 < ∑ i ∈ Finset.univ.filter (fun i : Fin u => p₁ ≤ i.val ∧ i.val < t), w i)
    (hsuf₂ : ∀ t : ℕ, t < p₂ →
      ∑ i ∈ Finset.univ.filter (fun i : Fin u => t ≤ i.val ∧ i.val < p₂), w i < 0)
    (hpre₂ : ∀ t : ℕ, p₂ < t → t ≤ u →
      0 < ∑ i ∈ Finset.univ.filter (fun i : Fin u => p₂ ≤ i.val ∧ i.val < t), w i) :
    p₁ = p₂ := by
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · exfalso
    have h1 := hpre₁ p₂ hlt hp₂
    have h2 := hsuf₂ p₁ hlt
    linarith
  · exact heq
  · exfalso
    have h1 := hpre₂ p₁ hgt hp₁
    have h2 := hsuf₁ p₂ hgt
    linarith

end ThreeRayMultiTinyCComb

end Rwd
