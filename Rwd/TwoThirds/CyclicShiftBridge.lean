/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.TwoThirds.UniversalBallot

/-!
# Exact Unconditioned Cyclic-Shift Representation (`SupportingChord` Bijection)

This module formalizes the exact cyclic-shift bijection linking `SupportingChord(j)` to the
unconditioned uniform measure on cyclic orderings of `S' = S \ {j}`:

1. **Zero-Sum Prefix Shift Identity (`ballotPrefixSum_addRight_eq_sub`)**:
   for any zero-sum weight vector `w : Fin m → ℝ` (`∑ i, w i = 0`), any permutation
   `τ : Equiv.Perm (Fin m)`, and any `a k : Fin m`,
   $$\mathrm{ballotPrefixSum}\;w\;(\tau \cdot \mathrm{addRight}\;a)\;k
     = \mathrm{ballotPrefixSum}\;w\;\tau\;(k + a) - \mathrm{ballotPrefixSum}\;w\;\tau\;a.$$
2. **Exact Cyclic-Orbit Uniqueness (`existsUnique_strictNegWalk_shift`)**:
   when all prefix sums `ballotPrefixSum w τ k` (`k : Fin m`) are pairwise distinct, every cyclic
   orbit `{τ * Equiv.addRight a | a : Fin m}` contains a **unique** shift `a` satisfying
   `IsStrictNegWalk w (τ * Equiv.addRight a)` (all internal vertices strictly below `0`).
3. **Exact Unconditioned Event Identity (`mul_card_strictNegWalk_filter_eq`)** and
   **Exact Count (`card_isStrictNegWalk_eq_factorial`)**:
   for every predicate `Q : Equiv.Perm (Fin m) → Prop`,
   $$m \cdot |\{\tau \in S_m : \mathrm{IsStrictNegWalk}\;w\;\tau \land Q(\tau)\}|
     = |\{\tau \in S_m : Q(\mathrm{shiftToMax}\;w\;\tau)\}|,$$
   and in particular `|{τ ∈ S_m : IsStrictNegWalk w τ}| = (m - 1)!` (exact probability `1 / m`).
-/

@[expose] public section

namespace Rwd

/-- All proper prefix sums (`k ≠ 0`) of `w ∘ τ` are strictly negative (`SupportingChord`). -/
def IsStrictNegWalk {m : ℕ} [NeZero m] (w : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : Prop :=
  ∀ k : Fin m, k ≠ 0 → ballotPrefixSum w τ k.val < 0

/-- **Zero-Sum Prefix Shift Identity**: shifting a zero-sum walk `w ∘ τ` cyclically by `a : Fin m`
subtracts the constant `ballotPrefixSum w τ a.val` from every vertex height. -/
theorem ballotPrefixSum_addRight_eq_sub {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (hzero : ∑ i : Fin m, w i = 0) (τ : Equiv.Perm (Fin m)) (a k : Fin m) :
    ballotPrefixSum w (τ * Equiv.addRight a) k.val =
      ballotPrefixSum w τ (k + a).val - ballotPrefixSum w τ a.val := by
  unfold ballotPrefixSum
  by_cases hwrap : k.val + a.val < m
  · have hka : (k + a).val = k.val + a.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hwrap]
    have hsplit : (Finset.univ.filter fun s : Fin m => s.val < (k + a).val) =
        (Finset.univ.filter fun s : Fin m => s.val < a.val) ∪
        (Finset.univ.filter fun s : Fin m => a.val ≤ s.val ∧ s.val < k.val + a.val) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hka]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun s : Fin m => s.val < a.val)
        (Finset.univ.filter fun s : Fin m => a.val ≤ s.val ∧ s.val < k.val + a.val) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hmid : ∑ r : Fin m with r.val < k.val, w ((τ * Equiv.addRight a) r) =
        ∑ s : Fin m with a.val ≤ s.val ∧ s.val < k.val + a.val, w (τ s) := by
      refine Finset.sum_bij (fun r _ => r + a) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hlt : r.val + a.val < m := by omega
        rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
        omega
      · intro r₁ _ r₂ _ h; exact add_right_cancel h
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨⟨s.val - a.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext
          rw [Fin.val_add]
          simp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      · intro r _; rfl
    rw [hsplit, Finset.sum_union hdisj, ← hmid]
    ring
  · have hge : m ≤ k.val + a.val := by omega
    have hka : (k + a).val = k.val + a.val - m := by
      rw [Fin.val_add]
      have hlt : k.val + a.val - m < m := by omega
      have h1 : k.val + a.val = (k.val + a.val - m) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      omega
    have hpart_r : (Finset.univ.filter fun r : Fin m => r.val < k.val) =
        (Finset.univ.filter fun r : Fin m => r.val < m - a.val) ∪
        (Finset.univ.filter fun r : Fin m => m - a.val ≤ r.val ∧ r.val < k.val) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj_r : Disjoint (Finset.univ.filter fun r : Fin m => r.val < m - a.val)
        (Finset.univ.filter fun r : Fin m => m - a.val ≤ r.val ∧ r.val < k.val) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have h1 : ∑ r : Fin m with r.val < m - a.val, w ((τ * Equiv.addRight a) r) =
        ∑ s : Fin m with a.val ≤ s.val, w (τ s) := by
      refine Finset.sum_bij (fun r _ => r + a) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro r₁ _ r₂ _ h; exact add_right_cancel h
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨⟨s.val - a.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext
          rw [Fin.val_add]
          simp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      · intro r _; rfl
    have h2 : ∑ r : Fin m with m - a.val ≤ r.val ∧ r.val < k.val,
          w ((τ * Equiv.addRight a) r) =
        ∑ s : Fin m with s.val < (k + a).val, w (τ s) := by
      refine Finset.sum_bij (fun r _ => r + a) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hlt : r.val + a.val - m < m := by omega
        have hmod : (r.val + a.val) % m = r.val + a.val - m := by
          have hadd : r.val + a.val = (r.val + a.val - m) + m := by omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [Fin.val_add, hmod, hka]
        omega
      · intro r₁ _ r₂ _ h; exact add_right_cancel h
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hka] at hs
        refine ⟨⟨s.val + m - a.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext
          rw [Fin.val_add]
          simp only
          have hadd : s.val + m - a.val + a.val = s.val + m := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
      · intro r _; rfl
    have htail : ∑ s : Fin m with s.val < a.val, w (τ s) +
        ∑ s : Fin m with a.val ≤ s.val, w (τ s) = 0 := by
      have hpart_s : (Finset.univ : Finset (Fin m)) =
          (Finset.univ.filter fun s : Fin m => s.val < a.val) ∪
          (Finset.univ.filter fun s : Fin m => a.val ≤ s.val) := by
        ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hdisj_s : Disjoint (Finset.univ.filter fun s : Fin m => s.val < a.val)
          (Finset.univ.filter fun s : Fin m => a.val ≤ s.val) := by
        rw [Finset.disjoint_left]
        intro s ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        omega
      rw [← Finset.sum_union hdisj_s, ← hpart_s, Equiv.sum_comp τ w, hzero]
    rw [hpart_r, Finset.sum_union hdisj_r, h1, h2]
    linarith

/-- **Unique Strict-Negative Shift in Every Cyclic Orbit**: when `w : Fin m → ℝ` has total sum `0`
and all prefix sums `ballotPrefixSum w τ k.val` are pairwise distinct, there is a unique shift
`a : Fin m` such that `IsStrictNegWalk w (τ * Equiv.addRight a)`. -/
theorem existsUnique_strictNegWalk_shift {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (hzero : ∑ i : Fin m, w i = 0) (τ : Equiv.Perm (Fin m))
    (hdist : ∀ a b : Fin m, a ≠ b → ballotPrefixSum w τ a.val ≠ ballotPrefixSum w τ b.val) :
    ∃! a : Fin m, IsStrictNegWalk w (τ * Equiv.addRight a) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ
    (fun x : Fin m => ballotPrefixSum w τ x.val) hne
  refine ⟨a, ?_, ?_⟩
  · intro k hk
    rw [ballotPrefixSum_addRight_eq_sub w hzero τ a k]
    have hle : ballotPrefixSum w τ (k + a).val ≤ ballotPrefixSum w τ a.val :=
      ha_max (k + a) (Finset.mem_univ _)
    have hne_ka : k + a ≠ a := by
      intro h
      have hk0 : k = 0 := by simpa using congrArg (· - a) h
      exact hk hk0
    have hne_val := hdist (k + a) a hne_ka
    exact sub_lt_zero.mpr (lt_of_le_of_ne hle hne_val)
  · intro b hb
    by_contra hba
    have hka := hb (a - b) (sub_ne_zero.mpr (Ne.symm hba))
    rw [ballotPrefixSum_addRight_eq_sub w hzero τ b (a - b), sub_add_cancel] at hka
    have hle : ballotPrefixSum w τ b.val ≤ ballotPrefixSum w τ a.val :=
      ha_max b (Finset.mem_univ _)
    linarith

open Classical in
/-- Canonical cyclic shift of `τ` to its unique `IsStrictNegWalk` representative (choosing `0`
if prefix sums are not distinct). -/
noncomputable def shiftToMax {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  if h : ∃ a : Fin m, IsStrictNegWalk w (τ * Equiv.addRight a) then
    τ * Equiv.addRight h.choose
  else
    τ

open Classical in
private lemma shiftToMax_spec {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (hzero : ∑ i : Fin m, w i = 0)
    (hdist : ∀ τ : Equiv.Perm (Fin m), ∀ a b : Fin m, a ≠ b →
      ballotPrefixSum w τ a.val ≠ ballotPrefixSum w τ b.val)
    (τ : Equiv.Perm (Fin m)) :
    IsStrictNegWalk w (shiftToMax w τ) ∧
      ∀ a : Fin m, IsStrictNegWalk w (τ * Equiv.addRight a) →
        τ * Equiv.addRight a = shiftToMax w τ := by
  have hu := existsUnique_strictNegWalk_shift w hzero τ (hdist τ)
  have hex : ∃ a : Fin m, IsStrictNegWalk w (τ * Equiv.addRight a) := hu.exists
  have hdef : shiftToMax w τ = τ * Equiv.addRight hex.choose := by
    simp only [shiftToMax, hex, ↓reduceDIte]
  rw [hdef]
  refine ⟨hex.choose_spec, ?_⟩
  intro a ha
  have heq : a = hex.choose := hu.unique ha hex.choose_spec
  rw [heq]

open Classical in
private lemma shiftToMax_mul_addRight {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (hzero : ∑ i : Fin m, w i = 0)
    (hdist : ∀ τ : Equiv.Perm (Fin m), ∀ a b : Fin m, a ≠ b →
      ballotPrefixSum w τ a.val ≠ ballotPrefixSum w τ b.val)
    (τ : Equiv.Perm (Fin m)) (c : Fin m) :
    shiftToMax w (τ * Equiv.addRight c) = shiftToMax w τ := by
  have hu := existsUnique_strictNegWalk_shift w hzero (τ * Equiv.addRight c) (hdist _)
  have hex : ∃ a : Fin m, IsStrictNegWalk w ((τ * Equiv.addRight c) * Equiv.addRight a) :=
    hu.exists
  have hrew : (τ * Equiv.addRight c) * Equiv.addRight hex.choose =
      τ * Equiv.addRight (hex.choose + c) := by
    rw [mul_assoc]
    congr 1
    apply Equiv.ext
    intro x
    simp [Equiv.addRight, add_assoc]
  have hneg : IsStrictNegWalk w (τ * Equiv.addRight (hex.choose + c)) := by
    rw [← hrew]
    exact hex.choose_spec
  have h2 := (shiftToMax_spec w hzero hdist τ).2 (hex.choose + c) hneg
  rw [← hrew] at h2
  have hdef : shiftToMax w (τ * Equiv.addRight c) =
      (τ * Equiv.addRight c) * Equiv.addRight hex.choose := by
    simp only [shiftToMax, hex, ↓reduceDIte]
  rw [hdef, h2]

open Classical in
private lemma shiftToMax_of_strictNeg {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (hzero : ∑ i : Fin m, w i = 0)
    (hdist : ∀ τ : Equiv.Perm (Fin m), ∀ a b : Fin m, a ≠ b →
      ballotPrefixSum w τ a.val ≠ ballotPrefixSum w τ b.val)
    {τ : Equiv.Perm (Fin m)} (hneg : IsStrictNegWalk w τ) :
    shiftToMax w τ = τ := by
  have h0 : Equiv.addRight (0 : Fin m) = 1 := by
    apply Equiv.ext
    intro x
    simp [Equiv.addRight]
  have h := (shiftToMax_spec w hzero hdist τ).2 0 (by simpa [h0] using hneg)
  simpa [h0] using h.symm

open Classical in
/-- **Exact Unconditioned Cyclic-Shift Representation**: for any zero-sum `w : Fin m → ℝ` with
distinct cyclic prefix sums and any predicate `Q : Equiv.Perm (Fin m) → Prop`,
`m * |{τ ∈ S_m : IsStrictNegWalk w τ ∧ Q τ}| = |{τ ∈ S_m : Q (shiftToMax w τ)}|`. -/
theorem mul_card_strictNegWalk_filter_eq {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (hzero : ∑ i : Fin m, w i = 0)
    (hdist : ∀ τ : Equiv.Perm (Fin m), ∀ a b : Fin m, a ≠ b →
      ballotPrefixSum w τ a.val ≠ ballotPrefixSum w τ b.val)
    (Q : Equiv.Perm (Fin m) → Prop) :
    m * (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
        IsStrictNegWalk w τ ∧ Q τ).card =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin m) => Q (shiftToMax w τ)).card := by
  let S := Finset.univ.filter fun τ : Equiv.Perm (Fin m) => IsStrictNegWalk w τ ∧ Q τ
  let T := Finset.univ.filter fun τ : Equiv.Perm (Fin m) => Q (shiftToMax w τ)
  have hcard_prod : (S ×ˢ (Finset.univ : Finset (Fin m))).card = m * S.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [← hcard_prod]
  refine Finset.card_bij (fun p _ => p.1 * Equiv.addRight p.2) ?_ ?_ ?_
  · rintro ⟨τ, a⟩ hp
    have hτ : IsStrictNegWalk w τ ∧ Q τ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [shiftToMax_mul_addRight w hzero hdist τ a,
        shiftToMax_of_strictNeg w hzero hdist hτ.1]
    exact hτ.2
  · rintro ⟨τ₁, a₁⟩ hp₁ ⟨τ₂, a₂⟩ hp₂ heq
    have hτ₁ : IsStrictNegWalk w τ₁ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2.1
    have hτ₂ : IsStrictNegWalk w τ₂ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2.1
    have hshift := congrArg (shiftToMax w) heq
    rw [shiftToMax_mul_addRight w hzero hdist τ₁ a₁,
        shiftToMax_of_strictNeg w hzero hdist hτ₁,
        shiftToMax_mul_addRight w hzero hdist τ₂ a₂,
        shiftToMax_of_strictNeg w hzero hdist hτ₂] at hshift
    subst hshift
    have ha_eq : Equiv.addRight a₁ = Equiv.addRight a₂ := mul_left_cancel heq
    have ha : a₁ = a₂ := by
      have h0 := Equiv.congr_fun ha_eq 0
      simpa [Equiv.addRight] using h0
    subst ha
    rfl
  · intro σ hσ
    have hQ : Q (shiftToMax w σ) := (Finset.mem_filter.mp hσ).2
    have hneg : IsStrictNegWalk w (shiftToMax w σ) :=
      (shiftToMax_spec w hzero hdist σ).1
    have hu := existsUnique_strictNegWalk_shift w hzero σ (hdist σ)
    have hex : ∃ a : Fin m, IsStrictNegWalk w (σ * Equiv.addRight a) := hu.exists
    have hdef : shiftToMax w σ = σ * Equiv.addRight hex.choose := by
      simp only [shiftToMax, hex, ↓reduceDIte]
    refine ⟨(shiftToMax w σ, -hex.choose), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hneg, hQ⟩⟩,
        Finset.mem_univ _⟩
    · rw [hdef, mul_assoc]
      have hcancel : Equiv.addRight hex.choose * Equiv.addRight (-hex.choose) = 1 := by
        apply Equiv.ext
        intro x
        simp [Equiv.addRight]
      rw [hcancel, mul_one]

open Classical in
/-- **Exact Count of `SupportingChord` Walks**: for `m ≥ 1`,
`m * |{τ ∈ S_m : IsStrictNegWalk w τ}| = m!`, i.e.,
`|{τ ∈ S_m : IsStrictNegWalk w τ}| = (m - 1)!`. -/
theorem card_isStrictNegWalk_eq_factorial {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (hzero : ∑ i : Fin m, w i = 0)
    (hdist : ∀ τ : Equiv.Perm (Fin m), ∀ a b : Fin m, a ≠ b →
      ballotPrefixSum w τ a.val ≠ ballotPrefixSum w τ b.val) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin m) => IsStrictNegWalk w τ).card =
      Nat.factorial (m - 1) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h := mul_card_strictNegWalk_filter_eq w hzero hdist (fun _ => True)
  simp only [and_true, Finset.filter_true, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at h
  have hfac : Nat.factorial m = m * Nat.factorial (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hfac] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

end Rwd
