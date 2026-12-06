/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.ConeComplementClosure

/-!
# Quarter-Gap Conical-Dust Closure & Equal-Ray Intermediate-Unbalanced 3-Ray Theorem

Extends `Rwd.ConeComplementClosure` from full typical gap `L₀ ≈ n / m` (`ρ ≥ 1 / 4`) to
quarter-gap `L₀ ≈ n / (4 m)` (`ρ ≥ 1 / 10`), crossing the zero-sum balance threshold and closing
intermediate-unbalanced equal-ray 3-ray step lists completely free of step-length hypotheses:

1. **`rho_multiGap_ge_tenth`**: If `p ≤ 1 / 2` and `1 / 4 ≤ L₀ * p`, then
   `(1 / 10 : ℝ) ≤ (1 - p) * (1 - (1 - p) ^ L₀)`.
2. **`treatProb_le_two_div_of_coneComplement_quarterGap`**: General `s.treatProb ≤ 2 / (n - 1)`
   for any planar `StepList n` (`4 ≤ n`) with core `H` of size `m ≥ max 160 (1000 * log (n + 2))`,
   `2 * (m + 1) ≤ n + 1`, `n + 1 ≤ 4 * L₀ * (m + 1)`, `m ≤ 4 * |B|`, `m ≤ 4 * |C|`, and
   `L₀ * y_max ≤ y₀`.
3. **`treatProb_le_two_div_of_threeRay_equalRay_unbalanced`**: Completely step-length-free
   `s.treatProb ≤ 2 / ((n : ℝ) - 1)` for every normalized 3-ray `StepList n` with equal step
   lengths on each ray whenever `nC ≤ nB ≤ 3 * nC`, `4 * (nB + nC) ≤ nA`, `160 ≤ nB + nC`, and
   `1000 * log (n + 2) ≤ nB + nC` (closing the intermediate-unbalanced 3-ray wedge where
   `nA` is arbitrarily large while `nB, nC = Ω(log n)`).
-/

@[expose] public section

namespace Rwd

namespace ConeComplementSubGap

open StepList ConeComplementMultiGap ThreeRayHex

/-- **Quarter-Gap Constant-Density Lower Bound**:
If `p ≤ 1 / 2` and `1 / 4 ≤ L₀ * p`, then `(1 / 10 : ℝ) ≤ (1 - p) * (1 - (1 - p) ^ L₀)`. -/
lemma rho_multiGap_ge_tenth {p : ℝ} {L₀ : ℕ} (hp1 : p ≤ 1 / 2)
    (hLp : (1 / 4 : ℝ) ≤ (L₀ : ℝ) * p) :
    (1 / 10 : ℝ) ≤ (1 - p) * (1 - (1 - p) ^ L₀) := by
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have hle_exp : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p); linarith
  have hpow_le : (1 - p) ^ L₀ ≤ Real.exp (-(1 / 4 : ℝ)) := by
    calc (1 - p) ^ L₀ ≤ (Real.exp (-p)) ^ L₀ := pow_le_pow_left₀ h1p_nonneg hle_exp L₀
      _ = Real.exp ((L₀ : ℝ) * (-p)) := (Real.exp_natCast_mul L₀ (-p)).symm
      _ ≤ Real.exp (-(1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hexp_le : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
      have := Real.add_one_le_exp (1 / 4 : ℝ); linarith
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5 / 4) h54
    linarith
  have hfactor2 : (1 / 5 : ℝ) ≤ 1 - (1 - p) ^ L₀ := by linarith
  nlinarith

/-- **General Quarter-Gap Balanced-Core + Conical-Dust `2 / (n - 1)` Closure Theorem**:
Closes `s.treatProb ≤ 2 / ((n : ℝ) - 1)` whenever `4 ≤ n`, `160 ≤ m`,
`1000 * log (n + 2) ≤ m`, `2 * (m + 1) ≤ n + 1`, `n + 1 ≤ 4 * L₀ * (m + 1)`,
`m ≤ 4 * |B|`, `m ≤ 4 * |C|`, and `L₀ * y_max ≤ y₀`. -/
theorem treatProb_le_two_div_of_coneComplement_quarterGap {n m L₀ : ℕ}
    (hn : 4 ≤ n) (hm160 : 160 ≤ m) (hmlog : 1000 * Real.log ((n : ℝ) + 2) ≤ (m : ℝ))
    (h2m : 2 * (m + 1) ≤ n + 1) (h4L₀m : n + 1 ≤ 4 * L₀ * (m + 1))
    (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (B C : Finset (Fin n)) (hBH : B ⊆ H) (hCH : C ⊆ H) (hBC : Disjoint B C)
    (hB4 : m ≤ 4 * B.card) (hC4 : m ≤ 4 * C.card)
    {α y₀ y_max : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀) (hymax_nonneg : 0 ≤ y_max)
    (hL₀_ymax : (L₀ : ℝ) * y_max ≤ y₀)
    (hB : ∀ b ∈ B, y₀ ≤ (s.steps b).2 ∧ α * (s.steps b).2 < (s.steps b).1)
    (hC : ∀ c ∈ C, y₀ ≤ (s.steps c).2 ∧ (s.steps c).1 < -α * (s.steps c).2)
    (hcone : ∀ a : Fin n, a ∉ H →
      0 < -(s.steps a).2 ∧ -(s.steps a).2 ≤ y_max ∧ |(s.steps a).1| ≤ α * (-(s.steps a).2)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  let p : ℝ := ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  let ρ : ℝ := (1 - p) * (1 - (1 - p) ^ L₀)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp1 : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ hn1_pos (by norm_num)]
    have h2mR : 2 * ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h2m
    linarith
  have hLp : (1 / 4 : ℝ) ≤ (L₀ : ℝ) * p := by
    dsimp only [p]
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) hn1_pos]
    have hR : ((n + 1 : ℕ) : ℝ) ≤ 4 * (L₀ : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h4L₀m
    linarith
  have hρ : (1 / 10 : ℝ) ≤ ρ := rho_multiGap_ge_tenth hp1 hLp
  let k : ℕ := m / 40 - 1
  have hk_ge : m ≤ 80 * k := by omega
  have h40k : 40 * k + 40 ≤ m + 1 := by omega
  have hkB : 2 * k ≤ B.card := by omega
  have hkC : 2 * k ≤ C.card := by omega
  have hthresh : (2 * k + 2 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((m + 1 : ℕ) : ℝ) * ρ := by
    have h40kR : 40 * (k : ℝ) + 40 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h40k
    nlinarith
  have hbase := treatProb_le_coneComplement_multiGap (by omega) (by omega) s H hH B C
    hBH hCH hBC hα hy₀ hymax_nonneg hL₀_ymax hB hC hcone k hkB hkC (δ := 1 / 2)
    (by norm_num) hthresh
  have hn_R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hlog_pos : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  -- Term 1: `(n + 1)(n + 2) exp(-((1/2)^2 * ((m + 1) * ρ)) / 2) ≤ 1 / (n - 1)`
  have hterm1 : ((n : ℝ) + 1) * ((n : ℝ) + 2) *
      Real.exp (-((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2) ≤ 1 / ((n : ℝ) - 1) := by
    have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hexp_arg : -((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2 ≤
        -(3 * Real.log ((n : ℝ) + 2)) := by
      have h1 : ((m + 1 : ℕ) : ℝ) / 80 ≤ (1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ) / 2 := by
        nlinarith
      push_cast at h1 ⊢
      linarith
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2) ≤
        1 / (((n : ℝ) + 2) ^ 3) := by
      calc Real.exp (-((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2)
          ≤ Real.exp (-(3 * Real.log ((n : ℝ) + 2))) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp (Real.log ((n : ℝ) + 2)))⁻¹ ^ 3 := by
            rw [Real.exp_neg,
              show (3 : ℝ) * Real.log ((n : ℝ) + 2) = ((3 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)
                by norm_num,
              Real.exp_natCast_mul, inv_pow]
        _ = 1 / (((n : ℝ) + 2) ^ 3) := by rw [Real.exp_log hn2_pos, one_div, inv_pow]
    calc ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          Real.exp (-((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2)
        ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * (1 / (((n : ℝ) + 2) ^ 3)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 1 / ((n : ℝ) - 1) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hn1_pos']
          nlinarith
  -- Term 2: `(1 - 2 (|B| - 2k)(|C| - 2k) / (m(m - 1))) ^ k ≤ 1 / (n - 1)`
  have hterm2 : (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
      ((m * (m - 1) : ℕ) : ℝ)) ^ k ≤ 1 / ((n : ℝ) - 1) := by
    have hB_gap : m ≤ 5 * (B.card - 2 * k) := by omega
    have hC_gap : m ≤ 5 * (C.card - 2 * k) := by omega
    have hprod_nat : m * (m - 1) ≤ 25 * ((B.card - 2 * k) * (C.card - 2 * k)) := by
      have h1 : m * m ≤ (5 * (B.card - 2 * k)) * (5 * (C.card - 2 * k)) :=
        Nat.mul_le_mul hB_gap hC_gap
      have h2 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      linarith
    have hden_pos : (0 : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m - 1)
    have hfrac_ge : (2 / 25 : ℝ) ≤
        2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      have hR : ((m * (m - 1) : ℕ) : ℝ) ≤ 25 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) := by
        exact_mod_cast hprod_nat
      linarith
    have hbase_nn : 0 ≤ 1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
        ((m * (m - 1) : ℕ) : ℝ) := by
      have hsubB : B.card - 2 * k ≤ B.card := Nat.sub_le _ _
      have hsubC : C.card - 2 * k ≤ C.card := Nat.sub_le _ _
      have hBC_sum : B.card + C.card ≤ m := by
        rw [← hH, ← Finset.card_union_of_disjoint hBC]
        exact Finset.card_le_card (Finset.union_subset hBH hCH)
      have hR : 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) ≤
          ((m * (m - 1) : ℕ) : ℝ) := by
        have h1 : (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) ≤
            (B.card : ℝ) * (C.card : ℝ) := by
          exact_mod_cast Nat.mul_le_mul hsubB hsubC
        have hsumR : (B.card : ℝ) + (C.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hBC_sum
        have hmR : (160 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm160
        have hcast : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hcast]
        nlinarith [sq_nonneg ((B.card : ℝ) - (C.card : ℝ))]
      rw [sub_nonneg, div_le_one hden_pos]
      exact hR
    have hle_exp : 1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
        ((m * (m - 1) : ℕ) : ℝ) ≤ Real.exp (-(2 / 25 : ℝ)) := by
      have h1 := Real.add_one_le_exp (-(2 / 25 : ℝ))
      linarith
    have hk_R : (m : ℝ) ≤ 80 * (k : ℝ) := by exact_mod_cast hk_ge
    calc (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
            ((m * (m - 1) : ℕ) : ℝ)) ^ k
        ≤ (Real.exp (-(2 / 25 : ℝ))) ^ k := pow_le_pow_left₀ hbase_nn hle_exp k
      _ = Real.exp ((k : ℝ) * (-(2 / 25 : ℝ))) := (Real.exp_natCast_mul k _).symm
      _ ≤ Real.exp (-Real.log ((n : ℝ) + 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / ((n : ℝ) + 2) := by rw [Real.exp_neg, Real.exp_log hn2_pos, one_div]
      _ ≤ 1 / ((n : ℝ) - 1) := one_div_le_one_div_of_le hn1_pos' (by linarith)
  calc s.treatProb
      ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          Real.exp (-((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2) +
          (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
            ((m * (m - 1) : ℕ) : ℝ)) ^ k := hbase
    _ ≤ 1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 1) := add_le_add hterm1 hterm2
    _ = 2 / ((n : ℝ) - 1) := by ring

/-- Explicit `GL₂(ℝ)` equivalence sending `A = (1, 0) ↦ (0, -2)`, `B = (0, 1) ↦ (2, 1)`, and
`C = (-1, -1) ↦ (-2, 1)`. -/
private noncomputable def threeRayConeEquiv' : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (2 * p.2, -2 * p.1 + p.2)
      map_add' := fun _ _ => by ext <;> simp <;> ring
      map_smul' := fun _ _ => by ext <;> simp <;> ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => (q.1 / 4 - q.2 / 2, q.1 / 2)
      map_add' := fun _ _ => by ext <;> simp <;> ring
      map_smul' := fun _ _ => by ext <;> simp <;> ring }
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun q => by ext <;> simp [f, g] <;> ring)
    (LinearMap.ext fun p => by ext <;> simp [f, g]; ring)

/-- **Step-Length-Free Equal-Ray Intermediate-Unbalanced 3-Ray `2 / (n - 1)` Theorem**:
For any normalized 3-ray `StepList n` (`OnNormRay`) with equal step lengths on each ray
(`a` on `A`, `b` on `B`, `c` on `C`), whenever `nC ≤ nB ≤ 3 * nC`, `4 * (nB + nC) ≤ nA`,
`160 ≤ nB + nC`, and `1000 * log (n + 2) ≤ nB + nC`,
`s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_two_div_of_threeRay_equalRay_unbalanced {n nA nB nC : ℕ}
    (s : StepList n) (τ : Fin n → NormRay)
    (hray : ∀ i : Fin n, OnNormRay (τ i) (s.steps i))
    (hcardA : (Finset.univ.filter fun i : Fin n => τ i = .A).card = nA)
    (hcardB : (Finset.univ.filter fun i : Fin n => τ i = .B).card = nB)
    (hcardC : (Finset.univ.filter fun i : Fin n => τ i = .C).card = nC)
    (hCB : nC ≤ nB) (hB3C : nB ≤ 3 * nC) (hA4m : 4 * (nB + nC) ≤ nA)
    (hm160 : 160 ≤ nB + nC)
    (hmlog : 1000 * Real.log ((n : ℝ) + 2) ≤ ((nB + nC : ℕ) : ℝ))
    {a b c : ℝ}
    (hA_eq : ∀ i : Fin n, τ i = .A → (s.steps i).1 = a)
    (hB_eq : ∀ j : Fin n, τ j = .B → (s.steps j).2 = b)
    (hC_eq : ∀ r : Fin n, τ r = .C → -(s.steps r).1 = c) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => τ i = .A
  let B : Finset (Fin n) := Finset.univ.filter fun i => τ i = .B
  let C : Finset (Fin n) := Finset.univ.filter fun i => τ i = .C
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; cases e2
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; cases e2
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; cases e2
  have hunion : A ∪ (B ∪ C) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      A, B, C]
    cases τ x <;> simp
  have hsum_n : nA + (nB + nC) = n := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
      Finset.card_union_of_disjoint hBC, hcardA, hcardB, hcardC, Finset.card_univ,
      Fintype.card_fin] at hc
    exact hc
  -- Zero-sum coordinate balance: `nA * a = nC * c` and `nB * b = nC * c`
  have hbal_x : (nA : ℝ) * a = (nC : ℝ) * c := by
    have h0 : ∑ i : Fin n, (s.steps i).1 = 0 := by
      rw [← Prod.fst_sum, s.sum_eq_zero]; rfl
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
      Finset.sum_union hBC] at h0
    have hsA : ∑ i ∈ A, (s.steps i).1 = (nA : ℝ) * a := by
      calc ∑ i ∈ A, (s.steps i).1 = ∑ _i ∈ A, a :=
            Finset.sum_congr rfl fun i hi => hA_eq i (Finset.mem_filter.mp hi).2
        _ = (nA : ℝ) * a := by rw [Finset.sum_const, hcardA, nsmul_eq_mul]
    have hsB : ∑ j ∈ B, (s.steps j).1 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have h := hray j; rw [(Finset.mem_filter.mp hj).2] at h
        exact (by simpa [OnNormRay] using h : (s.steps j).1 = 0 ∧ 0 < (s.steps j).2).1
    have hsC : ∑ r ∈ C, (s.steps r).1 = -((nC : ℝ) * c) := by
      calc ∑ r ∈ C, (s.steps r).1 = ∑ _r ∈ C, (-c) :=
            Finset.sum_congr rfl fun r hr => by linarith [hC_eq r (Finset.mem_filter.mp hr).2]
        _ = -((nC : ℝ) * c) := by rw [Finset.sum_const, hcardC, nsmul_eq_mul]; ring
    linarith
  have hbal_y : (nB : ℝ) * b = (nC : ℝ) * c := by
    have h0 : ∑ i : Fin n, (s.steps i).2 = 0 := by
      rw [← Prod.snd_sum, s.sum_eq_zero]; rfl
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
      Finset.sum_union hBC] at h0
    have hsA : ∑ i ∈ A, (s.steps i).2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h := hray i; rw [(Finset.mem_filter.mp hi).2] at h
        exact (by simpa [OnNormRay] using h : 0 < (s.steps i).1 ∧ (s.steps i).2 = 0).2
    have hsB : ∑ j ∈ B, (s.steps j).2 = (nB : ℝ) * b := by
      calc ∑ j ∈ B, (s.steps j).2 = ∑ _j ∈ B, b :=
            Finset.sum_congr rfl fun j hj => hB_eq j (Finset.mem_filter.mp hj).2
        _ = (nB : ℝ) * b := by rw [Finset.sum_const, hcardB, nsmul_eq_mul]
    have hsC : ∑ r ∈ C, (s.steps r).2 = -((nC : ℝ) * c) := by
      calc ∑ r ∈ C, (s.steps r).2 = ∑ _r ∈ C, (-c) :=
            Finset.sum_congr rfl fun r hr => by
              have h := hray r; rw [(Finset.mem_filter.mp hr).2] at h
              have h2 := (by simpa [OnNormRay] using h :
                (s.steps r).1 < 0 ∧ (s.steps r).2 = (s.steps r).1).2
              linarith [hC_eq r (Finset.mem_filter.mp hr).2]
        _ = -((nC : ℝ) * c) := by rw [Finset.sum_const, hcardC, nsmul_eq_mul]; ring
    linarith
  -- Positivity of `a, b, c` and `b ≤ c`
  have ha_pos : 0 < a := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hcardA]; omega : 0 < A.card)
    have hτ := (Finset.mem_filter.mp hi₀).2
    have h := hray i₀; rw [hτ] at h
    have h1 := (by simpa [OnNormRay] using h : 0 < (s.steps i₀).1 ∧ (s.steps i₀).2 = 0).1
    linarith [hA_eq i₀ hτ]
  have hb_pos : 0 < b := by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [hcardB]; omega : 0 < B.card)
    have hτ := (Finset.mem_filter.mp hj₀).2
    have h := hray j₀; rw [hτ] at h
    have h2 := (by simpa [OnNormRay] using h : (s.steps j₀).1 = 0 ∧ 0 < (s.steps j₀).2).2
    linarith [hB_eq j₀ hτ]
  have hbc : b ≤ c := by
    have hCB_R : (nC : ℝ) ≤ (nB : ℝ) := by exact_mod_cast hCB
    have hnC_pos : (0 : ℝ) < (nC : ℝ) := by exact_mod_cast (by omega : 0 < nC)
    nlinarith
  -- Choose quarter-gap `L₀ = (n + 1) / (4 * (m + 1)) + 1`
  let m : ℕ := nB + nC
  let L₀ : ℕ := (n + 1) / (4 * (m + 1)) + 1
  have h4L₀m : n + 1 ≤ 4 * L₀ * (m + 1) := by
    have hdiv := Nat.lt_div_mul_add (a := n + 1) (b := 4 * (m + 1)) (by omega)
    dsimp only [L₀]; nlinarith
  have h2L₀nB : 2 * L₀ * nB ≤ nA := by
    have hmul : 4 * (m + 1) * (L₀ - 1) ≤ n + 1 := by
      dsimp only [L₀]; rw [Nat.add_sub_cancel]; exact Nat.mul_div_le (n + 1) (4 * (m + 1))
    have hstep1 : 8 * (m + 1) * nB * (L₀ - 1) ≤ 2 * nB * (n + 1) := by
      have := Nat.mul_le_mul_left (2 * nB) hmul
      linarith
    have hstep2 : 8 * (m + 1) * nB * L₀ ≤ 2 * nB * (n + 1) + 8 * (m + 1) * nB := by
      have hL1 : L₀ = (L₀ - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le _))).symm
      calc 8 * (m + 1) * nB * L₀ = 8 * (m + 1) * nB * ((L₀ - 1) + 1) := by rw [← hL1]
        _ = 8 * (m + 1) * nB * (L₀ - 1) + 8 * (m + 1) * nB := by ring
        _ ≤ 2 * nB * (n + 1) + 8 * (m + 1) * nB := Nat.add_le_add_right hstep1 _
    have h4nB : 4 * nB ≤ 3 * m := by omega
    have h16 : 16 * (m + 1) * (2 * L₀ * nB) ≤ 16 * (m + 1) * nA := by
      have hA : 4 * m ≤ nA := hA4m
      have hn_eq : n = nA + m := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left h16 (by omega)
  have hL₀_a : (L₀ : ℝ) * (2 * a) ≤ b := by
    have h2R : 2 * (L₀ : ℝ) * (nB : ℝ) ≤ (nA : ℝ) := by exact_mod_cast h2L₀nB
    have hnB_pos : (0 : ℝ) < (nB : ℝ) := by exact_mod_cast (by omega : 0 < nB)
    have hna_eq : (nA : ℝ) * a = (nB : ℝ) * b := by linarith
    nlinarith
  let s' := s.mapLinear threeRayConeEquiv'
  rw [← s.treatProb_mapLinear threeRayConeEquiv']
  let H : Finset (Fin n) := B ∪ C
  have hH_card : H.card = m := by rw [Finset.card_union_of_disjoint hBC, hcardB, hcardC]
  refine treatProb_le_two_div_of_coneComplement_quarterGap (by omega) hm160 hmlog
    (by omega) h4L₀m s' H hH_card B C Finset.subset_union_left Finset.subset_union_right hBC
    (by rw [hcardB]; omega) (by rw [hcardC]; omega) (α := 1) (y₀ := b) (y_max := 2 * a)
    (by norm_num) hb_pos (by linarith) hL₀_a ?_ ?_ ?_
  · intro j hj
    have hτ : τ j = .B := (Finset.mem_filter.mp hj).2
    have h := hray j; rw [hτ] at h
    have hj_eq := hB_eq j hτ
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h : (s.steps j).1 = 0 ∧ 0 < (s.steps j).2)
    change b ≤ -2 * (s.steps j).1 + (s.steps j).2 ∧
      1 * (-2 * (s.steps j).1 + (s.steps j).2) < 2 * (s.steps j).2
    rw [h1]; constructor <;> linarith
  · intro r hr
    have hτ : τ r = .C := (Finset.mem_filter.mp hr).2
    have h := hray r; rw [hτ] at h
    have hr_eq := hC_eq r hτ
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h :
      (s.steps r).1 < 0 ∧ (s.steps r).2 = (s.steps r).1)
    change b ≤ -2 * (s.steps r).1 + (s.steps r).2 ∧
      2 * (s.steps r).2 < -1 * (-2 * (s.steps r).1 + (s.steps r).2)
    rw [h2]; constructor <;> linarith
  · intro i hi
    have hτ : τ i = .A := by
      cases h : τ i with
      | A => rfl
      | B =>
        exact absurd (Finset.mem_union_left C (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) hi
      | C =>
        exact absurd (Finset.mem_union_right B (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) hi
    have h := hray i; rw [hτ] at h
    have hi_eq := hA_eq i hτ
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h : 0 < (s.steps i).1 ∧ (s.steps i).2 = 0)
    change 0 < -(-2 * (s.steps i).1 + (s.steps i).2) ∧
      -(-2 * (s.steps i).1 + (s.steps i).2) ≤ 2 * a ∧
      |2 * (s.steps i).2| ≤ 1 * (-(-2 * (s.steps i).1 + (s.steps i).2))
    rw [h2, mul_zero, abs_zero]
    exact ⟨by linarith, by linarith, by linarith⟩

end ConeComplementSubGap

end Rwd
