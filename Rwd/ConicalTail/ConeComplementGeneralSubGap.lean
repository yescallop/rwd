/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.ConeComplementSubGap

/-!
# General Sub-Gap Conical-Dust Closure & Bounded-Ratio Unbalanced 3-Ray Theorem

Generalizes `Rwd.ConeComplementSubGap` from `c = 4` (`ρ ≥ 1 / 10`) and equal ray lengths to
**arbitrary** sub-gap parameter `c ≥ 1` (`ρ ≥ 1 / (2 (c + 1))`), arbitrary unbalanced core cones
`B, C ⊆ H`, and bounded-ratio arbitrary-aspect-ratio 3-ray step lists:

1. **`rho_multiGap_ge_inv`**: For every `c : ℝ` (`0 < c`), if `p ≤ 1 / 2` and `1 / c ≤ L₀ * p`,
   then `1 / (2 * (c + 1)) ≤ (1 - p) * (1 - (1 - p) ^ L₀)`.
2. **`treatProb_le_two_div_of_coneComplement_generalSubGap`**: General `s.treatProb ≤ 2 / (n - 1)`
   for any planar `StepList n` (`4 ≤ n`), any `c ≥ 1`, any core `H` (`|H| = m ≥ 4`,
   `2 * (m + 1) ≤ n + 1`, `n + 1 ≤ c * L₀ * (m + 1)`), any disjoint `B, C ⊆ H`, and any `k` with:
   - `8 * (c + 1) * (k + 1) ≤ m + 1`, `2 * k ≤ B.card`, `2 * k ≤ C.card`,
   - `48 * (c + 1) * log (n + 2) ≤ m + 1`,
   - `m * (m - 1) * log (n + 2) ≤ 2 * k * (B.card - 2 * k) * (C.card - 2 * k)`.
3. **`treatProb_le_two_div_of_threeRay_boundedRatio_unbalanced`**: Closes normalized 3-ray step
   lists with arbitrary bounded ray-length spread `R ≥ 1` (`a_i ≤ R * (S / nA)`,
   `b_j ≥ (S / nB) / R`, `c_r ≥ (S / nC) / R`) and arbitrary aspect ratio `nC ≤ nB` whenever
   `8 * R^2 * (nB + nC) ≤ nA` and `nC` satisfies the explicit `O_{R, K}(log n)` threshold.
-/

@[expose] public section

namespace Rwd

namespace ConeComplementGeneralSubGap

open StepList ConeComplementMultiGap ThreeRayHex

/-- **General `1 / c`-Sub-Gap Constant-Density Lower Bound**:
For any `c > 0`, if `p ≤ 1 / 2` and `1 / c ≤ L₀ * p`, then
`1 / (2 * (c + 1)) ≤ (1 - p) * (1 - (1 - p) ^ L₀)`. -/
lemma rho_multiGap_ge_inv {c p : ℝ} {L₀ : ℕ} (hc : 0 < c) (hp1 : p ≤ 1 / 2)
    (hLp : 1 / c ≤ (L₀ : ℝ) * p) :
    1 / (2 * (c + 1)) ≤ (1 - p) * (1 - (1 - p) ^ L₀) := by
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have hle_exp : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p); linarith
  have hpow_le : (1 - p) ^ L₀ ≤ Real.exp (-(1 / c)) := by
    calc (1 - p) ^ L₀ ≤ (Real.exp (-p)) ^ L₀ := pow_le_pow_left₀ h1p_nonneg hle_exp L₀
      _ = Real.exp ((L₀ : ℝ) * (-p)) := (Real.exp_natCast_mul L₀ (-p)).symm
      _ ≤ Real.exp (-(1 / c)) := Real.exp_le_exp.mpr (by linarith)
  have hexp_le : Real.exp (-(1 / c)) ≤ c / (c + 1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hge : (c + 1) / c ≤ Real.exp (1 / c) := by
      have h1 := Real.add_one_le_exp (1 / c)
      have h2 : (c + 1) / c = 1 / c + 1 := by field_simp [hc.ne']; ring
      linarith
    have hpos : 0 < (c + 1) / c := div_pos (by linarith) hc
    have hdiv := one_div_le_one_div_of_le hpos hge
    have hinv : 1 / ((c + 1) / c) = c / (c + 1) := by
      field_simp [hc.ne', (show c + 1 ≠ 0 by linarith)]
    linarith
  have hfactor2 : 1 / (c + 1) ≤ 1 - (1 - p) ^ L₀ := by
    have h1 : 1 - c / (c + 1) = 1 / (c + 1) := by field_simp [(show c + 1 ≠ 0 by linarith)]; ring
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - p := by linarith
  have hmul : (1 / 2 : ℝ) * (1 / (c + 1)) ≤ (1 - p) * (1 - (1 - p) ^ L₀) :=
    mul_le_mul hhalf hfactor2 (by positivity) h1p_nonneg
  have heq : (1 / 2 : ℝ) * (1 / (c + 1)) = 1 / (2 * (c + 1)) := by
    field_simp [(show c + 1 ≠ 0 by linarith)]
  linarith

/-- **General Sub-Gap Conical-Dust `2 / (n - 1)` Closure Theorem**:
For any `c ≥ 1`, any planar `StepList n` (`4 ≤ n`), any core `H` (`|H| = m ≥ 4`,
`2 * (m + 1) ≤ n + 1`, `n + 1 ≤ c * L₀ * (m + 1)`), any disjoint `B, C ⊆ H`, and any `k`
satisfying `8 * (c + 1) * (k + 1) ≤ m + 1`, `2 * k ≤ |B|`, `2 * k ≤ |C|`,
`48 * (c + 1) * log (n + 2) ≤ m + 1`, and
`m * (m - 1) * log (n + 2) ≤ 2 * k * (|B| - 2 * k) * (|C| - 2 * k)`,
`s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_two_div_of_coneComplement_generalSubGap {n m L₀ c k : ℕ}
    (hn : 4 ≤ n) (hm4 : 4 ≤ m) (hc1 : 1 ≤ c)
    (h2m : 2 * (m + 1) ≤ n + 1) (hcL₀m : n + 1 ≤ c * L₀ * (m + 1))
    (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (B C : Finset (Fin n)) (hBH : B ⊆ H) (hCH : C ⊆ H) (hBC : Disjoint B C)
    (hkB : 2 * k ≤ B.card) (hkC : 2 * k ≤ C.card)
    (hkm : 8 * (c + 1) * (k + 1) ≤ m + 1)
    (hmlog : 48 * ((c + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤ ((m + 1 : ℕ) : ℝ))
    (hklog : ((m * (m - 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤
      2 * (k : ℝ) * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ))
    {α y₀ y_max : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀) (hymax_nonneg : 0 ≤ y_max)
    (hL₀_ymax : (L₀ : ℝ) * y_max ≤ y₀)
    (hB : ∀ b ∈ B, y₀ ≤ (s.steps b).2 ∧ α * (s.steps b).2 < (s.steps b).1)
    (hC : ∀ c' ∈ C, y₀ ≤ (s.steps c').2 ∧ (s.steps c').1 < -α * (s.steps c').2)
    (hcone : ∀ a : Fin n, a ∉ H →
      0 < -(s.steps a).2 ∧ -(s.steps a).2 ≤ y_max ∧ |(s.steps a).1| ≤ α * (-(s.steps a).2)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  let p : ℝ := ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  let ρ : ℝ := (1 - p) * (1 - (1 - p) ^ L₀)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by linarith
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp1 : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ hn1_pos (by norm_num)]
    have h2mR : 2 * ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h2m
    linarith
  have hLp : 1 / (c : ℝ) ≤ (L₀ : ℝ) * p := by
    dsimp only [p]
    rw [← mul_div_assoc, div_le_div_iff₀ hc_pos hn1_pos]
    have hR : ((n + 1 : ℕ) : ℝ) ≤ (c : ℝ) * (L₀ : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcL₀m
    linarith
  have hρ : 1 / (2 * ((c : ℝ) + 1)) ≤ ρ := rho_multiGap_ge_inv hc_pos hp1 hLp
  have hthresh : (2 * k + 2 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((m + 1 : ℕ) : ℝ) * ρ := by
    have hkmR : 8 * ((c : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hkm
    have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (1 / (2 * ((c : ℝ) + 1))) ≤
        (1 - (1 / 2 : ℝ)) * ((m + 1 : ℕ) : ℝ) * ρ := by
      have : (1 - (1 / 2 : ℝ)) * ((m + 1 : ℕ) : ℝ) = (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hρ (by positivity)
    have h2 : (2 * (k : ℝ) + 2) ≤ (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (1 / (2 * ((c : ℝ) + 1))) := by
      rw [show (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (1 / (2 * ((c : ℝ) + 1))) =
        ((m + 1 : ℕ) : ℝ) / (4 * ((c : ℝ) + 1)) by field_simp [hc1_pos.ne']; ring,
        le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hbase := treatProb_le_coneComplement_multiGap hm4 (by omega) s H hH B C
    hBH hCH hBC hα hy₀ hymax_nonneg hL₀_ymax hB hC hcone k hkB hkC (δ := 1 / 2)
    (by norm_num) hthresh
  have hn_R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  -- Term 1
  have hterm1 : ((n : ℝ) + 1) * ((n : ℝ) + 2) *
      Real.exp (-((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2) ≤ 1 / ((n : ℝ) - 1) := by
    have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((m + 1 : ℕ) : ℝ) / (16 * ((c : ℝ) + 1)) ≤
        (1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hρ (show 0 ≤ ((m + 1 : ℕ) : ℝ) / 8 by positivity)
      have heq1 : ((m + 1 : ℕ) : ℝ) / 8 * (1 / (2 * ((c : ℝ) + 1))) =
          ((m + 1 : ℕ) : ℝ) / (16 * ((c : ℝ) + 1)) := by field_simp [hc1_pos.ne']; ring
      have heq2 : ((m + 1 : ℕ) : ℝ) / 8 * ρ = (1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ) / 2 := by
        ring
      linarith
    have hmlog' : 48 * ((c : ℝ) + 1) * Real.log ((n : ℝ) + 2) ≤ ((m + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hmlog
    have h3log : 3 * Real.log ((n : ℝ) + 2) ≤ ((m + 1 : ℕ) : ℝ) / (16 * ((c : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2) ≤
        1 / (((n : ℝ) + 2) ^ 3) := by
      calc Real.exp (-((1 / 2 : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2)
          ≤ Real.exp (-(3 * Real.log ((n : ℝ) + 2))) := Real.exp_le_exp.mpr (by linarith)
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
  -- Term 2
  have hterm2 : (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
      ((m * (m - 1) : ℕ) : ℝ)) ^ k ≤ 1 / ((n : ℝ) - 1) := by
    have hden_pos : (0 : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m - 1)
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
        have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
        have hcast : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hcast]
        nlinarith [sq_nonneg ((B.card : ℝ) - (C.card : ℝ))]
      rw [sub_nonneg, div_le_one hden_pos]
      exact hR
    let q : ℝ := 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)
    have hle_exp : 1 - q ≤ Real.exp (-q) := by
      have := Real.add_one_le_exp (-q); linarith
    have hkq : Real.log ((n : ℝ) + 2) ≤ (k : ℝ) * q := by
      dsimp only [q]
      rw [← mul_div_assoc, le_div_iff₀ hden_pos]
      linarith
    calc (1 - q) ^ k
        ≤ (Real.exp (-q)) ^ k := pow_le_pow_left₀ hbase_nn hle_exp k
      _ = Real.exp ((k : ℝ) * (-q)) := (Real.exp_natCast_mul k (-q)).symm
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
private noncomputable def threeRayConeEquiv'' : Plane ≃ₗ[ℝ] Plane :=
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

/-- **Bounded-Ratio Arbitrary-Aspect-Ratio Unbalanced 3-Ray `2 / (n - 1)` Theorem**:
For any normalized 3-ray `StepList n` (`OnNormRay`) with ray counts `(nA, nB, nC)` (`nC ≤ nB`,
`m = nB + nC`), ray-length spread `R ≥ 1` (`a_i ≤ R * (S / nA)`, `b_j ≥ (S / nB) / R`,
`c_r ≥ (S / nC) / R` where `S = ∑_{i ∈ A} a_i`), and `c = 8 * R ^ 2`, if `8 * R^2 * m ≤ nA`
and there exists `k` with `8 * (c + 1) * (k + 1) ≤ m + 1`, `2 * k ≤ nC`,
`48 * (c + 1) * log (n + 2) ≤ m + 1`, and
`m * (m - 1) * log (n + 2) ≤ 2 * k * (nB - 2 * k) * (nC - 2 * k)`,
then `s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_two_div_of_threeRay_boundedRatio_unbalanced {n nA nB nC R k : ℕ}
    (hR1 : 1 ≤ R) (hC1 : 1 ≤ nC) (hCB : nC ≤ nB) (hm4 : 4 ≤ nB + nC)
    (hA_big : 8 * R ^ 2 * (nB + nC) ≤ nA)
    (s : StepList n) (τ : Fin n → NormRay)
    (hray : ∀ i : Fin n, OnNormRay (τ i) (s.steps i))
    (hcardA : (Finset.univ.filter fun i : Fin n => τ i = .A).card = nA)
    (hcardB : (Finset.univ.filter fun i : Fin n => τ i = .B).card = nB)
    (hcardC : (Finset.univ.filter fun i : Fin n => τ i = .C).card = nC)
    (hkC : 2 * k ≤ nC)
    (hkm : 8 * (8 * R ^ 2 + 1) * (k + 1) ≤ nB + nC + 1)
    (hmlog : 48 * ((8 * R ^ 2 + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤ ((nB + nC + 1 : ℕ) : ℝ))
    (hklog : (((nB + nC) * (nB + nC - 1) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤
      2 * (k : ℝ) * (((nB - 2 * k) * (nC - 2 * k) : ℕ) : ℝ))
    (hA_bd : ∀ i : Fin n, τ i = .A →
      (s.steps i).1 ≤
        (R : ℝ) * ((∑ x ∈ Finset.univ.filter fun x => τ x = .A, (s.steps x).1) / (nA : ℝ)))
    (hB_bd : ∀ j : Fin n, τ j = .B →
      ((∑ x ∈ Finset.univ.filter fun x => τ x = .B, (s.steps x).2) / (nB : ℝ)) / (R : ℝ) ≤
        (s.steps j).2)
    (hC_bd : ∀ r : Fin n, τ r = .C →
      ((∑ x ∈ Finset.univ.filter fun x => τ x = .C, -(s.steps x).1) / (nC : ℝ)) / (R : ℝ) ≤
        -(s.steps r).1) :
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
  -- Common ray sum `S = ∑_A x = ∑_B y = ∑_C (-x) > 0`
  let S : ℝ := ∑ x ∈ A, (s.steps x).1
  have hS_pos : 0 < S := by
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hcardA]; nlinarith)
    refine Finset.sum_pos (fun i hi => ?_) hAne
    have h := hray i; rw [(Finset.mem_filter.mp hi).2] at h
    exact (by simpa [OnNormRay] using h : 0 < (s.steps i).1 ∧ (s.steps i).2 = 0).1
  have hSC_eq : ∑ r ∈ C, -(s.steps r).1 = S := by
    have h0 : ∑ i : Fin n, (s.steps i).1 = 0 := by rw [← Prod.fst_sum, s.sum_eq_zero]; rfl
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
      Finset.sum_union hBC] at h0
    have hsB : ∑ j ∈ B, (s.steps j).1 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have h := hray j; rw [(Finset.mem_filter.mp hj).2] at h
        exact (by simpa [OnNormRay] using h : (s.steps j).1 = 0 ∧ 0 < (s.steps j).2).1
    rw [Finset.sum_neg_distrib]
    dsimp only [S]; linarith
  have hSB_eq : ∑ j ∈ B, (s.steps j).2 = S := by
    have h0 : ∑ i : Fin n, (s.steps i).2 = 0 := by rw [← Prod.snd_sum, s.sum_eq_zero]; rfl
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
      Finset.sum_union hBC] at h0
    have hsA : ∑ i ∈ A, (s.steps i).2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h := hray i; rw [(Finset.mem_filter.mp hi).2] at h
        exact (by simpa [OnNormRay] using h : 0 < (s.steps i).1 ∧ (s.steps i).2 = 0).2
    have hsC : ∑ r ∈ C, (s.steps r).2 = -S := by
      have heq : ∑ r ∈ C, (s.steps r).2 = ∑ r ∈ C, (s.steps r).1 :=
        Finset.sum_congr rfl fun r hr => by
          have h := hray r; rw [(Finset.mem_filter.mp hr).2] at h
          exact (by simpa [OnNormRay] using h :
            (s.steps r).1 < 0 ∧ (s.steps r).2 = (s.steps r).1).2
      rw [heq]; rw [Finset.sum_neg_distrib] at hSC_eq; linarith
    linarith
  -- Choose `c = 8 * R ^ 2`, `L₀ = (n + 1) / (c * (m + 1)) + 1`
  let m : ℕ := nB + nC
  let c : ℕ := 8 * R ^ 2
  have hc_ge8 : 8 ≤ c := by dsimp only [c]; nlinarith
  have h8m_nA : 8 * m ≤ nA := by
    have : 8 * m ≤ c * m := Nat.mul_le_mul_right m hc_ge8
    exact this.trans hA_big
  let L₀ : ℕ := (n + 1) / (c * (m + 1)) + 1
  have hcL₀m : n + 1 ≤ c * L₀ * (m + 1) := by
    have hdiv := Nat.lt_div_mul_add (a := n + 1) (b := c * (m + 1)) (by nlinarith)
    dsimp only [L₀]; nlinarith
  have h2R2L₀nB : 2 * R ^ 2 * L₀ * nB ≤ nA := by
    have hmul : c * (m + 1) * (L₀ - 1) ≤ n + 1 := by
      dsimp only [L₀]; rw [Nat.add_sub_cancel]; exact Nat.mul_div_le (n + 1) (c * (m + 1))
    have hL1 : L₀ = (L₀ - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le _))).symm
    have hstep1 : c * (m + 1) * L₀ ≤ n + 1 + c * (m + 1) := by
      calc c * (m + 1) * L₀ = c * (m + 1) * ((L₀ - 1) + 1) := by rw [← hL1]
        _ = c * (m + 1) * (L₀ - 1) + c * (m + 1) := by ring
        _ ≤ n + 1 + c * (m + 1) := Nat.add_le_add_right hmul _
    have hstep2 : 4 * (m + 1) * (2 * R ^ 2 * L₀ * nB) ≤ 4 * (m + 1) * nA := by
      have hc_eq : c = 8 * R ^ 2 := rfl
      have h1 : 4 * (m + 1) * (2 * R ^ 2 * L₀ * nB) = (c * (m + 1) * L₀) * nB := by
        rw [hc_eq]; ring
      rw [h1]
      have h2 : (c * (m + 1) * L₀) * nB ≤ (n + 1 + c * (m + 1)) * nB :=
        Nat.mul_le_mul_right nB hstep1
      have hnB_le : nB ≤ m := by omega
      have h3 : (n + 1 + c * (m + 1)) * nB ≤ (n + 1 + c * (m + 1)) * m :=
        Nat.mul_le_mul_left _ hnB_le
      have hA_c : c * m ≤ nA := hA_big
      have h4 : (n + 1 + c * (m + 1)) * m ≤ 4 * (m + 1) * nA := by
        have hn_eq : n = nA + m := by omega
        have hcm : n + 1 + c * (m + 1) ≤ 4 * nA := by
          have : c * 4 ≤ c * m := Nat.mul_le_mul_left c hm4
          have : c * (m + 1) = c * m + c := by ring
          omega
        have hmul_m : (n + 1 + c * (m + 1)) * m ≤ (4 * nA) * m := Nat.mul_le_mul_right m hcm
        nlinarith
      exact h2.trans (h3.trans h4)
    exact Nat.le_of_mul_le_mul_left hstep2 (by omega)
  let y₀ : ℝ := (S / (nB : ℝ)) / (R : ℝ)
  let a_max : ℝ := (R : ℝ) * (S / (nA : ℝ))
  have hnA_pos : (0 : ℝ) < (nA : ℝ) := by exact_mod_cast (show 0 < nA by omega)
  have hnB_pos : (0 : ℝ) < (nB : ℝ) := by exact_mod_cast (show 0 < nB by omega)
  have hnC_pos : (0 : ℝ) < (nC : ℝ) := by exact_mod_cast (show 0 < nC by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hy₀_pos : 0 < y₀ := by positivity
  have hL₀_a : (L₀ : ℝ) * (2 * a_max) ≤ y₀ := by
    dsimp only [y₀, a_max]
    have hR2 : 2 * ((R : ℝ) ^ 2) * (L₀ : ℝ) * (nB : ℝ) ≤ (nA : ℝ) := by exact_mod_cast h2R2L₀nB
    rw [show (L₀ : ℝ) * (2 * ((R : ℝ) * (S / (nA : ℝ)))) =
        (2 * (L₀ : ℝ) * (R : ℝ) * S) / (nA : ℝ) by ring,
      div_div, div_le_div_iff₀ hnA_pos (mul_pos hnB_pos hR_pos)]
    nlinarith
  let s' := s.mapLinear threeRayConeEquiv''
  rw [← s.treatProb_mapLinear threeRayConeEquiv'']
  let H : Finset (Fin n) := B ∪ C
  have hH_card : H.card = m := by rw [Finset.card_union_of_disjoint hBC, hcardB, hcardC]
  refine treatProb_le_two_div_of_coneComplement_generalSubGap (by omega) hm4 (by omega)
    (by omega) hcL₀m s' H hH_card B C Finset.subset_union_left Finset.subset_union_right hBC
    (by rw [hcardB]; omega) (by rw [hcardC]; exact hkC) hkm hmlog
    (by rw [hcardB, hcardC]; exact hklog) (α := 1) (y₀ := y₀) (y_max := 2 * a_max) (by norm_num)
    hy₀_pos (by positivity) hL₀_a ?_ ?_ ?_
  · intro j hj
    have hτ : τ j = .B := (Finset.mem_filter.mp hj).2
    have h := hray j; rw [hτ] at h
    have hbd := hB_bd j hτ
    change ((∑ x ∈ B, (s.steps x).2) / (nB : ℝ)) / (R : ℝ) ≤ (s.steps j).2 at hbd
    rw [hSB_eq] at hbd
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h : (s.steps j).1 = 0 ∧ 0 < (s.steps j).2)
    change y₀ ≤ -2 * (s.steps j).1 + (s.steps j).2 ∧
      1 * (-2 * (s.steps j).1 + (s.steps j).2) < 2 * (s.steps j).2
    rw [h1]; constructor <;> linarith
  · intro r hr
    have hτ : τ r = .C := (Finset.mem_filter.mp hr).2
    have h := hray r; rw [hτ] at h
    have hbd := hC_bd r hτ
    change ((∑ x ∈ C, -(s.steps x).1) / (nC : ℝ)) / (R : ℝ) ≤ -(s.steps r).1 at hbd
    rw [hSC_eq] at hbd
    have hy₀_le : y₀ ≤ (S / (nC : ℝ)) / (R : ℝ) := by
      dsimp only [y₀]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left hS_pos.le hnC_pos (by exact_mod_cast hCB)) hR_pos.le
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h :
      (s.steps r).1 < 0 ∧ (s.steps r).2 = (s.steps r).1)
    change y₀ ≤ -2 * (s.steps r).1 + (s.steps r).2 ∧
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
    have hbd := hA_bd i hτ
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h : 0 < (s.steps i).1 ∧ (s.steps i).2 = 0)
    change 0 < -(-2 * (s.steps i).1 + (s.steps i).2) ∧
      -(-2 * (s.steps i).1 + (s.steps i).2) ≤ 2 * a_max ∧
      |2 * (s.steps i).2| ≤ 1 * (-(-2 * (s.steps i).1 + (s.steps i).2))
    rw [h2, mul_zero, abs_zero]
    exact ⟨by linarith, by linarith, by linarith⟩

end ConeComplementGeneralSubGap

end Rwd
