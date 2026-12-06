/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.ConeComplementMultiGap
public import Rwd.ThreeRay.HexOrder

/-!
# Balanced Core + Conical Dust `2 / (n - 1)` Closure Theorem

Extracts the explicit `s.treatProb ≤ 2 / (n - 1)` confirmation from
`SmallCoreAssembly.treatProb_le_coneComplement_multiGap_explicit`, closing both general planar step
lists with a balanced `O(log n)`-sized core + conical dust cloud (even when total dust mass is
`Θ(m · y₀)`) and intermediate-unbalanced 3-ray step lists:

1. **`treatProb_le_two_div_of_coneComplement_balanced`**:
   For any `s : StepList n` (`4 ≤ n`) with core `H` of size `m`, disjoint `B, C ⊆ H` satisfying
   `m ≤ 4 * B.card`, `m ≤ 4 * C.card`, `64 ≤ m`, `1024 * log (n + 2) ≤ m`, `2 * (m + 1) ≤ n + 1`,
   `n + 1 ≤ L₀ * (m + 1)`, `L₀ * y_max ≤ y₀`, and conical dust on `Hᶜ`,
   `s.treatProb ≤ 2 / ((n : ℝ) - 1)`.
2. **`treatProb_le_two_div_of_threeRay_unbalanced_coneDust`**:
   Via an explicit `GL₂(ℝ)` map sending `A = (1, 0) ↦ (0, -2)`, `B = (0, 1) ↦ (2, 1)`,
   `C = (-1, -1) ↦ (-2, 1)` (with `α = 1`), closes normalized 3-ray step lists with `m = nB + nC`,
   `m ≤ 4 * nB`, `m ≤ 4 * nC`, `64 ≤ m`, `1024 * log (n + 2) ≤ m`, `2 * (m + 1) ≤ n + 1`, and
   `2 * L₀ * a_i ≤ min(b_j, c_r)` for all `A`-steps `i`, `B`-steps `j`, `C`-steps `r`.
-/

@[expose] public section

namespace Rwd

namespace ConeComplementClosure

open StepList ConeComplementMultiGap ThreeRayHex

/-- **General Balanced-Core + Conical-Dust `2 / (n - 1)` Closure Theorem**:
Whenever a core `H` (`|H| = m ≥ max 64 (1024 * log (n + 2))`, `2 * (m + 1) ≤ n + 1`) contains
disjoint cones `B, C ⊆ H` with `m ≤ 4 * |B|`, `m ≤ 4 * |C|`, and every step outside `H` lies in
the complementary downward cone with individual height `≤ y₀ / L₀` (`n + 1 ≤ L₀ * (m + 1)`),
`s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_two_div_of_coneComplement_balanced {n m L₀ : ℕ}
    (hn : 4 ≤ n) (hm64 : 64 ≤ m) (hmlog : 1024 * Real.log ((n : ℝ) + 2) ≤ (m : ℝ))
    (h2m : 2 * (m + 1) ≤ n + 1) (hL₀m : n + 1 ≤ L₀ * (m + 1))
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
  let k : ℕ := m / 16 - 1
  have hk_ge : m ≤ 32 * k := by omega
  have h16k : 16 * k + 16 ≤ m + 1 := by omega
  have hkB : 2 * k ≤ B.card := by omega
  have hkC : 2 * k ≤ C.card := by omega
  have hbase := treatProb_le_coneComplement_multiGap_explicit (by omega) h2m hL₀m s H hH B C
    hBH hCH hBC hα hy₀ hymax_nonneg hL₀_ymax hB hC hcone k hkB hkC h16k
  have hn_R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hlog_pos : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  -- Term 1: `(n + 1)(n + 2) exp(-(m + 1) / 32) ≤ 1 / (n - 1)`
  have hterm1 : ((n : ℝ) + 1) * ((n : ℝ) + 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) / 32)) ≤
      1 / ((n : ℝ) - 1) := by
    have hexp_arg : -(((m + 1 : ℕ) : ℝ) / 32) ≤ -(3 * Real.log ((n : ℝ) + 2)) := by
      push_cast; linarith
    have hexp_le : Real.exp (-(((m + 1 : ℕ) : ℝ) / 32)) ≤ 1 / (((n : ℝ) + 2) ^ 3) := by
      calc Real.exp (-(((m + 1 : ℕ) : ℝ) / 32))
          ≤ Real.exp (-(3 * Real.log ((n : ℝ) + 2))) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp (Real.log ((n : ℝ) + 2)))⁻¹ ^ 3 := by
            rw [Real.exp_neg,
              show (3 : ℝ) * Real.log ((n : ℝ) + 2) = ((3 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)
                by norm_num,
              Real.exp_natCast_mul, inv_pow]
        _ = 1 / (((n : ℝ) + 2) ^ 3) := by rw [Real.exp_log hn2_pos, one_div, inv_pow]
    calc ((n : ℝ) + 1) * ((n : ℝ) + 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) / 32))
        ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * (1 / (((n : ℝ) + 2) ^ 3)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 1 / ((n : ℝ) - 1) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hn1_pos]
          nlinarith
  -- Term 2: `(1 - 2 (|B| - 2k)(|C| - 2k) / (m(m - 1))) ^ k ≤ 1 / (n - 1)`
  have hterm2 : (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
      ((m * (m - 1) : ℕ) : ℝ)) ^ k ≤ 1 / ((n : ℝ) - 1) := by
    have hB_gap : m ≤ 8 * (B.card - 2 * k) := by omega
    have hC_gap : m ≤ 8 * (C.card - 2 * k) := by omega
    have hprod_nat : m * (m - 1) ≤ 64 * ((B.card - 2 * k) * (C.card - 2 * k)) := by
      have h1 : m * m ≤ (8 * (B.card - 2 * k)) * (8 * (C.card - 2 * k)) :=
        Nat.mul_le_mul hB_gap hC_gap
      have h2 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      linarith
    have hden_pos : (0 : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m - 1)
    have hfrac_ge : (1 / 32 : ℝ) ≤
        2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      have hR : ((m * (m - 1) : ℕ) : ℝ) ≤ 64 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) := by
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
        have hmR : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm64
        have hcast : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hcast]
        nlinarith [sq_nonneg ((B.card : ℝ) - (C.card : ℝ))]
      rw [sub_nonneg, div_le_one hden_pos]
      exact hR
    have hle_exp : 1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
        ((m * (m - 1) : ℕ) : ℝ) ≤ Real.exp (-(1 / 32 : ℝ)) := by
      have h1 := Real.add_one_le_exp (-(1 / 32 : ℝ))
      linarith
    have hk_R : (m : ℝ) ≤ 32 * (k : ℝ) := by exact_mod_cast hk_ge
    calc (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
            ((m * (m - 1) : ℕ) : ℝ)) ^ k
        ≤ (Real.exp (-(1 / 32 : ℝ))) ^ k := pow_le_pow_left₀ hbase_nn hle_exp k
      _ = Real.exp ((k : ℝ) * (-(1 / 32 : ℝ))) := (Real.exp_natCast_mul k _).symm
      _ ≤ Real.exp (-Real.log ((n : ℝ) + 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / ((n : ℝ) + 2) := by rw [Real.exp_neg, Real.exp_log hn2_pos, one_div]
      _ ≤ 1 / ((n : ℝ) - 1) := one_div_le_one_div_of_le hn1_pos (by linarith)
  calc s.treatProb
      ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) / 32)) +
          (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
            ((m * (m - 1) : ℕ) : ℝ)) ^ k := hbase
    _ ≤ 1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 1) := add_le_add hterm1 hterm2
    _ = 2 / ((n : ℝ) - 1) := by ring

/-- Explicit `GL₂(ℝ)` equivalence sending `A = (1, 0) ↦ (0, -2)`, `B = (0, 1) ↦ (2, 1)`, and
`C = (-1, -1) ↦ (-2, 1)`. -/
private noncomputable def threeRayConeEquiv : Plane ≃ₗ[ℝ] Plane :=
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

/-- **Intermediate-Unbalanced Three-Ray Conical-Dust `2 / (n - 1)` Closure Theorem**:
For any normalized 3-ray `StepList n` (`4 ≤ n`, `OnNormRay`) where the `B`- and `C`-rays form a
balanced core `H = {τ ≠ .A}` of size `m = nB + nC ≥ max 64 (1024 * log (n + 2))` with
`2 * (m + 1) ≤ n + 1`, `n + 1 ≤ L₀ * (m + 1)`, `m ≤ 4 * nB`, `m ≤ 4 * nC`, and every `A`-step
length satisfies `2 * L₀ * a_i ≤ min(b_j, c_r)` (relative to a lower bound `y₀ > 0` on `B`- and
`C`-step lengths), `s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_two_div_of_threeRay_unbalanced_coneDust {n nB nC L₀ : ℕ}
    (hn : 4 ≤ n) (hm64 : 64 ≤ nB + nC)
    (hmlog : 1024 * Real.log ((n : ℝ) + 2) ≤ ((nB + nC : ℕ) : ℝ))
    (h2m : 2 * (nB + nC + 1) ≤ n + 1) (hL₀m : n + 1 ≤ L₀ * (nB + nC + 1))
    (hB4 : nB + nC ≤ 4 * nB) (hC4 : nB + nC ≤ 4 * nC)
    (s : StepList n) (τ : Fin n → NormRay)
    (hray : ∀ i : Fin n, OnNormRay (τ i) (s.steps i))
    (hcardB : (Finset.univ.filter fun i : Fin n => τ i = .B).card = nB)
    (hcardC : (Finset.univ.filter fun i : Fin n => τ i = .C).card = nC)
    {y₀ a_max : ℝ} (hy₀ : 0 < y₀) (hamax : 0 ≤ a_max)
    (hL₀_a : (L₀ : ℝ) * (2 * a_max) ≤ y₀)
    (hB_lo : ∀ j : Fin n, τ j = .B → y₀ ≤ (s.steps j).2)
    (hC_lo : ∀ r : Fin n, τ r = .C → y₀ ≤ -(s.steps r).1)
    (hA_hi : ∀ i : Fin n, τ i = .A → (s.steps i).1 ≤ a_max) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  let s' := s.mapLinear threeRayConeEquiv
  rw [← s.treatProb_mapLinear threeRayConeEquiv]
  let B : Finset (Fin n) := Finset.univ.filter fun i => τ i = .B
  let C : Finset (Fin n) := Finset.univ.filter fun i => τ i = .C
  let H : Finset (Fin n) := B ∪ C
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x hxB hxC
    have h1 := (Finset.mem_filter.mp hxB).2
    have h2 := (Finset.mem_filter.mp hxC).2
    rw [h1] at h2; cases h2
  have hH_card : H.card = nB + nC := by
    rw [Finset.card_union_of_disjoint hBC, hcardB, hcardC]
  refine treatProb_le_two_div_of_coneComplement_balanced hn hm64 hmlog h2m hL₀m s' H hH_card
    B C Finset.subset_union_left Finset.subset_union_right hBC (by rw [hcardB]; exact hB4)
    (by rw [hcardC]; exact hC4) (α := 1) (y₀ := y₀) (y_max := 2 * a_max) (by norm_num) hy₀
    (by linarith) hL₀_a ?_ ?_ ?_
  · intro b hb
    have hτ : τ b = .B := (Finset.mem_filter.mp hb).2
    have h := hray b; rw [hτ] at h
    have hb_lo := hB_lo b hτ
    change y₀ ≤ -2 * (s.steps b).1 + (s.steps b).2 ∧
      1 * (-2 * (s.steps b).1 + (s.steps b).2) < 2 * (s.steps b).2
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h : (s.steps b).1 = 0 ∧ 0 < (s.steps b).2)
    rw [h1]; constructor <;> linarith
  · intro c hc
    have hτ : τ c = .C := (Finset.mem_filter.mp hc).2
    have h := hray c; rw [hτ] at h
    have hc_lo := hC_lo c hτ
    change y₀ ≤ -2 * (s.steps c).1 + (s.steps c).2 ∧
      2 * (s.steps c).2 < -1 * (-2 * (s.steps c).1 + (s.steps c).2)
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h :
      (s.steps c).1 < 0 ∧ (s.steps c).2 = (s.steps c).1)
    rw [h2]; constructor <;> linarith
  · intro a ha
    have hτ : τ a = .A := by
      cases h : τ a with
      | A => rfl
      | B =>
        exact absurd (Finset.mem_union_left C (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)) ha
      | C =>
        exact absurd (Finset.mem_union_right B (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)) ha
    have h := hray a; rw [hτ] at h
    have ha_hi := hA_hi a hτ
    obtain ⟨h1, h2⟩ := (by simpa [OnNormRay] using h : 0 < (s.steps a).1 ∧ (s.steps a).2 = 0)
    change 0 < -(-2 * (s.steps a).1 + (s.steps a).2) ∧
      -(-2 * (s.steps a).1 + (s.steps a).2) ≤ 2 * a_max ∧
      |2 * (s.steps a).2| ≤ 1 * (-(-2 * (s.steps a).1 + (s.steps a).2))
    rw [h2, mul_zero, abs_zero]
    exact ⟨by linarith, by linarith, by linarith⟩

end ConeComplementClosure

end Rwd
