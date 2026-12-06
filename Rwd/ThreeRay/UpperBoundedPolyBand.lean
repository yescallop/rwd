/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.ThreeConeUpperBoundedLinear

/-!
# Aspect-Ratio-Free (`K`-Free), Lower-Bound-Free Arbitrary-Ray 3-Ray Polynomial-Band Closure

Applies `Rwd.ThreeConeUpperBoundedLinear` via an explicit `GL₂(ℝ)` equivalence sending three
arbitrary zero-sum rays `(uA, uB, uC)` (`det2 uB uC ≠ 0`) to `(0, -2)`, `(sA/sB, sA/sB)`, and
`(-sA/sC, sA/sC)` (with exact vertical mass balance `M = 2`), yielding two completely
`GL₂(ℝ)`-invariant, lower-bound-free, aspect-ratio-free (`K`-free) 3-ray theorems:

1. **`treatProb_le_two_div_of_threeRay_upperBounded_linear`**:
   For ANY `R ≥ 1`, arbitrary three rays `(uA, uB, uC)` (`det2 uB uC ≠ 0`), and ANY zero-sum
   3-ray `StepList n` partitioned as `A ∪ B ∪ C = Finset.univ` (`|C| ≤ |B| ≤ |A|`) with positive
   weights satisfying ONLY one-sided upper bounds `w_i ≤ R * ray_avg` (zero lower bounds!), if
   * `32 * R * (2 * (2 + R)^2 + 1) ≤ |C|`, and
   * `3840 * R^3 * (2 * (2 + R)^2 + 1) * |B| * log (n + 2) ≤ |C|^2`,
   then `s.treatProb ≤ 2 / ((n : ℝ) - 1)` for EVERY `|A| ≥ |B|`.

2. **`treatProb_le_two_div_of_threeRay_upperBounded_polyBand`**:
   Combining Theorem 1 with `RangeRetaining`, for ANY `R ≥ 1` and ANY arbitrary-ray zero-sum
   3-ray `StepList n` (`|C| ≤ |B| ≤ |A|`, **NO aspect-ratio `K` bound**, **NO `|B|` bound**,
   **NO `|A|` bound**, **ZERO lower bounds on step lengths**), if
   * `32 * R * (2 * (2 + R)^2 + 1) ≤ |C|`, and
   * `460800 * R^3 * (2 * (2 + R)^2 + 1) * n * (log (n + 2))^2 ≤ |C|^3`,
   then `s.treatProb ≤ 2 / ((n : ℝ) - 1)`.
-/

@[expose] public section

namespace Rwd

namespace ThreeRayUpperBoundedPolyBand

open StepList ThreeConeUpperBoundedLinear

/-- Explicit `GL₂(ℝ)` equivalence sending `uB ↦ (sA / sB, sA / sB)`,
`uC ↦ (-sA / sC, sA / sC)`, and (by zero-sum balance) `uA ↦ (0, -2)`. -/
private noncomputable def threeRayConeEquiv (uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (sA sB sC : ℝ) (hsA : 0 < sA) (hsB : 0 < sB) (hsC : 0 < sC) : Plane ≃ₗ[ℝ] Plane :=
  let D : ℝ := det2 uB uC
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p =>
        ((sA / (sB * D)) * det2 p uC - (sA / (sC * D)) * det2 uB p,
         (sA / (sB * D)) * det2 p uC + (sA / (sC * D)) * det2 uB p)
      map_add' := fun _ _ => by ext <;> simp only [det2, Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun _ _ => by
        ext <;> simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
          ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q =>
        ((sB / (2 * sA)) * (q.2 + q.1)) • uB + ((sC / (2 * sA)) * (q.2 - q.1)) • uC
      map_add' := fun _ _ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      map_smul' := fun _ _ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, RingHom.id_apply] <;> ring }
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun p => by
      have hD : uB.1 * uC.2 - uB.2 * uC.1 ≠ 0 := hdet
      ext
      · change (sA / (sB * D)) * det2 (((sB / (2 * sA)) * (p.2 + p.1)) • uB +
              ((sC / (2 * sA)) * (p.2 - p.1)) • uC) uC -
            (sA / (sC * D)) * det2 uB (((sB / (2 * sA)) * (p.2 + p.1)) • uB +
              ((sC / (2 * sA)) * (p.2 - p.1)) • uC) = p.1
        simp only [det2, D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hsA.ne', hsB.ne', hsC.ne', hD]; ring
      · change (sA / (sB * D)) * det2 (((sB / (2 * sA)) * (p.2 + p.1)) • uB +
              ((sC / (2 * sA)) * (p.2 - p.1)) • uC) uC +
            (sA / (sC * D)) * det2 uB (((sB / (2 * sA)) * (p.2 + p.1)) • uB +
              ((sC / (2 * sA)) * (p.2 - p.1)) • uC) = p.2
        simp only [det2, D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hsA.ne', hsB.ne', hsC.ne', hD]; ring)
    (LinearMap.ext fun p => by
      have hD : uB.1 * uC.2 - uB.2 * uC.1 ≠ 0 := hdet
      ext
      · change ((sB / (2 * sA)) *
              (((sA / (sB * D)) * det2 p uC + (sA / (sC * D)) * det2 uB p) +
               ((sA / (sB * D)) * det2 p uC - (sA / (sC * D)) * det2 uB p))) * uB.1 +
            ((sC / (2 * sA)) *
              (((sA / (sB * D)) * det2 p uC + (sA / (sC * D)) * det2 uB p) -
               ((sA / (sB * D)) * det2 p uC - (sA / (sC * D)) * det2 uB p))) * uC.1 = p.1
        simp only [det2, D]
        field_simp [hsA.ne', hsB.ne', hsC.ne', hD]; ring
      · change ((sB / (2 * sA)) *
              (((sA / (sB * D)) * det2 p uC + (sA / (sC * D)) * det2 uB p) +
               ((sA / (sB * D)) * det2 p uC - (sA / (sC * D)) * det2 uB p))) * uB.2 +
            ((sC / (2 * sA)) *
              (((sA / (sB * D)) * det2 p uC + (sA / (sC * D)) * det2 uB p) -
               ((sA / (sB * D)) * det2 p uC - (sA / (sC * D)) * det2 uB p))) * uC.2 = p.2
        simp only [det2, D]
        field_simp [hsA.ne', hsB.ne', hsC.ne', hD]; ring)

/-- Common 3-cone coordinate setup for an arbitrary-ray zero-sum 3-ray `StepList n`. -/
private lemma threeRay_cone_setup {n R : ℕ}
    (s : StepList n) (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (A B C : Finset (Fin n)) (hcover : A ∪ B ∪ C = Finset.univ)
    (hAB_disj : Disjoint A B) (hAC_disj : Disjoint A C) (hBC_disj : Disjoint B C)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hC_ne : C.Nonempty)
    (w : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hA_step : ∀ a ∈ A, s.steps a = w a • uA)
    (hB_step : ∀ b ∈ B, s.steps b = w b • uB)
    (hC_step : ∀ c ∈ C, s.steps c = w c • uC)
    (hA_hi : ∀ a ∈ A, w a ≤ (R : ℝ) * ((∑ x ∈ A, w x) / (A.card : ℝ)))
    (hB_hi : ∀ b ∈ B, w b ≤ (R : ℝ) * ((∑ x ∈ B, w x) / (B.card : ℝ)))
    (hC_hi : ∀ c ∈ C, w c ≤ (R : ℝ) * ((∑ x ∈ C, w x) / (C.card : ℝ))) :
    ∃ L : Plane ≃ₗ[ℝ] Plane,
      (∀ b ∈ B, 0 < (L (s.steps b)).2 ∧ (1 / 2 : ℝ) * (L (s.steps b)).2 < (L (s.steps b)).1) ∧
      (∀ c ∈ C, 0 < (L (s.steps c)).2 ∧ (L (s.steps c)).1 < -(1 / 2 : ℝ) * (L (s.steps c)).2) ∧
      (∀ a ∈ A, 0 < -(L (s.steps a)).2 ∧
        |(L (s.steps a)).1| ≤ (1 / 2 : ℝ) * (-(L (s.steps a)).2)) ∧
      (∀ a ∈ A, -(L (s.steps a)).2 ≤
        (R : ℝ) * ((∑ x ∈ A, -(L (s.steps x)).2) / (A.card : ℝ))) ∧
      (∀ b ∈ B, (L (s.steps b)).2 ≤
        (R : ℝ) * ((∑ x ∈ B, (L (s.steps x)).2) / (B.card : ℝ))) ∧
      (∀ c ∈ C, (L (s.steps c)).2 ≤
        (R : ℝ) * ((∑ x ∈ C, (L (s.steps x)).2) / (C.card : ℝ))) ∧
      (∑ x ∈ A, -(L (s.steps x)).2 ≤ (2 : ℝ) * ∑ x ∈ B, (L (s.steps x)).2) ∧
      (∑ x ∈ A, -(L (s.steps x)).2 ≤ (2 : ℝ) * ∑ x ∈ C, (L (s.steps x)).2) := by
  let sA : ℝ := ∑ x ∈ A, w x
  let sB : ℝ := ∑ x ∈ B, w x
  let sC : ℝ := ∑ x ∈ C, w x
  have hsA : 0 < sA := Finset.sum_pos (fun x _ => hw_pos x) hA_ne
  have hsB : 0 < sB := Finset.sum_pos (fun x _ => hw_pos x) hB_ne
  have hsC : 0 < sC := Finset.sum_pos (fun x _ => hw_pos x) hC_ne
  have hABC_disj : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC_disj, hBC_disj⟩
  have hsum_zero : sA • uA + sB • uB + sC • uC = 0 := by
    have h0 : ∑ i : Fin n, s.steps i = 0 := s.sum_eq_zero
    rw [← hcover, Finset.sum_union hABC_disj, Finset.sum_union hAB_disj] at h0
    have h1 : ∑ a ∈ A, s.steps a = sA • uA := by
      rw [Finset.sum_congr rfl hA_step, ← Finset.sum_smul]
    have h2 : ∑ b ∈ B, s.steps b = sB • uB := by
      rw [Finset.sum_congr rfl hB_step, ← Finset.sum_smul]
    have h3 : ∑ c ∈ C, s.steps c = sC • uC := by
      rw [Finset.sum_congr rfl hC_step, ← Finset.sum_smul]
    rw [h1, h2, h3] at h0; exact h0
  let L := threeRayConeEquiv uB uC hdet sA sB sC hsA hsB hsC
  have hD : uB.1 * uC.2 - uB.2 * uC.1 ≠ 0 := hdet
  have hLuB : L uB = (sA / sB, sA / sB) := by
    ext
    · change (sA / (sB * det2 uB uC)) * det2 uB uC - (sA / (sC * det2 uB uC)) * det2 uB uB =
        sA / sB
      simp only [det2]; field_simp [hsB.ne', hsC.ne', hD]; ring
    · change (sA / (sB * det2 uB uC)) * det2 uB uC + (sA / (sC * det2 uB uC)) * det2 uB uB =
        sA / sB
      simp only [det2]; field_simp [hsB.ne', hsC.ne', hD]; ring
  have hLuC : L uC = (-(sA / sC), sA / sC) := by
    ext
    · change (sA / (sB * det2 uB uC)) * det2 uC uC - (sA / (sC * det2 uB uC)) * det2 uB uC =
        -(sA / sC)
      simp only [det2]; field_simp [hsB.ne', hsC.ne', hD]; ring
    · change (sA / (sB * det2 uB uC)) * det2 uC uC + (sA / (sC * det2 uB uC)) * det2 uB uC =
        sA / sC
      simp only [det2]; field_simp [hsB.ne', hsC.ne', hD]; ring
  have hLuA : L uA = (0, -2) := by
    have hL0 : L (sA • uA + sB • uB + sC • uC) = 0 := by rw [hsum_zero, map_zero]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hLuB, hLuC] at hL0
    have h1 := congrArg Prod.fst hL0
    have h2 := congrArg Prod.snd hL0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hB_c : sB * (sA / sB) = sA := mul_div_cancel₀ sA hsB.ne'
    have hC_c : sC * (sA / sC) = sA := mul_div_cancel₀ sA hsC.ne'
    ext
    · have : sA * (L uA).1 = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_left hsA.ne'
    · have : sA * ((L uA).2 + 2) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp this).resolve_left hsA.ne']
  have hL_A : ∀ a ∈ A, L (s.steps a) = (0, -2 * w a) := fun a ha => by
    rw [hA_step a ha, map_smul, hLuA]; ext <;> simp [mul_comm]
  have hL_B : ∀ b ∈ B, L (s.steps b) = (w b * (sA / sB), w b * (sA / sB)) := fun b hb => by
    rw [hB_step b hb, map_smul, hLuB]; ext <;> simp
  have hL_C : ∀ c ∈ C, L (s.steps c) = (-(w c * (sA / sC)), w c * (sA / sC)) := fun c hc => by
    rw [hC_step c hc, map_smul, hLuC]; ext <;> simp
  have hSA_eq : ∑ x ∈ A, -(L (s.steps x)).2 = 2 * sA := by
    have h1 : ∑ x ∈ A, -(L (s.steps x)).2 = ∑ x ∈ A, 2 * w x :=
      Finset.sum_congr rfl fun a ha => by rw [hL_A a ha]; dsimp only; ring
    rw [h1, ← Finset.mul_sum]
  have hSB_eq : ∑ x ∈ B, (L (s.steps x)).2 = sA := by
    have h1 : ∑ x ∈ B, (L (s.steps x)).2 = ∑ x ∈ B, w x * (sA / sB) :=
      Finset.sum_congr rfl fun b hb => by rw [hL_B b hb]
    rw [h1, ← Finset.sum_mul]
    exact mul_div_cancel₀ sA hsB.ne'
  have hSC_eq : ∑ x ∈ C, (L (s.steps x)).2 = sA := by
    have h1 : ∑ x ∈ C, (L (s.steps x)).2 = ∑ x ∈ C, w x * (sA / sC) :=
      Finset.sum_congr rfl fun c hc => by rw [hL_C c hc]
    rw [h1, ← Finset.sum_mul]
    exact mul_div_cancel₀ sA hsC.ne'
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; rw [hL_B b hb]; dsimp only
    have hpos : 0 < w b * (sA / sB) := mul_pos (hw_pos b) (div_pos hsA hsB)
    constructor <;> linarith
  · intro c hc; rw [hL_C c hc]; dsimp only
    have hpos : 0 < w c * (sA / sC) := mul_pos (hw_pos c) (div_pos hsA hsC)
    constructor <;> linarith
  · intro a ha; rw [hL_A a ha]; dsimp only
    have hpos : 0 < w a := hw_pos a
    rw [abs_zero]; constructor <;> linarith
  · intro a ha; rw [hL_A a ha, hSA_eq]; dsimp only
    have h := hA_hi a ha
    have hrew : (R : ℝ) * ((2 * sA) / (A.card : ℝ)) = 2 * ((R : ℝ) * (sA / (A.card : ℝ))) := by
      ring
    linarith
  · intro b hb; rw [hL_B b hb, hSB_eq]; dsimp only
    have h := mul_le_mul_of_nonneg_right (hB_hi b hb) (div_pos hsA hsB).le
    have hrew : (R : ℝ) * (sB / (B.card : ℝ)) * (sA / sB) = (R : ℝ) * (sA / (B.card : ℝ)) := by
      field_simp [hsB.ne']
    linarith
  · intro c hc; rw [hL_C c hc, hSC_eq]; dsimp only
    have h := mul_le_mul_of_nonneg_right (hC_hi c hc) (div_pos hsA hsC).le
    have hrew : (R : ℝ) * (sC / (C.card : ℝ)) * (sA / sC) = (R : ℝ) * (sA / (C.card : ℝ)) := by
      field_simp [hsC.ne']
    linarith
  · rw [hSA_eq, hSB_eq]
  · rw [hSA_eq, hSC_eq]

/-- **Aspect-Ratio-Free (`K`-Free), Lower-Bound-Free Linear Arbitrary-Ray 3-Ray Theorem**:
For ANY `R ≥ 1`, arbitrary rays `(uA, uB, uC)` (`det2 uB uC ≠ 0`), and ANY zero-sum 3-ray
`StepList n` partitioned as `A ∪ B ∪ C = Finset.univ` (`|C| ≤ |B| ≤ |A|`) with positive weights
satisfying ONLY one-sided upper bounds `≤ R * ray_avg` (zero lower bounds!), if
`32 * R * (2 * (2 + R)^2 + 1) ≤ |C|` and
`3840 * R^3 * (2 * (2 + R)^2 + 1) * |B| * log (n + 2) ≤ |C|^2`, then
`s.treatProb ≤ 2 / ((n : ℝ) - 1)` for EVERY `|A| ≥ |B|`. -/
theorem treatProb_le_two_div_of_threeRay_upperBounded_linear {n R : ℕ} (hR1 : 1 ≤ R)
    (s : StepList n) (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (A B C : Finset (Fin n)) (hcover : A ∪ B ∪ C = Finset.univ)
    (hAB_disj : Disjoint A B) (hAC_disj : Disjoint A C) (hBC_disj : Disjoint B C)
    (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card)
    (hC_min : 32 * R * (2 * (2 + R) ^ 2 + 1) ≤ C.card)
    (hC_lin : 3840 * (R : ℝ) ^ 3 * ((2 * (2 + R) ^ 2 + 1 : ℕ) : ℝ) * (B.card : ℝ) *
      Real.log ((n : ℝ) + 2) ≤ (C.card : ℝ) ^ 2)
    (w : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hA_step : ∀ a ∈ A, s.steps a = w a • uA)
    (hB_step : ∀ b ∈ B, s.steps b = w b • uB)
    (hC_step : ∀ c ∈ C, s.steps c = w c • uC)
    (hA_hi : ∀ a ∈ A, w a ≤ (R : ℝ) * ((∑ x ∈ A, w x) / (A.card : ℝ)))
    (hB_hi : ∀ b ∈ B, w b ≤ (R : ℝ) * ((∑ x ∈ B, w x) / (B.card : ℝ)))
    (hC_hi : ∀ c ∈ C, w c ≤ (R : ℝ) * ((∑ x ∈ C, w x) / (C.card : ℝ))) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hC_pos : 0 < C.card := by nlinarith
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  obtain ⟨L, hBc, hCc, hAc, hAh, hBh, hCh, hMB, hMC⟩ :=
    threeRay_cone_setup s uA uB uC hdet A B C hcover hAB_disj hAC_disj hBC_disj
      hA_ne hB_ne hC_ne w hw_pos hA_step hB_step hC_step hA_hi hB_hi hC_hi
  exact treatProb_le_two_div_of_threeCone_upperBounded_linear (M := 2) hR1 (by omega) s L
    (α := 1 / 2) (by norm_num) A B C hcover hCB hBA hC_min hC_lin hBc hCc hAc hAh hBh hCh
    (by simpa using hMB) (by simpa using hMC)

/-- **Aspect-Ratio-Free (`K`-Free), Lower-Bound-Free `n^{1/3} (log n)^{2/3}` Polynomial-Band
Arbitrary-Ray 3-Ray Theorem**:
For ANY `R ≥ 1`, arbitrary rays `(uA, uB, uC)` (`det2 uB uC ≠ 0`), and ANY zero-sum 3-ray
`StepList n` partitioned as `A ∪ B ∪ C = Finset.univ` (`|C| ≤ |B| ≤ |A|`, **NO aspect-ratio `K`
bound**, **NO `|B|` bound**, **NO `|A|` bound**, **ZERO lower bounds on step lengths**) with
positive weights satisfying ONLY one-sided upper bounds `≤ R * ray_avg`, if
`32 * R * (2 * (2 + R)^2 + 1) ≤ |C|` and
`460800 * R^3 * (2 * (2 + R)^2 + 1) * n * (log (n + 2))^2 ≤ |C|^3`, then
`s.treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem treatProb_le_two_div_of_threeRay_upperBounded_polyBand {n R : ℕ} (hR1 : 1 ≤ R)
    (s : StepList n) (uA uB uC : Plane) (hdet : det2 uB uC ≠ 0)
    (A B C : Finset (Fin n)) (hcover : A ∪ B ∪ C = Finset.univ)
    (hAB_disj : Disjoint A B) (hAC_disj : Disjoint A C) (hBC_disj : Disjoint B C)
    (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card)
    (hC_min : 32 * R * (2 * (2 + R) ^ 2 + 1) ≤ C.card)
    (hC_cube : 460800 * (R : ℝ) ^ 3 * ((2 * (2 + R) ^ 2 + 1 : ℕ) : ℝ) * (n : ℝ) *
      (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (C.card : ℝ) ^ 3)
    (w : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hA_step : ∀ a ∈ A, s.steps a = w a • uA)
    (hB_step : ∀ b ∈ B, s.steps b = w b • uB)
    (hC_step : ∀ c ∈ C, s.steps c = w c • uC)
    (hA_hi : ∀ a ∈ A, w a ≤ (R : ℝ) * ((∑ x ∈ A, w x) / (A.card : ℝ)))
    (hB_hi : ∀ b ∈ B, w b ≤ (R : ℝ) * ((∑ x ∈ B, w x) / (B.card : ℝ)))
    (hC_hi : ∀ c ∈ C, w c ≤ (R : ℝ) * ((∑ x ∈ C, w x) / (C.card : ℝ))) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hC_pos : 0 < C.card := by nlinarith
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  obtain ⟨L, hBc, hCc, hAc, hAh, hBh, hCh, hMB, hMC⟩ :=
    threeRay_cone_setup s uA uB uC hdet A B C hcover hAB_disj hAC_disj hBC_disj
      hA_ne hB_ne hC_ne w hw_pos hA_step hB_step hC_step hA_hi hB_hi hC_hi
  exact treatProb_le_two_div_of_threeCone_upperBounded_polyBand (M := 2) hR1 (by omega) s L
    (α := 1 / 2) (by norm_num) A B C hcover hCB hBA hC_min hC_cube hBc hCc hAc hAh hBh hCh
    (by simpa using hMB) (by simpa using hMC)

end ThreeRayUpperBoundedPolyBand

end Rwd
