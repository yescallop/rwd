/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.ThreeConeClosure
public import Rwd.HighDepth

/-!
# Exact Three-Cone Tukey Depth & Sub-Cone Closure Theorems

Proves that any step list `s : StepList n` merely **containing** three subsets `A, B, C ⊆ Fin n`
(not necessarily partitioning `Finset.univ`) with cyclically positive determinants has closed Tukey
depth at least `min |A| (min |B| |C|)`:

1. **`threeCone_not_hasClosedDepth`**: If `1 ≤ min |A| (min |B| |C|)` and `hAB, hBC, hCA` hold,
   then `¬ s.HasClosedDepth (min |A| (min |B| |C|) - 1)`. Proof: any `U` of size `< min` misses
   some `a₀ ∈ A, b₀ ∈ B, c₀ ∈ C`; the exact Cramer identity
   `det2 b₀ c₀ • a₀ + det2 c₀ a₀ • b₀ + det2 a₀ b₀ • c₀ = 0` forces `ℓ a₀ = ℓ b₀ = ℓ c₀ = 0`,
   hence `ℓ = 0` since `{a₀, b₀}` spans `ℝ²`.
2. **`threeCone_exact_closedDepth`**: Combined with `ThreeConeClosure.threeCone_hasClosedDepth`,
   every 3-cone partition `A ∪ B ∪ C = Finset.univ` with `1 ≤ |C| ≤ |B| ≤ |A|` has exact closed
   Tukey depth `|C|` (`s.HasClosedDepth |C| ∧ ¬ s.HasClosedDepth (|C| - 1)`).
3. **`treatProb_le_two_div_of_contains_threeCone_highDepth`**: If `n ≥ 4` and `s` contains three
   cones with `4 √(n log n) ≤ min |A| (min |B| |C|)`, then `s.treatProb ≤ 2 / (n - 1)`.
4. **`treatProb_le_two_div_of_contains_threeCone_rich`**: If `n ≥ 24`, `3 ≤ d`,
   `s.HasClosedDepth d`,
   and `s` contains three cones with
   `20 * (n - 1) * (n - 2) * log (12 * d * (3 + log (d * (d - 1)))) ≤ |A||B||C|`,
   then `s.treatProb ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

namespace ThreeConeDepth

open StepList ThreeConeClosure

/-- Exact 2D Cramer identity:
`det2 b c • a + det2 c a • b + det2 a b • c = 0` for all `a, b, c : Plane`. -/
private lemma det2_cramer_zero (a b c : Plane) :
    det2 b c • a + det2 c a • b + det2 a b • c = 0 := by
  ext
  · simp only [det2, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]; ring
  · simp only [det2, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]; ring

/-- If `det2 a b ≠ 0` and a linear functional `ℓ : Plane →ₗ[ℝ] ℝ` satisfies `ℓ a = 0` and
`ℓ b = 0`, then `ℓ v = 0` for all `v : Plane`. -/
private lemma linear_eq_zero_of_det2_ne_zero {a b : Plane} (hdet : det2 a b ≠ 0)
    (ℓ : Plane →ₗ[ℝ] ℝ) (ha : ℓ a = 0) (hb : ℓ b = 0) (v : Plane) :
    ℓ v = 0 := by
  have hcomb : det2 a b • v = det2 v b • a + det2 a v • b := by
    ext
    · simp only [det2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [det2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  have h0 : det2 a b * ℓ v = 0 := by
    calc det2 a b * ℓ v = ℓ (det2 a b • v) := by rw [map_smul, smul_eq_mul]
      _ = ℓ (det2 v b • a + det2 a v • b) := by rw [hcomb]
      _ = det2 v b * ℓ a + det2 a v * ℓ b := by rw [map_add, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul]
      _ = 0 := by rw [ha, hb]; ring
  exact (mul_eq_zero.mp h0).resolve_left hdet

/-- **Universal Sub-Cone Tukey Depth Lower Bound**:
Any `s : StepList n` containing three subsets `A, B, C ⊆ Fin n` (not necessarily covering
`Finset.univ`) with `1 ≤ min |A| (min |B| |C|)` and cyclically positive determinants satisfies
`¬ s.HasClosedDepth (min |A| (min |B| |C|) - 1)`. -/
theorem threeCone_not_hasClosedDepth {n : ℕ} (s : StepList n) (A B C : Finset (Fin n))
    (hmin : 1 ≤ min A.card (min B.card C.card))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c))
    (hCA : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a)) :
    ¬ s.HasClosedDepth (min A.card (min B.card C.card) - 1) := by
  rintro ⟨U, ℓ, hUcard, ⟨x₀, _, hx₀⟩, hle⟩
  have hmiss : ∀ S : Finset (Fin n), U.card < S.card → ∃ x ∈ S, x ∉ U := by
    intro S hlt
    by_contra h
    push Not at h
    exact not_le_of_gt hlt (Finset.card_le_card h)
  obtain ⟨a₀, ha₀A, ha₀U⟩ := hmiss A (by omega)
  obtain ⟨b₀, hb₀B, hb₀U⟩ := hmiss B (by omega)
  obtain ⟨c₀, hc₀C, hc₀U⟩ := hmiss C (by omega)
  have hℓa : ℓ (s.steps a₀) ≤ 0 := hle a₀ ha₀U
  have hℓb : ℓ (s.steps b₀) ≤ 0 := hle b₀ hb₀U
  have hℓc : ℓ (s.steps c₀) ≤ 0 := hle c₀ hc₀U
  have h1 : 0 < det2 (s.steps a₀) (s.steps b₀) := hAB a₀ ha₀A b₀ hb₀B
  have h2 : 0 < det2 (s.steps b₀) (s.steps c₀) := hBC b₀ hb₀B c₀ hc₀C
  have h3 : 0 < det2 (s.steps c₀) (s.steps a₀) := hCA c₀ hc₀C a₀ ha₀A
  have hsum0 :
      det2 (s.steps b₀) (s.steps c₀) * ℓ (s.steps a₀) +
      det2 (s.steps c₀) (s.steps a₀) * ℓ (s.steps b₀) +
      det2 (s.steps a₀) (s.steps b₀) * ℓ (s.steps c₀) = 0 := by
    have h0 := congrArg ℓ (det2_cramer_zero (s.steps a₀) (s.steps b₀) (s.steps c₀))
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using h0
  have ha0 : ℓ (s.steps a₀) = 0 := by nlinarith
  have hb0 : ℓ (s.steps b₀) = 0 := by nlinarith
  have hx0 : ℓ (s.steps x₀) = 0 :=
    linear_eq_zero_of_det2_ne_zero h1.ne' ℓ ha0 hb0 (s.steps x₀)
  linarith

/-- **Exact Closed Tukey Depth of Any Three-Cone Partition**:
Every 3-cone partition `A ∪ B ∪ C = Finset.univ` with `1 ≤ |C| ≤ |B| ≤ |A|` and cyclically
positive determinants has exact closed Tukey depth `|C|`. -/
theorem threeCone_exact_closedDepth {n : ℕ} (s : StepList n) (A B C : Finset (Fin n))
    (hcover : A ∪ B ∪ C = Finset.univ)
    (hC1 : 1 ≤ C.card) (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c))
    (hCA : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a)) :
    s.HasClosedDepth C.card ∧ ¬ s.HasClosedDepth (C.card - 1) := by
  refine ⟨threeCone_hasClosedDepth s A B C hcover
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hAB hBC, ?_⟩
  have hmin : min A.card (min B.card C.card) = C.card := by omega
  rw [← hmin]
  exact threeCone_not_hasClosedDepth s A B C (by omega) hAB hBC hCA

/-- **Sub-Cone High-Depth Closure**:
If `n ≥ 4` and `s : StepList n` contains three subsets `A, B, C ⊆ Fin n` with cyclically positive
determinants and `4 √(n log n) ≤ min |A| (min |B| |C|)`, then `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_contains_threeCone_highDepth {n : ℕ} (hn : 4 ≤ n)
    (s : StepList n) (A B C : Finset (Fin n))
    (hmin : 1 ≤ min A.card (min B.card C.card))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c))
    (hCA : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a))
    (hhigh : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      ((min A.card (min B.card C.card) : ℕ) : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) :=
  s.treatProb_le_two_div_of_highDepth hn hmin
    (threeCone_not_hasClosedDepth s A B C hmin hAB hBC hCA) hhigh

/-- **Sub-Cone Triple-Rich Closure**:
If `n ≥ 24`, `3 ≤ d`, `s.HasClosedDepth d`, and `s : StepList n` contains three subsets
`A, B, C ⊆ Fin n` with cyclically positive determinants and
`20 * (n - 1) * (n - 2) * log (12 * d * (3 + log (d * (d - 1)))) ≤ |A||B||C|`,
then `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_contains_threeCone_rich {n d : ℕ} (hn : 24 ≤ n) (hd3 : 3 ≤ d)
    (s : StepList n) (hdepth : s.HasClosedDepth d) (A B C : Finset (Fin n))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s.steps a) (s.steps b))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s.steps b) (s.steps c))
    (hCA : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s.steps c) (s.steps a))
    (hrich : 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
      (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hn_R : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
  have hBge : (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≤ (s.strictEnclosingTripleCount : ℝ) := by
    have hnat := threeCone_strictEnclosingTripleCount_ge s A B C hAB hBC hCA
    exact_mod_cast hnat
  have hBcond :
      20 * Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
        (s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  exact s.treatProb_le_two_div_of_strictEnclosingTriples hn hd3 hdepth hBcond

end ThreeConeDepth

end Rwd
