/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.ThreeConeUpperBoundedLinear

/-!
# Aspect-Ratio-Free (`K`-Free), Outlier-Tolerant, Lower-Bound-Free Three-Cone Closure

Upgrades `Rwd.ThreeConeOutlierClosure` by replacing `GeneralConicalTailClosure` with the
parameter-free linear-`K` theorem in `GeneralConicalTailLinear`, eliminating the aspect-ratio
parameter `K` (`|B| ≤ K * |C|`) and relaxing the outlier budget on `A` from `K_out * |C|` to
`K_out * |B|`:

1. **`treatProb_le_two_div_of_threeCone_outlierTolerant_linear`**:
   For ANY `R ≥ 1, M ≥ 1, K_out : ℕ`, `GL₂(ℝ)` map `L`, slope `α > 0`, and planar `StepList n`
   partitioned into three cones `A ∪ B ∪ C = Finset.univ` (`|C| ≤ |B| ≤ |A|`) with vertical mass
   balance `S_A ≤ M * S_B, M * S_C` and one-sided upper bounds `y_b ≤ R * avg_B`, `y_c ≤ R * avg_C`
   (zero lower bounds on any cone, and zero upper bound on `A_big`!), letting
   `A_big := A.filter (fun a => R * (S_A / |A|) < -(L (s.steps a)).2)`:
   if `|A_big| ≤ K_out * |B|`, `3 * (|B| + |C| + |A_big|) ≤ 2 * n`,
   `32 * R * (2 * (M + R)^2 + 1) ≤ |C|`, and
   `960 * R^3 * (2 * (M + R)^2 + 1) * (K_out + 2)^2 * |B| * log (n + 2) ≤ |C|^2`, then
   `s.treatProb ≤ 2 / ((n : ℝ) - 1)` for EVERY `|A| ≥ |B|`.

2. **`treatProb_le_two_div_of_threeCone_outlierTolerant_polyBand`**:
   Combining Theorem 1 with `RangeRetaining` (`120 * n * log(n + 2) ≤ |B| * |C|`), for ANY
   `R ≥ 1, M ≥ 1, K_out : ℕ` (NO `K` bound, NO `|B|` bound, NO `|A|` bound, ZERO lower bounds,
   up to `K_out * |B|` arbitrarily huge outliers on `A`!), if `|A_big| ≤ K_out * |B|`,
   `3 * (|B| + |C| + |A_big|) ≤ 2 * n`, `32 * R * (2 * (M + R)^2 + 1) ≤ |C|`, and
   `115200 * R^3 * (2 * (M + R)^2 + 1) * (K_out + 2)^2 * n * (log (n + 2))^2 ≤ |C|^3`, then
   `s.treatProb ≤ 2 / ((n : ℝ) - 1)`.
-/

@[expose] public section

namespace Rwd

namespace ThreeConeOutlierLinear

open StepList ThreeConeDepth ThreeConeClosure
  GeneralConicalTailLinear ThreeConeUpperBoundedClosure

/-- Horizontal reflection `(x, y) ↦ (-x, y)`. -/
private def flipX : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (-p.1, p.2)
      map_add' := fun _ _ => by ext <;> simp [add_comm]
      map_smul' := fun _ _ => by ext <;> simp }
  LinearEquiv.ofLinearMap f f
    (LinearMap.ext fun _ => by ext <;> simp [f])
    (LinearMap.ext fun _ => by ext <;> simp [f])

/-- Elementary log domination `12 * d * (3 + log(d*(d-1))) ≤ (n + 2)^2` for `3 ≤ d`, `3 d ≤ n`,
`144 ≤ n`. -/
private lemma inner_log_le_sq {n d : ℕ} (hd3 : 3 ≤ d) (h3d : 3 * d ≤ n) (hn144 : 144 ≤ n) :
    12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))) ≤ ((n : ℝ) + 2) ^ 2 := by
  have hd_R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have h3d_R : 3 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3d
  have hn_R : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn144
  have h12d : 12 * (d : ℝ) ≤ 4 * (n : ℝ) := by linarith
  have hlog4 : Real.log ((d : ℝ) * ((d : ℝ) - 1)) ≤ 4 * Real.sqrt (d : ℝ) := by
    let u : ℝ := Real.sqrt (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
    have hu4 : u ^ 4 = (d : ℝ) * ((d : ℝ) - 1) := by
      dsimp only [u]
      have h1 : Real.sqrt (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) ^ 2 =
          Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 = (d : ℝ) * ((d : ℝ) - 1) :=
        Real.sq_sqrt (by nlinarith)
      calc Real.sqrt (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) ^ 4
          = (Real.sqrt (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) ^ 2 := by rw [h1]
        _ = (d : ℝ) * ((d : ℝ) - 1) := h2
    have hlog_eq : Real.log ((d : ℝ) * ((d : ℝ) - 1)) = 4 * Real.log u := by
      rw [← hu4, Real.log_pow]; simp only [Nat.cast_ofNat]
    have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hsqrt_le : Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ≤ (d : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have hu_le : u ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hsqrt_le
    linarith
  have h4sqrt : 4 * Real.sqrt (d : ℝ) ≤ (n : ℝ) / 5 := by
    have hsq : Real.sqrt (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 3) := Real.sqrt_le_sqrt (by linarith)
    have hsq2 : Real.sqrt ((n : ℝ) / 3) ≤ (n : ℝ) / 20 := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    linarith
  have hfac : 3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)) ≤ (n : ℝ) / 4 := by linarith
  have hlog_nn : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) :=
    Real.log_nonneg (by nlinarith)
  have hmul := mul_le_mul h12d hfac (by linarith) (by linarith)
  nlinarith

/-- Numeric transfer from outlier-tolerant linear threshold to `GeneralConicalTailLinear`. -/
private lemma outlier_sharp_transfer {n R M K_out nH nB nC nB' nC' : ℕ}
    (hR1 : 1 ≤ R) (hH_le : nH ≤ (K_out + 2) * nB)
    (hC_min : 32 * R * (2 * (M + R) ^ 2 + 1) ≤ nC)
    (hC_lin : 960 * (R : ℝ) ^ 3 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
      (((K_out + 2) ^ 2 : ℕ) : ℝ) * (nB : ℝ) * Real.log ((n : ℝ) + 2) ≤ (nC : ℝ) ^ 2)
    (hB' : nB ≤ 2 * R * nB') (hC' : nC ≤ 2 * R * nC') :
    16 * (2 * (M + R) ^ 2 + 1) ≤ nC' ∧
    120 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) * ((nH : ℝ) ^ 2) * Real.log ((n : ℝ) + 2) ≤
      (nB' : ℝ) * (nC' : ℝ) ^ 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hC'_min : 16 * (2 * (M + R) ^ 2 + 1) ≤ nC' := by
    have hmul : 2 * R * (16 * (2 * (M + R) ^ 2 + 1)) ≤ 2 * R * nC' := by
      calc 2 * R * (16 * (2 * (M + R) ^ 2 + 1))
          = 32 * R * (2 * (M + R) ^ 2 + 1) := by ring
        _ ≤ nC := hC_min
        _ ≤ 2 * R * nC' := hC'
    exact le_of_mul_le_mul_left hmul (by omega)
  have hH_R : (nH : ℝ) ≤ ((K_out + 2 : ℕ) : ℝ) * (nB : ℝ) := by exact_mod_cast hH_le
  have hH2_le : (nH : ℝ) ^ 2 ≤ (((K_out + 2) ^ 2 : ℕ) : ℝ) * (nB : ℝ) ^ 2 := by
    have hsq : (nH : ℝ) ^ 2 ≤ (((K_out + 2 : ℕ) : ℝ) * (nB : ℝ)) ^ 2 := by nlinarith
    have hcast : (((K_out + 2) ^ 2 : ℕ) : ℝ) * (nB : ℝ) ^ 2 =
        (((K_out + 2 : ℕ) : ℝ) * (nB : ℝ)) ^ 2 := by push_cast; ring
    linarith
  have hB'_R : (nB : ℝ) ≤ 2 * (R : ℝ) * (nB' : ℝ) := by exact_mod_cast hB'
  have hC'_R : (nC : ℝ) ≤ 2 * (R : ℝ) * (nC' : ℝ) := by exact_mod_cast hC'
  have hC'_sq : (nC : ℝ) ^ 2 ≤ 4 * (R : ℝ) ^ 2 * (nC' : ℝ) ^ 2 := by nlinarith
  have hprod_BC : (nB : ℝ) * (nC : ℝ) ^ 2 ≤
      (8 * (R : ℝ) ^ 3) * ((nB' : ℝ) * (nC' : ℝ) ^ 2) := by
    have h1 := mul_le_mul hB'_R hC'_sq (sq_nonneg _) (by positivity)
    calc (nB : ℝ) * (nC : ℝ) ^ 2
        ≤ (2 * (R : ℝ) * (nB' : ℝ)) * (4 * (R : ℝ) ^ 2 * (nC' : ℝ) ^ 2) := h1
      _ = (8 * (R : ℝ) ^ 3) * ((nB' : ℝ) * (nC' : ℝ) ^ 2) := by ring
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
  have hmul_8R3 : (8 * (R : ℝ) ^ 3) *
      (120 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) * ((nH : ℝ) ^ 2) * Real.log ((n : ℝ) + 2)) ≤
      (8 * (R : ℝ) ^ 3) * ((nB' : ℝ) * (nC' : ℝ) ^ 2) := by
    calc (8 * (R : ℝ) ^ 3) *
          (120 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) * ((nH : ℝ) ^ 2) * Real.log ((n : ℝ) + 2))
        = ((8 * (R : ℝ) ^ 3) * 120 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
            Real.log ((n : ℝ) + 2)) * ((nH : ℝ) ^ 2) := by ring
      _ ≤ ((8 * (R : ℝ) ^ 3) * 120 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
            Real.log ((n : ℝ) + 2)) * ((((K_out + 2) ^ 2 : ℕ) : ℝ) * (nB : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hH2_le (by positivity)
      _ = (nB : ℝ) * (960 * (R : ℝ) ^ 3 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
            (((K_out + 2) ^ 2 : ℕ) : ℝ) * (nB : ℝ) * Real.log ((n : ℝ) + 2)) := by ring
      _ ≤ (nB : ℝ) * (nC : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hC_lin (by positivity)
      _ ≤ (8 * (R : ℝ) ^ 3) * ((nB' : ℝ) * (nC' : ℝ) ^ 2) := hprod_BC
  exact ⟨hC'_min, le_of_mul_le_mul_left hmul_8R3 (by positivity)⟩

set_option maxHeartbeats 400000 in
-- Reverse-Markov filter and flipX branch elaboration
/-- **Linear-`K`, Outlier-Tolerant, Lower-Bound-Free Closure for Arbitrary Three-Cone Partitions**:
Allows arbitrarily many tiny steps on ALL three cones AND up to `K_out * |B|` arbitrarily huge
outliers on `A` (with zero aspect-ratio `K` assumption!). -/
theorem treatProb_le_two_div_of_threeCone_outlierTolerant_linear {n R M K_out : ℕ}
    (hR1 : 1 ≤ R) (hM1 : 1 ≤ M)
    (s : StepList n) (L : Plane ≃ₗ[ℝ] Plane) {α : ℝ} (hα : 0 < α)
    (A B C : Finset (Fin n)) (hcover : A ∪ B ∪ C = Finset.univ)
    (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card)
    (hC_min : 32 * R * (2 * (M + R) ^ 2 + 1) ≤ C.card)
    (hC_lin : 960 * (R : ℝ) ^ 3 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
      (((K_out + 2) ^ 2 : ℕ) : ℝ) * (B.card : ℝ) * Real.log ((n : ℝ) + 2) ≤ (C.card : ℝ) ^ 2)
    (hB_cone : ∀ b ∈ B, 0 < (L (s.steps b)).2 ∧ α * (L (s.steps b)).2 < (L (s.steps b)).1)
    (hC_cone : ∀ c ∈ C, 0 < (L (s.steps c)).2 ∧ (L (s.steps c)).1 < -α * (L (s.steps c)).2)
    (hA_cone : ∀ a ∈ A, 0 < -(L (s.steps a)).2 ∧ |(L (s.steps a)).1| ≤ α * (-(L (s.steps a)).2))
    (hB_hi : ∀ b ∈ B,
      (L (s.steps b)).2 ≤ (R : ℝ) * ((∑ x ∈ B, (L (s.steps x)).2) / (B.card : ℝ)))
    (hC_hi : ∀ c ∈ C,
      (L (s.steps c)).2 ≤ (R : ℝ) * ((∑ x ∈ C, (L (s.steps x)).2) / (C.card : ℝ)))
    (hMB : ∑ x ∈ A, -(L (s.steps x)).2 ≤ (M : ℝ) * ∑ x ∈ B, (L (s.steps x)).2)
    (hMC : ∑ x ∈ A, -(L (s.steps x)).2 ≤ (M : ℝ) * ∑ x ∈ C, (L (s.steps x)).2)
    (hout :
      open scoped Classical in
      let A_big := A.filter fun a =>
        (R : ℝ) * ((∑ x ∈ A, -(L (s.steps x)).2) / (A.card : ℝ)) < -(L (s.steps a)).2
      A_big.card ≤ K_out * B.card ∧ 3 * (B.card + C.card + A_big.card) ≤ 2 * n) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  classical
  dsimp only at hout
  obtain ⟨hAbig_K, h3H⟩ := hout
  have hBC_disj : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x hxB hxC
    have h1 := hB_cone x hxB; have h2 := hC_cone x hxC; nlinarith
  have hA_disj_BC : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]; intro x hxA hxBC
    have h1 := (hA_cone x hxA).1
    rcases Finset.mem_union.mp hxBC with hxB | hxC
    · linarith [(hB_cone x hxB).1]
    · linarith [(hC_cone x hxC).1]
  let SA : ℝ := ∑ x ∈ A, -(L (s.steps x)).2
  let SB : ℝ := ∑ x ∈ B, (L (s.steps x)).2
  let SC : ℝ := ∑ x ∈ C, (L (s.steps x)).2
  let y_max : ℝ := (R : ℝ) * (SA / (A.card : ℝ))
  let A_big : Finset (Fin n) := A.filter fun a => y_max < -(L (s.steps a)).2
  let A_small : Finset (Fin n) := A.filter fun a => ¬ (y_max < -(L (s.steps a)).2)
  let H : Finset (Fin n) := (B ∪ C) ∪ A_big
  have hBC_card : (B ∪ C).card = B.card + C.card := Finset.card_union_of_disjoint hBC_disj
  have hBC_disj_Abig : Disjoint (B ∪ C) A_big :=
    hA_disj_BC.symm.mono_right (Finset.filter_subset _ A)
  have hH_card : H.card = B.card + C.card + A_big.card := by
    rw [Finset.card_union_of_disjoint hBC_disj_Abig, hBC_card]
  have hA_eq : Finset.univ \ H = A_small := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter,
      H, A_big, A_small]
    constructor
    · intro hx
      push Not at hx
      have hxA : x ∈ A := by
        have : x ∈ A ∪ (B ∪ C) := by rw [← Finset.union_assoc, hcover]; exact Finset.mem_univ x
        exact (Finset.mem_union.mp this).resolve_right (by
          intro hbc; rcases Finset.mem_union.mp hbc with hb | hc
          · exact hx.1.1 hb
          · exact hx.1.2 hc)
      exact ⟨hxA, not_lt.mpr (hx.2 hxA)⟩
    · rintro ⟨hxA, hle⟩
      rintro ((hxB | hxC) | ⟨_, hgt⟩)
      · exact Finset.disjoint_left.mp hA_disj_BC hxA (Finset.mem_union_left C hxB)
      · exact Finset.disjoint_left.mp hA_disj_BC hxA (Finset.mem_union_right B hxC)
      · exact hle hgt
  have hsum_n : A.card + (B.card + C.card) = n := by
    have hu : A ∪ (B ∪ C) = Finset.univ := by rw [← Finset.union_assoc, hcover]
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hA_disj_BC, hBC_card,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hAsmall_card : A_small.card + H.card = n := by
    have hu : (Finset.univ \ H) ∪ H = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ H)
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint Finset.sdiff_disjoint, hA_eq, Finset.card_univ,
      Fintype.card_fin] at hc
    exact hc
  have hMR2 : 4 ≤ (M + R) ^ 2 := by nlinarith
  have hC_ge3 : 3 ≤ C.card := by nlinarith
  have h3C : 3 * C.card ≤ n := by omega
  change A_big.card ≤ K_out * B.card at hAbig_K
  change 3 * (B.card + C.card + A_big.card) ≤ 2 * n at h3H
  have hH_le_2A : H.card ≤ 2 * (Finset.univ \ H).card := by rw [hA_eq]; omega
  have hH_le_Kout : H.card ≤ (K_out + 2) * B.card := by
    calc H.card = B.card + C.card + A_big.card := hH_card
      _ ≤ B.card + B.card + K_out * B.card := by omega
      _ = (K_out + 2) * B.card := by ring
  -- Depth `s.HasClosedDepth C.card` via `s.mapLinear L`
  have hdepth : s.HasClosedDepth C.card := by
    let s' := s.mapLinear L
    have hAB_det : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s'.steps a) (s'.steps b) := fun a ha b hb => by
      change 0 < det2 (L (s.steps a)) (L (s.steps b))
      have ⟨ha1, ha2⟩ := hA_cone a ha; have ⟨hb1, hb2⟩ := hB_cone b hb
      have hax : -(α * -(L (s.steps a)).2) ≤ (L (s.steps a)).1 := (abs_le.mp ha2).1
      simp only [det2]; nlinarith
    have hBC_det : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s'.steps b) (s'.steps c) := fun b hb c hc => by
      change 0 < det2 (L (s.steps b)) (L (s.steps c))
      have ⟨hb1, hb2⟩ := hB_cone b hb; have ⟨hc1, hc2⟩ := hC_cone c hc
      have h1 : α * (L (s.steps b)).2 * (L (s.steps c)).2 <
          (L (s.steps b)).1 * (L (s.steps c)).2 := mul_lt_mul_of_pos_right hb2 hc1
      have h2 : (L (s.steps b)).2 * (L (s.steps c)).1 <
          (L (s.steps b)).2 * (-α * (L (s.steps c)).2) := mul_lt_mul_of_pos_left hc2 hb1
      have h3 : 0 < α * (L (s.steps b)).2 * (L (s.steps c)).2 := by positivity
      simp only [det2]; linarith
    have hCA_det : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s'.steps c) (s'.steps a) := fun c hc a ha => by
      change 0 < det2 (L (s.steps c)) (L (s.steps a))
      have ⟨hc1, hc2⟩ := hC_cone c hc; have ⟨ha1, ha2⟩ := hA_cone a ha
      have hax : (L (s.steps a)).1 ≤ α * -(L (s.steps a)).2 := (abs_le.mp ha2).2
      simp only [det2]; nlinarith
    have hd' := (threeCone_exact_closedDepth s' A B C hcover (by omega) hCB hBA
      hAB_det hBC_det hCA_det).1
    rcases hd' with ⟨U, ℓ, hUcard, ⟨x₀, hx₀U, hx₀⟩, hle⟩
    refine ⟨U, ℓ.comp L.toLinearMap, hUcard, ⟨x₀, hx₀U, ?_⟩, fun i hi => ?_⟩
    · simpa [s', StepList.mapLinear] using hx₀
    · simpa [s', StepList.mapLinear] using hle i hi
  -- Vertical sums and reverse-Markov subsets `B_hi ⊆ B`, `C_hi ⊆ C`
  have hSA_pos : 0 < SA := Finset.sum_pos (fun a ha => (hA_cone a ha).1)
    (Finset.card_pos.mp (by omega))
  have hSB_pos : 0 < SB := Finset.sum_pos (fun b hb => (hB_cone b hb).1)
    (Finset.card_pos.mp (by omega))
  have hSC_pos : 0 < SC := Finset.sum_pos (fun c hc => (hC_cone c hc).1)
    (Finset.card_pos.mp (by omega))
  let B_hi : Finset (Fin n) := B.filter fun b => (SB / (B.card : ℝ)) / 2 ≤ (L (s.steps b)).2
  let C_hi : Finset (Fin n) := C.filter fun c => (SC / (C.card : ℝ)) / 2 ≤ (L (s.steps c)).2
  have hB_hi_card : B.card ≤ 2 * R * B_hi.card :=
    card_ge_half_avg_of_upperBounded B (fun x => (L (s.steps x)).2) hR1 hSB_pos hB_hi
  have hC_hi_card : C.card ≤ 2 * R * C_hi.card :=
    card_ge_half_avg_of_upperBounded C (fun x => (L (s.steps x)).2) hR1 hSC_pos hC_hi
  have hB_hi_sub : B_hi ⊆ H :=
    (Finset.filter_subset _ B).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hC_hi_sub : C_hi ⊆ H :=
    (Finset.filter_subset _ C).trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have hBC_hi_disj : Disjoint B_hi C_hi :=
    hBC_disj.mono (Finset.filter_subset _ B) (Finset.filter_subset _ C)
  -- Common vertical scale `y₀` and `y_max`
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast (by omega : 0 < H.card)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  let y₀ : ℝ := SA / (2 * (M : ℝ) * (H.card : ℝ))
  have hy₀ : 0 < y₀ := by dsimp only [y₀]; positivity
  have hymax_nn : 0 ≤ y_max := by dsimp only [y_max]; positivity
  have hB_hi_y : ∀ b ∈ B_hi, y₀ ≤ (L (s.steps b)).2 := fun b hb => by
    have h1 := (Finset.mem_filter.mp hb).2
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
    have hB_le_H : (B.card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast (by omega : B.card ≤ H.card)
    have h2 : y₀ ≤ (SB / (B.card : ℝ)) / 2 := by
      dsimp only [y₀]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hMB (by positivity : (0 : ℝ) ≤ 2 * (B.card : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_left hB_le_H (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) * SB)
      linarith
    linarith
  have hC_hi_y : ∀ c ∈ C_hi, y₀ ≤ (L (s.steps c)).2 := fun c hc => by
    have h1 := (Finset.mem_filter.mp hc).2
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (by omega : 0 < C.card)
    have hC_le_H : (C.card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast (by omega : C.card ≤ H.card)
    have h2 : y₀ ≤ (SC / (C.card : ℝ)) / 2 := by
      dsimp only [y₀]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hMC (by positivity : (0 : ℝ) ≤ 2 * (C.card : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_left hC_le_H (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) * SC)
      linarith
    linarith
  have hReff1 : 1 ≤ M + R := by omega
  have hAsmall_le_A : (A_small.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le A _
  have hscale : ((Finset.univ \ H).card : ℝ) * y_max ≤
      ((M + R : ℕ) : ℝ) ^ 2 * (H.card : ℝ) * y₀ := by
    rw [hA_eq]
    have h0 : (A_small.card : ℝ) * y_max ≤ (A.card : ℝ) * y_max :=
      mul_le_mul_of_nonneg_right hAsmall_le_A hymax_nn
    dsimp only [y₀, y_max] at h0 ⊢
    have h1 : (A.card : ℝ) * ((R : ℝ) * (SA / (A.card : ℝ))) = (R : ℝ) * SA := by
      field_simp [hA_pos.ne']
    have h2 : (2 * (M : ℝ) * (R : ℝ)) * (H.card : ℝ) * (SA / (2 * (M : ℝ) * (H.card : ℝ))) =
        (R : ℝ) * SA := by
      field_simp [hM_pos.ne', hH_pos.ne']
    have hMR_sq : 2 * (M : ℝ) * (R : ℝ) ≤ ((M + R : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hfac : 0 ≤ (H.card : ℝ) * (SA / (2 * (M : ℝ) * (H.card : ℝ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hMR_sq hfac
    linarith
  by_cases hord : C_hi.card ≤ B_hi.card
  · obtain ⟨hmin, hsharp⟩ := outlier_sharp_transfer hR1 hH_le_Kout hC_min hC_lin
      hB_hi_card hC_hi_card
    exact treatProb_le_two_div_of_conicalTail_sharp hC_ge3 h3C hReff1 s hdepth L
      hα hy₀ hymax_nn H B_hi C_hi hB_hi_sub hC_hi_sub hBC_hi_disj hord hH_le_2A hmin hsharp
      hscale
      (fun b hb => ⟨hB_hi_y b hb, (hB_cone b (Finset.mem_filter.mp hb).1).2⟩)
      (fun c hc => ⟨hC_hi_y c hc, (hC_cone c (Finset.mem_filter.mp hc).1).2⟩)
      (fun a ha_not => by
        have haS : a ∈ A_small := by
          have : a ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_not⟩
          rwa [hA_eq] at this
        obtain ⟨haA, hle⟩ := Finset.mem_filter.mp haS
        exact ⟨(hA_cone a haA).1, not_lt.mp hle, (hA_cone a haA).2⟩)
  · -- Swap `B_hi ↔ C_hi` via horizontal reflection `flipX`
    have hB_le_C : B_hi.card ≤ C_hi.card := by omega
    have hB_le_Chi : B.card ≤ 2 * R * C_hi.card :=
      le_trans hB_hi_card (Nat.mul_le_mul_left (2 * R) hB_le_C)
    have hC_le_Bhi : C.card ≤ 2 * R * B_hi.card := le_trans hCB hB_hi_card
    obtain ⟨hmin, hsharp⟩ := outlier_sharp_transfer hR1 hH_le_Kout hC_min hC_lin
      hB_le_Chi hC_le_Bhi
    let L' : Plane ≃ₗ[ℝ] Plane := L.trans flipX
    exact treatProb_le_two_div_of_conicalTail_sharp hC_ge3 h3C hReff1 s hdepth L'
      hα hy₀ hymax_nn H C_hi B_hi hC_hi_sub hB_hi_sub hBC_hi_disj.symm hB_le_C hH_le_2A
      hmin hsharp hscale
      (fun c hc => by
        change y₀ ≤ (L (s.steps c)).2 ∧ α * (L (s.steps c)).2 < -(L (s.steps c)).1
        exact ⟨hC_hi_y c hc, by linarith [(hC_cone c (Finset.mem_filter.mp hc).1).2]⟩)
      (fun b hb => by
        change y₀ ≤ (L (s.steps b)).2 ∧ -(L (s.steps b)).1 < -α * (L (s.steps b)).2
        exact ⟨hB_hi_y b hb, by linarith [(hB_cone b (Finset.mem_filter.mp hb).1).2]⟩)
      (fun a ha_not => by
        have haS : a ∈ A_small := by
          have : a ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_not⟩
          rwa [hA_eq] at this
        obtain ⟨haA, hle⟩ := Finset.mem_filter.mp haS
        change 0 < -(L (s.steps a)).2 ∧ -(L (s.steps a)).2 ≤ y_max ∧
          |-(L (s.steps a)).1| ≤ α * -(L (s.steps a)).2
        rw [abs_neg]
        exact ⟨(hA_cone a haA).1, not_lt.mp hle, (hA_cone a haA).2⟩)

/-- **Aspect-Ratio-Free (`K`-Free), Outlier-Tolerant, Lower-Bound-Free `n^{1/3} (log n)^{2/3}`
Polynomial-Band Closure for Arbitrary Three-Cone Partitions**:
Allows arbitrarily many tiny steps on all three cones, up to `K_out * |B|` arbitrarily huge
outliers on `A`, and ZERO aspect-ratio `K` bound. -/
theorem treatProb_le_two_div_of_threeCone_outlierTolerant_polyBand {n R M K_out : ℕ}
    (hR1 : 1 ≤ R) (hM1 : 1 ≤ M)
    (s : StepList n) (L : Plane ≃ₗ[ℝ] Plane) {α : ℝ} (hα : 0 < α)
    (A B C : Finset (Fin n)) (hcover : A ∪ B ∪ C = Finset.univ)
    (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card)
    (hC_min : 32 * R * (2 * (M + R) ^ 2 + 1) ≤ C.card)
    (hC_cube : 115200 * (R : ℝ) ^ 3 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
      (((K_out + 2) ^ 2 : ℕ) : ℝ) * (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (C.card : ℝ) ^ 3)
    (hB_cone : ∀ b ∈ B, 0 < (L (s.steps b)).2 ∧ α * (L (s.steps b)).2 < (L (s.steps b)).1)
    (hC_cone : ∀ c ∈ C, 0 < (L (s.steps c)).2 ∧ (L (s.steps c)).1 < -α * (L (s.steps c)).2)
    (hA_cone : ∀ a ∈ A, 0 < -(L (s.steps a)).2 ∧ |(L (s.steps a)).1| ≤ α * (-(L (s.steps a)).2))
    (hB_hi : ∀ b ∈ B,
      (L (s.steps b)).2 ≤ (R : ℝ) * ((∑ x ∈ B, (L (s.steps x)).2) / (B.card : ℝ)))
    (hC_hi : ∀ c ∈ C,
      (L (s.steps c)).2 ≤ (R : ℝ) * ((∑ x ∈ C, (L (s.steps x)).2) / (C.card : ℝ)))
    (hMB : ∑ x ∈ A, -(L (s.steps x)).2 ≤ (M : ℝ) * ∑ x ∈ B, (L (s.steps x)).2)
    (hMC : ∑ x ∈ A, -(L (s.steps x)).2 ≤ (M : ℝ) * ∑ x ∈ C, (L (s.steps x)).2)
    (hout :
      open scoped Classical in
      let A_big := A.filter fun a =>
        (R : ℝ) * ((∑ x ∈ A, -(L (s.steps x)).2) / (A.card : ℝ)) < -(L (s.steps a)).2
      A_big.card ≤ K_out * B.card ∧ 3 * (B.card + C.card + A_big.card) ≤ 2 * n) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  by_cases hBC_rich : 120 * (n : ℝ) * Real.log ((n : ℝ) + 2) ≤ (B.card : ℝ) * (C.card : ℝ)
  · -- Regime 1: `|B| * |C| ≥ 120 * n * log(n + 2)`, closed by `RangeRetaining`
    have hBC_disj : Disjoint B C := by
      rw [Finset.disjoint_left]; intro x hxB hxC
      have h1 := hB_cone x hxB; have h2 := hC_cone x hxC; nlinarith
    have hA_disj_BC : Disjoint A (B ∪ C) := by
      rw [Finset.disjoint_left]; intro x hxA hxBC
      have h1 := (hA_cone x hxA).1
      rcases Finset.mem_union.mp hxBC with hxB | hxC
      · linarith [(hB_cone x hxB).1]
      · linarith [(hC_cone x hxC).1]
    have hsum_n : A.card + (B.card + C.card) = n := by
      have hu : A ∪ (B ∪ C) = Finset.univ := by rw [← Finset.union_assoc, hcover]
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hA_disj_BC, Finset.card_union_of_disjoint hBC_disj,
        Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hMR2 : 4 ≤ (M + R) ^ 2 := by nlinarith
    have hC288 : 288 ≤ C.card := by nlinarith
    have hC_ge3 : 3 ≤ C.card := by omega
    have h3C : 3 * C.card ≤ n := by omega
    have hn144 : 144 ≤ n := by omega
    have hn24 : 24 ≤ n := by omega
    have h3A : n ≤ 3 * A.card := by omega
    let s' := s.mapLinear L
    rw [← s.treatProb_mapLinear L]
    have hAB_det : ∀ a ∈ A, ∀ b ∈ B, 0 < det2 (s'.steps a) (s'.steps b) := fun a ha b hb => by
      change 0 < det2 (L (s.steps a)) (L (s.steps b))
      have ⟨ha1, ha2⟩ := hA_cone a ha; have ⟨hb1, hb2⟩ := hB_cone b hb
      have hax : -(α * -(L (s.steps a)).2) ≤ (L (s.steps a)).1 := (abs_le.mp ha2).1
      simp only [det2]; nlinarith
    have hBC_det : ∀ b ∈ B, ∀ c ∈ C, 0 < det2 (s'.steps b) (s'.steps c) := fun b hb c hc => by
      change 0 < det2 (L (s.steps b)) (L (s.steps c))
      have ⟨hb1, hb2⟩ := hB_cone b hb; have ⟨hc1, hc2⟩ := hC_cone c hc
      have h1 : α * (L (s.steps b)).2 * (L (s.steps c)).2 <
          (L (s.steps b)).1 * (L (s.steps c)).2 := mul_lt_mul_of_pos_right hb2 hc1
      have h2 : (L (s.steps b)).2 * (L (s.steps c)).1 <
          (L (s.steps b)).2 * (-α * (L (s.steps c)).2) := mul_lt_mul_of_pos_left hc2 hb1
      have h3 : 0 < α * (L (s.steps b)).2 * (L (s.steps c)).2 := by positivity
      simp only [det2]; linarith
    have hCA_det : ∀ c ∈ C, ∀ a ∈ A, 0 < det2 (s'.steps c) (s'.steps a) := fun c hc a ha => by
      change 0 < det2 (L (s.steps c)) (L (s.steps a))
      have ⟨hc1, hc2⟩ := hC_cone c hc; have ⟨ha1, ha2⟩ := hA_cone a ha
      have hax : (L (s.steps a)).1 ≤ α * -(L (s.steps a)).2 := (abs_le.mp ha2).2
      simp only [det2]; nlinarith
    have hdepth' : s'.HasClosedDepth C.card :=
      (threeCone_exact_closedDepth s' A B C hcover (by omega) hCB hBA
        hAB_det hBC_det hCA_det).1
    refine treatProb_le_two_div_of_contains_threeCone_rich hn24 hC_ge3 s' hdepth' A B C
      hAB_det hBC_det hCA_det ?_
    have hn_R : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
    have hlog_le :
        Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) ≤
          2 * Real.log ((n : ℝ) + 2) := by
      have hpos :
          0 < 12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1)))) := by
        have hd_R : (3 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC_ge3
        have h1 : (1 : ℝ) ≤ (C.card : ℝ) * ((C.card : ℝ) - 1) := by nlinarith
        have h2 : 0 ≤ Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1)) := Real.log_nonneg h1
        positivity
      calc Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1)))))
          ≤ Real.log (((n : ℝ) + 2) ^ 2) :=
            Real.log_le_log hpos (inner_log_le_sq hC_ge3 h3C hn144)
        _ = 2 * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    have h3A_R : (n : ℝ) ≤ 3 * (A.card : ℝ) := by exact_mod_cast h3A
    have hprod1 : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h20 : 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1))))) ≤
        40 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) := by
      calc 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
              Real.log (12 * ((C.card : ℝ) * (3 + Real.log ((C.card : ℝ) * ((C.card : ℝ) - 1)))))
          ≤ 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * Real.log ((n : ℝ) + 2)) := by
            have hfac : 0 ≤ 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
            exact mul_le_mul_of_nonneg_left hlog_le hfac
        _ = 40 * (((n : ℝ) - 1) * ((n : ℝ) - 2)) * Real.log ((n : ℝ) + 2) := by ring
        _ ≤ 40 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) := by gcongr
    have h40 : 40 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) ≤
        (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
      have h1 : 120 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) ≤
          (n : ℝ) * ((B.card : ℝ) * (C.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hBC_rich (show (0 : ℝ) ≤ (n : ℝ) by linarith)
        linarith
      have h2 : (n : ℝ) * ((B.card : ℝ) * (C.card : ℝ)) ≤
          3 * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right h3A_R
          (by positivity : 0 ≤ (B.card : ℝ) * (C.card : ℝ))
        linarith
      linarith
    linarith
  · -- Regime 2: `|B| * |C| < 120 * n * log(n + 2)`, closed by linear-`K` outlier conical tail
    push Not at hBC_rich
    have hMR2 : 4 ≤ (M + R) ^ 2 := by nlinarith
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := by
      have : 0 < C.card := by nlinarith
      exact_mod_cast this
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    have hC_lin : 960 * (R : ℝ) ^ 3 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
        (((K_out + 2) ^ 2 : ℕ) : ℝ) * (B.card : ℝ) * Real.log ((n : ℝ) + 2) ≤
        (C.card : ℝ) ^ 2 := by
      have hfac : 0 ≤ 960 * (R : ℝ) ^ 3 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
          (((K_out + 2) ^ 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by positivity
      have hmul : (960 * (R : ℝ) ^ 3 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
          (((K_out + 2) ^ 2 : ℕ) : ℝ) * (B.card : ℝ) * Real.log ((n : ℝ) + 2)) * (C.card : ℝ) ≤
          (C.card : ℝ) ^ 2 * (C.card : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hBC_rich.le hfac
        linarith [hC_cube, show (C.card : ℝ) ^ 2 * (C.card : ℝ) = (C.card : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right hmul hC_pos
    exact treatProb_le_two_div_of_threeCone_outlierTolerant_linear hR1 hM1 s L hα A B C hcover
      hCB hBA hC_min hC_lin hB_cone hC_cone hA_cone hB_hi hC_hi hMB hMC hout

end ThreeConeOutlierLinear

end Rwd
