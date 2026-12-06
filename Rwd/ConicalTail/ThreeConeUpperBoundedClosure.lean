/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.GeneralConicalTailClosure

/-!
# Lower-Bound-Free (`|A|`-Free) Closure for Upper-Bounded Arbitrary Three-Cone Partitions

Eliminates ALL lower-bound assumptions on step lengths from `ThreeConeBoundedRatioClosure` via
reverse-Markov quantile selection on `B` and `C`, routing arbitrarily tiny steps in `B` and `C`
into the unconstrained core noise `H \ (B_hi ∪ C_hi)` of
`GeneralConicalTailClosure.treatProb_le_two_div_of_conicalTail_boundedRatio`:

1. **`card_ge_half_avg_of_upperBounded`**: Reverse-Markov lemma: if `∀ x ∈ S, f x ≤ R * avg(f)`
   and `0 < ∑ f`, then `|S| ≤ 2 * R * |{x ∈ S | avg(f) / 2 ≤ f x}|`.
2. **`treatProb_le_two_div_of_threeCone_upperBounded_all_A`**:
   For ANY `R ≥ 1`, `K ≥ 1`, `M ≥ 1`, `GL₂(ℝ)` map `L`, slope `α > 0`, and planar `StepList n`
   partitioned into three cones `A ∪ B ∪ C = Finset.univ` (`|C| ≤ |B| ≤ |A|`, `|B| ≤ K * |C|`)
   in `L`-coordinates with **ONLY upper bounds** on vertical step lengths
   (`-y_a ≤ R * avg_A`, `y_b ≤ R * avg_B`, `y_c ≤ R * avg_C`) and vertical mass balance
   `S_A ≤ M * S_B`, `S_A ≤ M * S_C` (zero lower bounds anywhere — arbitrarily tiny steps allowed
   in all three cones!), letting `R_eff := M + R` and `K_eff := 2 * R * (K + 1)`, if
   `32 * R * (2 * R_eff^2 + 1) ≤ |C|` and
   `240 * R * (2 * R_eff^2 + 1) * (K_eff + 1)^2 * log (n + 2) ≤ |C|`, then
   `s.treatProb ≤ 2 / ((n : ℝ) - 1)` for **EVERY** `|A| ≥ |B|`.
-/

@[expose] public section

namespace Rwd

namespace ThreeConeUpperBoundedClosure

open StepList ThreeConeDepth GeneralConicalTailClosure

/-- Horizontal reflection `(x, y) ↦ (-x, y)` swapping the right cone `{x > α y}` and left cone
`{x < -α y}` while preserving `{|x| ≤ α (-y)}` and `y`-coordinates. -/
private def flipX : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (-p.1, p.2)
      map_add' := fun _ _ => by ext <;> simp [add_comm]
      map_smul' := fun _ _ => by ext <;> simp }
  LinearEquiv.ofLinearMap f f
    (LinearMap.ext fun _ => by ext <;> simp [f])
    (LinearMap.ext fun _ => by ext <;> simp [f])

/-- **Reverse-Markov Quantile Lower Bound**:
If every `x ∈ S` satisfies `f x ≤ R * (∑_{y ∈ S} f y / |S|)` and `0 < ∑_{y ∈ S} f y`, then the
subset `S_hi := {x ∈ S | (∑_{y ∈ S} f y / |S|) / 2 ≤ f x}` satisfies `|S| ≤ 2 * R * |S_hi|`. -/
lemma card_ge_half_avg_of_upperBounded {α : Type*} (S : Finset α)
    (f : α → ℝ) {R : ℕ} (_hR : 1 ≤ R)
    (hS_pos : 0 < ∑ x ∈ S, f x)
    (hhi : ∀ x ∈ S, f x ≤ (R : ℝ) * ((∑ y ∈ S, f y) / (S.card : ℝ))) :
    open scoped Classical in
    S.card ≤ 2 * R * (S.filter fun x => ((∑ y ∈ S, f y) / (S.card : ℝ)) / 2 ≤ f x).card := by
  classical
  let avg : ℝ := (∑ y ∈ S, f y) / (S.card : ℝ)
  let S_hi := S.filter fun x => avg / 2 ≤ f x
  let S_lo := S.filter fun x => ¬ (avg / 2 ≤ f x)
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS_pos
    exact lt_irrefl 0 hS_pos
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  have hsplit : ∑ x ∈ S, f x = (∑ x ∈ S_hi, f x) + (∑ x ∈ S_lo, f x) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => avg / 2 ≤ f x) f).symm
  have hsum_hi : ∑ x ∈ S_hi, f x ≤ (S_hi.card : ℝ) * ((R : ℝ) * avg) := by
    calc ∑ x ∈ S_hi, f x ≤ ∑ _x ∈ S_hi, ((R : ℝ) * avg) :=
          Finset.sum_le_sum fun x hx => hhi x (Finset.mem_filter.mp hx).1
      _ = (S_hi.card : ℝ) * ((R : ℝ) * avg) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_lo : ∑ x ∈ S_lo, f x ≤ (S_lo.card : ℝ) * (avg / 2) := by
    calc ∑ x ∈ S_lo, f x ≤ ∑ _x ∈ S_lo, (avg / 2) :=
          Finset.sum_le_sum fun x hx => le_of_not_ge (Finset.mem_filter.mp hx).2
      _ = (S_lo.card : ℝ) * (avg / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlo_le : (S_lo.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le S _
  have havg_pos : 0 < avg := div_pos hS_pos hScard_pos
  have hsum_eq : ∑ x ∈ S, f x = (S.card : ℝ) * avg := by
    exact (mul_div_cancel₀ (∑ y ∈ S, f y) hScard_pos.ne').symm
  have hbound : (S.card : ℝ) * avg ≤
      (S_hi.card : ℝ) * ((R : ℝ) * avg) + (S.card : ℝ) * (avg / 2) := by
    have hlo_bound : (S_lo.card : ℝ) * (avg / 2) ≤ (S.card : ℝ) * (avg / 2) :=
      mul_le_mul_of_nonneg_right hlo_le (div_nonneg havg_pos.le (by norm_num))
    linarith [hsplit, hsum_hi, hsum_lo, hsum_eq, hlo_bound]
  have hfinal_R : (S.card : ℝ) ≤ 2 * (R : ℝ) * (S_hi.card : ℝ) := by
    have hmul : (S.card : ℝ) * avg ≤ (2 * (R : ℝ) * (S_hi.card : ℝ)) * avg := by linarith
    exact le_of_mul_le_mul_right hmul havg_pos
  have hcast : ((S.card : ℕ) : ℝ) ≤ ((2 * R * S_hi.card : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hcast

/-- **Lower-Bound-Free (`|A|`-Free) Closure for Upper-Bounded Arbitrary Three-Cone Partitions**:
For any `R ≥ 1, K ≥ 1, M ≥ 1`, `GL₂(ℝ)` map `L`, slope `α > 0`, and planar `StepList n`
partitioned into three cones `A ∪ B ∪ C = Finset.univ` (`|C| ≤ |B| ≤ |A|`, `|B| ≤ K * |C|`)
in `L`-coordinates with ONLY upper bounds on vertical step lengths (`≤ R * cone_avg`) and
vertical mass balance `S_A ≤ M * S_B`, `S_A ≤ M * S_C`, if
`32 * R * (2 * (M + R)^2 + 1) ≤ |C|` and
`240 * R * (2 * (M + R)^2 + 1) * (2 * R * (K + 1) + 1)^2 * log (n + 2) ≤ |C|`, then
`s.treatProb ≤ 2 / ((n : ℝ) - 1)` for EVERY `|A| ≥ |B|` (with zero lower bounds on any step!). -/
theorem treatProb_le_two_div_of_threeCone_upperBounded_all_A {n R K M : ℕ}
    (hR1 : 1 ≤ R) (_hK1 : 1 ≤ K) (hM1 : 1 ≤ M)
    (s : StepList n) (L : Plane ≃ₗ[ℝ] Plane) {α : ℝ} (hα : 0 < α)
    (A B C : Finset (Fin n)) (hcover : A ∪ B ∪ C = Finset.univ)
    (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card) (hBK : B.card ≤ K * C.card)
    (hC_min : 32 * R * (2 * (M + R) ^ 2 + 1) ≤ C.card)
    (hC_log : 240 * (R : ℝ) * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
      (((2 * R * (K + 1) + 1) ^ 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) ≤ (C.card : ℝ))
    (hB_cone : ∀ b ∈ B, 0 < (L (s.steps b)).2 ∧ α * (L (s.steps b)).2 < (L (s.steps b)).1)
    (hC_cone : ∀ c ∈ C, 0 < (L (s.steps c)).2 ∧ (L (s.steps c)).1 < -α * (L (s.steps c)).2)
    (hA_cone : ∀ a ∈ A, 0 < -(L (s.steps a)).2 ∧ |(L (s.steps a)).1| ≤ α * (-(L (s.steps a)).2))
    (hA_hi : ∀ a ∈ A,
      -(L (s.steps a)).2 ≤ (R : ℝ) * ((∑ x ∈ A, -(L (s.steps x)).2) / (A.card : ℝ)))
    (hB_hi : ∀ b ∈ B,
      (L (s.steps b)).2 ≤ (R : ℝ) * ((∑ x ∈ B, (L (s.steps x)).2) / (B.card : ℝ)))
    (hC_hi : ∀ c ∈ C,
      (L (s.steps c)).2 ≤ (R : ℝ) * ((∑ x ∈ C, (L (s.steps x)).2) / (C.card : ℝ)))
    (hMB : ∑ x ∈ A, -(L (s.steps x)).2 ≤ (M : ℝ) * ∑ x ∈ B, (L (s.steps x)).2)
    (hMC : ∑ x ∈ A, -(L (s.steps x)).2 ≤ (M : ℝ) * ∑ x ∈ C, (L (s.steps x)).2) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  classical
  -- Disjointness & cardinalities
  have hBC_disj : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x hxB hxC
    have h1 := hB_cone x hxB; have h2 := hC_cone x hxC; nlinarith
  have hA_disj_BC : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]; intro x hxA hxBC
    have h1 := (hA_cone x hxA).1
    rcases Finset.mem_union.mp hxBC with hxB | hxC
    · linarith [(hB_cone x hxB).1]
    · linarith [(hC_cone x hxC).1]
  let H : Finset (Fin n) := B ∪ C
  have hH_card : H.card = B.card + C.card := Finset.card_union_of_disjoint hBC_disj
  have hA_eq : Finset.univ \ H = A := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, H]
    constructor
    · intro hx
      have : x ∈ A ∪ (B ∪ C) := by rw [← Finset.union_assoc, hcover]; exact Finset.mem_univ x
      exact (Finset.mem_union.mp this).resolve_right hx
    · intro hxA hxBC
      exact Finset.disjoint_left.mp hA_disj_BC hxA hxBC
  have hsum_n : A.card + H.card = n := by
    have hu : A ∪ H = Finset.univ := by rw [← Finset.union_assoc, hcover]
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hA_disj_BC, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hMR2 : 4 ≤ (M + R) ^ 2 := by nlinarith
  have hC_ge3 : 3 ≤ C.card := by nlinarith
  have h3C : 3 * C.card ≤ n := by omega
  have hH_le_2A : H.card ≤ 2 * (Finset.univ \ H).card := by rw [hA_eq]; omega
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
  let SA : ℝ := ∑ x ∈ A, -(L (s.steps x)).2
  let SB : ℝ := ∑ x ∈ B, (L (s.steps x)).2
  let SC : ℝ := ∑ x ∈ C, (L (s.steps x)).2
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
  have hB_hi_sub : B_hi ⊆ H := (Finset.filter_subset _ B).trans Finset.subset_union_left
  have hC_hi_sub : C_hi ⊆ H := (Finset.filter_subset _ C).trans Finset.subset_union_right
  have hBC_hi_disj : Disjoint B_hi C_hi :=
    hBC_disj.mono (Finset.filter_subset _ B) (Finset.filter_subset _ C)
  -- Common vertical scale `y₀` and `y_max`
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast (by omega : 0 < H.card)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  let y₀ : ℝ := SA / (2 * (M : ℝ) * (H.card : ℝ))
  let y_max : ℝ := (R : ℝ) * (SA / (A.card : ℝ))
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
  -- Effective parameters `R_eff = M + R`, `K_eff = 2 * R * (K + 1)`
  let R_eff : ℕ := M + R
  let K_eff : ℕ := 2 * R * (K + 1)
  have hReff1 : 1 ≤ R_eff := by omega
  have hKeff1 : 1 ≤ K_eff := by dsimp only [K_eff]; nlinarith
  have hscale : ((Finset.univ \ H).card : ℝ) * y_max ≤
      (R_eff : ℝ) ^ 2 * (H.card : ℝ) * y₀ := by
    rw [hA_eq]
    dsimp only [y₀, y_max, R_eff]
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
  -- Common bounds for any `D` with `C.card ≤ 2 * R * D.card`
  have hD_bounds : ∀ D : Finset (Fin n), C.card ≤ 2 * R * D.card →
      H.card ≤ (K_eff + 1) * D.card ∧
      16 * (2 * R_eff ^ 2 + 1) ≤ D.card ∧
      120 * ((2 * R_eff ^ 2 + 1 : ℕ) : ℝ) * (((K_eff + 1) ^ 2 : ℕ) : ℝ) *
        Real.log ((n : ℝ) + 2) ≤ (D.card : ℝ) := fun D hD => by
    have hH_le : H.card ≤ (K + 1) * C.card := by
      calc H.card = B.card + C.card := hH_card
        _ ≤ K * C.card + C.card := Nat.add_le_add_right hBK C.card
        _ = (K + 1) * C.card := by ring
    have hHK : H.card ≤ (K_eff + 1) * D.card := by
      calc H.card ≤ (K + 1) * C.card := hH_le
        _ ≤ (K + 1) * (2 * R * D.card) := Nat.mul_le_mul_left _ hD
        _ = K_eff * D.card := by dsimp only [K_eff]; ring
        _ ≤ (K_eff + 1) * D.card := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hD_min : 16 * (2 * R_eff ^ 2 + 1) ≤ D.card := by
      have hmul : 2 * R * (16 * (2 * R_eff ^ 2 + 1)) ≤ 2 * R * D.card := by
        calc 2 * R * (16 * (2 * R_eff ^ 2 + 1))
            = 32 * R * (2 * (M + R) ^ 2 + 1) := by dsimp only [R_eff]; ring
          _ ≤ C.card := hC_min
          _ ≤ 2 * R * D.card := hD
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hD_log : 120 * ((2 * R_eff ^ 2 + 1 : ℕ) : ℝ) * (((K_eff + 1) ^ 2 : ℕ) : ℝ) *
        Real.log ((n : ℝ) + 2) ≤ (D.card : ℝ) := by
      have hD_R : (C.card : ℝ) ≤ 2 * (R : ℝ) * (D.card : ℝ) := by exact_mod_cast hD
      have hmul : (2 * (R : ℝ)) *
          (120 * ((2 * R_eff ^ 2 + 1 : ℕ) : ℝ) * (((K_eff + 1) ^ 2 : ℕ) : ℝ) *
            Real.log ((n : ℝ) + 2)) ≤ (2 * (R : ℝ)) * (D.card : ℝ) := by
        calc (2 * (R : ℝ)) *
              (120 * ((2 * R_eff ^ 2 + 1 : ℕ) : ℝ) * (((K_eff + 1) ^ 2 : ℕ) : ℝ) *
                Real.log ((n : ℝ) + 2))
            = 240 * (R : ℝ) * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) *
                (((2 * R * (K + 1) + 1) ^ 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
              dsimp only [R_eff, K_eff]; ring
          _ ≤ (C.card : ℝ) := hC_log
          _ ≤ (2 * (R : ℝ)) * (D.card : ℝ) := by linarith [hD_R]
      exact le_of_mul_le_mul_left hmul (by positivity)
    exact ⟨hHK, hD_min, hD_log⟩
  by_cases hord : C_hi.card ≤ B_hi.card
  · obtain ⟨hHK, hmin, hlog⟩ := hD_bounds C_hi hC_hi_card
    exact treatProb_le_two_div_of_conicalTail_boundedRatio hC_ge3 h3C hReff1 hKeff1 s hdepth L
      hα hy₀ hymax_nn H B_hi C_hi hB_hi_sub hC_hi_sub hBC_hi_disj hord hHK hH_le_2A hmin hlog
      hscale
      (fun b hb => ⟨hB_hi_y b hb, (hB_cone b (Finset.mem_filter.mp hb).1).2⟩)
      (fun c hc => ⟨hC_hi_y c hc, (hC_cone c (Finset.mem_filter.mp hc).1).2⟩)
      (fun a ha_not => by
        have haA : a ∈ A := by
          have : a ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_not⟩
          rwa [hA_eq] at this
        exact ⟨(hA_cone a haA).1, hA_hi a haA, (hA_cone a haA).2⟩)
  · -- Swap `B_hi ↔ C_hi` via horizontal reflection `flipX`
    have hB_le_C : B_hi.card ≤ C_hi.card := by omega
    have hC_le_B_hi : C.card ≤ 2 * R * B_hi.card := le_trans hCB hB_hi_card
    obtain ⟨hHK, hmin, hlog⟩ := hD_bounds B_hi hC_le_B_hi
    let L' : Plane ≃ₗ[ℝ] Plane := L.trans flipX
    exact treatProb_le_two_div_of_conicalTail_boundedRatio hC_ge3 h3C hReff1 hKeff1 s hdepth L'
      hα hy₀ hymax_nn H C_hi B_hi hC_hi_sub hB_hi_sub hBC_hi_disj.symm hB_le_C hHK hH_le_2A
      hmin hlog hscale
      (fun c hc => by
        change y₀ ≤ (L (s.steps c)).2 ∧ α * (L (s.steps c)).2 < -(L (s.steps c)).1
        exact ⟨hC_hi_y c hc, by linarith [(hC_cone c (Finset.mem_filter.mp hc).1).2]⟩)
      (fun b hb => by
        change y₀ ≤ (L (s.steps b)).2 ∧ -(L (s.steps b)).1 < -α * (L (s.steps b)).2
        exact ⟨hB_hi_y b hb, by linarith [(hB_cone b (Finset.mem_filter.mp hb).1).2]⟩)
      (fun a ha_not => by
        have haA : a ∈ A := by
          have : a ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_not⟩
          rwa [hA_eq] at this
        change 0 < -(L (s.steps a)).2 ∧ -(L (s.steps a)).2 ≤ y_max ∧
          |-(L (s.steps a)).1| ≤ α * -(L (s.steps a)).2
        rw [abs_neg]
        exact ⟨(hA_cone a haA).1, hA_hi a haA, (hA_cone a haA).2⟩)

end ThreeConeUpperBoundedClosure

end Rwd
