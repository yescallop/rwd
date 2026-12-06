/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.Umlaufsatz.PolygonTurning

/-!
# Discrete Hopf Umlaufsatz and Three-Ray Structural Theorem (Theorem A)

This file completes the discrete Hopf Umlaufsatz for `SimplePoly K` (`3 ≤ K`)
via ear-cutting / diagonal-splitting induction with horizontal left-ray
crossing parity (`chainCross`), and derives Theorem A (Extremum Dichotomy and
Turning-Number Parity) for three-ray simple walks.

## Main results

- `Rwd.SimplePoly.turningSum_eq_two_pi_of_lexMin_pos`: if a simple polygon has
  positive orientation (`0 < det2`) at its lexicographically minimal vertex,
  then its total signed exterior turning angle is `2 * π`.
- `Rwd.SimplePoly.turningSum_eq_neg_two_pi_of_lexMin_neg`: negative orientation
  at the lex-min vertex implies total turning angle `-2 * π`.
- `Rwd.SimplePoly.turningSum_eq_pm_two_pi`: every simple polygon has total
  turning angle `±2 * π`.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

namespace SimplePoly

/-! ### Section 1: Reversal and 90-degree rotations -/

lemma closedSeg_comm (a b : Plane) : closedSeg a b = closedSeg b a := by
  ext x; constructor <;> rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> simp <;> ring
  · refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> simp <;> ring

/-- Reverse the cyclic vertex order of a simple polygon. -/
def reverse {K : ℕ} [NeZero K] (P : SimplePoly K) : SimplePoly K where
  hK := P.hK
  v i := P.v (Fin.rev i)
  hstep i := by
    have hrev_succ : Fin.rev (i + 1) + 1 = Fin.rev i := by
      rw [Fin.rev_add]; abel
    intro heq
    have := P.hstep (Fin.rev (i + 1))
    rw [hrev_succ] at this
    exact this heq.symm
  hno_back i c hc hback := by
    have hrev1 : Fin.rev (i + 1) + 1 = Fin.rev i := by rw [Fin.rev_add]; abel
    have hrev2 : Fin.rev (i + 1 + 1) + 1 = Fin.rev (i + 1) := by rw [Fin.rev_add]; abel
    have h1 : P.v (Fin.rev (i + 1 + 1)) - P.v (Fin.rev (i + 1)) =
        -(P.v (Fin.rev (i + 1 + 1) + 1) - P.v (Fin.rev (i + 1 + 1))) := by
      rw [hrev2]; abel
    have h2 : P.v (Fin.rev i) - P.v (Fin.rev (i + 1)) =
        P.v (Fin.rev (i + 1) + 1) - P.v (Fin.rev (i + 1)) := by rw [hrev1]
    rw [h1, h2] at hback
    have hinv : P.v (Fin.rev (i + 1) + 1) - P.v (Fin.rev (i + 1)) =
        c⁻¹ • (P.v (Fin.rev (i + 1 + 1)) - P.v (Fin.rev (i + 1 + 1) + 1)) := by
      have h3 : -(P.v (Fin.rev (i + 1 + 1) + 1) - P.v (Fin.rev (i + 1 + 1))) =
          P.v (Fin.rev (i + 1 + 1)) - P.v (Fin.rev (i + 1 + 1) + 1) := by abel
      rw [h3] at hback
      rw [hback, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
    have hres := P.hno_back (Fin.rev (i + 1 + 1)) c⁻¹ (inv_pos.mpr hc)
    rw [← hrev2] at hinv
    exact hres hinv
  hinter i j hij := by
    have hrev_succ : ∀ x : Fin K, Fin.rev (x + 1) + 1 = Fin.rev x := fun x ↦ by
      rw [Fin.rev_add, sub_add_cancel]
    have hseg : ∀ x : Fin K,
        closedSeg (P.v (Fin.rev x)) (P.v (Fin.rev (x + 1))) =
        closedSeg (P.v (Fin.rev (x + 1))) (P.v (Fin.rev (x + 1) + 1)) := fun x ↦ by
      rw [hrev_succ x, closedSeg_comm]
    rw [hseg i, hseg j]
    have hne : Fin.rev (i + 1) ≠ Fin.rev (j + 1) := fun h ↦
      hij (add_right_cancel (Fin.rev_injective h))
    rw [P.hinter (Fin.rev (i + 1)) (Fin.rev (j + 1)) hne]
    have hiff1 : (Fin.rev (j + 1) = Fin.rev (i + 1) + 1) ↔ (i = j + 1) := by
      rw [hrev_succ i]
      constructor
      · intro h; exact (Fin.rev_injective h).symm
      · intro h; rw [h]
    have hiff2 : (Fin.rev (i + 1) = Fin.rev (j + 1) + 1) ↔ (j = i + 1) := by
      rw [hrev_succ j]
      constructor
      · intro h; exact (Fin.rev_injective h).symm
      · intro h; rw [h]
    by_cases hji : j = i + 1
    · have hij' : i ≠ j + 1 := by
        intro h
        have hK := P.hK
        have h1val : (1 : Fin K).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have h2 : (1 : Fin K) + 1 = 0 := by
          have := congrArg (fun x ↦ x - i) (h.trans (by rw [hji]))
          simpa [show i + 1 + 1 - i = (1 : Fin K) + 1 by abel] using this.symm
        have hv := congrArg Fin.val h2
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hv; simp at hv
      have h1 : ¬ (Fin.rev (j + 1) = Fin.rev (i + 1) + 1) := mt hiff1.mp hij'
      have h2 : Fin.rev (i + 1) = Fin.rev (j + 1) + 1 := hiff2.mpr hji
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_left hji]
      rw [hji]
    · by_cases hij' : i = j + 1
      · have h1 : Fin.rev (j + 1) = Fin.rev (i + 1) + 1 := hiff1.mpr hij'
        simp only [ite_eq_left h1, ite_eq_right hji, ite_eq_left hij']
        rw [hij']
      · have h1 : ¬ (Fin.rev (j + 1) = Fin.rev (i + 1) + 1) := mt hiff1.mp hij'
        have h2 : ¬ (Fin.rev (i + 1) = Fin.rev (j + 1) + 1) := mt hiff2.mp hji
        simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right hji, ite_eq_right hij']

lemma turningSum_reverse {K : ℕ} [NeZero K] (P : SimplePoly K) :
    P.reverse.turningSum = -P.turningSum := by
  unfold turningSum
  rw [← Finset.sum_neg_distrib]
  -- Biject `i ↦ Fin.rev (i + 1 + 1)` on `Fin K`.
  refine Finset.sum_bij (fun i _ ↦ Fin.rev (i + 1 + 1)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ _ i₂ _ h
    exact add_right_cancel (add_right_cancel (Fin.rev_injective h))
  · intro j _
    exact ⟨Fin.rev j - 1 - 1, Finset.mem_univ _, by simp [sub_add_cancel]⟩
  · intro i _
    have hrev1 : Fin.rev (i + 1) + 1 = Fin.rev i := by rw [Fin.rev_add]; abel
    have hrev2 : Fin.rev (i + 1 + 1) + 1 = Fin.rev (i + 1) := by rw [Fin.rev_add]; abel
    have he0 : P.reverse.edge i = -P.edge (Fin.rev (i + 1)) := by
      simp only [edge, reverse]; rw [← hrev1]; abel
    have he1 : P.reverse.edge (i + 1) = -P.edge (Fin.rev (i + 1 + 1)) := by
      simp only [edge, reverse]; rw [← hrev2]; abel
    rw [he0, he1, turnAngle_neg_both]
    rw [← hrev2]
    -- Show `turnAngle (P.edge (a + 1)) (P.edge a) = -turnAngle (P.edge a) (P.edge (a + 1))`.
    set a := Fin.rev (i + 1 + 1)
    by_cases hdet : det2 (P.edge a) (P.edge (a + 1)) = 0
    · -- Collinear and not backtracking, so positive scalar multiple; both turnAngles are `0`!
      have ha_ne := P.edge_ne_zero a
      have ha1_ne := P.edge_ne_zero (a + 1)
      obtain ⟨c, hc⟩ : ∃ c : ℝ, P.edge (a + 1) = c • P.edge a := by
        by_cases hx : (P.edge a).1 = 0
        · have hy : (P.edge a).2 ≠ 0 := fun h ↦ ha_ne (Prod.ext hx h)
          have hx1 : (P.edge (a + 1)).1 = 0 := by
            unfold det2 at hdet; rw [hx] at hdet
            exact (mul_eq_zero.mp
              (by linarith : (P.edge a).2 * (P.edge (a + 1)).1 = 0)).resolve_left hy
          refine ⟨(P.edge (a + 1)).2 / (P.edge a).2, ?_⟩
          ext
          · simp [hx, hx1]
          · simp [smul_eq_mul, div_mul_cancel₀ _ hy]
        · refine ⟨(P.edge (a + 1)).1 / (P.edge a).1, ?_⟩
          ext
          · simp [smul_eq_mul, div_mul_cancel₀ _ hx]
          · unfold det2 at hdet
            simp only [Prod.smul_snd, smul_eq_mul]
            field_simp [hx]; linarith
      have hc_ne : c ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hc; exact ha1_ne hc
      have hc_pos : 0 < c := by
        rcases lt_or_gt_of_ne hc_ne with hneg | hpos
        · exfalso
          have hback : P.edge (a + 1) = (-c) • (-(P.edge a)) := by
            rw [neg_smul, smul_neg, neg_neg]; exact hc
          have := P.hno_back a (-c) (by linarith)
          simp only [edge] at hback
          exact this (by convert hback using 1; ext <;> simp)
        · exact hpos
      have hc_inv : P.edge a = c⁻¹ • P.edge (a + 1) := by
        rw [hc, smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul]
      rw [hc, turnAngle_eq_zero_of_pos_smul ha_ne hc_pos]
      rw [← hc, hc_inv, turnAngle_eq_zero_of_pos_smul ha1_ne (inv_pos.mpr hc_pos), neg_zero]
    · exact turnAngle_swap hdet

/-- +90° counterclockwise rotation `(u, v) ↦ (-v, u)`. -/
def rot90 : Plane ≃ₗ[ℝ] Plane where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp

/-- -90° clockwise rotation `(u, v) ↦ (v, -u)`. -/
def rot270 : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.2, -p.1)
  invFun p := (-p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp

lemma det2_rot90 (p q : Plane) : det2 (rot90 p) (rot90 q) = det2 p q := by
  simp [det2, rot90]; ring

lemma det2_rot270 (p q : Plane) : det2 (rot270 p) (rot270 q) = det2 p q := by
  simp [det2, rot270]; ring

lemma turnAngle_rot90 (p q : Plane) : turnAngle (rot90 p) (rot90 q) = turnAngle p q := by
  unfold turnAngle
  congr 1
  have h1 : ∀ z : Plane, toComplex (rot90 z) = Complex.I * toComplex z := fun z ↦ by
    apply Complex.ext <;> simp [toComplex, rot90]
  rw [h1 p, h1 q, mul_div_mul_left _ _ Complex.I_ne_zero]

lemma turnAngle_rot270 (p q : Plane) : turnAngle (rot270 p) (rot270 q) = turnAngle p q := by
  unfold turnAngle
  congr 1
  have h1 : ∀ z : Plane, toComplex (rot270 z) = (-Complex.I) * toComplex z := fun z ↦ by
    apply Complex.ext <;> simp [toComplex, rot270]
  rw [h1 p, h1 q, mul_div_mul_left _ _ (neg_ne_zero.mpr Complex.I_ne_zero)]

/-- Map a `SimplePoly K` through any linear equivalence `L : Plane ≃ₗ[ℝ] Plane`. -/
def mapLinear {K : ℕ} [NeZero K] (P : SimplePoly K)
    (L : Plane ≃ₗ[ℝ] Plane) : SimplePoly K where
  hK := P.hK
  v i := L (P.v i)
  hstep i h := P.hstep i (L.injective h)
  hno_back i c hc h := by
    apply P.hno_back i c hc
    apply L.injective
    simpa [map_sub, map_smul] using h
  hinter i j hij := by
    have himg : ∀ a b : Plane, closedSeg (L a) (L b) = L '' closedSeg a b := fun a b ↦ by
      ext x; constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨a + t • (b - a), ⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_⟩
        simp [map_add, map_smul, map_sub]
      · rintro ⟨y, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
        exact ⟨t, ⟨ht0, ht1⟩, by simp [map_add, map_smul, map_sub]⟩
    rw [himg, himg, ← Set.image_inter L.injective, P.hinter i j hij]
    split_ifs <;> simp

lemma turningSum_mapRot90 {K : ℕ} [NeZero K] (P : SimplePoly K) :
    (P.mapLinear rot90).turningSum = P.turningSum := by
  unfold turningSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : ∀ j, (P.mapLinear rot90).edge j = rot90 (P.edge j) := fun j ↦ by
    simp [edge, mapLinear, map_sub]
  rw [he i, he (i + 1), turnAngle_rot90]

lemma turningSum_mapRot270 {K : ℕ} [NeZero K] (P : SimplePoly K) :
    (P.mapLinear rot270).turningSum = P.turningSum := by
  unfold turningSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : ∀ j, (P.mapLinear rot270).edge j = rot270 (P.edge j) := fun j ↦ by
    simp [edge, mapLinear, map_sub]
  rw [he i, he (i + 1), turnAngle_rot270]

/-! ### Section 2: Barycentric coordinates and triangle exit geometry -/

/-- Barycentric coordinates of `p` with respect to a positively oriented triangle `(p₀, p₁, p₂)`. -/
noncomputable def baryA (p₀ p₁ p₂ p : Plane) : ℝ :=
  det2 (p₁ - p) (p₂ - p) / det2 (p₁ - p₀) (p₂ - p₀)

noncomputable def baryB (p₀ p₁ p₂ p : Plane) : ℝ :=
  det2 (p₂ - p) (p₀ - p) / det2 (p₁ - p₀) (p₂ - p₀)

noncomputable def baryC (p₀ p₁ p₂ p : Plane) : ℝ :=
  det2 (p₀ - p) (p₁ - p) / det2 (p₁ - p₀) (p₂ - p₀)

/-- Membership in the closed triangle `conv(p₀, p₁, p₂)` (when `det2 (p₁ - p₀) (p₂ - p₀) > 0`). -/
def InClosedTri (p₀ p₁ p₂ p : Plane) : Prop :=
  0 ≤ baryA p₀ p₁ p₂ p ∧ 0 ≤ baryB p₀ p₁ p₂ p ∧ 0 ≤ baryC p₀ p₁ p₂ p

lemma bary_sum_eq_one {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p + baryB p₀ p₁ p₂ p + baryC p₀ p₁ p₂ p = 1 := by
  unfold baryA baryB baryC
  rw [← add_div, ← add_div, div_eq_one_iff_eq hD]
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

lemma baryA_affine (p₀ p₁ p₂ a b : Plane) (t : ℝ) :
    baryA p₀ p₁ p₂ ((1 - t) • a + t • b) =
      (1 - t) * baryA p₀ p₁ p₂ a + t * baryA p₀ p₁ p₂ b := by
  unfold baryA
  set D := det2 (p₁ - p₀) (p₂ - p₀)
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hD]
    simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

lemma baryB_affine (p₀ p₁ p₂ a b : Plane) (t : ℝ) :
    baryB p₀ p₁ p₂ ((1 - t) • a + t • b) =
      (1 - t) * baryB p₀ p₁ p₂ a + t * baryB p₀ p₁ p₂ b := by
  unfold baryB
  set D := det2 (p₁ - p₀) (p₂ - p₀)
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hD]
    simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

lemma baryC_affine (p₀ p₁ p₂ a b : Plane) (t : ℝ) :
    baryC p₀ p₁ p₂ ((1 - t) • a + t • b) =
      (1 - t) * baryC p₀ p₁ p₂ a + t * baryC p₀ p₁ p₂ b := by
  unfold baryC
  set D := det2 (p₁ - p₀) (p₂ - p₀)
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hD]
    simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

lemma bary_reconstruct {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p • p₀ + baryB p₀ p₁ p₂ p • p₁ + baryC p₀ p₁ p₂ p • p₂ = p := by
  unfold baryA baryB baryC
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [hD]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [hD]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

lemma mem_closedSeg_of_baryA_zero {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0)
    (hT : InClosedTri p₀ p₁ p₂ p) (h0 : baryA p₀ p₁ p₂ p = 0) :
    p ∈ closedSeg p₁ p₂ := by
  have hsum := bary_sum_eq_one (p := p) hD
  have hrec := bary_reconstruct (p := p) hD
  rw [h0, zero_add] at hsum
  rw [h0, zero_smul, zero_add] at hrec
  refine ⟨baryC p₀ p₁ p₂ p, ⟨hT.2.2, by linarith [hT.2.1]⟩, ?_⟩
  dsimp only; conv_rhs => rw [← hrec]
  ext <;> simp only [Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -p₁.1 * hsum
  · linear_combination -p₁.2 * hsum

lemma mem_closedSeg_of_baryB_zero {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0)
    (hT : InClosedTri p₀ p₁ p₂ p) (h0 : baryB p₀ p₁ p₂ p = 0) :
    p ∈ closedSeg p₂ p₀ := by
  have hsum := bary_sum_eq_one (p := p) hD
  have hrec := bary_reconstruct (p := p) hD
  rw [h0, add_zero] at hsum
  rw [h0, zero_smul, add_zero] at hrec
  refine ⟨baryA p₀ p₁ p₂ p, ⟨hT.1, by linarith [hT.2.2]⟩, ?_⟩
  dsimp only; conv_rhs => rw [← hrec]
  ext <;> simp only [Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -p₂.1 * hsum
  · linear_combination -p₂.2 * hsum

lemma mem_closedSeg_of_baryC_zero {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0)
    (hT : InClosedTri p₀ p₁ p₂ p) (h0 : baryC p₀ p₁ p₂ p = 0) :
    p ∈ closedSeg p₀ p₁ := by
  have hsum := bary_sum_eq_one (p := p) hD
  have hrec := bary_reconstruct (p := p) hD
  rw [h0, add_zero] at hsum
  rw [h0, zero_smul, add_zero] at hrec
  refine ⟨baryB p₀ p₁ p₂ p, ⟨hT.2.1, by linarith [hT.1]⟩, ?_⟩
  dsimp only; conv_rhs => rw [← hrec]
  ext <;> simp only [Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -p₀.1 * hsum
  · linear_combination -p₀.2 * hsum

lemma bary_self_p0 {p₀ p₁ p₂ : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p₀ = 1 ∧ baryB p₀ p₁ p₂ p₀ = 0 ∧ baryC p₀ p₁ p₂ p₀ = 0 := by
  refine ⟨div_self hD, ?_, ?_⟩
  · unfold baryB; simp [det2]
  · unfold baryC; simp [det2]

lemma bary_self_p1 {p₀ p₁ p₂ : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p₁ = 0 ∧ baryB p₀ p₁ p₂ p₁ = 1 ∧ baryC p₀ p₁ p₂ p₁ = 0 := by
  refine ⟨by unfold baryA; simp [det2], ?_, by unfold baryC; simp [det2]⟩
  unfold baryB
  rw [div_eq_one_iff_eq hD]
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

lemma bary_self_p2 {p₀ p₁ p₂ : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p₂ = 0 ∧ baryB p₀ p₁ p₂ p₂ = 0 ∧ baryC p₀ p₁ p₂ p₂ = 1 := by
  refine ⟨by unfold baryA; simp [det2], by unfold baryB; simp [det2], ?_⟩
  unfold baryC
  rw [div_eq_one_iff_eq hD]
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

/-- Exit lemma for a segment `[x, b]` starting in a closed triangle `T = conv(p₀, p₁, p₂)`
with `b ∉ T`: there is an exit point `y ∈ closedSeg x b` on `∂T` where the first
barycentric coordinate to become negative hits `0` (so any coordinate that is `> 0` at `x`
and `≥ 0` at `b` remains `> 0` at `y`). -/
lemma seg_exit_tri {p₀ p₁ p₂ x b : Plane}
    (hx : InClosedTri p₀ p₁ p₂ x) (hb : ¬ InClosedTri p₀ p₁ p₂ b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      let y := (1 - t) • x + t • b
      InClosedTri p₀ p₁ p₂ y ∧
      ((baryA p₀ p₁ p₂ y = 0 ∧ baryA p₀ p₁ p₂ b < 0) ∨
       (baryB p₀ p₁ p₂ y = 0 ∧ baryB p₀ p₁ p₂ b < 0) ∨
       (baryC p₀ p₁ p₂ y = 0 ∧ baryC p₀ p₁ p₂ b < 0)) := by
  set a0 := baryA p₀ p₁ p₂ x; set a1 := baryA p₀ p₁ p₂ b
  set b0 := baryB p₀ p₁ p₂ x; set b1 := baryB p₀ p₁ p₂ b
  set c0 := baryC p₀ p₁ p₂ x; set c1 := baryC p₀ p₁ p₂ b
  have ha0 : 0 ≤ a0 := hx.1; have hb0 : 0 ≤ b0 := hx.2.1; have hc0 : 0 ≤ c0 := hx.2.2
  have hneg : a1 < 0 ∨ b1 < 0 ∨ c1 < 0 := by
    by_contra h; push Not at h; exact hb ⟨h.1, h.2.1, h.2.2⟩
  -- For each coordinate `u0 ≥ 0`, its exit time is `u0 / (u0 - u1)` when `u1 < 0`.
  let tA : ℝ := if a1 < 0 then a0 / (a0 - a1) else 2
  let tB : ℝ := if b1 < 0 then b0 / (b0 - b1) else 2
  let tC : ℝ := if c1 < 0 then c0 / (c0 - c1) else 2
  let t : ℝ := min tA (min tB tC)
  have ht_nonneg : 0 ≤ t := by
    apply le_min
    · dsimp only [tA]; split_ifs with h
      · exact div_nonneg ha0 (by linarith)
      · norm_num
    · apply le_min
      · dsimp only [tB]; split_ifs with h
        · exact div_nonneg hb0 (by linarith)
        · norm_num
      · dsimp only [tC]; split_ifs with h
        · exact div_nonneg hc0 (by linarith)
        · norm_num
  have ht_lt1 : t < 1 := by
    rcases hneg with h | h | h
    · exact (min_le_left _ _).trans_lt
        (by simp only [tA, ite_eq_left h]; exact (div_lt_one (by linarith)).mpr (by linarith))
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
        (by simp only [tB, ite_eq_left h]; exact (div_lt_one (by linarith)).mpr (by linarith))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (by simp only [tC, ite_eq_left h]; exact (div_lt_one (by linarith)).mpr (by linarith))
  have hcoord_nonneg : ∀ {u0 u1 : ℝ}, 0 ≤ u0 →
      t ≤ (if u1 < 0 then u0 / (u0 - u1) else 2) → 0 ≤ (1 - t) * u0 + t * u1 := by
    intro u0 u1 hu0 hle
    by_cases h : u1 < 0
    · simp only [ite_eq_left h] at hle
      have hmul : t * (u0 - u1) ≤ u0 := (le_div_iff₀ (by linarith)).mp hle
      linarith
    · push Not at h; nlinarith
  have hA_nn : 0 ≤ baryA p₀ p₁ p₂ ((1 - t) • x + t • b) := by
    rw [baryA_affine]; exact hcoord_nonneg ha0 (min_le_left _ _)
  have hB_nn : 0 ≤ baryB p₀ p₁ p₂ ((1 - t) • x + t • b) := by
    rw [baryB_affine]; exact hcoord_nonneg hb0 ((min_le_right _ _).trans (min_le_left _ _))
  have hC_nn : 0 ≤ baryC p₀ p₁ p₂ ((1 - t) • x + t • b) := by
    rw [baryC_affine]; exact hcoord_nonneg hc0 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t, ⟨ht_nonneg, le_of_lt ht_lt1⟩, ⟨hA_nn, hB_nn, hC_nn⟩, ?_⟩
  rcases min_cases tA (min tB tC) with ⟨htA, _⟩ | ⟨htBC, _⟩
  · left
    have hlt : a1 < 0 := by
      by_contra hge
      have ht2 : t = 2 := by change min tA (min tB tC) = 2; rw [htA]; simp [tA, ite_eq_right hge]
      linarith
    refine ⟨?_, hlt⟩
    rw [baryA_affine]; dsimp only [t]; rw [htA]; simp only [tA, ite_eq_left hlt]
    change (1 - a0 / (a0 - a1)) * a0 + a0 / (a0 - a1) * a1 = 0
    field_simp [show a0 - a1 ≠ 0 by linarith]; ring
  · rcases min_cases tB tC with ⟨htB, _⟩ | ⟨htC, _⟩
    · right; left
      have hlt : b1 < 0 := by
        by_contra hge
        have ht2 : t = 2 := by
          change min tA (min tB tC) = 2; rw [htBC, htB]; simp [tB, ite_eq_right hge]
        linarith
      refine ⟨?_, hlt⟩
      rw [baryB_affine]; dsimp only [t]; rw [htBC, htB]; simp only [tB, ite_eq_left hlt]
      change (1 - b0 / (b0 - b1)) * b0 + b0 / (b0 - b1) * b1 = 0
      field_simp [show b0 - b1 ≠ 0 by linarith]; ring
    · right; right
      have hlt : c1 < 0 := by
        by_contra hge
        have ht2 : t = 2 := by
          change min tA (min tB tC) = 2; rw [htBC, htC]; simp [tC, ite_eq_right hge]
        linarith
      refine ⟨?_, hlt⟩
      rw [baryC_affine]; dsimp only [t]; rw [htBC, htC]; simp only [tC, ite_eq_left hlt]
      change (1 - c0 / (c0 - c1)) * c0 + c0 / (c0 - c1) * c1 = 0
      field_simp [show c0 - c1 ≠ 0 by linarith]; ring

/-! ### Section 3: Crossing parity on polygons and triangles -/

/-- Horizontal left-ray crossing parity of a simple polygon `P` at point `q`. -/
noncomputable def polyCross {K : ℕ} [NeZero K] (P : SimplePoly K) (q : Plane) : Bool :=
  chainCross P.seq q K

/-- Midpoint of edge `i` of `P`. -/
noncomputable def midEdge {K : ℕ} [NeZero K] (P : SimplePoly K) (i : Fin K) : Plane :=
  (1 / 2 : ℝ) • (P.v i + P.v (i + 1))

/-- Outward (right-hand) normal of a nonzero vector `(u, v)`: `(v, -u)`,
satisfying `det2 u (rightNormal u) = -(u.1^2 + u.2^2) < 0`. -/
def rightNormal (u : Plane) : Plane := (u.2, -u.1)

lemma det2_rightNormal (u : Plane) : det2 u (rightNormal u) = -(u.1 ^ 2 + u.2 ^ 2) := by
  simp [det2, rightNormal]; ring

lemma det2_rightNormal_neg {u : Plane} (hu : u ≠ 0) : det2 u (rightNormal u) < 0 := by
  rw [det2_rightNormal]
  have : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    by_contra h
    push Not at h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact hu (Prod.ext h1 h2)
  linarith

/-- Crossing parity invariant for a positively oriented (CCW) simple polygon:
near every edge midpoint, points on the right side have `polyCross = false` (exterior)
and points on the left side have `polyCross = true` (interior). -/
def HasRightExt {K : ℕ} [NeZero K] (P : SimplePoly K) : Prop :=
  ∀ i : Fin K, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
    P.polyCross (P.midEdge i + ε • rightNormal (P.edge i)) = false ∧
    P.polyCross (P.midEdge i - ε • rightNormal (P.edge i)) = true

/-- Helper: `chainCross W q m` is the `xor` of `segCross (W k) (W (k + 1)) q` for `k < m`. -/
lemma chainCross_add (W : ℕ → Plane) (q : Plane) (a b : ℕ) :
    chainCross W q (a + b) = xor (chainCross W q a) (chainCross (fun k ↦ W (a + k)) q b) := by
  induction b with
  | zero => simp [chainCross]
  | succ b ih =>
    rw [← Nat.add_assoc, chainCross, chainCross, ih, Bool.xor_assoc, Nat.add_assoc]

lemma chainCross_reverse_eq (W : ℕ → Plane) (q : Plane) (m : ℕ) :
    chainCross (fun k ↦ W (m - k)) q m = chainCross W q m := by
  induction m with
  | zero => simp [chainCross]
  | succ m ih =>
    -- Split `chainCross (fun k ↦ W (m + 1 - k)) q (m + 1)` at index `0`:
    have h1 : chainCross (fun k ↦ W (m + 1 - k)) q (m + 1) =
        xor (chainCross (fun k ↦ W (m + 1 - k)) q 1)
          (chainCross (fun k ↦ W (m + 1 - (1 + k))) q m) := by
      have := chainCross_add (fun k ↦ W (m + 1 - k)) q 1 m
      rwa [show 1 + m = m + 1 by omega] at this
    rw [h1]
    have hhead : chainCross (fun k ↦ W (m + 1 - k)) q 1 = segCross (W m) (W (m + 1)) q := by
      simp only [chainCross, Bool.false_xor, Nat.sub_zero, Nat.add_sub_cancel]
      exact segCross_comm (W (m + 1)) (W m) q
    have htail : (fun k ↦ W (m + 1 - (1 + k))) = (fun k ↦ W (m - k)) := by
      funext k; congr 1; omega
    rw [hhead, htail, ih, chainCross, Bool.xor_comm]

lemma polyCross_reverse {K : ℕ} [NeZero K] (P : SimplePoly K) (q : Plane) :
    P.reverse.polyCross q = P.polyCross q := by
  unfold polyCross
  -- Compare `P.reverse.seq k` with `P.seq (K - k)` (shifted by 1, since `Fin.rev 0 = K - 1`).
  have hK := P.hK
  have hrev_seq : ∀ k ≤ K, P.reverse.seq k =
      (fun j ↦ if j = 0 then P.v (Fin.rev 0) else P.seq (j - 1)) (K - k) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.sub_zero, show K ≠ 0 by omega, ↓reduceIte]
      rw [P.reverse.seq_of_lt (by omega), P.seq_of_lt (by omega)]
      simp only [SimplePoly.reverse]
      congr 1
    · by_cases hkK : k = K
      · subst hkK
        simp only [Nat.sub_self, ↓reduceIte, P.reverse.seq_closed]
        rw [P.reverse.seq_of_lt (by omega)]; rfl
      · have hlt : k < K := by omega
        have hne : K - k ≠ 0 := by omega
        simp only [ite_eq_right hne]
        rw [P.reverse.seq_of_lt hlt, P.seq_of_lt (by omega)]
        simp only [SimplePoly.reverse]
        congr 1
  let W : ℕ → Plane := fun j ↦ if j = 0 then P.v (Fin.rev 0) else P.seq (j - 1)
  have heq : chainCross P.reverse.seq q K = chainCross (fun k ↦ W (K - k)) q K := by
    suffices ∀ m ≤ K, chainCross P.reverse.seq q m = chainCross (fun k ↦ W (K - k)) q m from
      this K (le_refl K)
    intro m hm
    induction m with
    | zero => simp [chainCross]
    | succ m ih =>
      rw [chainCross, chainCross, ih (by omega), hrev_seq m (by omega), hrev_seq (m + 1) hm]
  rw [heq, chainCross_reverse_eq W q K]
  have hsplit1 : chainCross W q K =
      xor (chainCross W q 1) (chainCross (fun k ↦ W (1 + k)) q (K - 1)) := by
    have := chainCross_add W q 1 (K - 1)
    rwa [show 1 + (K - 1) = K by omega] at this
  have hW0 : chainCross W q 1 = segCross (P.v (Fin.rev 0)) (P.v 0) q := by
    simp only [chainCross, Bool.false_xor, W, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self]
    rw [P.seq_of_lt (by omega)]; rfl
  have hWtail : chainCross (fun k ↦ W (1 + k)) q (K - 1) = chainCross P.seq q (K - 1) := by
    suffices ∀ m ≤ K - 1, chainCross (fun k ↦ W (1 + k)) q m = chainCross P.seq q m from
      this (K - 1) (le_refl _)
    intro m hm
    induction m with
    | zero => simp [chainCross]
    | succ m ih =>
      rw [chainCross, chainCross, ih (by omega)]
      simp only [W, show 1 + m ≠ 0 by omega, show 1 + (m + 1) ≠ 0 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
  have hK_split : chainCross P.seq q K =
      xor (chainCross P.seq q (K - 1)) (segCross (P.seq (K - 1)) (P.seq K) q) := by
    have h := chainCross_add P.seq q (K - 1) 1
    have h1 : chainCross (fun k ↦ P.seq (K - 1 + k)) q 1 =
        segCross (P.seq (K - 1)) (P.seq K) q := by
      simp only [chainCross, Bool.false_xor, Nat.add_zero, show K - 1 + 1 = K by omega]
    rw [h1] at h
    exact (congrArg (chainCross P.seq q) (by omega : K = K - 1 + 1)).trans h
  rw [hsplit1, hW0, hWtail, hK_split, Bool.xor_comm]
  congr 1
  rw [P.seq_of_lt (by omega), P.seq_closed, P.seq_of_lt (by omega)]
  rfl

/-- `chainCross` of a 3-vertex triangle `(p₀, p₁, p₂)`. -/
def triSeq (p₀ p₁ p₂ : Plane) : ℕ → Plane
  | 0 => p₀
  | 1 => p₁
  | 2 => p₂
  | _ => p₀

lemma triSeq_closed (p₀ p₁ p₂ : Plane) : triSeq p₀ p₁ p₂ 3 = triSeq p₀ p₁ p₂ 0 := rfl

noncomputable def triCross (p₀ p₁ p₂ q : Plane) : Bool :=
  chainCross (triSeq p₀ p₁ p₂) q 3

lemma triCross_eq (p₀ p₁ p₂ q : Plane) :
    triCross p₀ p₁ p₂ q =
      xor (xor (segCross p₀ p₁ q) (segCross p₁ p₂ q)) (segCross p₂ p₀ q) := by
  simp [triCross, chainCross, triSeq]

/-- Any point strictly outside a positively oriented triangle `(p₀, p₁, p₂)` has
`triCross p₀ p₁ p₂ q = false`. -/
lemma triCross_eq_false_of_outside {p₀ p₁ p₂ q : Plane}
    (hD : 0 < det2 (p₁ - p₀) (p₂ - p₀)) (hout : ¬ InClosedTri p₀ p₁ p₂ q) :
    triCross p₀ p₁ p₂ q = false := by
  -- Choose a large bounding box `[-M, M]²` strictly containing `{p₀, p₁, p₂, q}`.
  set B : ℝ := max (max |p₀.1| |p₀.2|) (max (max |p₁.1| |p₁.2|)
    (max (max |p₂.1| |p₂.2|) (max |q.1| |q.2|))) + 1
  have hB_pos : 0 < B := by positivity
  have hbox_pt : ∀ p ∈ ({p₀, p₁, p₂, q} : Set Plane), |p.1| < B ∧ |p.2| < B := by
    have h01 : max |p₀.1| |p₀.2| < B := by
      simp only [B]
      linarith [le_max_left (max |p₀.1| |p₀.2|)
        (max (max |p₁.1| |p₁.2|) (max (max |p₂.1| |p₂.2|) (max |q.1| |q.2|)))]
    have hrest1 : max (max |p₁.1| |p₁.2|) (max (max |p₂.1| |p₂.2|) (max |q.1| |q.2|)) < B := by
      simp only [B]
      linarith [le_max_right (max |p₀.1| |p₀.2|)
        (max (max |p₁.1| |p₁.2|) (max (max |p₂.1| |p₂.2|) (max |q.1| |q.2|)))]
    have h11 : max |p₁.1| |p₁.2| < B := lt_of_le_of_lt (le_max_left _ _) hrest1
    have hrest2 : max (max |p₂.1| |p₂.2|) (max |q.1| |q.2|) < B :=
      lt_of_le_of_lt (le_max_right _ _) hrest1
    have h21 : max |p₂.1| |p₂.2| < B := lt_of_le_of_lt (le_max_left _ _) hrest2
    have hq1 : max |q.1| |q.2| < B := lt_of_le_of_lt (le_max_right _ _) hrest2
    intro p hp
    rcases hp with h | h | h | h <;> rw [h]
    · exact ⟨lt_of_le_of_lt (le_max_left _ _) h01, lt_of_le_of_lt (le_max_right _ _) h01⟩
    · exact ⟨lt_of_le_of_lt (le_max_left _ _) h11, lt_of_le_of_lt (le_max_right _ _) h11⟩
    · exact ⟨lt_of_le_of_lt (le_max_left _ _) h21, lt_of_le_of_lt (le_max_right _ _) h21⟩
    · exact ⟨lt_of_le_of_lt (le_max_left _ _) hq1, lt_of_le_of_lt (le_max_right _ _) hq1⟩
  have hp0B := hbox_pt p₀ (by simp)
  have hp1B := hbox_pt p₁ (by simp)
  have hp2B := hbox_pt p₂ (by simp)
  -- Helper: any segment disjoint from `{x | |x.1| < B ∧ |x.2| < B}` is disjoint from all 3 edges.
  have hseg_disj_box : ∀ a b : Plane,
      (∀ z ∈ closedSeg a b, B ≤ |z.1| ∨ B ≤ |z.2|) →
      triCross p₀ p₁ p₂ a = triCross p₀ p₁ p₂ b := by
    intro a b hout_seg
    refine chainCross_eq_of_seg_disjoint (triSeq_closed p₀ p₁ p₂) fun k hk ↦ ?_
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_edge
    have hbound : |z.1| < B ∧ |z.2| < B := by
      have hconv : ∀ u v : Plane, |u.1| < B ∧ |u.2| < B → |v.1| < B ∧ |v.2| < B →
          z ∈ closedSeg u v → |z.1| < B ∧ |z.2| < B := by
        intro u v hu hv ⟨t, ⟨ht0, ht1⟩, hzeq⟩
        have h1 : z.1 = (1 - t) * u.1 + t * v.1 := by
          have := congrArg Prod.fst hzeq; simp at this; linarith
        have h2 : z.2 = (1 - t) * u.2 + t * v.2 := by
          have := congrArg Prod.snd hzeq; simp at this; linarith
        have hu1 := abs_lt.mp hu.1; have hv1 := abs_lt.mp hv.1
        have hu2 := abs_lt.mp hu.2; have hv2 := abs_lt.mp hv.2
        by_cases ht : t = 0
        · subst ht
          exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
      interval_cases k
      · exact hconv p₀ p₁ hp0B hp1B hz_edge
      · exact hconv p₁ p₂ hp1B hp2B hz_edge
      · exact hconv p₂ p₀ hp2B hp0B hz_edge
    rcases hout_seg z hz_seg with h1 | h2 <;> linarith [hbound.1, hbound.2]
  -- At any corner `(±M, ±M)` with `M ≥ B`, `triCross = false`.
  have hcorner_false : ∀ M : ℝ, B ≤ M → ∀ sx sy : ℝ, sx = M ∨ sx = -M → sy = M ∨ sy = -M →
      triCross p₀ p₁ p₂ (sx, sy) = false := by
    intro M hBM sx sy hsx hsy
    have hMM_false : triCross p₀ p₁ p₂ (-M, -M) = false := by
      rw [triCross_eq]
      have h0 : -M < p₀.1 := by linarith [(abs_lt.mp hp0B.1).1]
      have h1 : -M < p₁.1 := by linarith [(abs_lt.mp hp1B.1).1]
      have h2 : -M < p₂.1 := by linarith [(abs_lt.mp hp2B.1).1]
      rw [segCross_of_lt_x h0 h1, segCross_of_lt_x h1 h2, segCross_of_lt_x h2 h0]; rfl
    have hstep1 : triCross p₀ p₁ p₂ (sx, sy) = triCross p₀ p₁ p₂ (-M, sy) := by
      apply hseg_disj_box
      rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
      right
      have hz2 : (sy + t * (sy - sy)) = sy := by ring
      change B ≤ |sy + t * (sy - sy)|
      rw [hz2]
      rcases hsy with hsy | hsy <;> rw [hsy]
      · rw [abs_of_pos (by linarith : 0 < M)]; exact hBM
      · rw [abs_neg, abs_of_pos (by linarith : 0 < M)]; exact hBM
    have hstep2 : triCross p₀ p₁ p₂ (-M, sy) = triCross p₀ p₁ p₂ (-M, -M) := by
      apply hseg_disj_box
      rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
      left
      change B ≤ |-M + t * (-M - -M)|
      have : -M + t * (-M - -M) = -M := by ring
      rw [this, abs_neg, abs_of_pos (by linarith : 0 < M)]; exact hBM
    rw [hstep1, hstep2, hMM_false]
  -- Now use the negative barycentric coordinate of `q` to find a corner `(±M, ±M)` in the same
  -- strict negative half-plane, so `[q, corner]` is disjoint from all 3 edges of `T`!
  have hhalf : ∃ (α β γ : ℝ), (α ≠ 0 ∨ β ≠ 0) ∧
      α * q.1 + β * q.2 + γ < 0 ∧
      (∀ z : Plane, InClosedTri p₀ p₁ p₂ z → 0 ≤ α * z.1 + β * z.2 + γ) := by
    have hDne : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0 := ne_of_gt hD
    have hneg : baryA p₀ p₁ p₂ q < 0 ∨ baryB p₀ p₁ p₂ q < 0 ∨ baryC p₀ p₁ p₂ q < 0 := by
      by_contra h; push Not at h; exact hout ⟨h.1, h.2.1, h.2.2⟩
    -- `det2 (u - z) (v - z)` is affine in `z`.
    have hdet_lin : ∀ u v z : Plane,
        det2 (u - z) (v - z) = (u.2 - v.2) * z.1 + (v.1 - u.1) * z.2 + det2 u v := by
      intro u v z; simp [det2]; ring
    rcases hneg with hA | hB' | hC
    · refine ⟨p₁.2 - p₂.2, p₂.1 - p₁.1, det2 p₁ p₂, ?_, ?_, ?_⟩
      · by_contra h0; push Not at h0
        have hp12 : p₁ = p₂ := Prod.ext (by linarith) (by linarith)
        rw [hp12] at hD; simp only [det2, Prod.fst_sub, Prod.snd_sub] at hD; linarith
      · rw [← hdet_lin]
        have := mul_neg_of_neg_of_pos hA hD; rwa [baryA, div_mul_cancel₀ _ hDne] at this
      · intro z hz; rw [← hdet_lin]
        have := mul_nonneg hz.1 (le_of_lt hD); rwa [baryA, div_mul_cancel₀ _ hDne] at this
    · refine ⟨p₂.2 - p₀.2, p₀.1 - p₂.1, det2 p₂ p₀, ?_, ?_, ?_⟩
      · by_contra h0; push Not at h0
        have hp20 : p₂ = p₀ := Prod.ext (by linarith) (by linarith)
        rw [hp20] at hD; simp only [det2, Prod.fst_sub, Prod.snd_sub] at hD; linarith
      · rw [← hdet_lin]
        have := mul_neg_of_neg_of_pos hB' hD; rwa [baryB, div_mul_cancel₀ _ hDne] at this
      · intro z hz; rw [← hdet_lin]
        have := mul_nonneg hz.2.1 (le_of_lt hD); rwa [baryB, div_mul_cancel₀ _ hDne] at this
    · refine ⟨p₀.2 - p₁.2, p₁.1 - p₀.1, det2 p₀ p₁, ?_, ?_, ?_⟩
      · by_contra h0; push Not at h0
        have hp01 : p₀ = p₁ := Prod.ext (by linarith) (by linarith)
        rw [hp01] at hD; simp only [det2, Prod.fst_sub, Prod.snd_sub] at hD; linarith
      · rw [← hdet_lin]
        have := mul_neg_of_neg_of_pos hC hD; rwa [baryC, div_mul_cancel₀ _ hDne] at this
      · intro z hz; rw [← hdet_lin]
        have := mul_nonneg hz.2.2 (le_of_lt hD); rwa [baryC, div_mul_cancel₀ _ hDne] at this
  obtain ⟨α, β, γ, hαβ, hq_neg, hT_nn⟩ := hhalf
  have habs_pos : 0 < |α| + |β| := by
    rcases hαβ with hα | hβ
    · linarith [abs_pos.mpr hα, abs_nonneg β]
    · linarith [abs_pos.mpr hβ, abs_nonneg α]
  set M : ℝ := max B ((|γ| + 1) / (|α| + |β|))
  have hBM : B ≤ M := le_max_left _ _
  let sx : ℝ := if 0 ≤ α then -M else M
  let sy : ℝ := if 0 ≤ β then -M else M
  have hc_neg : α * sx + β * sy + γ < 0 := by
    have h1 : α * sx = -|α| * M := by
      dsimp only [sx]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    have h2 : β * sy = -|β| * M := by
      dsimp only [sy]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hM_ge : (|γ| + 1) / (|α| + |β|) ≤ M := le_max_right _ _
    have hmul : |γ| + 1 ≤ M * (|α| + |β|) := (div_le_iff₀ habs_pos).mp hM_ge
    linarith [le_abs_self γ]
  have hdisj : triCross p₀ p₁ p₂ q = triCross p₀ p₁ p₂ (sx, sy) := by
    refine chainCross_eq_of_seg_disjoint (triSeq_closed p₀ p₁ p₂) fun k hk ↦ ?_
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_edge
    have hz_neg : α * z.1 + β * z.2 + γ < 0 := by
      rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h1 : (q + t • ((sx, sy) - q)).1 = (1 - t) * q.1 + t * sx := by simp; ring
      have h2 : (q + t • ((sx, sy) - q)).2 = (1 - t) * q.2 + t * sy := by simp; ring
      rw [h1, h2]
      have : α * ((1 - t) * q.1 + t * sx) + β * ((1 - t) * q.2 + t * sy) + γ =
          (1 - t) * (α * q.1 + β * q.2 + γ) + t * (α * sx + β * sy + γ) := by ring
      rw [this]; by_cases ht : t = 0
      · subst ht; linarith
      · nlinarith [lt_of_le_of_ne ht0 (Ne.symm ht)]
    have hz_inT : InClosedTri p₀ p₁ p₂ z := by
      have hDne : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0 := ne_of_gt hD
      have hseg_in : ∀ u v : Plane, InClosedTri p₀ p₁ p₂ u → InClosedTri p₀ p₁ p₂ v →
          z ∈ closedSeg u v → InClosedTri p₀ p₁ p₂ z := by
        intro u v hu hv ⟨t, ⟨ht0, ht1⟩, hzeq⟩
        have heq : z = (1 - t) • u + t • v := by rw [← hzeq]; ext <;> simp <;> ring
        rw [heq]
        refine ⟨?_, ?_, ?_⟩
        · rw [baryA_affine]; nlinarith [hu.1, hv.1]
        · rw [baryB_affine]; nlinarith [hu.2.1, hv.2.1]
        · rw [baryC_affine]; nlinarith [hu.2.2, hv.2.2]
      have h0T : InClosedTri p₀ p₁ p₂ p₀ := by
        have := bary_self_p0 hDne; exact ⟨by linarith, by linarith, by linarith⟩
      have h1T : InClosedTri p₀ p₁ p₂ p₁ := by
        have := bary_self_p1 hDne; exact ⟨by linarith, by linarith, by linarith⟩
      have h2T : InClosedTri p₀ p₁ p₂ p₂ := by
        have := bary_self_p2 hDne; exact ⟨by linarith, by linarith, by linarith⟩
      interval_cases k
      · exact hseg_in p₀ p₁ h0T h1T hz_edge
      · exact hseg_in p₁ p₂ h1T h2T hz_edge
      · exact hseg_in p₂ p₀ h2T h0T hz_edge
    linarith [hT_nn z hz_inT]
  rw [hdisj]
  exact hcorner_false M hBM sx sy
    (by dsimp only [sx]; split_ifs <;> simp)
    (by dsimp only [sy]; split_ifs <;> simp)

/-- Any point strictly inside a positively oriented triangle `(p₀, p₁, p₂)` has
`triCross p₀ p₁ p₂ q = true`. -/
lemma triCross_eq_true_of_inside {p₀ p₁ p₂ q : Plane}
    (hD : 0 < det2 (p₁ - p₀) (p₂ - p₀))
    (hA : 0 < baryA p₀ p₁ p₂ q) (hB : 0 < baryB p₀ p₁ p₂ q) (hC : 0 < baryC p₀ p₁ p₂ q) :
    triCross p₀ p₁ p₂ q = true := by
  have hDne : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0 := ne_of_gt hD
  -- First, for any interior point `r` with `r.2 ∉ {p₀.2, p₁.2, p₂.2}`, compute `triCross = true`!
  have hgen : ∀ r : Plane,
      0 < baryA p₀ p₁ p₂ r → 0 < baryB p₀ p₁ p₂ r → 0 < baryC p₀ p₁ p₂ r →
      r.2 ≠ p₀.2 → r.2 ≠ p₁.2 → r.2 ≠ p₂.2 → triCross p₀ p₁ p₂ r = true := by
    intro r hrA hrB hrC h0 h1 h2
    have hsum := bary_sum_eq_one (p := r) hDne
    have hrec := bary_reconstruct (p := r) hDne
    have hrec2 : baryA p₀ p₁ p₂ r * p₀.2 + baryB p₀ p₁ p₂ r * p₁.2 +
        baryC p₀ p₁ p₂ r * p₂.2 = r.2 := by
      simpa using congrArg Prod.snd hrec
    -- Determinants of `(p_i, p_j)` vs `r`:
    have hd01 : det2 (p₁ - p₀) (r - p₀) = baryC p₀ p₁ p₂ r * det2 (p₁ - p₀) (p₂ - p₀) := by
      unfold baryC; field_simp [hDne]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    have hd12 : det2 (p₂ - p₁) (r - p₁) = baryA p₀ p₁ p₂ r * det2 (p₁ - p₀) (p₂ - p₀) := by
      unfold baryA; field_simp [hDne]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    have hd20 : det2 (p₀ - p₂) (r - p₂) = baryB p₀ p₁ p₂ r * det2 (p₁ - p₀) (p₂ - p₀) := by
      unfold baryB; field_simp [hDne]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    have hpos01 : 0 < det2 (p₁ - p₀) (r - p₀) := by rw [hd01]; positivity
    have hpos12 : 0 < det2 (p₂ - p₁) (r - p₁) := by rw [hd12]; positivity
    have hpos20 : 0 < det2 (p₀ - p₂) (r - p₂) := by rw [hd20]; positivity
    have hneg10 : det2 (p₀ - p₁) (r - p₁) < 0 := by
      have : det2 (p₀ - p₁) (r - p₁) = -det2 (p₁ - p₀) (r - p₀) := by simp [det2]; ring
      linarith
    have hneg21 : det2 (p₁ - p₂) (r - p₂) < 0 := by
      have : det2 (p₁ - p₂) (r - p₂) = -det2 (p₂ - p₁) (r - p₁) := by simp [det2]; ring
      linarith
    have hneg02 : det2 (p₂ - p₀) (r - p₀) < 0 := by
      have : det2 (p₂ - p₀) (r - p₀) = -det2 (p₀ - p₂) (r - p₂) := by simp [det2]; ring
      linarith
    have hsc_pos : ∀ a b : Plane, 0 < det2 (b - a) (r - a) → det2 (a - b) (r - b) < 0 →
        a.2 ≠ r.2 → b.2 ≠ r.2 →
        segCross a b r = if b.2 < r.2 ∧ r.2 < a.2 then true else false := by
      intro a b hpos hneg ha hb
      unfold segCross
      split_ifs with h
      · have hor : (a.2 < r.2 ∧ r.2 ≤ b.2 ∧ det2 (b - a) (r - a) < 0) ∨
            (b.2 < r.2 ∧ r.2 ≤ a.2 ∧ det2 (a - b) (r - b) < 0) :=
          Or.inr ⟨h.1, le_of_lt h.2, hneg⟩
        simp only [bDec, decide_eq_true_eq]; exact hor
      · have hnor : ¬ ((a.2 < r.2 ∧ r.2 ≤ b.2 ∧ det2 (b - a) (r - a) < 0) ∨
            (b.2 < r.2 ∧ r.2 ≤ a.2 ∧ det2 (a - b) (r - b) < 0)) := by
          rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · linarith
          · exact h ⟨h1, lt_of_le_of_ne h2 ha.symm⟩
        simp only [bDec, decide_eq_false_iff_not]; exact hnor
    rw [triCross_eq,
      hsc_pos p₀ p₁ hpos01 hneg10 h0.symm h1.symm,
      hsc_pos p₁ p₂ hpos12 hneg21 h1.symm h2.symm,
      hsc_pos p₂ p₀ hpos20 hneg02 h2.symm h0.symm]
    rcases lt_or_gt_of_ne h0 with ha | ha <;>
    rcases lt_or_gt_of_ne h1 with hb | hb <;>
    rcases lt_or_gt_of_ne h2 with hc | hc
    · exfalso
      have h1 := mul_lt_mul_of_pos_left ha hrA
      have h2 := mul_lt_mul_of_pos_left hb hrB
      have h3 := mul_lt_mul_of_pos_left hc hrC
      have h4 : (baryA p₀ p₁ p₂ r + baryB p₀ p₁ p₂ r + baryC p₀ p₁ p₂ r) * r.2 = r.2 := by
        rw [hsum, one_mul]
      linarith
    · simp only [ite_eq_right (show ¬ (p₁.2 < r.2 ∧ r.2 < p₀.2) by intro h; linarith),
        ite_eq_left (show p₂.2 < r.2 ∧ r.2 < p₁.2 from ⟨hc, hb⟩),
        ite_eq_right (show ¬ (p₀.2 < r.2 ∧ r.2 < p₂.2) by intro h; linarith)]; rfl
    · simp only [ite_eq_left (show p₁.2 < r.2 ∧ r.2 < p₀.2 from ⟨hb, ha⟩),
        ite_eq_right (show ¬ (p₂.2 < r.2 ∧ r.2 < p₁.2) by intro h; linarith),
        ite_eq_right (show ¬ (p₀.2 < r.2 ∧ r.2 < p₂.2) by intro h; linarith)]; rfl
    · simp only [ite_eq_left (show p₁.2 < r.2 ∧ r.2 < p₀.2 from ⟨hb, ha⟩),
        ite_eq_right (show ¬ (p₂.2 < r.2 ∧ r.2 < p₁.2) by intro h; linarith),
        ite_eq_right (show ¬ (p₀.2 < r.2 ∧ r.2 < p₂.2) by intro h; linarith)]; rfl
    · simp only [ite_eq_right (show ¬ (p₁.2 < r.2 ∧ r.2 < p₀.2) by intro h; linarith),
        ite_eq_right (show ¬ (p₂.2 < r.2 ∧ r.2 < p₁.2) by intro h; linarith),
        ite_eq_left (show p₀.2 < r.2 ∧ r.2 < p₂.2 from ⟨ha, hc⟩)]; rfl
    · simp only [ite_eq_right (show ¬ (p₁.2 < r.2 ∧ r.2 < p₀.2) by intro h; linarith),
        ite_eq_left (show p₂.2 < r.2 ∧ r.2 < p₁.2 from ⟨hc, hb⟩),
        ite_eq_right (show ¬ (p₀.2 < r.2 ∧ r.2 < p₂.2) by intro h; linarith)]; rfl
    · simp only [ite_eq_right (show ¬ (p₁.2 < r.2 ∧ r.2 < p₀.2) by intro h; linarith),
        ite_eq_right (show ¬ (p₂.2 < r.2 ∧ r.2 < p₁.2) by intro h; linarith),
        ite_eq_left (show p₀.2 < r.2 ∧ r.2 < p₂.2 from ⟨ha, hc⟩)]; rfl
    · exfalso
      have h1 := mul_lt_mul_of_pos_left ha hrA
      have h2 := mul_lt_mul_of_pos_left hb hrB
      have h3 := mul_lt_mul_of_pos_left hc hrC
      have h4 : (baryA p₀ p₁ p₂ r + baryB p₀ p₁ p₂ r + baryC p₀ p₁ p₂ r) * r.2 = r.2 := by
        rw [hsum, one_mul]
      linarith
  -- Perturb `q` vertically by a small `ε > 0` so `r = q + (0, ε)` stays in `int(T)`
  -- and avoids `{p₀.2, p₁.2, p₂.2}`.
  have hlip : ∀ ε : ℝ,
      baryA p₀ p₁ p₂ (q + (0, ε)) =
        baryA p₀ p₁ p₂ q + ε * (p₂.1 - p₁.1) / det2 (p₁ - p₀) (p₂ - p₀) ∧
      baryB p₀ p₁ p₂ (q + (0, ε)) =
        baryB p₀ p₁ p₂ q + ε * (p₀.1 - p₂.1) / det2 (p₁ - p₀) (p₂ - p₀) ∧
      baryC p₀ p₁ p₂ (q + (0, ε)) =
        baryC p₀ p₁ p₂ q + ε * (p₁.1 - p₀.1) / det2 (p₁ - p₀) (p₂ - p₀) := by
    intro ε; unfold baryA baryB baryC
    refine ⟨?_, ?_, ?_⟩ <;> (rw [← add_div]; congr 1; simp [det2]; ring)
  set L : ℝ := (|p₂.1 - p₁.1| + |p₀.1 - p₂.1| + |p₁.1 - p₀.1| + 1) / det2 (p₁ - p₀) (p₂ - p₀)
  have hL_pos : 0 < L := div_pos (by positivity) hD
  set m_bary : ℝ := min (baryA p₀ p₁ p₂ q) (min (baryB p₀ p₁ p₂ q) (baryC p₀ p₁ p₂ q))
  have hm_pos : 0 < m_bary := lt_min hA (lt_min hB hC)
  let gap : ℝ → ℝ := fun y ↦ if q.2 < y then y - q.2 else 1
  have hgap_pos : ∀ y : ℝ, 0 < gap y := fun y ↦ by dsimp only [gap]; split_ifs <;> linarith
  set ε : ℝ := min (m_bary / (2 * L)) (min (gap p₀.2) (min (gap p₁.2) (gap p₂.2)) / 2)
  have hε_pos : 0 < ε := lt_min (div_pos hm_pos (by positivity))
    (div_pos (lt_min (hgap_pos _) (lt_min (hgap_pos _) (hgap_pos _))) (by norm_num))
  have hε_bary : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < baryA p₀ p₁ p₂ (q + (0, t * ε)) ∧
      0 < baryB p₀ p₁ p₂ (q + (0, t * ε)) ∧
      0 < baryC p₀ p₁ p₂ (q + (0, t * ε)) := by
    intro t ⟨ht0, ht1⟩
    have hte_le : t * ε ≤ m_bary / (2 * L) := by
      have : ε ≤ m_bary / (2 * L) := min_le_left _ _
      nlinarith
    have hte_nn : 0 ≤ t * ε := mul_nonneg ht0 (le_of_lt hε_pos)
    have hmul : (t * ε) * L ≤ m_bary / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp hte_le
      linarith
    have h_abs : ∀ d : ℝ, |d| / det2 (p₁ - p₀) (p₂ - p₀) ≤ L →
        -(t * ε) * L ≤ (t * ε) * d / det2 (p₁ - p₀) (p₂ - p₀) := by
      intro d hd
      have h1 : -|d| ≤ d := neg_abs_le d
      have h2 : (t * ε) * (-|d|) / det2 (p₁ - p₀) (p₂ - p₀) ≤
          (t * ε) * d / det2 (p₁ - p₀) (p₂ - p₀) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hte_nn) (le_of_lt hD)
      have h3 : -(t * ε) * L ≤ -(t * ε) * (|d| / det2 (p₁ - p₀) (p₂ - p₀)) := by nlinarith
      linarith [show (t * ε) * (-|d|) / det2 (p₁ - p₀) (p₂ - p₀) =
        -(t * ε) * (|d| / det2 (p₁ - p₀) (p₂ - p₀)) by ring]
    have hL1 : |p₂.1 - p₁.1| / det2 (p₁ - p₀) (p₂ - p₀) ≤ L :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg (p₀.1 - p₂.1), abs_nonneg (p₁.1 - p₀.1)])
        (le_of_lt hD)
    have hL2 : |p₀.1 - p₂.1| / det2 (p₁ - p₀) (p₂ - p₀) ≤ L :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg (p₂.1 - p₁.1), abs_nonneg (p₁.1 - p₀.1)])
        (le_of_lt hD)
    have hL3 : |p₁.1 - p₀.1| / det2 (p₁ - p₀) (p₂ - p₀) ≤ L :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg (p₂.1 - p₁.1), abs_nonneg (p₀.1 - p₂.1)])
        (le_of_lt hD)
    have hl := hlip (t * ε)
    refine ⟨?_, ?_, ?_⟩
    · linarith [hl.1, h_abs (p₂.1 - p₁.1) hL1, min_le_left (baryA p₀ p₁ p₂ q)
        (min (baryB p₀ p₁ p₂ q) (baryC p₀ p₁ p₂ q))]
    · have hmB : m_bary ≤ baryB p₀ p₁ p₂ q :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith [hl.2.1, h_abs (p₀.1 - p₂.1) hL2]
    · have hmC : m_bary ≤ baryC p₀ p₁ p₂ q :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith [hl.2.2, h_abs (p₁.1 - p₀.1) hL3]
  have hne_y : ∀ y : ℝ, ε < gap y → (q + (0, ε)).2 ≠ y := by
    intro y hlt heq
    simp only [Prod.snd_add] at heq
    have hqy : q.2 < y := by linarith
    simp only [gap, ite_eq_left hqy] at hlt
    linarith
  have hε_lt_gap : ∀ y ∈ ({p₀.2, p₁.2, p₂.2} : Set ℝ), ε < gap y := by
    intro y hy
    have hle : ε ≤ min (gap p₀.2) (min (gap p₁.2) (gap p₂.2)) / 2 := min_le_right _ _
    rcases hy with h | h | h <;> rw [h]
    · have h0 : min (gap p₀.2) (min (gap p₁.2) (gap p₂.2)) ≤ gap p₀.2 := min_le_left _ _
      linarith [hgap_pos p₀.2]
    · have h1 : min (gap p₀.2) (min (gap p₁.2) (gap p₂.2)) ≤ gap p₁.2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith [hgap_pos p₁.2]
    · have h2 : min (gap p₀.2) (min (gap p₁.2) (gap p₂.2)) ≤ gap p₂.2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith [hgap_pos p₂.2]
  have hdisj : triCross p₀ p₁ p₂ q = triCross p₀ p₁ p₂ (q + (0, ε)) := by
    refine chainCross_eq_of_seg_disjoint (triSeq_closed p₀ p₁ p₂) fun k hk ↦ ?_
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_edge
    rcases hz_seg with ⟨t, ht, rfl⟩
    dsimp only at hz_edge
    have hzeq : q + t • (q + (0, ε) - q) = q + (0, t * ε) := by ext <;> simp
    rw [hzeq] at hz_edge
    have hpos := hε_bary t ht
    interval_cases k
    · rcases hz_edge with ⟨s, _, hs⟩
      have h0 : baryC p₀ p₁ p₂ (q + (0, t * ε)) = 0 := by
        simp only [triSeq] at hs
        rw [← hs, show p₀ + s • (p₁ - p₀) = (1 - s) • p₀ + s • p₁ by ext <;> simp <;> ring,
          baryC_affine, (bary_self_p0 hDne).2.2, (bary_self_p1 hDne).2.2]; ring
      linarith [hpos.2.2]
    · rcases hz_edge with ⟨s, _, hs⟩
      have h0 : baryA p₀ p₁ p₂ (q + (0, t * ε)) = 0 := by
        simp only [triSeq] at hs
        rw [← hs, show p₁ + s • (p₂ - p₁) = (1 - s) • p₁ + s • p₂ by ext <;> simp <;> ring,
          baryA_affine, (bary_self_p1 hDne).1, (bary_self_p2 hDne).1]; ring
      linarith [hpos.1]
    · rcases hz_edge with ⟨s, _, hs⟩
      have h0 : baryB p₀ p₁ p₂ (q + (0, t * ε)) = 0 := by
        simp only [triSeq] at hs
        rw [← hs, show p₂ + s • (p₀ - p₂) = (1 - s) • p₂ + s • p₀ by ext <;> simp <;> ring,
          baryB_affine, (bary_self_p2 hDne).2.1, (bary_self_p0 hDne).2.1]; ring
      linarith [hpos.2.1]
  rw [hdisj]
  have h1 := hε_bary 1 ⟨by norm_num, le_refl 1⟩
  simp only [one_mul] at h1
  exact hgen (q + (0, ε)) h1.1 h1.2.1 h1.2.2
    (hne_y p₀.2 (hε_lt_gap p₀.2 (by simp)))
    (hne_y p₁.2 (hε_lt_gap p₁.2 (by simp)))
    (hne_y p₂.2 (hε_lt_gap p₂.2 (by simp)))

/-! ### Section 4: Shift invariance, base case `K = 3`, and angular order lemma -/

lemma polyCross_shift {K : ℕ} [NeZero K] (P : SimplePoly K) (s : Fin K) (q : Plane) :
    (P.shift s).polyCross q = P.polyCross q := by
  unfold polyCross
  have hK := P.hK
  -- Split `(P.shift s).seq` at `K - s.val` and `P.seq` at `s.val`!
  have h1 : chainCross (P.shift s).seq q K =
      xor (chainCross (P.shift s).seq q (K - s.val))
        (chainCross (fun k ↦ (P.shift s).seq (K - s.val + k)) q s.val) := by
    have h := chainCross_add (P.shift s).seq q (K - s.val) s.val
    exact (congrArg (chainCross (P.shift s).seq q) (by omega : K = K - s.val + s.val)).trans h
  have h2 : chainCross P.seq q K =
      xor (chainCross P.seq q s.val)
        (chainCross (fun k ↦ P.seq (s.val + k)) q (K - s.val)) := by
    have h := chainCross_add P.seq q s.val (K - s.val)
    exact (congrArg (chainCross P.seq q) (by omega : K = s.val + (K - s.val))).trans h
  have hA : chainCross (P.shift s).seq q (K - s.val) =
      chainCross (fun k ↦ P.seq (s.val + k)) q (K - s.val) := by
    suffices ∀ m ≤ K - s.val, chainCross (P.shift s).seq q m =
        chainCross (fun k ↦ P.seq (s.val + k)) q m from this (K - s.val) (le_refl _)
    intro m hm
    induction m with
    | zero => simp [chainCross]
    | succ m ih =>
      rw [chainCross, chainCross, ih (by omega)]
      have heq_pt : ∀ j ≤ K - s.val, (P.shift s).seq j = P.seq (s.val + j) := by
        intro j hj
        by_cases hlt : j < K - s.val
        · rw [(P.shift s).seq_of_lt (by omega), P.seq_of_lt (by omega)]
          simp only [SimplePoly.shift]
          congr 1; apply Fin.ext
          simp only [Fin.val_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hj_eq : j = K - s.val := by omega
          subst hj_eq
          by_cases hs0 : s.val = 0
          · have hse : s = 0 := Fin.ext hs0
            subst hse
            simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_add,
              (P.shift 0).seq_closed, P.seq_closed]
            rw [(P.shift 0).seq_of_lt (by omega), P.seq_of_lt (by omega)]
            rfl
          · rw [(P.shift s).seq_of_lt (by omega), show s.val + (K - s.val) = K by omega,
              P.seq_closed, P.seq_of_lt (by omega)]
            simp only [SimplePoly.shift]
            congr 1; apply Fin.ext
            simp only [Fin.val_add]; rw [show K - s.val + s.val = K by omega, Nat.mod_self]
      rw [heq_pt m (by omega), heq_pt (m + 1) hm]
  have hB : chainCross (fun k ↦ (P.shift s).seq (K - s.val + k)) q s.val =
      chainCross P.seq q s.val := by
    suffices ∀ m ≤ s.val, chainCross (fun k ↦ (P.shift s).seq (K - s.val + k)) q m =
        chainCross P.seq q m from this s.val (le_refl _)
    intro m hm
    induction m with
    | zero => simp [chainCross]
    | succ m ih =>
      rw [chainCross, chainCross, ih (by omega)]
      have heq_pt : ∀ j ≤ s.val, (P.shift s).seq (K - s.val + j) = P.seq j := by
        intro j hj
        by_cases hlt : j < s.val
        · rw [(P.shift s).seq_of_lt (by omega), P.seq_of_lt (by omega)]
          simp only [SimplePoly.shift]
          congr 1; apply Fin.ext
          simp only [Fin.val_add]; rw [show K - s.val + j + s.val = K + j by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hj_eq : j = s.val := by omega
          subst hj_eq
          rw [show K - s.val + s.val = K by omega, (P.shift s).seq_closed,
            (P.shift s).seq_of_lt (by omega), P.seq_of_lt (by omega)]
          simp only [SimplePoly.shift]
          congr 1; apply Fin.ext; simp
      rw [heq_pt m (by omega), heq_pt (m + 1) hm]
  rw [h1, h2, hA, hB, Bool.xor_comm]

lemma hasRightExt_shift {K : ℕ} [NeZero K] (P : SimplePoly K) (s : Fin K) :
    (P.shift s).HasRightExt ↔ P.HasRightExt := by
  constructor
  · intro h i
    obtain ⟨δ, hδ, hε⟩ := h (i - s)
    refine ⟨δ, hδ, fun ε h1 h2 ↦ ?_⟩
    have hm : (P.shift s).midEdge (i - s) = P.midEdge i := by
      simp [midEdge, SimplePoly.shift, show i - s + 1 + s = i + 1 by abel]
    have he : (P.shift s).edge (i - s) = P.edge i := by
      simp [edge, SimplePoly.shift, show i - s + 1 + s = i + 1 by abel]
    have hres := hε ε h1 h2
    rw [polyCross_shift, polyCross_shift, hm, he] at hres
    exact hres
  · intro h i
    obtain ⟨δ, hδ, hε⟩ := h (i + s)
    refine ⟨δ, hδ, fun ε h1 h2 ↦ ?_⟩
    have hm : (P.shift s).midEdge i = P.midEdge (i + s) := by
      simp [midEdge, SimplePoly.shift, show i + 1 + s = i + s + 1 by abel]
    have he : (P.shift s).edge i = P.edge (i + s) := by
      simp [edge, SimplePoly.shift, show i + 1 + s = i + s + 1 by abel]
    rw [polyCross_shift, polyCross_shift, hm, he]
    exact hε ε h1 h2

/-- Closed line segments in `Plane` are closed sets. -/
lemma isClosed_closedSeg (a b : Plane) : IsClosed (closedSeg a b) := by
  have hcont : Continuous (fun t : ℝ ↦ a + t • (b - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (isCompact_Icc.image hcont).isClosed

/-- Base case `K = 3`: a positively oriented simple triangle has `turningSum = 2π`
and `HasRightExt`. -/
lemma turningSum_and_rightExt_three (P : SimplePoly 3)
    (hpos : 0 < det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0)) :
    P.turningSum = 2 * Real.pi ∧ P.HasRightExt := by
  have hDne : det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) ≠ 0 := ne_of_gt hpos
  constructor
  · -- `turningSum = 2π` directly from `turnAngle_triangle_pos`.
    unfold turningSum
    rw [Fin.sum_univ_three]
    have hsum : P.edge 0 + P.edge 1 + P.edge 2 = 0 := by
      simp only [edge, show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide,
        show (2 : Fin 3) + 1 = 0 by decide]
      abel
    have hdet01 : 0 < det2 (P.edge 0) (P.edge 1) := by
      have : det2 (P.edge 0) (P.edge 1) = det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) := by
        simp only [edge, show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide,
          det2, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have htri := turnAngle_triangle_pos hsum hdet01
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h12 : (1 : Fin 3) + 1 = 2 := by decide
    have h20 : (2 : Fin 3) + 1 = 0 := by decide
    rw [h01, h12, h20]
    linarith
  · -- `HasRightExt`: `P.polyCross q = triCross (P.v 0) (P.v 1) (P.v 2) q`.
    have hpc : ∀ q : Plane, P.polyCross q = triCross (P.v 0) (P.v 1) (P.v 2) q := fun q ↦ by
      simp only [polyCross, triCross, chainCross, SimplePoly.seq, triSeq, Bool.false_xor]
      rfl
    intro i
    -- For each of the 3 edges `i = 0, 1, 2`, at `midEdge i ± ε • rightNormal (edge i)`:
    -- * The barycentric coordinate opposite edge `i` is `∓ ε * ‖edge i‖² / D`!
    -- * The other two barycentric coordinates are `1/2 ± O(ε)` (strictly `> 0` for small `ε`)!
    have he_ne := P.edge_ne_zero i
    have hnorm_pos : 0 < (P.edge i).1 ^ 2 + (P.edge i).2 ^ 2 := by
      have := det2_rightNormal_neg he_ne; rw [det2_rightNormal] at this; linarith
    -- Linearization of barycentric coordinates along `midEdge i + t • rightNormal (edge i)`:
    have hbary_lin : ∀ (a b c : Plane) (t : ℝ),
        let p := (1 / 2 : ℝ) • (a + b) + t • rightNormal (b - a)
        det2 (b - a) (c - a) = det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) →
        baryC a b c p = -t * ((b - a).1 ^ 2 + (b - a).2 ^ 2) / det2 (b - a) (c - a) ∧
        (∃ δ > 0, ∀ ε : ℝ, |ε| < δ →
          0 < baryA a b c ((1 / 2 : ℝ) • (a + b) + ε • rightNormal (b - a)) ∧
          0 < baryB a b c ((1 / 2 : ℝ) • (a + b) + ε • rightNormal (b - a))) := by
      intro a b c t p hDeq
      have hD_pos : 0 < det2 (b - a) (c - a) := hDeq ▸ hpos
      have hD_ne : det2 (b - a) (c - a) ≠ 0 := ne_of_gt hD_pos
      constructor
      · unfold baryC
        congr 1
        simp only [p, det2, rightNormal, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      · -- `baryA` and `baryB` at `t = 0` are both `1/2`, and linear in `t`!
        set cA : ℝ := det2 (b - c) (rightNormal (b - a)) / det2 (b - a) (c - a)
        set cB : ℝ := det2 (c - a) (rightNormal (b - a)) / det2 (b - a) (c - a)
        have hA_eq : ∀ ε : ℝ, baryA a b c ((1 / 2 : ℝ) • (a + b) + ε • rightNormal (b - a)) =
            1 / 2 - ε * cA := by
          intro ε; unfold baryA; dsimp only [cA]; field_simp [hD_ne]
          simp only [det2, rightNormal, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have hB_eq : ∀ ε : ℝ, baryB a b c ((1 / 2 : ℝ) • (a + b) + ε • rightNormal (b - a)) =
            1 / 2 - ε * cB := by
          intro ε; unfold baryB; dsimp only [cB]; field_simp [hD_ne]
          simp only [det2, rightNormal, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        set M : ℝ := |cA| + |cB| + 1
        refine ⟨1 / (4 * M), by positivity, fun ε hε ↦ ?_⟩
        have hεM : |ε| * M < 1 / 4 := by
          have := mul_lt_mul_of_pos_right hε (by positivity : 0 < M)
          rwa [show 1 / (4 * M) * M = 1 / 4 by field_simp [show M ≠ 0 by positivity]] at this
        have h1 : |ε * cA| ≤ |ε| * M := by
          rw [abs_mul]; gcongr; simp only [M]; linarith [abs_nonneg cB]
        have h2 : |ε * cB| ≤ |ε| * M := by
          rw [abs_mul]; gcongr; simp only [M]; linarith [abs_nonneg cA]
        rw [hA_eq ε, hB_eq ε]
        exact ⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h2).2]⟩
    -- Cyclic invariance of `baryA, baryB, baryC`:
    have hcyc : ∀ (a b c p : Plane), det2 (b - a) (c - a) = det2 (c - b) (a - b) := by
      intro a b c p; simp [det2]; ring
    match i with
    | ⟨0, _⟩ =>
      have ⟨hC_eq, δ, hδ, hAB⟩ := hbary_lin (P.v 0) (P.v 1) (P.v 2) 0 rfl
      refine ⟨δ, hδ, fun ε hε0 hεd ↦ ?_⟩
      have hm : P.midEdge ⟨0, by decide⟩ = (1 / 2 : ℝ) • (P.v 0 + P.v 1) := by simp [midEdge]
      have he : P.edge ⟨0, by decide⟩ = P.v 1 - P.v 0 := by simp [edge]
      rw [hpc, hpc, hm, he]
      constructor
      · apply triCross_eq_false_of_outside hpos
        intro hT
        have hC := (hbary_lin (P.v 0) (P.v 1) (P.v 2) ε rfl).1
        have hneg : baryC (P.v 0) (P.v 1) (P.v 2)
            ((1 / 2 : ℝ) • (P.v 0 + P.v 1) + ε • rightNormal (P.v 1 - P.v 0)) < 0 := by
          rw [hC]; exact div_neg_of_neg_of_pos (by nlinarith [he ▸ hnorm_pos]) hpos
        linarith [hT.2.2]
      · have hsub : (1 / 2 : ℝ) • (P.v 0 + P.v 1) - ε • rightNormal (P.v 1 - P.v 0) =
            (1 / 2 : ℝ) • (P.v 0 + P.v 1) + (-ε) • rightNormal (P.v 1 - P.v 0) := by
          rw [neg_smul, sub_eq_add_neg]
        rw [hsub]
        have ⟨hA, hB⟩ := hAB (-ε) (by rw [abs_neg, abs_of_pos hε0]; exact hεd)
        have hC := (hbary_lin (P.v 0) (P.v 1) (P.v 2) (-ε) rfl).1
        have hCpos : 0 < baryC (P.v 0) (P.v 1) (P.v 2)
            ((1 / 2 : ℝ) • (P.v 0 + P.v 1) + (-ε) • rightNormal (P.v 1 - P.v 0)) := by
          rw [hC]; exact div_pos (by nlinarith [he ▸ hnorm_pos]) hpos
        exact triCross_eq_true_of_inside hpos hA hB hCpos
    | ⟨1, _⟩ =>
      have hD1 : det2 (P.v 2 - P.v 1) (P.v 0 - P.v 1) = det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) :=
        (hcyc (P.v 0) (P.v 1) (P.v 2) 0).symm
      have ⟨_, δ, hδ, hAB⟩ := hbary_lin (P.v 1) (P.v 2) (P.v 0) 0 hD1
      refine ⟨δ, hδ, fun ε hε0 hεd ↦ ?_⟩
      have hm : P.midEdge ⟨1, by decide⟩ = (1 / 2 : ℝ) • (P.v 1 + P.v 2) := by simp [midEdge]
      have he : P.edge ⟨1, by decide⟩ = P.v 2 - P.v 1 := by simp [edge]
      have hshift_bary : ∀ p : Plane,
          baryA (P.v 0) (P.v 1) (P.v 2) p = baryC (P.v 1) (P.v 2) (P.v 0) p ∧
          baryB (P.v 0) (P.v 1) (P.v 2) p = baryA (P.v 1) (P.v 2) (P.v 0) p ∧
          baryC (P.v 0) (P.v 1) (P.v 2) p = baryB (P.v 1) (P.v 2) (P.v 0) p := by
        intro p; unfold baryA baryB baryC; rw [hD1]; exact ⟨rfl, rfl, rfl⟩
      rw [hpc, hpc, hm, he]
      constructor
      · apply triCross_eq_false_of_outside hpos
        intro hT
        have hC := (hbary_lin (P.v 1) (P.v 2) (P.v 0) ε hD1).1
        have hneg : baryA (P.v 0) (P.v 1) (P.v 2)
            ((1 / 2 : ℝ) • (P.v 1 + P.v 2) + ε • rightNormal (P.v 2 - P.v 1)) < 0 := by
          rw [(hshift_bary _).1, hC, hD1]
          exact div_neg_of_neg_of_pos (by nlinarith [he ▸ hnorm_pos]) hpos
        linarith [hT.1]
      · have hsub : (1 / 2 : ℝ) • (P.v 1 + P.v 2) - ε • rightNormal (P.v 2 - P.v 1) =
            (1 / 2 : ℝ) • (P.v 1 + P.v 2) + (-ε) • rightNormal (P.v 2 - P.v 1) := by
          rw [neg_smul, sub_eq_add_neg]
        rw [hsub]
        have ⟨hA1, hB1⟩ := hAB (-ε) (by rw [abs_neg, abs_of_pos hε0]; exact hεd)
        have hC1 := (hbary_lin (P.v 1) (P.v 2) (P.v 0) (-ε) hD1).1
        have hC1pos : 0 < baryC (P.v 1) (P.v 2) (P.v 0)
            ((1 / 2 : ℝ) • (P.v 1 + P.v 2) + (-ε) • rightNormal (P.v 2 - P.v 1)) := by
          rw [hC1, hD1]; exact div_pos (by nlinarith [he ▸ hnorm_pos]) hpos
        have hs := hshift_bary ((1 / 2 : ℝ) • (P.v 1 + P.v 2) + (-ε) • rightNormal (P.v 2 - P.v 1))
        exact triCross_eq_true_of_inside hpos (hs.1 ▸ hC1pos) (hs.2.1 ▸ hA1) (hs.2.2 ▸ hB1)
    | ⟨2, _⟩ =>
      have hD2 : det2 (P.v 0 - P.v 2) (P.v 1 - P.v 2) = det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) := by
        simp [det2]; ring
      have ⟨_, δ, hδ, hAB⟩ := hbary_lin (P.v 2) (P.v 0) (P.v 1) 0 hD2
      refine ⟨δ, hδ, fun ε hε0 hεd ↦ ?_⟩
      have hm : P.midEdge ⟨2, by decide⟩ = (1 / 2 : ℝ) • (P.v 2 + P.v 0) := by simp [midEdge]
      have he : P.edge ⟨2, by decide⟩ = P.v 0 - P.v 2 := by simp [edge]
      have hshift_bary : ∀ p : Plane,
          baryA (P.v 0) (P.v 1) (P.v 2) p = baryB (P.v 2) (P.v 0) (P.v 1) p ∧
          baryB (P.v 0) (P.v 1) (P.v 2) p = baryC (P.v 2) (P.v 0) (P.v 1) p ∧
          baryC (P.v 0) (P.v 1) (P.v 2) p = baryA (P.v 2) (P.v 0) (P.v 1) p := by
        intro p; unfold baryA baryB baryC; rw [hD2]; exact ⟨rfl, rfl, rfl⟩
      rw [hpc, hpc, hm, he]
      constructor
      · apply triCross_eq_false_of_outside hpos
        intro hT
        have hC := (hbary_lin (P.v 2) (P.v 0) (P.v 1) ε hD2).1
        have hneg : baryB (P.v 0) (P.v 1) (P.v 2)
            ((1 / 2 : ℝ) • (P.v 2 + P.v 0) + ε • rightNormal (P.v 0 - P.v 2)) < 0 := by
          rw [(hshift_bary _).2.1, hC, hD2]
          exact div_neg_of_neg_of_pos (by nlinarith [he ▸ hnorm_pos]) hpos
        linarith [hT.2.1]
      · have hsub : (1 / 2 : ℝ) • (P.v 2 + P.v 0) - ε • rightNormal (P.v 0 - P.v 2) =
            (1 / 2 : ℝ) • (P.v 2 + P.v 0) + (-ε) • rightNormal (P.v 0 - P.v 2) := by
          rw [neg_smul, sub_eq_add_neg]
        rw [hsub]
        have ⟨hA1, hB1⟩ := hAB (-ε) (by rw [abs_neg, abs_of_pos hε0]; exact hεd)
        have hC1 := (hbary_lin (P.v 2) (P.v 0) (P.v 1) (-ε) hD2).1
        have hC1pos : 0 < baryC (P.v 2) (P.v 0) (P.v 1)
            ((1 / 2 : ℝ) • (P.v 2 + P.v 0) + (-ε) • rightNormal (P.v 0 - P.v 2)) := by
          rw [hC1, hD2]; exact div_pos (by nlinarith [he ▸ hnorm_pos]) hpos
        have hs := hshift_bary ((1 / 2 : ℝ) • (P.v 2 + P.v 0) + (-ε) • rightNormal (P.v 0 - P.v 2))
        exact triCross_eq_true_of_inside hpos (hs.1 ▸ hB1) (hs.2.1 ▸ hC1pos) (hs.2.2 ▸ hA1)

end SimplePoly

end Rwd
