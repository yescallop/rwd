/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Rwd.Basic
public import Rwd.Equivalences
public import Rwd.Symmetries

/-!
# Turning-Angle Theorem for Simple Closed Polygons

This module proves the elementary turning-angle theorem (discrete Hopf Umlaufsatz) for simple
closed polygonal curves in `ℝ²` via chord-splitting induction and finite-segment horizontal
ray-crossing parity:

* For any simple closed polygon `P : Fin K → Plane` (`3 ≤ K`, no collinear consecutive edges),
  the sum of signed exterior turning angles `turningSum P` equals `+2π` if the lexicographically
  minimal vertex turns counterclockwise (`det2 > 0`) and `-2π` if it turns clockwise (`det2 < 0`).
* As immediate corollaries for any simple walk of a three-ray step list (`A = (-2a, 0)`,
  `B = (b, b)`, `C = (c, -c)`):
  1. **Extremum Dichotomy**: exactly one of the global maximum gap `g_max` and global minimum gap
     `g_min` receives an `A`-run.
  2. **Turning-Number Parity**: the number of transition gaps (`B → C` or `C → B`) receiving an
     `A`-run is odd.
-/

@[expose] public section

namespace Rwd

open Finset

/-! ### Section 1: Signed Turning Angles via `Complex.arg` -/

/-- Embed `Plane = ℝ × ℝ` into `ℂ`. -/
def toComplex (p : Plane) : ℂ := ⟨p.1, p.2⟩

lemma toComplex_ne_zero {p : Plane} (hp : p ≠ 0) : toComplex p ≠ 0 := by
  intro h
  apply hp
  ext
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

lemma toComplex_div_re (u v : Plane) :
    (toComplex v / toComplex u).re = (u.1 * v.1 + u.2 * v.2) / (u.1 ^ 2 + u.2 ^ 2) := by
  simp only [toComplex, Complex.div_re, Complex.normSq_mk]
  ring

lemma toComplex_div_im (u v : Plane) :
    (toComplex v / toComplex u).im = det2 u v / (u.1 ^ 2 + u.2 ^ 2) := by
  simp only [toComplex, det2, Complex.div_im, Complex.normSq_mk]
  ring

/-- Signed exterior turning angle from nonzero vector `u` to nonzero vector `v`, in `(-π, π]`. -/
noncomputable def turnAngle (u v : Plane) : ℝ :=
  Complex.arg (toComplex v / toComplex u)

lemma turnAngle_pos_of_det2_pos {u v : Plane} (h : 0 < det2 u v) :
    0 < turnAngle u v ∧ turnAngle u v < Real.pi := by
  have hu : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    by_contra hle; push Not at hle
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    simp [det2, h1, h2] at h
  have him : 0 < (toComplex v / toComplex u).im := by
    rw [toComplex_div_im]; exact div_pos h hu
  have hnn : 0 ≤ (toComplex v / toComplex u).arg := Complex.arg_nonneg_iff.mpr (le_of_lt him)
  have hne0 : (toComplex v / toComplex u).arg ≠ 0 := fun h0 ↦ by
    have := (Complex.arg_eq_zero_iff.mp h0).2; linarith
  exact ⟨lt_of_le_of_ne hnn hne0.symm,
    lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ by
      have := Complex.arg_eq_pi_iff.mp hpi
      linarith⟩

lemma turnAngle_neg_of_det2_neg {u v : Plane} (h : det2 u v < 0) :
    -Real.pi < turnAngle u v ∧ turnAngle u v < 0 := by
  have hu : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    by_contra hle; push Not at hle
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    simp [det2, h1, h2] at h
  have him : (toComplex v / toComplex u).im < 0 := by
    rw [toComplex_div_im]; exact div_neg_of_neg_of_pos h hu
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr him⟩

lemma turnAngle_eq_zero_of_pos_smul {u : Plane} (hu : u ≠ 0) {c : ℝ} (hc : 0 < c) :
    turnAngle u (c • u) = 0 := by
  unfold turnAngle
  have h1 : toComplex (c • u) = (c : ℂ) * toComplex u := by
    apply Complex.ext <;> simp [toComplex, smul_eq_mul]
  rw [h1, mul_div_cancel_right₀ _ (toComplex_ne_zero hu)]
  exact Complex.arg_ofReal_of_nonneg (le_of_lt hc)

lemma turnAngle_eq_pi_of_neg_smul {u : Plane} (hu : u ≠ 0) {c : ℝ} (hc : c < 0) :
    turnAngle u (c • u) = Real.pi := by
  unfold turnAngle
  have h1 : toComplex (c • u) = (c : ℂ) * toComplex u := by
    apply Complex.ext <;> simp [toComplex, smul_eq_mul]
  rw [h1, mul_div_cancel_right₀ _ (toComplex_ne_zero hu)]
  exact Complex.arg_ofReal_of_neg hc

lemma turnAngle_scale_left {u v : Plane} {c : ℝ} (hc : 0 < c) :
    turnAngle (c • u) v = turnAngle u v := by
  unfold turnAngle
  have h1 : toComplex (c • u) = (c : ℂ) * toComplex u := by
    apply Complex.ext <;> simp [toComplex, smul_eq_mul]
  rw [h1]
  have heq : toComplex v / ((c : ℂ) * toComplex u) =
      ((c⁻¹ : ℝ) : ℂ) * (toComplex v / toComplex u) := by
    rw [Complex.ofReal_inv]; ring
  rw [heq, Complex.arg_ofReal_mul (inv_pos.mpr hc)]

lemma turnAngle_scale_right {u v : Plane} {c : ℝ} (hc : 0 < c) :
    turnAngle u (c • v) = turnAngle u v := by
  unfold turnAngle
  have h1 : toComplex (c • v) = (c : ℂ) * toComplex v := by
    apply Complex.ext <;> simp [toComplex, smul_eq_mul]
  rw [h1, mul_div_assoc, Complex.arg_ofReal_mul hc]

lemma turnAngle_neg_both {u v : Plane} : turnAngle (-u) (-v) = turnAngle u v := by
  unfold turnAngle
  have h1 : toComplex (-u) = -toComplex u := by apply Complex.ext <;> simp [toComplex]
  have h2 : toComplex (-v) = -toComplex v := by apply Complex.ext <;> simp [toComplex]
  rw [h1, h2, neg_div_neg_eq]

lemma turnAngle_swap {u v : Plane} (h : det2 u v ≠ 0) :
    turnAngle v u = -turnAngle u v := by
  have hu : u ≠ 0 := fun h0 ↦ h (by simp [det2, h0])
  have hv : v ≠ 0 := fun h0 ↦ h (by simp [det2, h0])
  unfold turnAngle
  have hinv : toComplex u / toComplex v = (toComplex v / toComplex u)⁻¹ := by
    rw [inv_div]
  rw [hinv, Complex.arg_inv]
  have hne_pi : Complex.arg (toComplex v / toComplex u) ≠ Real.pi := by
    intro hpi
    have him : (toComplex v / toComplex u).im = 0 := (Complex.arg_eq_pi_iff.mp hpi).2
    rw [toComplex_div_im] at him
    have hden : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
      intro hz; apply hu; apply Prod.ext <;>
      [change u.1 = 0; change u.2 = 0] <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact h ((div_eq_zero_iff.mp him).resolve_right hden)
  simp [hne_pi]

/-- Angle addition when `turnAngle u w + turnAngle w v ∈ (-π, π]`. -/
lemma turnAngle_add {u w v : Plane} (hu : u ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0)
    (hlo : -Real.pi < turnAngle u w + turnAngle w v)
    (hhi : turnAngle u w + turnAngle w v ≤ Real.pi) :
    turnAngle u w + turnAngle w v = turnAngle u v := by
  unfold turnAngle at *
  have hmul : (toComplex w / toComplex u) * (toComplex v / toComplex w) =
      toComplex v / toComplex u := by
    field_simp [toComplex_ne_zero hu, toComplex_ne_zero hw]
  rw [← hmul]
  exact (Complex.arg_mul (div_ne_zero (toComplex_ne_zero hw) (toComplex_ne_zero hu))
    (div_ne_zero (toComplex_ne_zero hv) (toComplex_ne_zero hw)) ⟨hlo, hhi⟩).symm

/-- Exact turning angles for the three rays `A = (-2, 0)`, `B = (1, 1)`, `C = (1, -1)`. -/
lemma turnAngle_BA : turnAngle (1, 1) (-2, 0) = 3 * Real.pi / 4 := by
  unfold turnAngle
  have hdiv : toComplex (-2, 0) / toComplex (1, 1) = (-1 : ℂ) + Complex.I := by
    apply Complex.ext
    · simp [toComplex, Complex.div_re, Complex.normSq_mk]; norm_num
    · simp [toComplex, Complex.div_im, Complex.normSq_mk]; linarith
  rw [hdiv]
  have hmul : ((-1 : ℂ) + Complex.I) =
      (Real.sqrt 2 : ℂ) * Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    have hcos : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
    have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re, add_zero,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, mul_one, mul_zero,
        sub_zero, zero_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_im, hcos]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    · simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im, neg_zero, zero_add,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero,
        add_zero, zero_mul, Complex.cos_ofReal_im, Complex.sin_ofReal_re, hsin]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hmul, Complex.arg_ofReal_mul (Real.sqrt_pos.mpr (by norm_num)), Complex.arg_exp_mul_I]
  rw [toIocMod_eq_self]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma turnAngle_AC : turnAngle (-2, 0) (1, -1) = 3 * Real.pi / 4 := by
  unfold turnAngle
  have hdiv : toComplex (1, -1) / toComplex (-2, 0) = (-1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [toComplex, Complex.div_re, Complex.normSq_mk]; norm_num
    · simp [toComplex, Complex.div_im, Complex.normSq_mk]
  rw [hdiv]
  have hsc : (-1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I =
      ((1 / 2 : ℝ) : ℂ) * ((-1 : ℂ) + Complex.I) := by
    apply Complex.ext
    · simp; norm_num
    · simp
  rw [hsc, Complex.arg_ofReal_mul (by norm_num)]
  have hdiv2 : toComplex (-2, 0) / toComplex (1, 1) = (-1 : ℂ) + Complex.I := by
    apply Complex.ext
    · simp [toComplex, Complex.div_re, Complex.normSq_mk]; norm_num
    · simp [toComplex, Complex.div_im, Complex.normSq_mk]; norm_num
  rw [← hdiv2]
  exact turnAngle_BA

lemma turnAngle_CB : turnAngle (1, -1) (1, 1) = Real.pi / 2 := by
  unfold turnAngle
  have hdiv : toComplex (1, 1) / toComplex (1, -1) = Complex.I := by
    apply Complex.ext
    · simp [toComplex, Complex.div_re, Complex.normSq_mk]; norm_num
    · simp [toComplex, Complex.div_im, Complex.normSq_mk]; norm_num
  rw [hdiv, Complex.arg_I]

lemma turnAngle_AB : turnAngle (-2, 0) (1, 1) = -(3 * Real.pi / 4) := by
  rw [turnAngle_swap (by simp [det2]), turnAngle_BA]

lemma turnAngle_CA : turnAngle (1, -1) (-2, 0) = -(3 * Real.pi / 4) := by
  rw [turnAngle_swap (by simp [det2]), turnAngle_AC]

lemma turnAngle_BC : turnAngle (1, 1) (1, -1) = -(Real.pi / 2) := by
  rw [turnAngle_swap (by simp [det2]), turnAngle_CB]

/-- For any counterclockwise triangle `(p, q, r)` (`det2 (q - p) (r - q) > 0`), the sum of the
three exterior turning angles is `2π`. -/
lemma turnAngle_triangle_pos {u v w : Plane} (hsum : u + v + w = 0) (huv : 0 < det2 u v) :
    turnAngle u v + turnAngle v w + turnAngle w u = 2 * Real.pi := by
  have hw_eq : w = -(u + v) := by
    ext <;> [have := congrArg Prod.fst hsum; have := congrArg Prod.snd hsum] <;>
      simp at this ⊢ <;> linarith
  have hvw : 0 < det2 v w := by
    rw [hw_eq]; simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at huv ⊢
    linarith
  have hwu : 0 < det2 w u := by
    rw [hw_eq]; simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at huv ⊢
    linarith
  have h1 := turnAngle_pos_of_det2_pos huv
  have h2 := turnAngle_pos_of_det2_pos hvw
  have h3 := turnAngle_pos_of_det2_pos hwu
  have hu : u ≠ 0 := fun h0 ↦ by simp [det2, h0] at huv
  have hv : v ≠ 0 := fun h0 ↦ by simp [det2, h0] at huv
  have hw : w ≠ 0 := fun h0 ↦ by simp [det2, h0] at hvw
  -- `exp(i * (θ₁ + θ₂ + θ₃)) = (v/u) * (w/v) * (u/w) / |...| = 1`
  -- Equivalently, `((turnAngle u v + turnAngle v w + turnAngle w u : ℝ) : Real.Angle) = 0`.
  have hang : ((turnAngle u v + turnAngle v w + turnAngle w u : ℝ) : Real.Angle) = 0 := by
    unfold turnAngle
    rw [Real.Angle.coe_add, Real.Angle.coe_add]
    rw [← Complex.arg_mul_coe_angle (div_ne_zero (toComplex_ne_zero hv) (toComplex_ne_zero hu))
        (div_ne_zero (toComplex_ne_zero hw) (toComplex_ne_zero hv)),
      ← Complex.arg_mul_coe_angle
        (mul_ne_zero (div_ne_zero (toComplex_ne_zero hv) (toComplex_ne_zero hu))
          (div_ne_zero (toComplex_ne_zero hw) (toComplex_ne_zero hv)))
        (div_ne_zero (toComplex_ne_zero hu) (toComplex_ne_zero hw))]
    have hprod : (toComplex v / toComplex u) * (toComplex w / toComplex v) *
        (toComplex u / toComplex w) = 1 := by
      field_simp [toComplex_ne_zero hu, toComplex_ne_zero hv, toComplex_ne_zero hw]
    rw [hprod, Complex.arg_one, Real.Angle.coe_zero]
  rw [Real.Angle.coe_eq_zero_iff] at hang
  obtain ⟨k, hk⟩ := hang
  rw [zsmul_eq_mul] at hk
  -- `0 < k * (2 * π) < 3 * π` implies `k = 1`!
  have hpos : 0 < (k : ℝ) * (2 * Real.pi) := by linarith
  have hlt : (k : ℝ) * (2 * Real.pi) < 3 * Real.pi := by linarith
  have hk_pos : (0 : ℤ) < k := by
    by_contra hle; push Not at hle
    have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
    nlinarith [Real.pi_pos]
  have hk_lt : k < 2 := by
    by_contra hge; push Not at hge
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    nlinarith [Real.pi_pos]
  have hk1 : k = 1 := by omega
  rw [hk1] at hk; simp at hk; linarith

lemma turnAngle_triangle_neg {u v w : Plane} (hsum : u + v + w = 0) (huv : det2 u v < 0) :
    turnAngle u v + turnAngle v w + turnAngle w u = -(2 * Real.pi) := by
  have hw_eq : w = -(u + v) := by
    ext <;> [have := congrArg Prod.fst hsum; have := congrArg Prod.snd hsum] <;>
      simp at this ⊢ <;> linarith
  have hvw : det2 v w < 0 := by
    rw [hw_eq]; simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at huv ⊢
    linarith
  have hwu : det2 w u < 0 := by
    rw [hw_eq]; simp only [det2, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at huv ⊢
    linarith
  have hsum' : (-u) + (-w) + (-v) = 0 := by
    ext <;> [have := congrArg Prod.fst hsum; have := congrArg Prod.snd hsum] <;>
      simp at this ⊢ <;> linarith
  have hdet' : 0 < det2 (-u) (-w) := by
    simp only [det2, Prod.fst_neg, Prod.snd_neg] at hwu ⊢; linarith
  have htri := turnAngle_triangle_pos hsum' hdet'
  rw [turnAngle_neg_both, turnAngle_neg_both, turnAngle_neg_both,
    turnAngle_swap (ne_of_lt hwu), turnAngle_swap (ne_of_lt hvw),
    turnAngle_swap (ne_of_lt huv)] at htri
  linarith


/-- Angle addition at `b` when splitting a CCW corner `(e_in, e_out)` along a ray `d` strictly
inside the interior cone `α • (-e_in) + β • e_out` (`α, β > 0`). -/
lemma turnAngle_split_corner {e_in e_out d : Plane}
    (hdet : 0 < det2 e_in e_out) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hd : d = α • (-e_in) + β • e_out) :
    turnAngle e_in d + turnAngle (-d) e_out = turnAngle e_in e_out + Real.pi := by
  have he_in : e_in ≠ 0 := fun h0 ↦ by simp [det2, h0] at hdet
  have he_out : e_out ≠ 0 := fun h0 ↦ by simp [det2, h0] at hdet
  have h1 : 0 < det2 e_in d := by
    rw [hd]; simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul] at hdet ⊢
    nlinarith
  have h2 : 0 < det2 (-d) e_out := by
    rw [hd]; simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul] at hdet ⊢
    nlinarith
  have hd_ne : d ≠ 0 := fun h0 ↦ by simp [det2, h0] at h1
  have ha1 := turnAngle_pos_of_det2_pos h1
  have ha2 := turnAngle_pos_of_det2_pos h2
  have ha3 := turnAngle_pos_of_det2_pos hdet
  have hang : ((turnAngle e_in d + turnAngle (-d) e_out - turnAngle e_in e_out - Real.pi : ℝ) :
      Real.Angle) = 0 := by
    unfold turnAngle
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, Real.Angle.coe_add]
    have hnd : toComplex (-d) = -toComplex d := by apply Complex.ext <;> simp [toComplex]
    have hpi : (Real.pi : Real.Angle) = (Complex.arg (-1 : ℂ) : Real.Angle) := by
      rw [Complex.arg_neg_one]
    rw [hpi, ← Complex.arg_mul_coe_angle
        (div_ne_zero (toComplex_ne_zero hd_ne) (toComplex_ne_zero he_in))
        (div_ne_zero (toComplex_ne_zero he_out) (toComplex_ne_zero (neg_ne_zero.mpr hd_ne)))]
    have hprod : (toComplex d / toComplex e_in) * (toComplex e_out / toComplex (-d)) =
        -(toComplex e_out / toComplex e_in) := by
      rw [hnd]; field_simp [toComplex_ne_zero he_in, toComplex_ne_zero hd_ne]
    rw [hprod]
    have hneg : -(toComplex e_out / toComplex e_in) =
        (-1 : ℂ) * (toComplex e_out / toComplex e_in) := by ring
    rw [hneg, Complex.arg_mul_coe_angle (by norm_num)
      (div_ne_zero (toComplex_ne_zero he_out) (toComplex_ne_zero he_in))]
    abel
  rw [Real.Angle.coe_eq_zero_iff] at hang
  obtain ⟨k, hk⟩ := hang
  rw [zsmul_eq_mul] at hk
  have hk0 : k = 0 := by
    have hlo : -2 * Real.pi < (k : ℝ) * (2 * Real.pi) := by linarith
    have hhi : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
    have h1 : (-1 : ℤ) < k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ -1 := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    have h2 : k < 1 := by
      by_contra hge; push Not at hge
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    omega
  rw [hk0] at hk; simp at hk; linarith

/-- CCW angle from `u` to `v` in `(0, 2π]` (with `2π` for positive scalar multiples). -/
noncomputable def ccwAngle (u v : Plane) : ℝ :=
  if 0 < turnAngle u v then turnAngle u v else turnAngle u v + 2 * Real.pi

lemma ccwAngle_pos {u v : Plane} : 0 < ccwAngle u v := by
  unfold ccwAngle
  split_ifs with h
  · exact h
  · unfold turnAngle; linarith [Complex.neg_pi_lt_arg (toComplex v / toComplex u), Real.pi_pos]

lemma ccwAngle_le_two_pi {u v : Plane} : ccwAngle u v ≤ 2 * Real.pi := by
  unfold ccwAngle
  split_ifs with h
  · unfold turnAngle; linarith [Complex.arg_le_pi (toComplex v / toComplex u), Real.pi_pos]
  · push Not at h; linarith

/-- Angle addition at the far endpoint `p_j` of an internal diagonal `d = p_j - p_i`:
when `-f_in` precedes `f_out` in CCW order starting from `-d`
(`ccwAngle (-d) (-f_in) < ccwAngle (-d) f_out`),
we have `turnAngle d f_out + turnAngle f_in (-d) = turnAngle f_in f_out + π`. -/
lemma turnAngle_split_far {d f_in f_out : Plane} (hd : d ≠ 0) (hin : f_in ≠ 0) (hout : f_out ≠ 0)
    (h_ne_in : ∀ c : ℝ, 0 < c → -f_in ≠ c • (-d))
    (h_ne_out : ∀ c : ℝ, 0 < c → f_out ≠ c • (-d))
    (h_no_back : ∀ c : ℝ, 0 < c → f_out ≠ c • (-f_in))
    (hccw : ccwAngle (-d) (-f_in) < ccwAngle (-d) f_out) :
    turnAngle d f_out + turnAngle f_in (-d) = turnAngle f_in f_out + Real.pi := by
  have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
  have hnin : -f_in ≠ 0 := neg_ne_zero.mpr hin
  set α := turnAngle (-d) (-f_in)
  set β := turnAngle (-d) f_out
  have hα_ne0 : α ≠ 0 := by
    intro h0
    have harg := Complex.arg_eq_zero_iff.mp h0
    have hre_ne : (toComplex (-f_in) / toComplex (-d)).re ≠ 0 := by
      intro hre0
      have hdiv0 : toComplex (-f_in) / toComplex (-d) = 0 := Complex.ext hre0 harg.2
      exact div_ne_zero (toComplex_ne_zero hnin) (toComplex_ne_zero hnd) hdiv0
    have hre : 0 < (toComplex (-f_in) / toComplex (-d)).re := lt_of_le_of_ne harg.1 hre_ne.symm
    have hEq : toComplex (-f_in) =
        ((toComplex (-f_in) / toComplex (-d)).re : ℂ) * toComplex (-d) := by
      have h1 : toComplex (-f_in) / toComplex (-d) =
          ((toComplex (-f_in) / toComplex (-d)).re : ℂ) := Complex.ext rfl (by simp [harg.2])
      rw [← h1, div_mul_cancel₀ _ (toComplex_ne_zero hnd)]
    apply h_ne_in (toComplex (-f_in) / toComplex (-d)).re hre
    apply Prod.ext
    · simpa [toComplex, smul_eq_mul] using congrArg Complex.re hEq
    · simpa [toComplex, smul_eq_mul] using congrArg Complex.im hEq
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    have harg := Complex.arg_eq_zero_iff.mp h0
    have hre_ne : (toComplex f_out / toComplex (-d)).re ≠ 0 := by
      intro hre0
      have hdiv0 : toComplex f_out / toComplex (-d) = 0 := Complex.ext hre0 harg.2
      exact div_ne_zero (toComplex_ne_zero hout) (toComplex_ne_zero hnd) hdiv0
    have hre : 0 < (toComplex f_out / toComplex (-d)).re := lt_of_le_of_ne harg.1 hre_ne.symm
    have hEq : toComplex f_out =
        ((toComplex f_out / toComplex (-d)).re : ℂ) * toComplex (-d) := by
      have h1 : toComplex f_out / toComplex (-d) =
          ((toComplex f_out / toComplex (-d)).re : ℂ) := Complex.ext rfl (by simp [harg.2])
      rw [← h1, div_mul_cancel₀ _ (toComplex_ne_zero hnd)]
    apply h_ne_out (toComplex f_out / toComplex (-d)).re hre
    apply Prod.ext
    · simpa [toComplex, smul_eq_mul] using congrArg Complex.re hEq
    · simpa [toComplex, smul_eq_mul] using congrArg Complex.im hEq
  have h_back_ne : turnAngle f_in f_out ≠ Real.pi := by
    intro hpi
    have harg := Complex.arg_eq_pi_iff.mp hpi
    have hEq : toComplex f_out = ((toComplex f_out / toComplex f_in).re : ℂ) * toComplex f_in := by
      have h1 : toComplex f_out / toComplex f_in = ((toComplex f_out / toComplex f_in).re : ℂ) :=
        Complex.ext rfl (by simp [harg.2])
      rw [← h1, div_mul_cancel₀ _ (toComplex_ne_zero hin)]
    apply h_no_back (-(toComplex f_out / toComplex f_in).re) (by linarith [harg.1])
    apply Prod.ext
    · have := congrArg Complex.re hEq; simp [toComplex, smul_eq_mul] at this ⊢; linarith
    · have := congrArg Complex.im hEq; simp [toComplex, smul_eq_mul] at this ⊢; linarith
  -- Express `turnAngle d f_out`, `turnAngle f_in (-d)`, `turnAngle f_in f_out` in terms of `α, β`.
  have hα_lo : -Real.pi < α := Complex.neg_pi_lt_arg _
  have hα_hi : α ≤ Real.pi := Complex.arg_le_pi _
  have hβ_lo : -Real.pi < β := Complex.neg_pi_lt_arg _
  have hβ_hi : β ≤ Real.pi := Complex.arg_le_pi _
  -- `turnAngle d f_out = if 0 < β then β - π else β + π`
  have ht1 : turnAngle d f_out = if 0 < β then β - Real.pi else β + Real.pi := by
    have hang : ((turnAngle d f_out - β - Real.pi : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub]
      change ((toComplex f_out / toComplex d).arg : Real.Angle) -
        ((toComplex f_out / toComplex (-d)).arg : Real.Angle) - (Real.pi : Real.Angle) = 0
      have h1 : toComplex f_out / toComplex d = (-1 : ℂ) * (toComplex f_out / toComplex (-d)) := by
        have hndc : toComplex (-d) = -toComplex d := by apply Complex.ext <;> simp [toComplex]
        rw [hndc]; ring
      rw [h1, Complex.arg_mul_coe_angle (by norm_num)
        (div_ne_zero (toComplex_ne_zero hout) (toComplex_ne_zero hnd)), Complex.arg_neg_one]
      abel
    rw [Real.Angle.coe_eq_zero_iff] at hang
    obtain ⟨k, hk⟩ := hang; rw [zsmul_eq_mul] at hk
    have ht_lo : -Real.pi < turnAngle d f_out := Complex.neg_pi_lt_arg _
    have ht_hi : turnAngle d f_out ≤ Real.pi := Complex.arg_le_pi _
    split_ifs with hβp
    · have hk_eq : k = -1 := by
        have : -2 * Real.pi < (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by linarith
        have : (k : ℝ) * (2 * Real.pi) < 0 := by linarith
        have h1 : (-2 : ℤ) < k := by
          by_contra hle; push Not at hle
          have : (k : ℝ) ≤ -2 := by exact_mod_cast hle
          nlinarith [Real.pi_pos]
        have h2 : k < 0 := by
          by_contra hge; push Not at hge
          have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        omega
      rw [hk_eq] at hk; push_cast at hk; linarith
    · push Not at hβp
      have hβn : β < 0 := lt_of_le_of_ne hβp hβ_ne0
      have hk_eq : k = 0 := by
        have h1 : (-1 : ℤ) < k := by
          by_contra hle; push Not at hle
          have : (k : ℝ) ≤ -1 := by exact_mod_cast hle
          nlinarith [Real.pi_pos]
        have h2 : k < 1 := by
          by_contra hge; push Not at hge
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        omega
      rw [hk_eq] at hk; push_cast at hk; linarith
  -- `turnAngle f_in (-d) = if 0 < α then π - α else -π - α` (note if `α = π`, `π - π = 0`).
  have ht2 : turnAngle f_in (-d) = if 0 < α then Real.pi - α else -Real.pi - α := by
    have hang : ((turnAngle f_in (-d) + α - Real.pi : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_add]
      change ((toComplex (-d) / toComplex f_in).arg : Real.Angle) +
        ((toComplex (-f_in) / toComplex (-d)).arg : Real.Angle) - (Real.pi : Real.Angle) = 0
      rw [← Complex.arg_mul_coe_angle
        (div_ne_zero (toComplex_ne_zero hnd) (toComplex_ne_zero hin))
        (div_ne_zero (toComplex_ne_zero hnin) (toComplex_ne_zero hnd))]
      have hprod : (toComplex (-d) / toComplex f_in) * (toComplex (-f_in) / toComplex (-d)) =
          (-1 : ℂ) := by
        have h1 : toComplex (-f_in) = -toComplex f_in := by apply Complex.ext <;> simp [toComplex]
        rw [h1]; field_simp [toComplex_ne_zero hin, toComplex_ne_zero hnd]
      rw [hprod, Complex.arg_neg_one]; abel
    rw [Real.Angle.coe_eq_zero_iff] at hang
    obtain ⟨k, hk⟩ := hang; rw [zsmul_eq_mul] at hk
    have ht_lo : -Real.pi < turnAngle f_in (-d) := Complex.neg_pi_lt_arg _
    have ht_hi : turnAngle f_in (-d) ≤ Real.pi := Complex.arg_le_pi _
    split_ifs with hαp
    · have hk_eq : k = 0 := by
        have h1 : (-1 : ℤ) < k := by
          by_contra hle; push Not at hle
          have : (k : ℝ) ≤ -1 := by exact_mod_cast hle
          nlinarith [Real.pi_pos]
        have h2 : k < 1 := by
          by_contra hge; push Not at hge
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        omega
      rw [hk_eq] at hk; push_cast at hk; linarith
    · push Not at hαp
      have hαn : α < 0 := lt_of_le_of_ne hαp hα_ne0
      have hk_eq : k = -1 := by
        have h1 : (-2 : ℤ) < k := by
          by_contra hle; push Not at hle
          have : (k : ℝ) ≤ -2 := by exact_mod_cast hle
          nlinarith [Real.pi_pos]
        have h2 : k < 0 := by
          by_contra hge; push Not at hge
          have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        omega
      rw [hk_eq] at hk; push_cast at hk; linarith
  -- Now compare `turnAngle d f_out + turnAngle f_in (-d)` with `turnAngle f_in f_out + π`.
  have hang : ((turnAngle d f_out + turnAngle f_in (-d) - turnAngle f_in f_out - Real.pi : ℝ) :
      Real.Angle) = 0 := by
    unfold turnAngle
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, Real.Angle.coe_add, ← Complex.arg_mul_coe_angle
      (div_ne_zero (toComplex_ne_zero hout) (toComplex_ne_zero hd))
      (div_ne_zero (toComplex_ne_zero hnd) (toComplex_ne_zero hin))]
    have hprod : (toComplex f_out / toComplex d) * (toComplex (-d) / toComplex f_in) =
        (-1 : ℂ) * (toComplex f_out / toComplex f_in) := by
      have hndc : toComplex (-d) = -toComplex d := by apply Complex.ext <;> simp [toComplex]
      rw [hndc]; field_simp [toComplex_ne_zero hd, toComplex_ne_zero hin]
    rw [hprod, Complex.arg_mul_coe_angle (by norm_num)
      (div_ne_zero (toComplex_ne_zero hout) (toComplex_ne_zero hin)), Complex.arg_neg_one]
    abel
  rw [Real.Angle.coe_eq_zero_iff] at hang
  obtain ⟨k, hk⟩ := hang; rw [zsmul_eq_mul] at hk
  have ht3_lo : -Real.pi < turnAngle f_in f_out := Complex.neg_pi_lt_arg _
  have ht3_hi : turnAngle f_in f_out < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) h_back_ne
  -- From `hccw`, we get `0 < turnAngle d f_out + turnAngle f_in (-d) < 2π`.
  have hsum_bounds : 0 < turnAngle d f_out + turnAngle f_in (-d) ∧
      turnAngle d f_out + turnAngle f_in (-d) < 2 * Real.pi := by
    change (if 0 < α then α else α + 2 * Real.pi) <
      (if 0 < β then β else β + 2 * Real.pi) at hccw
    rw [ht1, ht2]
    by_cases hαp : 0 < α <;> by_cases hβp : 0 < β
    · simp only [ite_eq_left hαp, ite_eq_left hβp] at hccw ⊢
      exact ⟨by linarith, by linarith⟩
    · simp only [ite_eq_left hαp, ite_eq_right hβp] at hccw ⊢
      push Not at hβp; have hβn : β < 0 := lt_of_le_of_ne hβp hβ_ne0
      exact ⟨by linarith, by linarith⟩
    · simp only [ite_eq_right hαp, ite_eq_left hβp] at hccw ⊢
      linarith
    · simp only [ite_eq_right hαp, ite_eq_right hβp] at hccw ⊢
      exact ⟨by linarith, by linarith⟩
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ -1 := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    have h2 : k < 1 := by
      by_contra hge; push Not at hge
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    omega
  rw [hk0] at hk; simp at hk; linarith


/-! ### Finite-segment left-ray crossing parity -/

/-- Classical Boolean indicator for a proposition. -/
noncomputable def bDec (P : Prop) : Bool :=
  letI := Classical.propDecidable P
  decide P

private lemma bDec_eq_true {P : Prop} (h : P) : bDec P = true := by
  unfold bDec
  exact @decide_eq_true P (Classical.propDecidable P) h

private lemma bDec_eq_false {P : Prop} (h : ¬ P) : bDec P = false := by
  unfold bDec
  exact @decide_eq_false P (Classical.propDecidable P) h

private lemma bDec_congr {P Q : Prop} (h : P ↔ Q) : bDec P = bDec Q := by
  by_cases hP : P
  · rw [bDec_eq_true hP, bDec_eq_true (h.mp hP)]
  · rw [bDec_eq_false hP, bDec_eq_false (fun hQ => hP (h.mpr hQ))]

/-- Whether the horizontal ray strictly to the left of `q` crosses the segment `[p, r]` under the
half-open height convention `min p.2 r.2 < q.2 ≤ max p.2 r.2`. -/
noncomputable def segCross (p r q : Plane) : Bool :=
  bDec ((p.2 < q.2 ∧ q.2 ≤ r.2 ∧ det2 (r - p) (q - p) < 0) ∨
        (r.2 < q.2 ∧ q.2 ≤ p.2 ∧ det2 (p - r) (q - r) < 0))

lemma segCross_comm (p r q : Plane) : segCross p r q = segCross r p q :=
  bDec_congr or_comm

lemma segCross_of_y_eq {p r : Plane} (h : p.2 = r.2) (q : Plane) :
    segCross p r q = false := by
  apply bDec_eq_false
  rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> linarith

lemma segCross_of_lt_x {p r q : Plane} (hp : q.1 < p.1) (hr : q.1 < r.1) :
    segCross p r q = false := by
  apply bDec_eq_false
  rintro (⟨h1, h2, hdet⟩ | ⟨h1, h2, hdet⟩)
  · simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet
    have hA : 0 ≤ (r.2 - q.2) * (p.1 - q.1) := mul_nonneg (by linarith) (by linarith)
    have hB : 0 < (q.2 - p.2) * (r.1 - q.1) := mul_pos (by linarith) (by linarith)
    linarith
  · simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet
    have hA : 0 ≤ (p.2 - q.2) * (r.1 - q.1) := mul_nonneg (by linarith) (by linarith)
    have hB : 0 < (q.2 - r.2) * (p.1 - q.1) := mul_pos (by linarith) (by linarith)
    linarith

lemma segCross_vertical {a b : ℝ} {q : Plane} (hq : 0 < q.1) :
    segCross (0, b) (0, a) q = bDec (min a b < q.2 ∧ q.2 ≤ max a b) := by
  apply bDec_congr
  simp only [det2, Prod.fst_sub, Prod.snd_sub, sub_zero, zero_mul, zero_sub, neg_lt_zero]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · linarith
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨h1, h2, mul_pos (by linarith) hq⟩
  · rw [min_eq_right hba, max_eq_left hba]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · exact ⟨h1, h2⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, h2, mul_pos (by linarith) hq⟩

private lemma det2_ne_zero_of_notMem_closedSeg {p r q : Plane}
    (hpr : p.2 < r.2) (hpq : p.2 ≤ q.2) (hqr : q.2 ≤ r.2) (hq : q ∉ closedSeg p r) :
    det2 (r - p) (q - p) ≠ 0 := by
  intro hdet
  apply hq
  refine ⟨(q.2 - p.2) / (r.2 - p.2), ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
  have hne : r.2 - p.2 ≠ 0 := by linarith
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp [hne]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp [hne]
    ring

private lemma det2_near_sign {v p q : Plane} (hdet : det2 v (q - p) ≠ 0) :
    ∃ ε > 0, ∀ q' : Plane, |q'.1 - q.1| < ε → |q'.2 - q.2| < ε →
      (det2 v (q' - p) < 0 ↔ det2 v (q - p) < 0) := by
  let L : ℝ := |v.1| + |v.2| + 1
  have hL : 0 < L := by positivity
  refine ⟨|det2 v (q - p)| / L, div_pos (abs_pos.mpr hdet) hL, fun q' hx hy => ?_⟩
  have hdiff : |det2 v (q' - p) - det2 v (q - p)| < |det2 v (q - p)| := by
    have heq : det2 v (q' - p) - det2 v (q - p) =
        v.1 * (q'.2 - q.2) - v.2 * (q'.1 - q.1) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [heq]
    have htri : |v.1 * (q'.2 - q.2) - v.2 * (q'.1 - q.1)| ≤
        |v.1| * |q'.2 - q.2| + |v.2| * |q'.1 - q.1| := by
      calc |v.1 * (q'.2 - q.2) - v.2 * (q'.1 - q.1)|
          ≤ |v.1 * (q'.2 - q.2)| + |v.2 * (q'.1 - q.1)| := abs_sub _ _
        _ = |v.1| * |q'.2 - q.2| + |v.2| * |q'.1 - q.1| := by rw [abs_mul, abs_mul]
    have h1 : |v.1| * |q'.2 - q.2| ≤ |v.1| * (|det2 v (q - p)| / L) :=
      mul_le_mul_of_nonneg_left hy.le (abs_nonneg _)
    have h2 : |v.2| * |q'.1 - q.1| ≤ |v.2| * (|det2 v (q - p)| / L) :=
      mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
    have h3 : (|v.1| + |v.2|) * (|det2 v (q - p)| / L) < |det2 v (q - p)| := by
      rw [mul_div_assoc', div_lt_iff₀ hL]
      have hpos : 0 < |det2 v (q - p)| := abs_pos.mpr hdet
      dsimp only [L]
      nlinarith
    linarith
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · rw [abs_of_neg hlt] at hdiff
    have := (abs_lt.mp hdiff).2
    exact ⟨fun _ => hlt, fun _ => by linarith⟩
  · rw [abs_of_pos hgt] at hdiff
    have := (abs_lt.mp hdiff).1
    exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩

private lemma segCross_near_lt {p r q : Plane} (hpr : p.2 < r.2) (hq : q ∉ closedSeg p r) :
    ∃ ε > 0, ∀ q' : Plane, |q'.1 - q.1| < ε → |q'.2 - q.2| < ε →
      xor (segCross p r q') (segCross p r q) =
        (bDec (q.2 < q'.2) &&
          xor (bDec (p.2 = q.2 ∧ p.1 < q.1)) (bDec (r.2 = q.2 ∧ r.1 < q.1))) := by
  have hsc : ∀ z : Plane, segCross p r z =
      bDec (p.2 < z.2 ∧ z.2 ≤ r.2 ∧ det2 (r - p) (z - p) < 0) := fun z =>
    bDec_congr ⟨fun h => h.elim id (fun ⟨h1, h2, _⟩ => by linarith), Or.inl⟩
  by_cases hbelow : q.2 < p.2
  · refine ⟨p.2 - q.2, by linarith, fun q' _ hy => ?_⟩
    have hq' : q'.2 < p.2 := by have := (abs_lt.mp hy).2; linarith
    rw [hsc q', hsc q,
      bDec_eq_false (show ¬ (p.2 < q'.2 ∧ q'.2 ≤ r.2 ∧ det2 (r - p) (q' - p) < 0) by
        intro h; linarith),
      bDec_eq_false (show ¬ (p.2 < q.2 ∧ q.2 ≤ r.2 ∧ det2 (r - p) (q - p) < 0) by
        intro h; linarith),
      bDec_eq_false (show ¬ (p.2 = q.2 ∧ p.1 < q.1) by intro h; linarith),
      bDec_eq_false (show ¬ (r.2 = q.2 ∧ r.1 < q.1) by intro h; linarith)]
    simp
  · push Not at hbelow
    by_cases habove : r.2 < q.2
    · refine ⟨q.2 - r.2, by linarith, fun q' _ hy => ?_⟩
      have hq' : r.2 < q'.2 := by have := (abs_lt.mp hy).1; linarith
      rw [hsc q', hsc q,
        bDec_eq_false (show ¬ (p.2 < q'.2 ∧ q'.2 ≤ r.2 ∧ det2 (r - p) (q' - p) < 0) by
          intro h; linarith),
        bDec_eq_false (show ¬ (p.2 < q.2 ∧ q.2 ≤ r.2 ∧ det2 (r - p) (q - p) < 0) by
          intro h; linarith),
        bDec_eq_false (show ¬ (p.2 = q.2 ∧ p.1 < q.1) by intro h; linarith),
        bDec_eq_false (show ¬ (r.2 = q.2 ∧ r.1 < q.1) by intro h; linarith)]
      simp
    · push Not at habove
      have hdet : det2 (r - p) (q - p) ≠ 0 :=
        det2_ne_zero_of_notMem_closedSeg hpr hbelow habove hq
      obtain ⟨ε₀, hε₀, hsign⟩ := det2_near_sign hdet
      by_cases hqp : p.2 = q.2
      · refine ⟨min ε₀ (r.2 - q.2), lt_min hε₀ (by linarith), fun q' hx hy => ?_⟩
        have hs := hsign q' (lt_of_lt_of_le hx (min_le_left _ _))
          (lt_of_lt_of_le hy (min_le_left _ _))
        have hq'r : q'.2 < r.2 := by
          have := (abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))).2; linarith
        have hdet_iff : det2 (r - p) (q - p) < 0 ↔ p.1 < q.1 := by
          have hval : det2 (r - p) (q - p) = -(r.2 - p.2) * (q.1 - p.1) := by
            simp only [det2, Prod.fst_sub, Prod.snd_sub, ← hqp]; ring
          rw [hval]
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        rw [hsc q', hsc q,
          bDec_eq_false (show ¬ (p.2 < q.2 ∧ q.2 ≤ r.2 ∧ det2 (r - p) (q - p) < 0) by
            intro h; linarith),
          bDec_eq_false (show ¬ (r.2 = q.2 ∧ r.1 < q.1) by intro h; linarith)]
        have hiff : (p.2 < q'.2 ∧ q'.2 ≤ r.2 ∧ det2 (r - p) (q' - p) < 0) ↔
            (q.2 < q'.2 ∧ p.1 < q.1) := by
          rw [hs, hdet_iff, hqp]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hq'r.le, h3⟩⟩
        rw [bDec_congr hiff, bDec_congr (show (p.2 = q.2 ∧ p.1 < q.1) ↔ p.1 < q.1 by simp [hqp])]
        by_cases hlt : q.2 < q'.2 <;> by_cases hpx : p.1 < q.1
        · rw [bDec_eq_true ⟨hlt, hpx⟩, bDec_eq_true hlt, bDec_eq_true hpx]; rfl
        · rw [bDec_eq_false (fun h => hpx h.2), bDec_eq_true hlt, bDec_eq_false hpx]; rfl
        · rw [bDec_eq_false (fun h => hlt h.1), bDec_eq_false hlt, bDec_eq_true hpx]; rfl
        · rw [bDec_eq_false (fun h => hlt h.1), bDec_eq_false hlt, bDec_eq_false hpx]; rfl
      · by_cases hqr : r.2 = q.2
        · refine ⟨min ε₀ (q.2 - p.2), lt_min hε₀ (by linarith), fun q' hx hy => ?_⟩
          have hs := hsign q' (lt_of_lt_of_le hx (min_le_left _ _))
            (lt_of_lt_of_le hy (min_le_left _ _))
          have hq'p : p.2 < q'.2 := by
            have := (abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))).1; linarith
          have hdet_iff : det2 (r - p) (q - p) < 0 ↔ r.1 < q.1 := by
            have hval : det2 (r - p) (q - p) = -(r.2 - p.2) * (q.1 - r.1) := by
              simp only [det2, Prod.fst_sub, Prod.snd_sub, ← hqr]; ring
            rw [hval]
            exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
          rw [hsc q', hsc q,
            bDec_eq_false (show ¬ (p.2 = q.2 ∧ p.1 < q.1) by intro h; exact hqp h.1),
            bDec_congr (show (r.2 = q.2 ∧ r.1 < q.1) ↔ r.1 < q.1 by simp [hqr])]
          have hiff1 : (p.2 < q'.2 ∧ q'.2 ≤ r.2 ∧ det2 (r - p) (q' - p) < 0) ↔
              (q'.2 ≤ q.2 ∧ r.1 < q.1) := by
            rw [hs, hdet_iff, hqr]
            exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨hq'p, h2, h3⟩⟩
          have hiff2 : (p.2 < q.2 ∧ q.2 ≤ r.2 ∧ det2 (r - p) (q - p) < 0) ↔ r.1 < q.1 := by
            rw [hdet_iff, hqr]
            exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨by linarith, le_rfl, h3⟩⟩
          rw [bDec_congr hiff1, bDec_congr hiff2]
          by_cases hrx : r.1 < q.1 <;> by_cases hlt : q.2 < q'.2
          · rw [bDec_eq_false (fun h => not_le_of_gt hlt h.1), bDec_eq_true hrx,
              bDec_eq_true hlt]; rfl
          · rw [bDec_eq_true ⟨not_lt.mp hlt, hrx⟩, bDec_eq_true hrx, bDec_eq_false hlt]; rfl
          · rw [bDec_eq_false (fun h => hrx h.2), bDec_eq_false hrx, bDec_eq_true hlt]; rfl
          · rw [bDec_eq_false (fun h => hrx h.2), bDec_eq_false hrx, bDec_eq_false hlt]; rfl
        · refine ⟨min ε₀ (min (q.2 - p.2) (r.2 - q.2)),
            lt_min hε₀ (lt_min (by linarith [lt_of_le_of_ne hbelow hqp])
              (by linarith [lt_of_le_of_ne habove (Ne.symm hqr)])), fun q' hx hy => ?_⟩
          have hs := hsign q' (lt_of_lt_of_le hx (min_le_left _ _))
            (lt_of_lt_of_le hy (min_le_left _ _))
          have hy2 := lt_of_lt_of_le hy (min_le_right _ _)
          have hq'p : p.2 < q'.2 := by
            have := (abs_lt.mp (lt_of_lt_of_le hy2 (min_le_left _ _))).1; linarith
          have hq'r : q'.2 < r.2 := by
            have := (abs_lt.mp (lt_of_lt_of_le hy2 (min_le_right _ _))).2; linarith
          rw [hsc q', hsc q,
            bDec_eq_false (show ¬ (p.2 = q.2 ∧ p.1 < q.1) by intro h; exact hqp h.1),
            bDec_eq_false (show ¬ (r.2 = q.2 ∧ r.1 < q.1) by intro h; exact hqr h.1)]
          have hiff : (p.2 < q'.2 ∧ q'.2 ≤ r.2 ∧ det2 (r - p) (q' - p) < 0) ↔
              (p.2 < q.2 ∧ q.2 ≤ r.2 ∧ det2 (r - p) (q - p) < 0) := by
            rw [hs]
            exact ⟨fun ⟨_, _, h3⟩ => ⟨lt_of_le_of_ne hbelow hqp, habove, h3⟩,
              fun ⟨_, _, h3⟩ => ⟨hq'p, hq'r.le, h3⟩⟩
          rw [bDec_congr hiff, Bool.xor_self]
          simp

private lemma segCross_near_eq_xor {p r q : Plane} (hq : q ∉ closedSeg p r) :
    ∃ ε > 0, ∀ q' : Plane, |q'.1 - q.1| < ε → |q'.2 - q.2| < ε →
      xor (segCross p r q') (segCross p r q) =
        (bDec (q.2 < q'.2) &&
          xor (bDec (p.2 = q.2 ∧ p.1 < q.1)) (bDec (r.2 = q.2 ∧ r.1 < q.1))) := by
  rcases lt_trichotomy p.2 r.2 with hlt | heq | hgt
  · exact segCross_near_lt hlt hq
  · refine ⟨1, zero_lt_one, fun q' _ _ => ?_⟩
    rw [segCross_of_y_eq heq q', segCross_of_y_eq heq q, Bool.xor_self]
    by_cases hpq : p.2 = q.2
    · have hrq : r.2 = q.2 := heq.symm.trans hpq
      have hsame : (p.1 < q.1) ↔ (r.1 < q.1) := by
        constructor <;> intro h <;> by_contra h' <;> push Not at h'
        · apply hq
          have hne : r.1 - p.1 ≠ 0 := by linarith
          refine ⟨(q.1 - p.1) / (r.1 - p.1), ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
            field_simp [hne]; ring
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hpq, hrq, sub_self,
              mul_zero, add_zero]
        · apply hq
          have hne : r.1 - p.1 ≠ 0 := by linarith
          have hle1 : (q.1 - p.1) / (r.1 - p.1) ≤ 1 := by
            rw [div_le_iff_of_neg (by linarith)]; linarith
          refine ⟨(q.1 - p.1) / (r.1 - p.1), ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
            hle1⟩, ?_⟩
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
            field_simp [hne]; ring
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hpq, hrq, sub_self,
              mul_zero, add_zero]
      have hiff : (p.2 = q.2 ∧ p.1 < q.1) ↔ (r.2 = q.2 ∧ r.1 < q.1) := by
        simp [hpq, hrq, hsame]
      rw [bDec_congr hiff, Bool.xor_self, Bool.and_false]
    · have hrq : r.2 ≠ q.2 := by rwa [← heq]
      rw [bDec_eq_false (show ¬ (p.2 = q.2 ∧ p.1 < q.1) from fun h => hpq h.1),
        bDec_eq_false (show ¬ (r.2 = q.2 ∧ r.1 < q.1) from fun h => hrq h.1)]
      simp
  · have hq' : q ∉ closedSeg r p := by
      rwa [closedSeg_eq_segment, segment_symm, ← closedSeg_eq_segment]
    obtain ⟨ε, hε, hloc⟩ := segCross_near_lt hgt hq'
    refine ⟨ε, hε, fun q' hx hy => ?_⟩
    rw [segCross_comm p r q', segCross_comm p r q, hloc q' hx hy, Bool.xor_comm]

/-- Cumulative left-ray crossing parity of the first `m` segments of a polygonal chain `W`. -/
noncomputable def chainCross (W : ℕ → Plane) (q : Plane) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (chainCross W q k) (segCross (W k) (W (k + 1)) q)

private lemma chainCross_near_telescoping (W : ℕ → Plane) (q : Plane) (m : ℕ)
    (hdisj : ∀ k < m, q ∉ closedSeg (W k) (W (k + 1))) :
    ∃ ε > 0, ∀ q' : Plane, |q'.1 - q.1| < ε → |q'.2 - q.2| < ε →
      xor (chainCross W q' m) (chainCross W q m) =
        (bDec (q.2 < q'.2) &&
          xor (bDec ((W 0).2 = q.2 ∧ (W 0).1 < q.1))
              (bDec ((W m).2 = q.2 ∧ (W m).1 < q.1))) := by
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, fun q' _ _ => ?_⟩
    simp [chainCross]
  | succ m ih =>
    obtain ⟨ε₁, hε₁, h1⟩ := ih (fun k hk => hdisj k (Nat.lt_succ_of_lt hk))
    obtain ⟨ε₂, hε₂, h2⟩ := segCross_near_eq_xor (hdisj m (Nat.lt_succ_self m))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q' hx hy => ?_⟩
    have h1' := h1 q' (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hy (min_le_left _ _))
    have h2' := h2 q' (lt_of_lt_of_le hx (min_le_right _ _)) (lt_of_lt_of_le hy (min_le_right _ _))
    simp only [chainCross]
    have hrearr : ∀ a b c d : Bool,
        xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide
    have htel : ∀ a b c d : Bool,
        xor (a && xor b c) (a && xor c d) = (a && xor b d) := by decide
    rw [hrearr, h1', h2', htel]

lemma chainCross_locally_const {W : ℕ → Plane} {L : ℕ} (hclosed : W L = W 0)
    {q : Plane} (hdisj : ∀ k < L, q ∉ closedSeg (W k) (W (k + 1))) :
    ∃ ε > 0, ∀ q' : Plane, |q'.1 - q.1| < ε → |q'.2 - q.2| < ε →
      chainCross W q' L = chainCross W q L := by
  obtain ⟨ε, hε, hloc⟩ := chainCross_near_telescoping W q L hdisj
  refine ⟨ε, hε, fun q' hx hy => ?_⟩
  have h := hloc q' hx hy
  rw [hclosed, Bool.xor_self, Bool.and_false] at h
  have hxor : ∀ a b : Bool, xor a b = false → a = b := by decide
  exact hxor _ _ h

/-- A locally constant `Bool`-valued function on `[0, 1]` is constant on `[0, 1]`. -/
private lemma bool_const_on_Icc (f : ℝ → Bool)
    (hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s : ℝ, |s - t| < δ → f s = f t) :
    f 0 = f 1 := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) t, f u = f 0}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun u hu => by
    have : u = 0 := le_antisymm hu.2 hu.1; rw [this]⟩
  have hbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  let c : ℝ := sSup S
  have hc0 : 0 ≤ c := le_csSup hbdd h0S
  have hc1 : c ≤ 1 := csSup_le ⟨0, h0S⟩ (fun t ht => ht.1.2)
  obtain ⟨δ, hδ, hδ_eq⟩ := hloc c ⟨hc0, hc1⟩
  have hfc : f c = f 0 := by
    obtain ⟨t, htS, htc⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self c hδ)
    have ht_le : t ≤ c := le_csSup hbdd htS
    have habs : |t - c| < δ := by rw [abs_lt]; constructor <;> linarith
    rw [← hδ_eq t habs]
    exact htS.2 t ⟨htS.1.1, le_rfl⟩
  have hc_eq : c = 1 := by
    by_contra hne
    have hlt : c < 1 := lt_of_le_of_ne hc1 hne
    let c' : ℝ := min 1 (c + δ / 2)
    have hc'S : c' ∈ S := by
      refine ⟨⟨le_trans hc0 (le_min hc1 (by linarith)), min_le_left _ _⟩, fun u hu => ?_⟩
      by_cases huc : u < c
      · obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ huc
        exact htS.2 u ⟨hu.1, hut.le⟩
      · push Not at huc
        have habs : |u - c| < δ := by
          rw [abs_lt]; constructor <;> linarith [hu.2, min_le_right (1 : ℝ) (c + δ / 2)]
        rw [hδ_eq u habs, hfc]
    have hle : c' ≤ c := le_csSup hbdd hc'S
    have hgt : c < c' := lt_min hlt (by linarith)
    linarith
  rw [← hc_eq, hfc]

lemma chainCross_eq_of_seg_disjoint {W : ℕ → Plane} {L : ℕ} (hclosed : W L = W 0)
    {p₁ p₂ : Plane} (hdisj : ∀ k < L, Disjoint (closedSeg p₁ p₂) (closedSeg (W k) (W (k + 1)))) :
    chainCross W p₁ L = chainCross W p₂ L := by
  let γ : ℝ → Plane := fun t => p₁ + t • (p₂ - p₁)
  have h0 : γ 0 = p₁ := by simp [γ]
  have h1 : γ 1 = p₂ := by simp [γ]
  have heq : chainCross W (γ 0) L = chainCross W (γ 1) L := by
    apply bool_const_on_Icc (fun t => chainCross W (γ t) L)
    intro t ht
    have hmem : γ t ∈ closedSeg p₁ p₂ := ⟨t, ht, rfl⟩
    obtain ⟨ε, hε, hloc⟩ := chainCross_locally_const hclosed
      (fun k hk h => Set.disjoint_left.mp (hdisj k hk) hmem h)
    let M : ℝ := |(p₂ - p₁).1| + |(p₂ - p₁).2| + 1
    have hM : 0 < M := by positivity
    refine ⟨ε / M, div_pos hε hM, fun s hs => ?_⟩
    apply hloc (γ s)
    · have hrew : (γ s).1 - (γ t).1 = (s - t) * (p₂ - p₁).1 := by simp [γ]; ring
      rw [hrew, abs_mul]
      have hle : |s - t| * |(p₂ - p₁).1| ≤ (ε / M) * |(p₂ - p₁).1| :=
        mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
      have hlt : (ε / M) * |(p₂ - p₁).1| < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
        dsimp only [M]; nlinarith [abs_nonneg (p₂ - p₁).1, abs_nonneg (p₂ - p₁).2]
      linarith
    · have hrew : (γ s).2 - (γ t).2 = (s - t) * (p₂ - p₁).2 := by simp [γ]; ring
      rw [hrew, abs_mul]
      have hle : |s - t| * |(p₂ - p₁).2| ≤ (ε / M) * |(p₂ - p₁).2| :=
        mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
      have hlt : (ε / M) * |(p₂ - p₁).2| < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
        dsimp only [M]; nlinarith [abs_nonneg (p₂ - p₁).1, abs_nonneg (p₂ - p₁).2]
      linarith
  rwa [h0, h1] at heq

lemma chainCross_eq_of_chain_disjoint {W : ℕ → Plane} {L : ℕ} (hclosed : W L = W 0)
    (U : ℕ → Plane) (M : ℕ)
    (hdisj : ∀ j < M, ∀ k < L,
      Disjoint (closedSeg (U j) (U (j + 1))) (closedSeg (W k) (W (k + 1)))) :
    chainCross W (U 0) L = chainCross W (U M) L := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [ih (fun j hj => hdisj j (Nat.lt_succ_of_lt hj))]
    exact chainCross_eq_of_seg_disjoint hclosed (hdisj M (Nat.lt_succ_self M))



/-! ### Section 3: Simple Closed Polygons and Lexicographic Extrema -/

/-- A simple closed polygon with `K ≥ 3` vertices (allowing collinear same-direction edges,
forbidding zero-length edges and backtracking). -/
structure SimplePoly (K : ℕ) [NeZero K] where
  hK : 3 ≤ K
  v : Fin K → Plane
  hstep : ∀ i : Fin K, v (i + 1) ≠ v i
  hno_back : ∀ (i : Fin K) (c : ℝ), 0 < c →
    v (i + 1 + 1) - v (i + 1) ≠ c • (v i - v (i + 1))
  hinter : ∀ i j : Fin K, i ≠ j →
    closedSeg (v i) (v (i + 1)) ∩ closedSeg (v j) (v (j + 1)) =
      if j = i + 1 then {v j}
      else if i = j + 1 then {v i}
      else ∅

namespace SimplePoly

variable {K : ℕ} [NeZero K]

/-- The `i`-th directed edge vector `v (i + 1) - v i`. -/
def edge (P : SimplePoly K) (i : Fin K) : Plane := P.v (i + 1) - P.v i

lemma edge_ne_zero (P : SimplePoly K) (i : Fin K) : P.edge i ≠ 0 :=
  sub_ne_zero.mpr (P.hstep i)

/-- Sum of signed exterior turning angles around the polygon. -/
noncomputable def turningSum (P : SimplePoly K) : ℝ :=
  ∑ i : Fin K, turnAngle (P.edge i) (P.edge (i + 1))

/-- Periodic vertex sequence `ℕ → Plane` for `chainCross`. -/
def seq (P : SimplePoly K) (k : ℕ) : Plane :=
  P.v (Fin.ofNat K k)

lemma seq_closed (P : SimplePoly K) : P.seq K = P.seq 0 := by
  simp [seq, Fin.ofNat]

lemma seq_of_lt (P : SimplePoly K) {k : ℕ} (hk : k < K) : P.seq k = P.v ⟨k, hk⟩ := by
  simp only [seq]; congr 1; apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt hk]

lemma seq_succ (P : SimplePoly K) (i : Fin K) : P.seq (i.val + 1) = P.v (i + 1) := by
  simp only [seq]; congr 1; apply Fin.ext; simp [Fin.ofNat, Fin.val_add]

/-- Every vertex of a `SimplePoly K` is distinct. -/
lemma injective_v (P : SimplePoly K) : Function.Injective P.v := by
  intro i j hij
  by_contra hne
  have hmem : P.v i ∈ closedSeg (P.v i) (P.v (i + 1)) ∩ closedSeg (P.v j) (P.v (j + 1)) :=
    ⟨left_mem_closedSeg _ _, hij ▸ left_mem_closedSeg _ _⟩
  rw [P.hinter i j hne] at hmem
  split_ifs at hmem with h1 h2
  · rw [h1] at hij; exact P.hstep i hij.symm
  · rw [h2] at hij; exact P.hstep j hij
  · exact hmem

/-- Lexicographic order on `Plane`: minimal `x`, breaking ties by minimal `y`. -/
def lexLe (p q : Plane) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Every `SimplePoly K` has a lexicographically minimal vertex `i₀`. -/
lemma exists_lexMin (P : SimplePoly K) : ∃ i₀ : Fin K, ∀ j : Fin K, lexLe (P.v i₀) (P.v j) := by
  classical
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨0, Finset.mem_univ _⟩
  let xMin := Finset.univ.inf' hne (fun i : Fin K ↦ (P.v i).1)
  let Sx := Finset.univ.filter (fun i : Fin K ↦ (P.v i).1 = xMin)
  have hSx_ne : Sx.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin K ↦ (P.v i).1)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_mem_eq_inf' hSx_ne (fun i : Fin K ↦ (P.v i).2)
  refine ⟨i₀, fun j ↦ ?_⟩
  have hx0 : (P.v i₀).1 = xMin := (Finset.mem_filter.mp hi₀S).2
  have hxj : xMin ≤ (P.v j).1 := Finset.inf'_le (fun i : Fin K ↦ (P.v i).1) (Finset.mem_univ j)
  rcases lt_or_eq_of_le hxj with hlt | heq
  · exact Or.inl (hx0.symm ▸ hlt)
  · right
    refine ⟨hx0.trans heq, ?_⟩
    have hjS : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
    rw [← hi₀_min]
    exact Finset.inf'_le (fun i : Fin K ↦ (P.v i).2) hjS

/-- At a lexicographically minimal vertex `i₀`, the incoming and outgoing edges are strictly
non-collinear (`det2 (P.edge (i₀ - 1)) (P.edge i₀) ≠ 0`). -/
lemma det2_ne_zero_of_lexMin (P : SimplePoly K) {i₀ : Fin K}
    (hmin : ∀ j : Fin K, lexLe (P.v i₀) (P.v j)) :
    det2 (P.edge (i₀ - 1)) (P.edge i₀) ≠ 0 := by
  intro hdet
  set a := P.v (i₀ - 1) - P.v i₀
  set b := P.v (i₀ + 1) - P.v i₀
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have h1 := P.injective_v h
    have h0 : (-1 : Fin K) = 0 := by simpa using congrArg (fun x ↦ x - i₀) h1
    have h1val : (1 : Fin K).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by have := P.hK; omega)]
    have hv := congrArg Fin.val h0
    rw [Fin.val_neg, h1val] at hv
    have := P.hK; simp [show K ≠ 1 by omega] at hv; omega
  have hb_ne : b ≠ 0 := P.edge_ne_zero i₀
  have hdet_ab : det2 a b = 0 := by
    have h1 : P.edge (i₀ - 1) = -a := by simp [edge, a]
    have h2 : P.edge i₀ = b := rfl
    rw [h1, h2] at hdet
    simp only [det2, Prod.fst_neg, Prod.snd_neg] at hdet ⊢; linarith
  have ha_pos : 0 < a.1 ∨ (a.1 = 0 ∧ 0 < a.2) := by
    rcases hmin (i₀ - 1) with h1 | ⟨h1, h2⟩
    · exact Or.inl (by simp [a]; linarith)
    · right; refine ⟨by simp [a]; linarith, ?_⟩
      by_contra hle; push Not at hle
      have hy : (P.v (i₀ - 1)).2 = (P.v i₀).2 := by simp [a] at hle; linarith
      exact ha_ne (sub_eq_zero.mpr (Prod.ext h1.symm hy))
  have hb_pos : 0 < b.1 ∨ (b.1 = 0 ∧ 0 < b.2) := by
    rcases hmin (i₀ + 1) with h1 | ⟨h1, h2⟩
    · exact Or.inl (by simp [b]; linarith)
    · right; refine ⟨by simp [b]; linarith, ?_⟩
      by_contra hle; push Not at hle
      have hy : (P.v (i₀ + 1)).2 = (P.v i₀).2 := by simp [b] at hle; linarith
      exact hb_ne (sub_eq_zero.mpr (Prod.ext h1.symm hy))
  have hback : ∃ c : ℝ, 0 < c ∧ b = c • a := by
    rcases ha_pos with ha1 | ⟨ha1, ha2⟩
    · rcases hb_pos with hb1 | ⟨hb1, hb2⟩
      · refine ⟨b.1 / a.1, div_pos hb1 ha1, Prod.ext ?_ ?_⟩
        · simp [smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt ha1)]
        · simp only [Prod.smul_snd, smul_eq_mul]
          simp only [det2] at hdet_ab
          have : b.1 * a.2 = a.1 * b.2 := by linarith
          field_simp [ne_of_gt ha1]; linarith
      · simp only [det2, hb1, mul_zero, sub_zero] at hdet_ab
        nlinarith
    · rcases hb_pos with hb1 | ⟨hb1, hb2⟩
      · simp only [det2, ha1, zero_mul, zero_sub, neg_eq_zero] at hdet_ab
        nlinarith
      · refine ⟨b.2 / a.2, div_pos hb2 ha2, Prod.ext ?_ ?_⟩
        · simp [ha1, hb1]
        · simp [smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt ha2)]
  obtain ⟨c, hc, hbc⟩ := hback
  have hnb := P.hno_back (i₀ - 1) c hc
  have h1 : (i₀ - 1) + 1 = i₀ := by abel
  rw [h1] at hnb
  exact hnb hbc

/-- Cyclic shift of a `SimplePoly K` by `s : Fin K`. -/
def shift (P : SimplePoly K) (s : Fin K) : SimplePoly K where
  hK := P.hK
  v := fun i ↦ P.v (i + s)
  hstep := fun i ↦ by
    have h1 : (i + 1) + s = (i + s) + 1 := by abel
    rw [h1]; exact P.hstep (i + s)
  hno_back := fun i c hc ↦ by
    have h1 : (i + 1) + s = (i + s) + 1 := by abel
    have h2 : (i + 1 + 1) + s = (i + s) + 1 + 1 := by abel
    rw [h1, h2]; exact P.hno_back (i + s) c hc
  hinter := fun i j hij ↦ by
    have hadd1 : ∀ x : Fin K, x + 1 + s = x + s + 1 := fun x ↦ by abel
    rw [hadd1 i, hadd1 j]
    have hne : i + s ≠ j + s := fun h ↦ hij (add_right_cancel h)
    rw [P.hinter (i + s) (j + s) hne]
    have hiff1 : (j + s = i + s + 1) ↔ (j = i + 1) := by
      constructor
      · intro h; exact add_right_cancel (h.trans (by abel))
      · intro h; rw [h]; abel
    have hiff2 : (i + s = j + s + 1) ↔ (i = j + 1) := by
      constructor
      · intro h; exact add_right_cancel (h.trans (by abel))
      · intro h; rw [h]; abel
    simp only [hiff1, hiff2]

lemma turningSum_shift (P : SimplePoly K) (s : Fin K) :
    (P.shift s).turningSum = P.turningSum := by
  unfold turningSum
  have hedge : ∀ i : Fin K, (P.shift s).edge i = P.edge (i + s) := fun i ↦ by
    simp only [edge, shift]; congr 2; abel
  simp_rw [hedge, show ∀ i : Fin K, i + 1 + s = (i + s) + 1 from fun i ↦ by abel]
  exact Equiv.sum_comp (Equiv.addRight s) (fun i ↦ turnAngle (P.edge i) (P.edge (i + 1)))

/-- Construct a `SimplePoly n` directly from any simple walk `s.IsSimpleWalk π` (`3 ≤ n`). -/
def ofStepList {n : ℕ} [NeZero n] (hn : 3 ≤ n) (s : StepList n) (π : Equiv.Perm (Fin n))
    (hsimp : s.IsSimpleWalk π) : SimplePoly n where
  hK := hn
  v := fun i ↦ s.waypoint π i.val
  hstep := fun i ↦ by
    have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hwp : s.waypoint π (i + 1).val = s.waypoint π i.val + s.steps (π i) := by
      by_cases hlt : i.val + 1 < n
      · have hv : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
        rw [hv]; exact s.waypoint_succ π i
      · have hlast : i.val + 1 = n := by omega
        have hv : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
        have hws := s.waypoint_succ π i; rw [hlast] at hws
        rw [hv, s.waypoint_zero, ← s.waypoint_self π]; exact hws
    rw [hwp]
    intro h
    have h0 : s.steps (π i) = 0 := by
      have := congrArg (fun x ↦ x - s.waypoint π i.val) h
      simpa using this
    exact s.nonzero (π i) h0
  hno_back := fun i c hc hback ↦ by
    have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hwp_step : ∀ j : Fin n, s.waypoint π (j + 1).val - s.waypoint π j.val = s.steps (π j) := by
      intro j
      by_cases hlt : j.val + 1 < n
      · have hv : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
        rw [hv, s.waypoint_succ π j, add_sub_cancel_left]
      · have hlast : j.val + 1 = n := by omega
        have hv : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
        have hws := s.waypoint_succ π j; rw [hlast] at hws
        rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
    rw [hwp_step (i + 1), ← neg_sub, hwp_step i] at hback
    have hopp : s.steps (π (i + 1)) = (-c) • s.steps (π i) := by
      rw [neg_smul, ← smul_neg]; exact hback
    have hrot : finRotate n i = i + 1 := finRotate_apply i
    exact s.not_isSimpleWalk_of_opposite_adj π i hc (by rw [hrot]; exact hopp) hsimp
  hinter := fun i j hij ↦ by
    have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hseg : ∀ k : Fin n, closedSeg (s.waypoint π k.val) (s.waypoint π (k + 1).val) =
        s.closedStepSeg π k := by
      intro k
      unfold StepList.closedStepSeg
      by_cases hlt : k.val + 1 < n
      · have hv : (k + 1).val = k.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
        rw [hv]
      · have hlast : k.val + 1 = n := by omega
        have hv : (k + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
        rw [hv, hlast, s.waypoint_zero, s.waypoint_self π]
    have hlt_case : ∀ a b : Fin n, a < b →
        closedSeg (s.waypoint π a.val) (s.waypoint π (a + 1).val) ∩
        closedSeg (s.waypoint π b.val) (s.waypoint π (b + 1).val) =
        if b = a + 1 then {s.waypoint π b.val}
        else if a = b + 1 then {s.waypoint π a.val}
        else ∅ := by
      intro a b hab
      rw [hseg a, hseg b, (s.isSimpleWalk_iff_closedStepSeg_inter hn π).mp hsimp a b hab]
      have hiff1 : (b.val = a.val + 1) ↔ (b = a + 1) := by
        constructor
        · intro h; apply Fin.ext; rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; exact h
        · intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, h1val] at hv
          by_cases hlt : a.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; exact hv
          · have : a.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hv; omega
      have hiff2 : (a.val = 0 ∧ b.val + 1 = n) ↔ (a = b + 1) := by
        constructor
        · rintro ⟨h1, h2⟩; apply Fin.ext; rw [Fin.val_add, h1val, h2, Nat.mod_self]; exact h1
        · intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, h1val] at hv
          by_cases hlt : b.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hbn : b.val + 1 = n := by omega
            rw [hbn, Nat.mod_self] at hv; exact ⟨hv, hbn⟩
      simp only [hiff1, hiff2]
      split_ifs with h1 h2
      · rfl
      · have ha0 : a.val = 0 := (hiff2.mpr h2).1
        rw [ha0, s.waypoint_zero]
      · rfl
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_case i j hlt
    · rw [Set.inter_comm, hlt_case j i hgt]
      by_cases h1 : i = j + 1
      · have hne2 : j ≠ i + 1 := by
          intro h2
          have h11 : (1 : Fin n) + 1 = 0 := by
            have := congrArg (fun x ↦ x - j) (h2.trans (by rw [h1]))
            simpa [show j + 1 + 1 - j = (1 : Fin n) + 1 by abel] using this.symm
          have hv := congrArg Fin.val h11
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hv; simp at hv
        simp only [ite_eq_left h1, ite_eq_right hne2]
      · simp only [ite_eq_right h1]

lemma turningSum_ofStepList {n : ℕ} [NeZero n] (hn : 3 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π) :
    (ofStepList hn s π hsimp).turningSum =
      ∑ i : Fin n, turnAngle (s.steps (π i)) (s.steps (π (i + 1))) := by
  have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  unfold turningSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hedge : ∀ j : Fin n, (ofStepList hn s π hsimp).edge j = s.steps (π j) := by
    intro j
    simp only [edge, ofStepList]
    by_cases hlt : j.val + 1 < n
    · have hv : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [hv, s.waypoint_succ π j, add_sub_cancel_left]
    · have hlast : j.val + 1 = n := by omega
      have hv : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      have hws := s.waypoint_succ π j; rw [hlast] at hws
      rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
  rw [hedge i, hedge (i + 1)]

end SimplePoly

end Rwd
