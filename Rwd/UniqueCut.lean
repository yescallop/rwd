/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.LowDepth

/-!
# Exposure-Free Unique-Cut Lemma

This module formalizes the exposure-free unique-cut lemma for closed planar step lists:
fixing a step label `u` and a cyclic order `r` of the remaining `m` labels (`2 ≤ m`), for each
prescribed sign of `det2 (s.steps u) (s.steps v)` at most one insertion of `u` yields a simple
polygon whose predecessor `z` and successor `v` satisfy `-z = a • u + b • v` with `a, b > 0`,
provided the cuts have distinct transverse coordinates.

The proof uses an elementary, general-position-free finite-segment ray-parity argument on the
periodic lift of the remaining cycle, requiring no Jordan Curve Theorem and no hull/exposure
selection, and derives the polygonal-block version (using actual individual flank steps) as a
direct corollary.
-/

@[expose] public section

namespace Rwd

/-! ### Finite-segment left-ray crossing parity -/

/-- Classical Boolean indicator for a proposition. -/
private noncomputable def bDec (P : Prop) : Bool :=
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
private noncomputable def segCross (p r q : Plane) : Bool :=
  bDec ((p.2 < q.2 ∧ q.2 ≤ r.2 ∧ det2 (r - p) (q - p) < 0) ∨
        (r.2 < q.2 ∧ q.2 ≤ p.2 ∧ det2 (p - r) (q - r) < 0))

private lemma segCross_comm (p r q : Plane) : segCross p r q = segCross r p q :=
  bDec_congr or_comm

private lemma segCross_of_y_eq {p r : Plane} (h : p.2 = r.2) (q : Plane) :
    segCross p r q = false := by
  apply bDec_eq_false
  rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> linarith

private lemma segCross_of_lt_x {p r q : Plane} (hp : q.1 < p.1) (hr : q.1 < r.1) :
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

private lemma segCross_vertical {a b : ℝ} {q : Plane} (hq : 0 < q.1) :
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
private noncomputable def chainCross (W : ℕ → Plane) (q : Plane) : ℕ → Bool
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

private lemma chainCross_locally_const {W : ℕ → Plane} {L : ℕ} (hclosed : W L = W 0)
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

private lemma chainCross_eq_of_seg_disjoint {W : ℕ → Plane} {L : ℕ} (hclosed : W L = W 0)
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

private lemma chainCross_eq_of_chain_disjoint {W : ℕ → Plane} {L : ℕ} (hclosed : W L = W 0)
    (U : ℕ → Plane) (M : ℕ)
    (hdisj : ∀ j < M, ∀ k < L,
      Disjoint (closedSeg (U j) (U (j + 1))) (closedSeg (W k) (W (k + 1)))) :
    chainCross W (U 0) L = chainCross W (U M) L := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [ih (fun j hj => hdisj j (Nat.lt_succ_of_lt hj))]
    exact chainCross_eq_of_seg_disjoint hclosed (hdisj M (Nat.lt_succ_self M))

/-! ### Right-half-plane polygonal arcs: interlacing and slope-forced contacts -/

/-- A segment `[(0, y₀), r]` with `r.1 > 0` does not cross the left ray from `(0, y) + t • d`
for sufficiently small `t > 0` whenever `y ≠ y₀` and `d.1 > 0`. -/
private lemma segCross_endpoint_axis_false {y₀ y : ℝ} {r d : Plane}
    (hr : 0 < r.1) (hd : 0 < d.1) (hy : y ≠ y₀) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ → segCross (0, y₀) r ((0, y) + t • d) = false := by
  have hnot : (0, y) ∉ closedSeg (0, y₀) r := by
    rintro ⟨s, _, heq⟩
    have hx : s * r.1 = 0 := by
      have := congrArg Prod.fst heq
      simpa using this
    have hs : s = 0 := (mul_eq_zero.mp hx).resolve_right hr.ne'
    have hy' : y₀ = y := by
      have := congrArg Prod.snd heq
      simpa [hs] using this
    exact hy hy'.symm
  obtain ⟨ε, hε, hloc⟩ := segCross_near_eq_xor hnot
  have h0 : segCross (0, y₀) r (0, y) = false := by
    apply bDec_eq_false
    rintro (⟨h1, h2, hdet⟩ | ⟨h1, h2, hdet⟩)
    · simp only [det2, Prod.fst_sub, Prod.snd_sub, sub_zero] at hdet
      have : 0 < r.1 * (y - y₀) := mul_pos hr (by linarith)
      linarith
    · simp only [det2, Prod.fst_sub, Prod.snd_sub, zero_sub] at hdet
      have : 0 < r.1 * (y₀ - y) := mul_pos hr (sub_pos.mpr (lt_of_le_of_ne h2 hy))
      linarith
  let M : ℝ := |d.1| + |d.2| + 1
  have hM : 0 < M := by positivity
  refine ⟨min (ε / M) (r.1 / d.1), lt_min (div_pos hε hM) (div_pos hr hd), fun t ht0 ht => ?_⟩
  have hte : t < ε / M := lt_of_lt_of_le ht (min_le_left _ _)
  have hx : |((0, y) + t • d).1 - (0, y).1| < ε := by
    have : ((0, y) + t • d).1 - (0, y).1 = t * d.1 := by simp
    rw [this, abs_mul, abs_of_pos ht0]
    have h1 : t * |d.1| ≤ (ε / M) * |d.1| := mul_le_mul_of_nonneg_right hte.le (abs_nonneg _)
    have h2 : (ε / M) * |d.1| < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
      dsimp only [M]; nlinarith [abs_nonneg d.1, abs_nonneg d.2]
    linarith
  have hy' : |((0, y) + t • d).2 - (0, y).2| < ε := by
    have : ((0, y) + t • d).2 - (0, y).2 = t * d.2 := by simp
    rw [this, abs_mul, abs_of_pos ht0]
    have h1 : t * |d.2| ≤ (ε / M) * |d.2| := mul_le_mul_of_nonneg_right hte.le (abs_nonneg _)
    have h2 : (ε / M) * |d.2| < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
      dsimp only [M]; nlinarith [abs_nonneg d.1, abs_nonneg d.2]
    linarith
  have hxor := hloc ((0, y) + t • d) hx hy'
  rw [h0, Bool.xor_false] at hxor
  have hfa1 : ¬ (((0 : ℝ), y₀).2 = ((0 : ℝ), y).2 ∧ ((0 : ℝ), y₀).1 < ((0 : ℝ), y).1) :=
    fun h => lt_irrefl _ h.2
  have hfa2 : ¬ (r.2 = ((0 : ℝ), y).2 ∧ r.1 < ((0 : ℝ), y).1) := fun h => by
    have : r.1 < 0 := h.2; linarith
  rw [bDec_eq_false hfa1, bDec_eq_false hfa2] at hxor
  simpa using hxor

/-- Close a right-half-plane arc `W 0, ..., W L` with the vertical axis segment `[W L, W 0]`. -/
private def closeArc (W : ℕ → Plane) (L : ℕ) (k : ℕ) : Plane :=
  if k ≤ L then W k else W 0

private lemma closeArc_closed (W : ℕ → Plane) (L : ℕ) :
    closeArc W L (L + 1) = closeArc W L 0 := by
  simp [closeArc]

private lemma chainCross_interior_false {W : ℕ → Plane} {L : ℕ}
    (hpos : ∀ k, 0 < k → k < L → 0 < (W k).1) (m : ℕ) (hm : m < L) :
    ∃ x₀ > 0, ∀ q : Plane, q.1 < x₀ →
      ∀ k, 1 ≤ k → k < m → segCross (W k) (W (k + 1)) q = false := by
  induction m with
  | zero => exact ⟨1, zero_lt_one, fun _ _ k hk1 hk0 => by omega⟩
  | succ m ih =>
    by_cases hm1 : 1 ≤ m
    · obtain ⟨x₁, hx₁, h1⟩ := ih (by omega)
      have hWm : 0 < (W m).1 := hpos m (by omega) (by omega)
      have hWm1 : 0 < (W (m + 1)).1 := hpos (m + 1) (by omega) (by omega)
      refine ⟨min x₁ (min (W m).1 (W (m + 1)).1), lt_min hx₁ (lt_min hWm hWm1),
        fun q hq k hk1 hkm => ?_⟩
      by_cases hkm' : k < m
      · exact h1 q (lt_of_lt_of_le hq (min_le_left _ _)) k hk1 hkm'
      · have hk_eq : k = m := by omega
        subst hk_eq
        have hq2 := lt_of_lt_of_le hq (min_le_right _ _)
        exact segCross_of_lt_x (lt_of_lt_of_le hq2 (min_le_left _ _))
          (lt_of_lt_of_le hq2 (min_le_right _ _))
    · exact ⟨1, zero_lt_one, fun _ _ k hk1 hkm => by omega⟩

private lemma chainCross_closeArc_eq {W : ℕ → Plane} {L : ℕ} (hL : 2 ≤ L) {q : Plane}
    (hint : ∀ k, 1 ≤ k → k < L - 1 → segCross (W k) (W (k + 1)) q = false) :
    chainCross (closeArc W L) q (L + 1) =
      xor (xor (segCross (W 0) (W 1) q) (segCross (W (L - 1)) (W L) q))
        (segCross (W L) (W 0) q) := by
  have hstep : ∀ m ≤ L, closeArc W L m = W m := fun m hm => by simp [closeArc, hm]
  have hL1 : closeArc W L (L + 1) = W 0 := by simp [closeArc]
  have hprefix : ∀ m, 1 ≤ m → m ≤ L - 1 →
      chainCross (closeArc W L) q m = segCross (W 0) (W 1) q := by
    intro m hm1 hmL
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp [chainCross, closeArc, show 1 ≤ L by omega]
      · have hih := ih (by omega) (by omega)
        simp only [chainCross, hih]
        rw [hstep m (by omega), hstep (m + 1) (by omega), hint m (by omega) (by omega),
          Bool.xor_false]
  have hL_step : chainCross (closeArc W L) q L =
      xor (segCross (W 0) (W 1) q) (segCross (W (L - 1)) (W L) q) := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, L = m + 1 := ⟨L - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hmeq : m = L - 1 := by omega
    conv_lhs => rw [hm]
    simp only [chainCross]
    rw [← hm, hmeq, hprefix (L - 1) (by omega) le_rfl, hstep (L - 1) (by omega), hstep L le_rfl]
  simp only [chainCross, hL_step, hstep L le_rfl, hL1]

private lemma arc_parity_near_axis {W : ℕ → Plane} {L : ℕ} {a b y : ℝ} {d : Plane}
    (hL : 2 ≤ L) (hW0 : W 0 = (0, a)) (hWL : W L = (0, b))
    (hpos : ∀ k, 0 < k → k < L → 0 < (W k).1)
    (hy_a : y ≠ a) (hy_b : y ≠ b) (hd : 0 < d.1) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ →
      chainCross (closeArc W L) ((0, y) + t • d) (L + 1) =
        bDec (min a b < y ∧ y < max a b) := by
  obtain ⟨x₀, hx₀, hint⟩ := chainCross_interior_false hpos (L - 1) (by omega)
  obtain ⟨t₁, ht₁, hseg0⟩ := segCross_endpoint_axis_false (hpos 1 (by omega) (by omega)) hd hy_a
  obtain ⟨t₂, ht₂, hsegL⟩ :=
    segCross_endpoint_axis_false (hpos (L - 1) (by omega) (by omega)) hd hy_b
  let gap : ℝ := min |y - a| |y - b|
  have hgap : 0 < gap := lt_min (abs_pos.mpr (sub_ne_zero.mpr hy_a))
    (abs_pos.mpr (sub_ne_zero.mpr hy_b))
  let ty : ℝ := gap / (|d.2| + 1)
  have hty : 0 < ty := div_pos hgap (by positivity)
  refine ⟨min (min t₁ t₂) (min (x₀ / d.1) ty),
    lt_min (lt_min ht₁ ht₂) (lt_min (div_pos hx₀ hd) hty), fun t ht0 ht => ?_⟩
  have ht1 : t < t₁ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht2 : t < t₂ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
  have htx : ((0, y) + t • d).1 < x₀ := by
    have hle : t < x₀ / d.1 := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add]
    exact (lt_div_iff₀ hd).mp hle
  have hty' : t < ty := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  have hq1 : 0 < ((0, y) + t • d).1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add]
    exact mul_pos ht0 hd
  rw [chainCross_closeArc_eq hL (fun k hk1 hkL => hint _ htx k hk1 hkL),
    hW0, hWL, hseg0 t ht0 ht1, segCross_comm (W (L - 1)) (0, b), hsegL t ht0 ht2,
    Bool.xor_false, Bool.false_xor, segCross_vertical hq1]
  apply bDec_congr
  have hdy : |t * d.2| < gap := by
    rw [abs_mul, abs_of_pos ht0]
    have h1 : t * |d.2| ≤ ty * |d.2| := mul_le_mul_of_nonneg_right hty'.le (abs_nonneg _)
    have h2 : ty * |d.2| < gap := by
      dsimp only [ty]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg d.2]
    linarith
  have hdya : |t * d.2| < |y - a| := lt_of_lt_of_le hdy (min_le_left _ _)
  have hdyb : |t * d.2| < |y - b| := lt_of_lt_of_le hdy (min_le_right _ _)
  have hya : a < y + t * d.2 ↔ a < y := by
    rcases lt_or_gt_of_ne hy_a with h | h
    · have habs : |y - a| = a - y := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hdya; have := (abs_lt.mp hdya).2
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · have habs : |y - a| = y - a := abs_of_pos (by linarith)
      rw [habs] at hdya; have := (abs_lt.mp hdya).1
      exact ⟨fun _ => h, fun _ => by linarith⟩
  have hyb : b < y + t * d.2 ↔ b < y := by
    rcases lt_or_gt_of_ne hy_b with h | h
    · have habs : |y - b| = b - y := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hdyb; have := (abs_lt.mp hdyb).2
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · have habs : |y - b| = y - b := abs_of_pos (by linarith)
      rw [habs] at hdyb; have := (abs_lt.mp hdyb).1
      exact ⟨fun _ => h, fun _ => by linarith⟩
  have hya_le : y + t * d.2 ≤ a ↔ y < a := by
    rcases lt_or_gt_of_ne hy_a with h | h
    · have habs : |y - a| = a - y := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hdya; have := (abs_lt.mp hdya).2
      exact ⟨fun _ => h, fun _ => by linarith⟩
    · have habs : |y - a| = y - a := abs_of_pos (by linarith)
      rw [habs] at hdya; have := (abs_lt.mp hdya).1
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hyb_le : y + t * d.2 ≤ b ↔ y < b := by
    rcases lt_or_gt_of_ne hy_b with h | h
    · have habs : |y - b| = b - y := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hdyb; have := (abs_lt.mp hdyb).2
      exact ⟨fun _ => h, fun _ => by linarith⟩
    · have habs : |y - b| = y - b := abs_of_pos (by linarith)
      rw [habs] at hdyb; have := (abs_lt.mp hdyb).1
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, hya, hyb_le]
  · rw [min_eq_right hba, max_eq_left hba, hyb, hya_le]

private lemma arc_parity_near_start_pos {W : ℕ → Plane} {L : ℕ} {a b : ℝ} {d : Plane}
    (hL : 2 ≤ L) (hW0 : W 0 = (0, a)) (hWL : W L = (0, b))
    (hpos : ∀ k, 0 < k → k < L → 0 < (W k).1)
    (hab : a < b) (hd : 0 < d.1) (hdet : 0 < det2 (W 1 - W 0) d) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ →
      chainCross (closeArc W L) ((0, a) + t • d) (L + 1) = true := by
  obtain ⟨x₀, hx₀, hint⟩ := chainCross_interior_false hpos (L - 1) (by omega)
  obtain ⟨t₂, ht₂, hsegL⟩ :=
    segCross_endpoint_axis_false (hpos (L - 1) (by omega) (by omega)) hd hab.ne
  have hW1x : 0 < (W 1).1 := hpos 1 (by omega) (by omega)
  let gap1 : ℝ := if (W 1).2 = a then 1 else |(W 1).2 - a|
  have hgap1 : 0 < gap1 := by
    dsimp only [gap1]
    split_ifs with h
    · exact zero_lt_one
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  let t₁ : ℝ := min (b - a) gap1 / (|d.2| + 1)
  have ht₁ : 0 < t₁ := div_pos (lt_min (by linarith) hgap1) (by positivity)
  refine ⟨min (min t₁ t₂) (x₀ / d.1), lt_min (lt_min ht₁ ht₂) (div_pos hx₀ hd),
    fun t ht0 ht => ?_⟩
  have ht1 : t < t₁ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht2 : t < t₂ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
  have htx : ((0, a) + t • d).1 < x₀ := by
    have hle : t < x₀ / d.1 := lt_of_lt_of_le ht (min_le_right _ _)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add]
    exact (lt_div_iff₀ hd).mp hle
  have hq1 : 0 < ((0, a) + t • d).1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add]
    exact mul_pos ht0 hd
  have hdy : |t * d.2| < min (b - a) gap1 := by
    rw [abs_mul, abs_of_pos ht0]
    have h1 : t * |d.2| ≤ t₁ * |d.2| := mul_le_mul_of_nonneg_right ht1.le (abs_nonneg _)
    have h2 : t₁ * |d.2| < min (b - a) gap1 := by
      dsimp only [t₁]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hposm : 0 < min (b - a) gap1 := lt_min (by linarith) hgap1
      nlinarith [abs_nonneg d.2]
    linarith
  have hdy_ba : |t * d.2| < b - a := lt_of_lt_of_le hdy (min_le_left _ _)
  have hdy_g1 : |t * d.2| < gap1 := lt_of_lt_of_le hdy (min_le_right _ _)
  rw [chainCross_closeArc_eq hL (fun k hk1 hkL => hint _ htx k hk1 hkL),
    hW0, hWL, segCross_comm (W (L - 1)) (0, b), hsegL t ht0 ht2,
    Bool.xor_false, segCross_vertical hq1]
  have hdet_t : 0 < det2 (W 1 - (0, a)) ((0, a) + t • d - (0, a)) := by
    rw [add_sub_cancel_left, det2_smul_right, ← hW0]
    exact mul_pos ht0 hdet
  have hdet_rev : det2 ((0, a) - W 1) ((0, a) + t • d - W 1) < 0 := by
    have heq : det2 ((0, a) - W 1) ((0, a) + t • d - W 1) =
        -det2 (W 1 - (0, a)) (t • d) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [heq, det2_smul_right, ← hW0]
    linarith [mul_pos ht0 hdet]
  by_cases hdy_pos : 0 < d.2
  · have hsc0 : segCross (0, a) (W 1) ((0, a) + t • d) = false := by
      apply bDec_eq_false
      rintro (⟨_, _, h⟩ | ⟨_, h2, _⟩)
      · linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
        linarith [mul_pos ht0 hdy_pos]
    have hscv : bDec (min a b < ((0, a) + t • d).2 ∧ ((0, a) + t • d).2 ≤ max a b) = true := by
      apply bDec_eq_true
      rw [min_eq_left hab.le, max_eq_right hab.le]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have := (abs_lt.mp hdy_ba).2
      exact ⟨by linarith [mul_pos ht0 hdy_pos], by linarith⟩
    rw [hsc0, hscv]; rfl
  · push Not at hdy_pos
    have hW1y : (W 1).2 < a := by
      rw [hW0] at hdet
      simp only [det2, Prod.fst_sub, Prod.snd_sub, sub_zero] at hdet
      nlinarith
    have hsc0 : segCross (0, a) (W 1) ((0, a) + t • d) = true := by
      apply bDec_eq_true
      refine Or.inr ⟨?_, ?_, hdet_rev⟩
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hgap_eq : gap1 = a - (W 1).2 := by
          dsimp only [gap1]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hW1y.ne), abs_of_neg (by linarith)]; ring
        rw [hgap_eq] at hdy_g1
        have := (abs_lt.mp hdy_g1).1
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith
    have hscv : bDec (min a b < ((0, a) + t • d).2 ∧ ((0, a) + t • d).2 ≤ max a b) = false := by
      apply bDec_eq_false
      rw [min_eq_left hab.le]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      intro h; nlinarith
    rw [hsc0, hscv]; rfl

private lemma arc_parity_near_start_neg {W : ℕ → Plane} {L : ℕ} {a b : ℝ} {d : Plane}
    (hL : 2 ≤ L) (hW0 : W 0 = (0, a)) (hWL : W L = (0, b))
    (hpos : ∀ k, 0 < k → k < L → 0 < (W k).1)
    (hba : b < a) (hd : 0 < d.1) (hdet : det2 (W 1 - W 0) d < 0) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ →
      chainCross (closeArc W L) ((0, a) + t • d) (L + 1) = true := by
  obtain ⟨x₀, hx₀, hint⟩ := chainCross_interior_false hpos (L - 1) (by omega)
  obtain ⟨t₂, ht₂, hsegL⟩ :=
    segCross_endpoint_axis_false (hpos (L - 1) (by omega) (by omega)) hd hba.ne'
  have hW1x : 0 < (W 1).1 := hpos 1 (by omega) (by omega)
  let gap1 : ℝ := if (W 1).2 = a then 1 else |(W 1).2 - a|
  have hgap1 : 0 < gap1 := by
    dsimp only [gap1]
    split_ifs with h
    · exact zero_lt_one
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  let t₁ : ℝ := min (a - b) gap1 / (|d.2| + 1)
  have ht₁ : 0 < t₁ := div_pos (lt_min (by linarith) hgap1) (by positivity)
  refine ⟨min (min t₁ t₂) (x₀ / d.1), lt_min (lt_min ht₁ ht₂) (div_pos hx₀ hd),
    fun t ht0 ht => ?_⟩
  have ht1 : t < t₁ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht2 : t < t₂ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
  have htx : ((0, a) + t • d).1 < x₀ := by
    have hle : t < x₀ / d.1 := lt_of_lt_of_le ht (min_le_right _ _)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add]
    exact (lt_div_iff₀ hd).mp hle
  have hq1 : 0 < ((0, a) + t • d).1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add]
    exact mul_pos ht0 hd
  have hdy : |t * d.2| < min (a - b) gap1 := by
    rw [abs_mul, abs_of_pos ht0]
    have h1 : t * |d.2| ≤ t₁ * |d.2| := mul_le_mul_of_nonneg_right ht1.le (abs_nonneg _)
    have h2 : t₁ * |d.2| < min (a - b) gap1 := by
      dsimp only [t₁]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hposm : 0 < min (a - b) gap1 := lt_min (by linarith) hgap1
      nlinarith [abs_nonneg d.2]
    linarith
  have hdy_ab : |t * d.2| < a - b := lt_of_lt_of_le hdy (min_le_left _ _)
  have hdy_g1 : |t * d.2| < gap1 := lt_of_lt_of_le hdy (min_le_right _ _)
  rw [chainCross_closeArc_eq hL (fun k hk1 hkL => hint _ htx k hk1 hkL),
    hW0, hWL, segCross_comm (W (L - 1)) (0, b), hsegL t ht0 ht2,
    Bool.xor_false, segCross_vertical hq1]
  have hdet_t : det2 (W 1 - (0, a)) ((0, a) + t • d - (0, a)) < 0 := by
    rw [add_sub_cancel_left, det2_smul_right, ← hW0]
    exact mul_neg_of_pos_of_neg ht0 hdet
  have hdet_rev : 0 < det2 ((0, a) - W 1) ((0, a) + t • d - W 1) := by
    have heq : det2 ((0, a) - W 1) ((0, a) + t • d - W 1) =
        -det2 (W 1 - (0, a)) (t • d) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [heq, det2_smul_right, ← hW0]
    linarith [mul_neg_of_pos_of_neg ht0 hdet]
  by_cases hdy_neg : d.2 ≤ 0
  · have hsc0 : segCross (0, a) (W 1) ((0, a) + t • d) = false := by
      apply bDec_eq_false
      rintro (⟨h1, _, _⟩ | ⟨_, _, h⟩)
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1
        nlinarith
      · linarith
    have hscv : bDec (min a b < ((0, a) + t • d).2 ∧ ((0, a) + t • d).2 ≤ max a b) = true := by
      apply bDec_eq_true
      rw [min_eq_right hba.le, max_eq_left hba.le]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have := (abs_lt.mp hdy_ab).1
      exact ⟨by linarith, by nlinarith⟩
    rw [hsc0, hscv]; rfl
  · push Not at hdy_neg
    have hW1y : a < (W 1).2 := by
      rw [hW0] at hdet
      simp only [det2, Prod.fst_sub, Prod.snd_sub, sub_zero] at hdet
      nlinarith
    have hsc0 : segCross (0, a) (W 1) ((0, a) + t • d) = true := by
      apply bDec_eq_true
      refine Or.inl ⟨?_, ?_, hdet_t⟩
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linarith [mul_pos ht0 hdy_neg]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hgap_eq : gap1 = (W 1).2 - a := by
          dsimp only [gap1]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hW1y.ne'), abs_of_pos (by linarith)]
        rw [hgap_eq] at hdy_g1
        have := (abs_lt.mp hdy_g1).2
        linarith
    have hscv : bDec (min a b < ((0, a) + t • d).2 ∧ ((0, a) + t • d).2 ≤ max a b) = false := by
      apply bDec_eq_false
      rw [max_eq_left hba.le]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      intro h; linarith [mul_pos ht0 hdy_neg]
    rw [hsc0, hscv]; rfl

private lemma closedSeg_subset_of_Icc {p r : Plane} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    closedSeg (p + t • (r - p)) r ⊆ closedSeg p r := by
  rintro x ⟨s, hs, rfl⟩
  refine ⟨t + s * (1 - t), ⟨by nlinarith [ht.1, ht.2, hs.1, hs.2],
    by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩, ?_⟩
  ext <;> simp <;> ring

private lemma closedSeg_subset_of_Icc_left {p r : Plane} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    closedSeg p (r + t • (p - r)) ⊆ closedSeg p r := by
  rintro x ⟨s, hs, rfl⟩
  refine ⟨s * (1 - t), ⟨by nlinarith [ht.1, ht.2, hs.1, hs.2],
    by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩, ?_⟩
  ext <;> simp <;> ring

private lemma closedSeg_pos_x {p r : Plane} (hp : 0 < p.1) (hr : 0 < r.1) :
    ∀ x ∈ closedSeg p r, 0 < x.1 := by
  rintro x ⟨t, ht, rfl⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
  have hrew : p.1 + t * (r.1 - p.1) = (1 - t) * p.1 + t * r.1 := by ring
  rw [hrew]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · have h1 : 0 ≤ (1 - t) * p.1 := mul_nonneg (by linarith [ht.2]) hp.le
    have h2 : 0 < t * r.1 := mul_pos ht0 hr
    linarith

/-- Core transfer lemma: if a right-half-plane arc `(U, M)` has opposite `closeArc W L`-parities
near its two ends `U 0` and `U M`, then `(U, M)` meets `(W, L)` at a point with strictly positive
`x`-coordinate. -/
private lemma rightArc_exists_pos_inter_of_parity {W U : ℕ → Plane} {L M : ℕ}
    {a b c d : ℝ}
    (hW0 : W 0 = (0, a)) (hWL : W L = (0, b))
    (hM : 2 ≤ M) (hU0 : U 0 = (0, c)) (hUM : U M = (0, d))
    (hUpos : ∀ j, 0 < j → j < M → 0 < (U j).1)
    (ht1 : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < 1 ∧
      chainCross (closeArc W L) (U 0 + t₁ • (U 1 - U 0)) (L + 1) = true)
    (ht2 : ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ < 1 ∧
      chainCross (closeArc W L) (U M + t₂ • (U (M - 1) - U M)) (L + 1) = false) :
    ∃ j < M, ∃ k < L, ∃ x : Plane,
      x ∈ closedSeg (U j) (U (j + 1)) ∧ x ∈ closedSeg (W k) (W (k + 1)) ∧ 0 < x.1 := by
  obtain ⟨t₁, ht1_pos, ht1_lt, hp1⟩ := ht1
  obtain ⟨t₂, ht2_pos, ht2_lt, hp2⟩ := ht2
  let p₁ : Plane := U 0 + t₁ • (U 1 - U 0)
  let p₂ : Plane := U M + t₂ • (U (M - 1) - U M)
  let U' : ℕ → Plane := fun j => if j = 0 then p₁ else if j = M then p₂ else U j
  have hp1_x : 0 < p₁.1 := by
    dsimp only [p₁]
    rw [hU0]; simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, zero_add, sub_zero]
    exact mul_pos ht1_pos (hUpos 1 (by omega) (by omega))
  have hp2_x : 0 < p₂.1 := by
    dsimp only [p₂]
    rw [hUM]; simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, zero_add, sub_zero]
    exact mul_pos ht2_pos (hUpos (M - 1) (by omega) (by omega))
  have hU'_x : ∀ j ≤ M, 0 < (U' j).1 := by
    intro j hj
    dsimp only [U']
    split_ifs with h0 hM'
    · exact hp1_x
    · exact hp2_x
    · exact hUpos j (by omega) (by omega)
  have hU'_sub : ∀ j < M, closedSeg (U' j) (U' (j + 1)) ⊆ closedSeg (U j) (U (j + 1)) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have h1ne : (1 : ℕ) ≠ M := by omega
      simp only [U', ↓reduceIte, h1ne]
      exact closedSeg_subset_of_Icc ⟨ht1_pos.le, ht1_lt.le⟩
    · by_cases hjM : j + 1 = M
      · have hjeq : M - 1 = j := by omega
        simp only [U', hj0, ↓reduceIte, show j ≠ M by omega, hjM, show M ≠ 0 by omega]
        have hp2_eq : p₂ = U (j + 1) + t₂ • (U j - U (j + 1)) := by
          dsimp only [p₂]; rw [hjM, hjeq]
        rw [hp2_eq, ← hjM]
        exact closedSeg_subset_of_Icc_left ⟨ht2_pos.le, ht2_lt.le⟩
      · simp only [U', hj0, ↓reduceIte, show j ≠ M by omega, show j + 1 ≠ 0 by omega, hjM]
        exact Set.Subset.rfl
  by_contra hno
  push Not at hno
  have hdisj : ∀ j < M, ∀ k < L + 1,
      Disjoint (closedSeg (U' j) (U' (j + 1)))
        (closedSeg (closeArc W L k) (closeArc W L (k + 1))) := by
    intro j hj k hk
    rw [Set.disjoint_left]
    intro x hxU hxW
    have hx_pos : 0 < x.1 :=
      closedSeg_pos_x (hU'_x j (by omega)) (hU'_x (j + 1) (by omega)) x hxU
    by_cases hkL : k < L
    · have hW1 : closeArc W L k = W k := by simp [closeArc, hkL.le]
      have hW2 : closeArc W L (k + 1) = W (k + 1) := by simp [closeArc, hkL]
      rw [hW1, hW2] at hxW
      exact (hno j hj k hkL x (hU'_sub j hj hxU) hxW).not_gt hx_pos
    · have hk_eq : k = L := by omega
      rw [hk_eq] at hxW
      have hW1 : closeArc W L L = (0, b) := by simp [closeArc, hWL]
      have hW2 : closeArc W L (L + 1) = (0, a) := by simp [closeArc, hW0]
      rw [hW1, hW2] at hxW
      rcases hxW with ⟨s, _, rfl⟩
      simp at hx_pos
  have heq := chainCross_eq_of_chain_disjoint (closeArc_closed W L) U' M hdisj
  have hU'0 : U' 0 = p₁ := by simp [U']
  have hU'M : U' M = p₂ := by simp [U', show M ≠ 0 by omega]
  rw [hU'0, hU'M, hp1, hp2] at heq
  exact Bool.noConfusion heq

/-- Claim A: if two right-half-plane arcs `(W, L)` (endpoints `a, b`) and `(U, M)` (endpoints
`c, d`) are disjoint, with `c` strictly between `a` and `b` and `d ∉ {a, b}`, then `d` also lies
strictly between `a` and `b`. -/
private lemma rightArc_end_between_of_disjoint {W U : ℕ → Plane} {L M : ℕ} {a b c d : ℝ}
    (hL : 2 ≤ L) (hW0 : W 0 = (0, a)) (hWL : W L = (0, b))
    (hWpos : ∀ k, 0 < k → k < L → 0 < (W k).1)
    (hM : 2 ≤ M) (hU0 : U 0 = (0, c)) (hUM : U M = (0, d))
    (hUpos : ∀ j, 0 < j → j < M → 0 < (U j).1)
    (hdisj : ∀ j < M, ∀ k < L,
      Disjoint (closedSeg (U j) (U (j + 1))) (closedSeg (W k) (W (k + 1))))
    (hc : min a b < c ∧ c < max a b) (hd_a : d ≠ a) (hd_b : d ≠ b) :
    min a b < d ∧ d < max a b := by
  by_contra hnot
  have hc_a : c ≠ a := by
    intro h; subst h
    rcases le_total c b with hcb | hbc
    · rw [min_eq_left hcb] at hc; exact lt_irrefl _ hc.1
    · rw [max_eq_left hbc] at hc; exact lt_irrefl _ hc.2
  have hc_b : c ≠ b := by
    intro h; subst h
    rcases le_total a c with hac | hca
    · rw [max_eq_right hac] at hc; exact lt_irrefl _ hc.2
    · rw [min_eq_right hca] at hc; exact lt_irrefl _ hc.1
  have hd1 : 0 < (U 1 - U 0).1 := by
    rw [hU0]; simp [hUpos 1 (by omega) (by omega)]
  have hd2 : 0 < (U (M - 1) - U M).1 := by
    rw [hUM]; simp [hUpos (M - 1) (by omega) (by omega)]
  obtain ⟨t₁₀, ht₁₀, hp₁⟩ := arc_parity_near_axis hL hW0 hWL hWpos hc_a hc_b hd1
  obtain ⟨t₂₀, ht₂₀, hp₂⟩ := arc_parity_near_axis hL hW0 hWL hWpos hd_a hd_b hd2
  obtain ⟨j, hj, k, hk, x, hxU, hxW, _⟩ := rightArc_exists_pos_inter_of_parity hW0 hWL hM hU0 hUM
    hUpos
    ⟨min (t₁₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), by
        have h := hp₁ (min (t₁₀ / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        rw [← hU0] at h
        rw [h, bDec_eq_true hc]⟩
    ⟨min (t₂₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), by
        have h := hp₂ (min (t₂₀ / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        rw [← hUM] at h
        rw [h, bDec_eq_false hnot]⟩
  exact Set.disjoint_left.mp (hdisj j hj k hk) hxU hxW

/-- Claim B (positive return): if `(W, L)` runs from `(0, 0)` to `(0, b)` with `0 < b`, and
`(U, M)` runs from `(0, 0)` to `(0, d)` with `d ∉ [0, b]` and steeper initial slope
`0 < det2 (W 1) (U 1)`, then `(U, M)` and `(W, L)` intersect at a point with `x > 0`. -/
private lemma rightArc_exists_pos_inter_of_pos_slope {W U : ℕ → Plane} {L M : ℕ} {b d : ℝ}
    (hL : 2 ≤ L) (hW0 : W 0 = (0, 0)) (hWL : W L = (0, b))
    (hWpos : ∀ k, 0 < k → k < L → 0 < (W k).1)
    (hM : 2 ≤ M) (hU0 : U 0 = (0, 0)) (hUM : U M = (0, d))
    (hUpos : ∀ j, 0 < j → j < M → 0 < (U j).1)
    (hb : 0 < b) (hdet : 0 < det2 (W 1) (U 1)) (hd : d < 0 ∨ b < d) :
    ∃ j < M, ∃ k < L, ∃ x : Plane,
      x ∈ closedSeg (U j) (U (j + 1)) ∧ x ∈ closedSeg (W k) (W (k + 1)) ∧ 0 < x.1 := by
  have hd1 : 0 < (U 1 - U 0).1 := by rw [hU0]; simp [hUpos 1 (by omega) (by omega)]
  have hd2 : 0 < (U (M - 1) - U M).1 := by rw [hUM]; simp [hUpos (M - 1) (by omega) (by omega)]
  have hdet' : 0 < det2 (W 1 - W 0) (U 1 - U 0) := by
    have h0 : (0 : Plane) = (0, 0) := rfl
    rw [hW0, hU0, ← h0, sub_zero, sub_zero]
    exact hdet
  have hd0 : d ≠ 0 := by rcases hd with h | h <;> linarith
  have hdb : d ≠ b := by rcases hd with h | h <;> linarith
  have hnot : ¬ (min 0 b < d ∧ d < max 0 b) := by
    rw [min_eq_left hb.le, max_eq_right hb.le]
    rintro ⟨h1, h2⟩; rcases hd with h | h <;> linarith
  obtain ⟨t₁₀, ht₁₀, hp₁⟩ := arc_parity_near_start_pos hL hW0 hWL hWpos hb hd1 hdet'
  obtain ⟨t₂₀, ht₂₀, hp₂⟩ := arc_parity_near_axis hL hW0 hWL hWpos hd0 hdb hd2
  exact rightArc_exists_pos_inter_of_parity hW0 hWL hM hU0 hUM hUpos
    ⟨min (t₁₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), by
        have h := hp₁ (min (t₁₀ / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        rwa [← hU0] at h⟩
    ⟨min (t₂₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), by
        have h := hp₂ (min (t₂₀ / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        rw [← hUM] at h
        rw [h, bDec_eq_false hnot]⟩

/-- Claim B (negative return): if `(W, L)` runs from `(0, 0)` to `(0, b)` with `b < 0`, and
`(U, M)` runs from `(0, 0)` to `(0, d)` with `d ∉ [b, 0]` and smaller initial slope
`det2 (W 1) (U 1) < 0`, then `(U, M)` and `(W, L)` intersect at a point with `x > 0`. -/
private lemma rightArc_exists_pos_inter_of_neg_slope {W U : ℕ → Plane} {L M : ℕ} {b d : ℝ}
    (hL : 2 ≤ L) (hW0 : W 0 = (0, 0)) (hWL : W L = (0, b))
    (hWpos : ∀ k, 0 < k → k < L → 0 < (W k).1)
    (hM : 2 ≤ M) (hU0 : U 0 = (0, 0)) (hUM : U M = (0, d))
    (hUpos : ∀ j, 0 < j → j < M → 0 < (U j).1)
    (hb : b < 0) (hdet : det2 (W 1) (U 1) < 0) (hd : d < b ∨ 0 < d) :
    ∃ j < M, ∃ k < L, ∃ x : Plane,
      x ∈ closedSeg (U j) (U (j + 1)) ∧ x ∈ closedSeg (W k) (W (k + 1)) ∧ 0 < x.1 := by
  have hd1 : 0 < (U 1 - U 0).1 := by rw [hU0]; simp [hUpos 1 (by omega) (by omega)]
  have hd2 : 0 < (U (M - 1) - U M).1 := by rw [hUM]; simp [hUpos (M - 1) (by omega) (by omega)]
  have hdet' : det2 (W 1 - W 0) (U 1 - U 0) < 0 := by
    have h0 : (0 : Plane) = (0, 0) := rfl
    rw [hW0, hU0, ← h0, sub_zero, sub_zero]
    exact hdet
  have hd0 : d ≠ 0 := by rcases hd with h | h <;> linarith
  have hdb : d ≠ b := by rcases hd with h | h <;> linarith
  have hnot : ¬ (min 0 b < d ∧ d < max 0 b) := by
    rw [min_eq_right hb.le, max_eq_left hb.le]
    rintro ⟨h1, h2⟩; rcases hd with h | h <;> linarith
  obtain ⟨t₁₀, ht₁₀, hp₁⟩ := arc_parity_near_start_neg hL hW0 hWL hWpos hb hd1 hdet'
  obtain ⟨t₂₀, ht₂₀, hp₂⟩ := arc_parity_near_axis hL hW0 hWL hWpos hd0 hdb hd2
  exact rightArc_exists_pos_inter_of_parity hW0 hWL hM hU0 hUM hUpos
    ⟨min (t₁₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), by
        have h := hp₁ (min (t₁₀ / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        rwa [← hU0] at h⟩
    ⟨min (t₂₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), by
        have h := hp₂ (min (t₂₀ / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        rw [← hUM] at h
        rw [h, bDec_eq_false hnot]⟩

/-! ### Insertion permutations, cone condition, and general position -/

/-- `-z` lies in the open positive cone generated by `u` and `v`: `-z = a • u + b • v` for some
`a > 0` and `b > 0`. -/
def InOpenCone (z u v : Plane) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ -z = a • u + b • v

lemma inOpenCone_mapLinear (A : Plane ≃ₗ[ℝ] Plane) {z u v : Plane} (h : InOpenCone z u v) :
    InOpenCone (A z) (A u) (A v) := by
  obtain ⟨a, b, ha, hb, heq⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← map_neg, heq, map_add, map_smul, map_smul]

/-- Insert the distinguished label `u` at cut position `k : Fin m` in the fixed cyclic order
`r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}` of the remaining `m` labels. In the resulting permutation,
step `0` is `u`, step `1` (the successor `v`) is `(r k).val`, and step `m` (the predecessor `z`)
is `(r (k - 1)).val`. -/
def insertStepPerm {m : ℕ} [NeZero m] (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases u (fun j => (r (k + j)).val)
  invFun i :=
    if h : i = u then 0 else (r.symm ⟨i, h⟩ - k).succ
  left_inv i := by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      have hne : (r (k + j)).val ≠ u := (r (k + j)).property
      simp [hne]
  right_inv i := by
    by_cases h : i = u
    · simp [h]
    · simp [h]

@[simp]
lemma insertStepPerm_zero {m : ℕ} [NeZero m] (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) :
    insertStepPerm u r k 0 = u := rfl

@[simp]
lemma insertStepPerm_succ {m : ℕ} [NeZero m] (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k j : Fin m) :
    insertStepPerm u r k j.succ = (r (k + j)).val := rfl

/-- Cyclic shift of the remaining-label ordering `r` starting at `k`. -/
private def shiftRem {m : ℕ} [NeZero m] {u : Fin (m + 1)}
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) :
    Fin m ≃ {i : Fin (m + 1) // i ≠ u} :=
  (Equiv.addLeft k).trans r

private lemma insertStepPerm_shiftRem {m : ℕ} [NeZero m] (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k j : Fin m) :
    insertStepPerm u (shiftRem r k) j = insertStepPerm u r (k + j) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro l
    simp [insertStepPerm, shiftRem, add_assoc]

namespace StepList

/-- Prefix sum of the first `k` steps of the remaining-label ordering `r`. -/
def remPrefix {m : ℕ} (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : ℕ) : Plane :=
  ∑ j : Fin m with j.val < k, s.steps (r j).val

@[simp]
lemma remPrefix_zero {m : ℕ} (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) :
    s.remPrefix u r 0 = 0 := by
  simp [remPrefix]

lemma remPrefix_succ {m : ℕ} (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (j : Fin m) :
    s.remPrefix u r (j.val + 1) = s.remPrefix u r j.val + s.steps (r j).val := by
  unfold remPrefix
  have hfilter :
      (Finset.univ.filter fun i : Fin m => i.val < j.val + 1) =
        insert j (Finset.univ.filter fun i : Fin m => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

lemma remPrefix_self {m : ℕ} (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) :
    s.remPrefix u r m = -s.steps u := by
  unfold remPrefix
  have hfilter : (Finset.univ.filter fun j : Fin m => j.val < m) = Finset.univ := by
    ext j; simp
  rw [hfilter]
  have hsum : ∑ j : Fin m, s.steps (r j).val =
      ∑ x : {i : Fin (m + 1) // i ≠ u}, s.steps x.val :=
    Equiv.sum_comp r (fun x : {i : Fin (m + 1) // i ≠ u} => s.steps x.val)
  rw [hsum]
  have hsub : ∑ x : {i : Fin (m + 1) // i ≠ u}, s.steps x.val =
      ∑ i ∈ Finset.univ.erase u, s.steps i := by
    rw [← Finset.sum_subtype (Finset.univ.erase u) (by simp) (fun i => s.steps i)]
  rw [hsub]
  have htot := s.sum_eq_zero
  rw [← Finset.add_sum_erase Finset.univ s.steps (Finset.mem_univ u)] at htot
  exact eq_neg_of_add_eq_zero_right htot

lemma remPrefix_mapLinear {m : ℕ} (s : StepList (m + 1)) (A : Plane ≃ₗ[ℝ] Plane)
    (u : Fin (m + 1)) (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : ℕ) :
    (s.mapLinear A).remPrefix u r k = A (s.remPrefix u r k) := by
  unfold remPrefix
  rw [map_sum]
  rfl

/-- General-position condition relative to a distinguished step `u`: no nonempty proper subset `A`
of the remaining labels has sum collinear with `s.steps u`. This respects the proper-union
qualification `insert u A ≠ Finset.univ` and follows immediately from `IsGeneralPosition`. -/
def HasDistinctCutAbscissas {n : ℕ} (s : StepList n) (u : Fin n) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → u ∉ A → insert u A ≠ Finset.univ →
    det2 (s.steps u) (∑ i ∈ A, s.steps i) ≠ 0

lemma IsGeneralPosition.hasDistinctCutAbscissas {n : ℕ} {s : StepList n}
    (hgp : s.IsGeneralPosition) (u : Fin n) : s.HasDistinctCutAbscissas u := by
  intro A hAne huA hAu
  have hdisj : Disjoint ({u} : Finset (Fin n)) A := Finset.disjoint_singleton_left.mpr huA
  have hunion : ({u} : Finset (Fin n)) ∪ A ≠ Finset.univ := by
    simpa [Finset.singleton_union] using hAu
  have h := hgp.2 {u} A hdisj (Finset.singleton_nonempty u) hAne hunion
  simpa using h

lemma hasDistinctCutAbscissas_remPrefix_ne {m : ℕ} {s : StepList (m + 1)} {u : Fin (m + 1)}
    (hgp : s.HasDistinctCutAbscissas u) (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    {k₁ k₂ : Fin m} (hne : k₁ ≠ k₂) :
    det2 (s.steps u) (s.remPrefix u r k₁.val) ≠ det2 (s.steps u) (s.remPrefix u r k₂.val) := by
  have hlt_case : ∀ a b : Fin m, a.val < b.val →
      det2 (s.steps u) (s.remPrefix u r a.val) ≠ det2 (s.steps u) (s.remPrefix u r b.val) := by
    intro a b hab heq
    let J : Finset (Fin m) := Finset.univ.filter fun j => a.val ≤ j.val ∧ j.val < b.val
    let A : Finset (Fin (m + 1)) := J.image (fun j => (r j).val)
    have hAne : A.Nonempty := ⟨(r a).val, Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩, rfl⟩⟩
    have huA : u ∉ A := by
      rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact (r j).property hj
    have hAu : insert u A ≠ Finset.univ := by
      intro htot
      have hmem : (r b).val ∈ insert u A := htot ▸ Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with hbu | hmemA
      · exact (r b).property hbu
      · rcases Finset.mem_image.mp hmemA with ⟨j, hjJ, hj⟩
        have hjb : j = b := r.injective (Subtype.ext hj)
        have := (Finset.mem_filter.mp hjJ).2.2
        omega
    have hsumA : ∑ i ∈ A, s.steps i = s.remPrefix u r b.val - s.remPrefix u r a.val := by
      have hinj : Set.InjOn (fun j : Fin m => (r j).val) (J : Set (Fin m)) := fun x _ y _ h =>
        r.injective (Subtype.ext h)
      rw [Finset.sum_image hinj]
      unfold remPrefix
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin m => j.val < a.val) J := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2.1
        omega
      have hunion : (Finset.univ.filter fun j : Fin m => j.val < a.val) ∪ J =
          Finset.univ.filter fun j : Fin m => j.val < b.val := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, J]
        omega
      have hadd := Finset.sum_union hdisj (f := fun j : Fin m => s.steps (r j).val)
      rw [hunion] at hadd
      exact eq_sub_of_add_eq' hadd.symm
    have h0 : det2 (s.steps u) (∑ i ∈ A, s.steps i) = 0 := by
      rw [hsumA, det2_sub_right, sub_eq_zero, heq]
    exact hgp A hAne huA hAu h0
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hlt_case k₁ k₂ hlt
  · exact (hlt_case k₂ k₁ hgt).symm

/-- A cut `k : Fin m` is a *good positive-sign cut* if inserting `u` at `k` gives a simple polygon
with `det2 (s.steps u) (s.steps v) > 0` and `-z ∈ cone°(u, v)`, where `z = r (k - 1)` and
`v = r k`. -/
def IsGoodPosCut {m : ℕ} [NeZero m] (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) : Prop :=
  s.IsSimpleWalk (insertStepPerm u r k) ∧
  0 < det2 (s.steps u) (s.steps (r k).val) ∧
  InOpenCone (s.steps (r (k - 1)).val) (s.steps u) (s.steps (r k).val)

/-- A cut `k : Fin m` is a *good negative-sign cut* if inserting `u` at `k` gives a simple polygon
with `det2 (s.steps u) (s.steps v) < 0` and `-z ∈ cone°(u, v)`. -/
def IsGoodNegCut {m : ℕ} [NeZero m] (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) : Prop :=
  s.IsSimpleWalk (insertStepPerm u r k) ∧
  det2 (s.steps u) (s.steps (r k).val) < 0 ∧
  InOpenCone (s.steps (r (k - 1)).val) (s.steps u) (s.steps (r k).val)

/-- A cut `k : Fin m` is a *good cut* (of either sign) if inserting `u` at `k` gives a simple
polygon with `-z ∈ cone°(u, v)`. -/
def IsGoodCut {m : ℕ} [NeZero m] (s : StepList (m + 1)) (u : Fin (m + 1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) : Prop :=
  s.IsSimpleWalk (insertStepPerm u r k) ∧
  InOpenCone (s.steps (r (k - 1)).val) (s.steps u) (s.steps (r k).val)

/-! ### Coordinate normalization and periodic-lift walk identities -/

/-- Orientation-preserving `GL₂(ℝ)` map sending `u ≠ 0` to `(0, -1)` and `p` to first coordinate
`det2 u p`. -/
private noncomputable def normalizeU (u : Plane) (hu : u ≠ 0) : Plane ≃ₗ[ℝ] Plane :=
  let D : ℝ := u.1 ^ 2 + u.2 ^ 2
  have hD : D ≠ 0 := fun h0 =>
    hu (Prod.ext (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2])
      (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2]))
  { toFun := fun p => (det2 u p, -(u.1 * p.1 + u.2 * p.2) / D)
    invFun := fun q => ((-u.2 * q.1 - u.1 * D * q.2) / D, (u.1 * q.1 - u.2 * D * q.2) / D)
    map_add' := fun p q => by
      ext
      · simp [det2]; ring
      · simp only [Prod.fst_add, Prod.snd_add]; ring
    map_smul' := fun c p => by
      ext
      · simp [det2]; ring
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    left_inv := fun p => by
      ext
      · simp only [det2]
        field_simp [hD]
        dsimp only [D]; ring
      · simp only [det2]
        field_simp [hD]
        dsimp only [D]; ring
    right_inv := fun q => by
      ext
      · simp only [det2]
        field_simp [hD]
        dsimp only [D]; ring
      · field_simp [hD]
        dsimp only [D]; ring }

private lemma normalizeU_fst (u : Plane) (hu : u ≠ 0) (p : Plane) :
    (normalizeU u hu p).1 = det2 u p := rfl

private lemma normalizeU_self (u : Plane) (hu : u ≠ 0) :
    normalizeU u hu u = (0, -1) := by
  have hD : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := fun h0 =>
    hu (Prod.ext (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2])
      (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2]))
  ext
  · simp [normalizeU]
  · simp only [normalizeU, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    field_simp [hD]

private lemma det2_normalizeU (u : Plane) (hu : u ≠ 0) (p q : Plane) :
    det2 (normalizeU u hu p) (normalizeU u hu q) = det2 p q := by
  have hD : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := fun h0 =>
    hu (Prod.ext (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2])
      (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2]))
  simp only [normalizeU, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, det2]
  field_simp [hD]
  ring

private lemma waypoint_insertStepPerm_zero {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) {j : ℕ} (hj : j ≤ m) :
    s.waypoint (insertStepPerm u r 0) (j + 1) = s.steps u + s.remPrefix u r j := by
  induction j with
  | zero =>
    have h0 := s.waypoint_succ (insertStepPerm u r 0) 0
    simpa [waypoint_zero, insertStepPerm_zero] using h0
  | succ j ih =>
    have hlt : j < m := by omega
    have h1 := s.waypoint_succ (insertStepPerm u r 0) ⟨j + 1, by omega⟩
    have h2 := s.remPrefix_succ u r ⟨j, hlt⟩
    have hstep : insertStepPerm u r 0 ⟨j + 1, by omega⟩ = (r ⟨j, hlt⟩).val := by
      have : (⟨j + 1, by omega⟩ : Fin (m + 1)) = (⟨j, hlt⟩ : Fin m).succ := rfl
      rw [this, insertStepPerm_succ, zero_add]
    rw [h1, ih (by omega), hstep, h2, add_assoc]

private lemma waypoint_insertStepPerm_shift {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) {j : ℕ}
    (hj : j ≤ m) :
    s.waypoint (insertStepPerm u r k) (j + 1) =
      if j + k.val ≤ m then
        s.steps u + s.remPrefix u r (k.val + j) - s.remPrefix u r k.val
      else
        s.remPrefix u r (k.val + j - m) - s.remPrefix u r k.val := by
  induction j with
  | zero =>
    have hk : 0 + k.val ≤ m := by omega
    simp only [hk, ↓reduceIte, add_zero, add_sub_cancel_right]
    have h0 := s.waypoint_succ (insertStepPerm u r k) 0
    simpa [waypoint_zero, insertStepPerm_zero] using h0
  | succ j ih =>
    have hlt : j < m := by omega
    have hstep : insertStepPerm u r k ⟨j + 1, by omega⟩ = (r (k + ⟨j, hlt⟩)).val := by
      have : (⟨j + 1, by omega⟩ : Fin (m + 1)) = (⟨j, hlt⟩ : Fin m).succ := rfl
      rw [this, insertStepPerm_succ]
    rw [s.waypoint_succ (insertStepPerm u r k) ⟨j + 1, by omega⟩, ih (by omega), hstep]
    by_cases h1 : j + 1 + k.val ≤ m
    · have h0 : j + k.val ≤ m := by omega
      have hadd_val : (k + ⟨j, hlt⟩).val = k.val + j := by
        rw [Fin.val_add]; change (k.val + j) % m = k.val + j; exact Nat.mod_eq_of_lt (by omega)
      have hr_eq : (r (k + ⟨j, hlt⟩)).val = (r ⟨k.val + j, by omega⟩).val :=
        congrArg (fun x => (r x).val) (Fin.ext hadd_val)
      simp only [h1, h0, ↓reduceIte]
      rw [hr_eq, show k.val + (j + 1) = (k.val + j) + 1 by omega,
        s.remPrefix_succ u r ⟨k.val + j, by omega⟩]
      abel
    · by_cases h0 : j + k.val < m
      · exfalso; omega
      · by_cases heq : j + k.val = m
        · have hle : j + k.val ≤ m := heq.le
          have hadd_val : (k + ⟨j, hlt⟩).val = 0 := by
            rw [Fin.val_add]; simp only [show k.val + j = m by omega, Nat.mod_self]
          have hr_eq : (r (k + ⟨j, hlt⟩)).val = (r ⟨0, by omega⟩).val :=
            congrArg (fun x => (r x).val) (Fin.ext hadd_val)
          simp only [h1, hle, ↓reduceIte]
          rw [hr_eq, show k.val + j = m by omega, s.remPrefix_self,
            show k.val + (j + 1) - m = 1 by omega,
            s.remPrefix_succ u r ⟨0, by omega⟩, s.remPrefix_zero]
          abel
        · have hgt : ¬ (j + k.val ≤ m) := by omega
          have hadd_val : (k + ⟨j, hlt⟩).val = k.val + j - m := by
            rw [Fin.val_add]
            have hm_le : m ≤ k.val + j := by omega
            have hlt2 : k.val + j - m < m := by omega
            change (k.val + j) % m = k.val + j - m
            rw [Nat.mod_eq_sub_mod hm_le, Nat.mod_eq_of_lt hlt2]
          have hr_eq : (r (k + ⟨j, hlt⟩)).val = (r ⟨k.val + j - m, by omega⟩).val :=
            congrArg (fun x => (r x).val) (Fin.ext hadd_val)
          simp only [h1, hgt, ↓reduceIte]
          rw [hr_eq, show k.val + (j + 1) - m = (k.val + j - m) + 1 by omega,
            s.remPrefix_succ u r ⟨k.val + j - m, by omega⟩]
          abel

private lemma remPrefix_shiftRem_fst {m : ℕ} [NeZero m] {s : StepList (m + 1)}
    {u : Fin (m + 1)} (hu : s.steps u = (0, -1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k j : Fin m) :
    (s.remPrefix u (shiftRem r k) j.val).1 =
      (s.remPrefix u r (k + j).val).1 - (s.remPrefix u r k.val).1 := by
  have h1 := s.waypoint_insertStepPerm_zero u (shiftRem r k) j.isLt.le
  rw [insertStepPerm_shiftRem, add_zero] at h1
  have h2 := s.waypoint_insertStepPerm_shift u r k j.isLt.le
  have heq : s.steps u + s.remPrefix u (shiftRem r k) j.val =
      if j.val + k.val ≤ m then
        s.steps u + s.remPrefix u r (k.val + j.val) - s.remPrefix u r k.val
      else
        s.remPrefix u r (k.val + j.val - m) - s.remPrefix u r k.val := h1.symm.trans h2
  have hfst := congrArg Prod.fst heq
  split_ifs at hfst with hle
  · by_cases hlt : k.val + j.val < m
    · have hk : (k + j).val = k.val + j.val := by
        rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
      rw [hk]
      simp only [hu, Prod.fst_add, Prod.fst_sub, zero_add] at hfst
      exact hfst
    · have hkm : k.val + j.val = m := by omega
      have hk : (k + j).val = 0 := by rw [Fin.val_add, hkm, Nat.mod_self]
      rw [hk, s.remPrefix_zero]
      rw [hkm, s.remPrefix_self] at hfst
      simp only [hu, Prod.fst_add, Prod.fst_sub, Prod.fst_neg, zero_add, neg_zero] at hfst
      simpa using hfst
  · have hkm : m ≤ k.val + j.val := by omega
    have hk : (k + j).val = k.val + j.val - m := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod hkm, Nat.mod_eq_of_lt (by omega)]
    rw [hk]
    simp only [hu, Prod.fst_add, Prod.fst_sub, zero_add] at hfst
    exact hfst

private lemma walk_injOn_Icc_one {m : ℕ} {s : StepList (m + 1)} {π : Equiv.Perm (Fin (m + 1))}
    (hsimple : s.IsSimpleWalk π) :
    Set.InjOn (s.walk π) (Set.Icc (1 : ℝ) (m + 1)) := by
  have hinj := (s.isSimpleWalk_iff_injOn_Ico (Nat.succ_pos m) π).mp hsimple
  intro t₁ ht₁ t₂ ht₂ heq
  by_cases h1 : t₁ < (m + 1 : ℝ)
  · by_cases h2 : t₂ < (m + 1 : ℝ)
    · exact hinj ⟨by linarith [ht₁.1], by push_cast; linarith⟩
        ⟨by linarith [ht₂.1], by push_cast; linarith⟩ heq
    · have ht2_eq : t₂ = (m + 1 : ℝ) := le_antisymm ht₂.2 (not_lt.mp h2)
      rw [ht2_eq, show (m + 1 : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, s.walk_n,
        ← s.walk_zero π] at heq
      have h0 := hinj ⟨by linarith [ht₁.1], by push_cast; linarith⟩ ⟨le_rfl, by positivity⟩ heq
      linarith [ht₁.1]
  · have ht1_eq : t₁ = (m + 1 : ℝ) := le_antisymm ht₁.2 (not_lt.mp h1)
    by_cases h2 : t₂ < (m + 1 : ℝ)
    · rw [ht1_eq, show (m + 1 : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, s.walk_n,
        ← s.walk_zero π] at heq
      have h0 := hinj ⟨le_rfl, by positivity⟩ ⟨by linarith [ht₂.1], by push_cast; linarith⟩ heq
      linarith [ht₂.1]
    · exact ht1_eq.trans (le_antisymm ht₂.2 (not_lt.mp h2)).symm

private lemma walk_shift_eq_zero_add {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ (m - k.val : ℕ)) :
    s.walk (insertStepPerm u r k) (t + 1) =
      s.walk (insertStepPerm u r 0) (t + k.val + 1) - s.remPrefix u r k.val := by
  by_cases htop : t = (m - k.val : ℕ)
  · subst htop
    have h1 : ((m - k.val : ℕ) : ℝ) + 1 = ((m - k.val + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((m - k.val : ℕ) : ℝ) + k.val + 1 = ((m + 1 : ℕ) : ℝ) := by
      have : m - k.val + k.val = m := Nat.sub_add_cancel k.isLt.le
      exact_mod_cast congrArg (· + 1) this
    rw [h1, h2, s.walk_nat _ (by omega), s.walk_nat _ le_rfl,
      s.waypoint_insertStepPerm_shift u r k (by omega),
      s.waypoint_insertStepPerm_zero u r le_rfl]
    have hle : m - k.val + k.val ≤ m := by omega
    simp only [hle, ↓reduceIte, show k.val + (m - k.val) = m by omega]
  · have ht_lt : t < (m - k.val : ℕ) := lt_of_le_of_ne ht1 htop
    let j : ℕ := Nat.floor t
    have hj_lt : j < m - k.val := (Nat.floor_lt ht0).mpr ht_lt
    have hj_le : (j : ℝ) ≤ t := Nat.floor_le ht0
    have hlt_j1 : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
    have hstep1 : s.walk (insertStepPerm u r k) (t + 1) =
        s.waypoint (insertStepPerm u r k) (j + 1) +
          (t - j) • s.steps (insertStepPerm u r k ⟨j + 1, by omega⟩) := by
      have h := s.walk_eq_on_Icc (insertStepPerm u r k) ⟨j + 1, by omega⟩ (t := t + 1)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      simpa [show t + 1 - ((j + 1 : ℕ) : ℝ) = t - j by push_cast; ring] using h
    have hstep2 : s.walk (insertStepPerm u r 0) (t + k.val + 1) =
        s.waypoint (insertStepPerm u r 0) (k.val + j + 1) +
          (t - j) • s.steps (insertStepPerm u r 0 ⟨k.val + j + 1, by omega⟩) := by
      have h := s.walk_eq_on_Icc (insertStepPerm u r 0) ⟨k.val + j + 1, by omega⟩
        (t := t + k.val + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [show t + (k.val : ℝ) + 1 - ((k.val + j + 1 : ℕ) : ℝ) = t - j by push_cast; ring] at h
      exact h
    rw [hstep1, hstep2, s.waypoint_insertStepPerm_shift u r k (by omega),
      s.waypoint_insertStepPerm_zero u r (by omega)]
    have hle : j + k.val ≤ m := by omega
    simp only [hle, ↓reduceIte]
    have hpeq : insertStepPerm u r k ⟨j + 1, by omega⟩ =
        insertStepPerm u r 0 ⟨k.val + j + 1, by omega⟩ := by
      have h1 : (⟨j + 1, by omega⟩ : Fin (m + 1)) = (⟨j, by omega⟩ : Fin m).succ := rfl
      have h2 : (⟨k.val + j + 1, by omega⟩ : Fin (m + 1)) =
          (⟨k.val + j, by omega⟩ : Fin m).succ := rfl
      rw [h1, h2, insertStepPerm_succ, insertStepPerm_succ, zero_add]
      congr 2; apply Fin.ext; rw [Fin.val_add]
      change (k.val + j) % m = k.val + j; exact Nat.mod_eq_of_lt (by omega)
    rw [hpeq]; abel

private lemma walk_shift_eq_wrap {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) (k : Fin m) {t : ℝ}
    (ht0 : (m - k.val : ℕ) ≤ t) (ht1 : t ≤ m) :
    s.walk (insertStepPerm u r k) (t + 1) =
      s.walk (insertStepPerm u r 0) (t + k.val - m + 1) - s.steps u - s.remPrefix u r k.val := by
  by_cases htop : t = m
  · subst htop
    have h1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (m : ℝ) + k.val - m + 1 = ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2, s.walk_nat _ le_rfl, s.walk_nat _ (by omega),
      s.waypoint_insertStepPerm_shift u r k le_rfl,
      s.waypoint_insertStepPerm_zero u r k.isLt.le]
    by_cases hk0 : k.val = 0
    · simp only [hk0, add_zero, le_rfl, ↓reduceIte, s.remPrefix_zero, sub_zero]
      rw [zero_add, s.remPrefix_self]; abel
    · have hgt : ¬ (m + k.val ≤ m) := by omega
      simp only [hgt, ↓reduceIte, show k.val + m - m = k.val by omega]
      abel
  · have ht_lt : t < m := lt_of_le_of_ne ht1 htop
    have ht_nonneg : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht0
    let j : ℕ := Nat.floor t
    have hj_lt : j < m := (Nat.floor_lt ht_nonneg).mpr ht_lt
    have hj_ge : m - k.val ≤ j := (Nat.le_floor_iff ht_nonneg).mpr ht0
    have hj_le : (j : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have hlt_j1 : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
    have hstep1 : s.walk (insertStepPerm u r k) (t + 1) =
        s.waypoint (insertStepPerm u r k) (j + 1) +
          (t - j) • s.steps (insertStepPerm u r k ⟨j + 1, by omega⟩) := by
      have h := s.walk_eq_on_Icc (insertStepPerm u r k) ⟨j + 1, by omega⟩ (t := t + 1)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      simpa [show t + 1 - ((j + 1 : ℕ) : ℝ) = t - j by push_cast; ring] using h
    have hstep2 : s.walk (insertStepPerm u r 0) (t + k.val - m + 1) =
        s.waypoint (insertStepPerm u r 0) (k.val + j - m + 1) +
          (t - j) • s.steps (insertStepPerm u r 0 ⟨k.val + j - m + 1, by omega⟩) := by
      have hcast : ((k.val + j - m + 1 : ℕ) : ℝ) = (k.val : ℝ) + j - m + 1 := by
        have hkm : m ≤ k.val + j := by omega
        rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_add]; push_cast; ring
      have h := s.walk_eq_on_Icc (insertStepPerm u r 0) ⟨k.val + j - m + 1, by omega⟩
        (t := t + k.val - m + 1) ⟨by rw [hcast]; linarith, by rw [hcast]; linarith⟩
      rw [show t + (k.val : ℝ) - m + 1 - ((k.val + j - m + 1 : ℕ) : ℝ) = t - j by
        rw [hcast]; ring] at h
      exact h
    rw [hstep1, hstep2, s.waypoint_insertStepPerm_shift u r k (by omega),
      s.waypoint_insertStepPerm_zero u r (by omega)]
    have hpeq : insertStepPerm u r k ⟨j + 1, by omega⟩ =
        insertStepPerm u r 0 ⟨k.val + j - m + 1, by omega⟩ := by
      have h1 : (⟨j + 1, by omega⟩ : Fin (m + 1)) = (⟨j, by omega⟩ : Fin m).succ := rfl
      have h2 : (⟨k.val + j - m + 1, by omega⟩ : Fin (m + 1)) =
          (⟨k.val + j - m, by omega⟩ : Fin m).succ := rfl
      rw [h1, h2, insertStepPerm_succ, insertStepPerm_succ, zero_add]
      congr 2; apply Fin.ext
      rw [Fin.val_add]
      change (k.val + j) % m = k.val + j - m
      rw [Nat.mod_eq_sub_mod (by omega : m ≤ k.val + j), Nat.mod_eq_of_lt (by omega)]
    rw [hpeq]
    by_cases heq : j + k.val = m
    · simp only [heq, le_rfl, ↓reduceIte, show k.val + j = m by omega, s.remPrefix_self,
        Nat.sub_self, s.remPrefix_zero]
      abel
    · have hgt : ¬ (j + k.val ≤ m) := by omega
      simp only [hgt, ↓reduceIte]
      abel

/-! ### Core nonsupporting strict-minimum lemma -/

/-- Three-case shifted contact between disjoint forward and backward right-half-plane arcs. -/
private lemma rightArc_exists_shifted_contact {W_fwd W_bwd W'_bwd : ℕ → Plane}
    {L_fwd L_bwd : ℕ} {P H : ℝ} {v z : Plane}
    (hLf : 2 ≤ L_fwd) (hLb : 2 ≤ L_bwd)
    (hWf0 : W_fwd 0 = (0, 0)) (hWfL : W_fwd L_fwd = (0, P)) (hWf1 : W_fwd 1 = v)
    (hWfpos : ∀ k, 0 < k → k < L_fwd → 0 < (W_fwd k).1)
    (hWb0 : W_bwd 0 = (0, 1)) (hWbL : W_bwd L_bwd = (0, H))
    (hWbpos : ∀ k, 0 < k → k < L_bwd → 0 < (W_bwd k).1)
    (hWb'0 : W'_bwd 0 = (0, 0)) (hWb'L : W'_bwd L_bwd = (0, H - 1)) (hWb'1 : W'_bwd 1 = -z)
    (hWb'pos : ∀ k, 0 < k → k < L_bwd → 0 < (W'_bwd k).1)
    (hdisj : ∀ j < L_bwd, ∀ k < L_fwd,
      Disjoint (closedSeg (W_bwd j) (W_bwd (j + 1))) (closedSeg (W_fwd k) (W_fwd (k + 1))))
    (hP_out : P < 0 ∨ 1 < P) (hH_out : H < 0 ∨ 1 < H) (hP_ne_H : P ≠ H)
    (hdet_zv : 0 < det2 (-z) v) :
    ∃ j < L_bwd, ∃ k < L_fwd, ∃ x : Plane,
      x ∈ closedSeg (W'_bwd j) (W'_bwd (j + 1)) ∧
      x ∈ closedSeg (W_fwd k) (W_fwd (k + 1)) ∧ 0 < x.1 := by
  rcases hP_out with hP_neg | hP_gt1
  · rcases hH_out with hH_neg | hH_gt1
    · have hH_le1 : H ≤ 1 := by linarith
      have hP_bet := rightArc_end_between_of_disjoint hLb hWb0 hWbL hWbpos hLf hWf0 hWfL hWfpos
        (fun j hj k hk => (hdisj k hk j hj).symm)
        ⟨by rw [min_eq_right hH_le1]; exact hH_neg,
         by rw [max_eq_left hH_le1]; exact zero_lt_one⟩
        (by linarith) hP_ne_H
      rw [min_eq_right hH_le1] at hP_bet
      exact rightArc_exists_pos_inter_of_neg_slope hLf hWf0 hWfL hWfpos hLb hWb'0 hWb'L hWb'pos
        hP_neg (by rw [hWf1, hWb'1, det2_swap]; linarith)
        (Or.inl (by linarith [hP_bet.1]))
    · obtain ⟨k, hk, j, hj, x, hxF, hxB, hx_pos⟩ :=
        rightArc_exists_pos_inter_of_pos_slope hLb hWb'0 hWb'L hWb'pos hLf hWf0 hWfL hWfpos
          (by linarith) (by rw [hWb'1, hWf1]; exact hdet_zv) (Or.inl hP_neg)
      exact ⟨j, hj, k, hk, x, hxB, hxF, hx_pos⟩
  · have hP0 : (0 : ℝ) ≤ P := le_trans zero_le_one hP_gt1.le
    have hH_bet := rightArc_end_between_of_disjoint hLf hWf0 hWfL hWfpos hLb hWb0 hWbL hWbpos
      hdisj
      ⟨by rw [min_eq_left hP0]; exact zero_lt_one,
       by rw [max_eq_right hP0]; exact hP_gt1⟩
      (by rcases hH_out with h | h <;> linarith) hP_ne_H.symm
    rw [min_eq_left hP0, max_eq_right hP0] at hH_bet
    have hH_gt1 : 1 < H := hH_out.resolve_left (by linarith [hH_bet.1])
    obtain ⟨k, hk, j, hj, x, hxF, hxB, hx_pos⟩ :=
      rightArc_exists_pos_inter_of_pos_slope hLb hWb'0 hWb'L hWb'pos hLf hWf0 hWfL hWfpos
        (by linarith) (by rw [hWb'1, hWf1]; exact hdet_zv) (Or.inr (by linarith [hH_bet.2]))
    exact ⟨j, hj, k, hk, x, hxB, hxF, hx_pos⟩

/-- Existence of two positive-abscissa contact times `0 < t₁ < t₂ < m` in the normalized
nonsupporting walk, with strictly positive abscissas on `(0, t₁) ∪ (t₂, m)`. -/
private lemma normalized_exists_contact_times {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hu : s.steps u = (0, -1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    (hgood : s.IsGoodPosCut u r 0)
    (hnonsup : ∃ j₀ : Fin m, (s.remPrefix u r j₀.val).1 < 0) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < (m : ℝ) ∧
      (∀ k' : Fin m, k' ≠ 0 → ((k'.val : ℝ) < t₁ ∨ t₂ < (k'.val : ℝ)) →
        0 < (s.remPrefix u r k'.val).1) ∧
      s.walk (insertStepPerm u r 0) (t₂ + 1) =
        s.walk (insertStepPerm u r 0) (t₁ + 1) - s.steps u := by
  let π := insertStepPerm u r 0
  let Q : ℝ → Plane := fun t => s.walk π (t + 1) - (0, -1)
  have hQ_nat : ∀ j ≤ m, Q j = s.remPrefix u r j := fun j hj => by
    dsimp only [Q]
    rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, s.walk_nat π (by omega),
      s.waypoint_insertStepPerm_zero u r hj, hu, add_sub_cancel_left]
  have hQ_zero : Q 0 = (0, 0) := by
    have h0 := hQ_nat 0 (Nat.zero_le m)
    rw [Nat.cast_zero, s.remPrefix_zero] at h0
    exact h0
  have hQ_m : Q m = (0, 1) := by
    rw [hQ_nat m le_rfl, s.remPrefix_self, hu]; ext <;> norm_num
  have hQ_inj : Set.InjOn Q (Set.Icc (0 : ℝ) m) := by
    have hinj := walk_injOn_Icc_one hgood.1
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ + 1 ∈ Set.Icc (1 : ℝ) (m + 1) := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have h2 : t₂ + 1 ∈ Set.Icc (1 : ℝ) (m + 1) := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have := hinj h1 h2 (sub_left_inj.mp heq)
    linarith
  have hQ_not_axis_seg : ∀ t : ℝ, 0 < t → t < m → Q t ∉ closedSeg (0, 0) (0, 1) := by
    intro t ht0 htm hmem
    rcases hmem with ⟨α, hα, hQeq⟩
    have hα_seg : s.walk π (1 - α) = s.walk π (t + 1) := by
      have h1 : s.walk π (1 - α) = s.waypoint π 0 + (1 - α - (0 : ℕ)) • s.steps (π 0) :=
        s.walk_eq_on_Icc π 0 ⟨by simp; linarith [hα.2], by simp; linarith [hα.1]⟩
      rw [h1, s.waypoint_zero, insertStepPerm_zero, hu]
      have hQeq' : s.walk π (t + 1) = (0, α) + (0, -1) := by
        have : Q t = (0, α) := by simpa using hQeq.symm
        exact eq_add_of_sub_eq this
      rw [hQeq']; ext
      · simp
      · simp; ring
    have hinj := (s.isSimpleWalk_iff_injOn_Ico (Nat.succ_pos m) π).mp hgood.1
    by_cases hα0 : α = 0
    · have h1 := hQ_inj ⟨ht0.le, htm.le⟩ ⟨le_rfl, Nat.cast_nonneg m⟩ (by
        rw [hQ_zero]; simpa [hα0] using hQeq.symm)
      linarith
    · have h1a : 1 - α ∈ Set.Ico (0 : ℝ) (m + 1 : ℕ) :=
        ⟨by linarith [hα.2], by push_cast; linarith [lt_of_le_of_ne hα.1 (Ne.symm hα0)]⟩
      have h2a : t + 1 ∈ Set.Ico (0 : ℝ) (m + 1 : ℕ) :=
        ⟨by linarith, by push_cast; linarith⟩
      have := hinj h1a h2a hα_seg
      linarith [hα.1]
  -- Initial forward and backward vectors `v` and `-z`.
  let v : Plane := s.steps (r 0).val
  let z : Plane := s.steps (r (0 - 1)).val
  have hv_x : 0 < v.1 := by
    have hdet := hgood.2.1
    rw [hu] at hdet
    simpa [det2, v] using hdet
  obtain ⟨a_c, b_c, ha_c, hb_c, hcone⟩ := hgood.2.2
  have hnegz_x : 0 < (-z).1 := by
    have : (-z).1 = b_c * v.1 := by
      have := congrArg Prod.fst hcone
      simpa [hu, v, z] using this
    rw [this]; exact mul_pos hb_c hv_x
  have hdet_zv : 0 < det2 (-z) v := by
    rw [show -z = a_c • s.steps u + b_c • v from hcone, det2_add_left, det2_smul_left,
      det2_smul_left, det2_self, mul_zero, add_zero, hu]
    have : det2 (0, -1) v = v.1 := by simp [det2]
    rw [this]; exact mul_pos ha_c hv_x
  have hQ1 : Q 1 = v := by
    have h1 := hQ_nat 1 (by omega)
    rw [Nat.cast_one] at h1
    rw [h1, show (1 : ℕ) = (0 : Fin m).val + 1 by rfl,
      s.remPrefix_succ u r 0, Fin.val_zero, s.remPrefix_zero, zero_add]
  have hQm1 : Q (m - 1 : ℕ) = (0, 1) + (-z) := by
    have h1 := s.remPrefix_succ u r ⟨m - 1, by omega⟩
    have hm_eq : (m - 1) + 1 = m := by omega
    rw [hm_eq, s.remPrefix_self, hu] at h1
    have hfin_eq : (⟨m - 1, by omega⟩ : Fin m) = 0 - 1 := by
      apply eq_sub_of_add_eq
      apply Fin.ext
      rw [Fin.val_add, Fin.val_zero]
      have h1_val : (1 : Fin m).val = 1 := by
        rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
      change (m - 1 + (1 : Fin m).val) % m = 0
      rw [h1_val, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
    have hr_eq : (r ⟨m - 1, by omega⟩).val = (r (0 - 1)).val :=
      congrArg (fun x => (r x).val) hfin_eq
    rw [hr_eq] at h1
    rw [hQ_nat (m - 1) (by omega)]
    have h1' : s.remPrefix u r (m - 1) + z = (0, 1) := by
      rw [← h1]; ext <;> norm_num
    have hfst := congrArg Prod.fst h1'
    have hsnd := congrArg Prod.snd h1'
    simp only [Prod.fst_add, Prod.snd_add] at hfst hsnd
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> linarith
  -- Locate `j₀` with `(Q j₀).1 < 0`, forward first return `t_fwd`, backward last return `t_bwd`.
  obtain ⟨j₀, hj₀⟩ := hnonsup
  have hj₀_x : (Q j₀.val).1 < 0 := by rwa [hQ_nat j₀.val j₀.isLt.le]
  have hj₀_ge2 : 2 ≤ j₀.val := by
    by_contra hlt; push Not at hlt
    interval_cases h : j₀.val
    · simp [hQ_zero] at hj₀_x
    · simp [hQ1] at hj₀_x; linarith
  have hj₀_le : j₀.val ≤ m - 2 := by
    by_contra hgt; push Not at hgt
    have heq : j₀.val = m - 1 := by omega
    rw [heq, hQm1] at hj₀_x
    simp only [Prod.fst_add, zero_add] at hj₀_x
    linarith
  have hex_fwd : ∃ j : ℕ, 1 ≤ j ∧ (Q (j + 1 : ℕ)).1 ≤ 0 :=
    ⟨j₀.val - 1, by omega, by rw [show j₀.val - 1 + 1 = j₀.val by omega]; exact hj₀_x.le⟩
  classical
  let j_fwd : ℕ := Nat.find hex_fwd
  have hj_fwd_spec := Nat.find_spec hex_fwd
  have hj_fwd_ge1 : 1 ≤ j_fwd := hj_fwd_spec.1
  have hj_fwd_le : j_fwd + 1 ≤ j₀.val := by
    have hle : j_fwd ≤ j₀.val - 1 := Nat.find_min' hex_fwd (m := j₀.val - 1) ⟨by omega, by
      rw [show j₀.val - 1 + 1 = j₀.val by omega]; exact hj₀_x.le⟩
    omega
  have hj_fwd_pos : ∀ j : ℕ, 1 ≤ j → j ≤ j_fwd → 0 < (Q j).1 := by
    intro j hj1 hjl
    by_cases hj1' : j = 1
    · subst hj1'; simpa [hQ1] using hv_x
    · have hmin := Nat.find_min hex_fwd (show j - 1 < j_fwd by omega)
      push Not at hmin
      have := hmin (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
  have hQ_jfwd_pos : 0 < (Q j_fwd).1 := hj_fwd_pos j_fwd hj_fwd_ge1 le_rfl
  have hQ_jfwd1_le : (Q (j_fwd + 1 : ℕ)).1 ≤ 0 := hj_fwd_spec.2
  let α_fwd : ℝ := (Q j_fwd).1 / ((Q j_fwd).1 - (Q (j_fwd + 1 : ℕ)).1)
  have hα_fwd_pos : 0 < α_fwd := div_pos hQ_jfwd_pos (by linarith)
  have hα_fwd_le1 : α_fwd ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let t_fwd : ℝ := (j_fwd : ℝ) + α_fwd
  have hQ_seg_eq : ∀ (j : ℕ) (hj : j < m) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      Q (j + α) = Q j + α • (Q (j + 1 : ℕ) - Q j) := by
    intro j hj α hα
    dsimp only [Q]
    have h1 := s.walk_eq_on_Icc π ⟨j + 1, by omega⟩ (t := j + α + 1)
      ⟨by push_cast; linarith [hα.1], by push_cast; linarith [hα.2]⟩
    have h2 : s.walk π ((j : ℝ) + 1) = s.waypoint π (j + 1) := by
      rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, s.walk_nat π (by omega)]
    have h3 : s.walk π ((j + 1 : ℕ) + 1) =
        s.waypoint π (j + 1) + s.steps (π ⟨j + 1, by omega⟩) := by
      rw [show ((j + 1 : ℕ) : ℝ) + 1 = ((j + 1 + 1 : ℕ) : ℝ) by push_cast; ring,
        s.walk_nat π (by omega), s.waypoint_succ π ⟨j + 1, by omega⟩]
    rw [h1, h2, h3]
    have hsub : (j : ℝ) + α + 1 - ((j + 1 : ℕ) : ℝ) = α := by push_cast; ring
    rw [hsub]; ext
    · simp
    · simp; ring
  have hQ_tfwd_x : (Q t_fwd).1 = 0 := by
    rw [hQ_seg_eq j_fwd (by omega) α_fwd ⟨hα_fwd_pos.le, hα_fwd_le1⟩]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, α_fwd]
    have hne : (Q j_fwd).1 - (Q (j_fwd + 1 : ℕ)).1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have htfwd_lt_j0 : t_fwd < j₀.val := by
    by_cases heq : j_fwd + 1 = j₀.val
    · have hlt1 : α_fwd < 1 := (div_lt_one (by linarith)).mpr (by rw [heq]; linarith)
      dsimp only [t_fwd]; rw [← heq]; push_cast; linarith
    · dsimp only [t_fwd]
      have : (j_fwd : ℝ) + 1 < (j₀.val : ℝ) := by exact_mod_cast (show j_fwd + 1 < j₀.val by omega)
      linarith
  -- Backward last return `t_bwd`.
  let S_bwd : Finset (Fin m) := Finset.univ.filter fun j => (Q j.val).1 ≤ 0
  have hS_bwd_ne : S_bwd.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_x.le⟩⟩
  let j_bwd_fin : Fin m := S_bwd.max' hS_bwd_ne
  let j_bwd : ℕ := j_bwd_fin.val
  have hj_bwd_mem : j_bwd_fin ∈ S_bwd := Finset.max'_mem S_bwd hS_bwd_ne
  have hQ_jbwd_le : (Q j_bwd).1 ≤ 0 := (Finset.mem_filter.mp hj_bwd_mem).2
  have hj_bwd_ge : j₀.val ≤ j_bwd :=
    Finset.le_max' S_bwd j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_x.le⟩)
  have hj_bwd_lt : j_bwd < m - 1 := by
    by_contra hge; push Not at hge
    have heq : j_bwd = m - 1 := by omega
    rw [heq, hQm1] at hQ_jbwd_le
    simp only [Prod.fst_add, zero_add] at hQ_jbwd_le
    linarith
  have hj_bwd_pos : ∀ j : ℕ, j_bwd < j → j < m → 0 < (Q j).1 := by
    intro j hj1 hjm
    by_contra hle; push Not at hle
    have hmem : (⟨j, hjm⟩ : Fin m) ∈ S_bwd := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have := Finset.le_max' S_bwd ⟨j, hjm⟩ hmem
    exact not_lt_of_ge this hj1
  have hQ_jbwd1_pos : 0 < (Q (j_bwd + 1 : ℕ)).1 := hj_bwd_pos (j_bwd + 1) (by omega) (by omega)
  let α_bwd : ℝ := -(Q j_bwd).1 / ((Q (j_bwd + 1 : ℕ)).1 - (Q j_bwd).1)
  have hα_bwd_nonneg : 0 ≤ α_bwd := div_nonneg (by linarith) (by linarith)
  have hα_bwd_lt1 : α_bwd < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let t_bwd : ℝ := (j_bwd : ℝ) + α_bwd
  have hQ_tbwd_x : (Q t_bwd).1 = 0 := by
    rw [hQ_seg_eq j_bwd (by omega) α_bwd ⟨hα_bwd_nonneg, hα_bwd_lt1.le⟩]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, α_bwd]
    have hne : (Q (j_bwd + 1 : ℕ)).1 - (Q j_bwd).1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have htfwd_lt_tbwd : t_fwd < t_bwd := by
    have : (j₀.val : ℝ) ≤ (j_bwd : ℝ) := by exact_mod_cast hj_bwd_ge
    dsimp only [t_bwd]; linarith
  -- Return heights `P` and `H`.
  let P : ℝ := (Q t_fwd).2
  let H : ℝ := (Q t_bwd).2
  have hQ_tfwd_eq : Q t_fwd = (0, P) := Prod.ext hQ_tfwd_x rfl
  have hQ_tbwd_eq : Q t_bwd = (0, H) := Prod.ext hQ_tbwd_x rfl
  have hP_out : P < 0 ∨ 1 < P := by
    by_contra h; push Not at h
    exact hQ_not_axis_seg t_fwd (by dsimp only [t_fwd]; positivity)
      (by linarith [show (j₀.val : ℝ) < m by exact_mod_cast j₀.isLt])
      ⟨P, h, by simp [hQ_tfwd_eq]⟩
  have hH_out : H < 0 ∨ 1 < H := by
    by_contra h; push Not at h
    have htf0 : (0 : ℝ) < t_fwd := by dsimp only [t_fwd]; positivity
    have hjb_le : (j_bwd : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j_bwd + 1 ≤ m)
    exact hQ_not_axis_seg t_bwd (by linarith) (by dsimp only [t_bwd]; linarith)
      ⟨H, h, by simp [hQ_tbwd_eq]⟩
  have htf_pos : 0 < t_fwd := by dsimp only [t_fwd]; positivity
  have htf_le_m : t_fwd ≤ (m : ℝ) := by
    have : (j₀.val : ℝ) ≤ m := by exact_mod_cast j₀.isLt.le
    linarith
  have htb_le_m : t_bwd ≤ (m : ℝ) := by
    have : (j_bwd : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j_bwd + 1 ≤ m)
    dsimp only [t_bwd]; linarith
  have hP_ne_H : P ≠ H := by
    intro hPH
    have hqeq : Q t_fwd = Q t_bwd := by rw [hQ_tfwd_eq, hQ_tbwd_eq, hPH]
    have heq := hQ_inj ⟨htf_pos.le, htf_le_m⟩ ⟨by linarith, htb_le_m⟩ hqeq
    linarith
  -- Construct the forward and backward right-half-plane polygonal arcs.
  let L_fwd : ℕ := j_fwd + 1
  let W_fwd : ℕ → Plane := fun j => if j ≤ j_fwd then Q j else Q t_fwd
  let L_bwd : ℕ := m - j_bwd
  let W_bwd : ℕ → Plane := fun j => if j < L_bwd then Q (m - j : ℕ) else Q t_bwd
  have hW_fwd_mem : ∀ j < L_fwd, ∀ x ∈ closedSeg (W_fwd j) (W_fwd (j + 1)),
      ∃ t ∈ Set.Icc (0 : ℝ) t_fwd, Q t = x := by
    intro j hj x hx
    rcases hx with ⟨s_t, hs_t, rfl⟩
    by_cases hjl : j < j_fwd
    · have h1 : W_fwd j = Q j := by simp [W_fwd, hjl.le]
      have h2 : W_fwd (j + 1) = Q (j + 1 : ℕ) := by simp [W_fwd, hjl]
      rw [h1, h2]
      refine ⟨(j : ℝ) + s_t, ⟨by linarith [hs_t.1, Nat.cast_nonneg (α := ℝ) j], ?_⟩,
        hQ_seg_eq j (by omega) s_t hs_t⟩
      have : (j : ℝ) + 1 ≤ (j_fwd : ℝ) := by exact_mod_cast (show j + 1 ≤ j_fwd by omega)
      dsimp only [t_fwd]; linarith [hs_t.2]
    · have hjeq : j = j_fwd := by omega
      subst hjeq
      have h1 : W_fwd j_fwd = Q j_fwd := by simp [W_fwd]
      have h2 : W_fwd (j_fwd + 1) = Q t_fwd := by simp [W_fwd]
      rw [h1, h2]
      refine ⟨(j_fwd : ℝ) + s_t * α_fwd, ⟨by
          nlinarith [hs_t.1, hα_fwd_pos, Nat.cast_nonneg (α := ℝ) j_fwd],
        by dsimp only [t_fwd]; nlinarith [hs_t.2, hα_fwd_pos]⟩, ?_⟩
      rw [hQ_seg_eq j_fwd (by omega) (s_t * α_fwd) ⟨by nlinarith [hs_t.1, hα_fwd_pos],
          by nlinarith [hs_t.2, hα_fwd_le1]⟩,
        hQ_seg_eq j_fwd (by omega) α_fwd ⟨hα_fwd_pos.le, hα_fwd_le1⟩]
      ext <;> simp <;> ring
  have hW_bwd_mem : ∀ j < L_bwd, ∀ x ∈ closedSeg (W_bwd j) (W_bwd (j + 1)),
      ∃ t ∈ Set.Icc t_bwd m, Q t = x := by
    intro j hj x hx
    rcases hx with ⟨s_t, hs_t, rfl⟩
    by_cases hjl : j + 1 < L_bwd
    · have h1 : W_bwd j = Q (m - j : ℕ) := by simp [W_bwd, hj]
      have h2 : W_bwd (j + 1) = Q (m - (j + 1) : ℕ) := by simp [W_bwd, hjl]
      rw [h1, h2]
      let i : ℕ := m - (j + 1)
      have hi_lt : i < m := by omega
      have hi1 : i + 1 = m - j := by omega
      have hge_jb : j_bwd + 1 ≤ i := by omega
      refine ⟨(i : ℝ) + (1 - s_t), ⟨?_, ?_⟩, ?_⟩
      · have : (j_bwd : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hge_jb
        dsimp only [t_bwd]; linarith [hs_t.2]
      · have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ m)
        linarith [hs_t.1]
      · rw [hQ_seg_eq i hi_lt (1 - s_t) ⟨by linarith [hs_t.2], by linarith [hs_t.1]⟩, hi1]
        ext <;> simp <;> ring
    · have hjeq : j + 1 = L_bwd := by omega
      have h1 : W_bwd j = Q (j_bwd + 1 : ℕ) := by
        simp [W_bwd, hj, show m - j = j_bwd + 1 by omega]
      have h2 : W_bwd (j + 1) = Q t_bwd := by simp [W_bwd, hjeq]
      rw [h1, h2]
      let β : ℝ := (1 - s_t) + s_t * α_bwd
      have hβ_ge : α_bwd ≤ β := by dsimp only [β]; nlinarith [hs_t.2, hα_bwd_lt1]
      have hβ_le : β ≤ 1 := by dsimp only [β]; nlinarith [hs_t.1, hα_bwd_lt1]
      refine ⟨(j_bwd : ℝ) + β, ⟨by dsimp only [t_bwd]; linarith, ?_⟩, ?_⟩
      · have : (j_bwd : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : j_bwd + 1 ≤ m)
        linarith
      · rw [hQ_seg_eq j_bwd (by omega) β ⟨le_trans hα_bwd_nonneg hβ_ge, hβ_le⟩,
          hQ_seg_eq j_bwd (by omega) α_bwd ⟨hα_bwd_nonneg, hα_bwd_lt1.le⟩]
        dsimp only [β]; ext <;> simp <;> ring
  have hdisj_arcs : ∀ j < L_bwd, ∀ k < L_fwd,
      Disjoint (closedSeg (W_bwd j) (W_bwd (j + 1))) (closedSeg (W_fwd k) (W_fwd (k + 1))) := by
    intro j hj k hk
    rw [Set.disjoint_left]
    intro x hxB hxF
    obtain ⟨t₂, ht₂, hQt₂⟩ := hW_bwd_mem j hj x hxB
    obtain ⟨t₁, ht₁, hQt₁⟩ := hW_fwd_mem k hk x hxF
    have hteq := hQ_inj ⟨ht₁.1, by linarith [ht₁.2, htf_le_m]⟩
      ⟨by linarith [htf_pos, htfwd_lt_tbwd, ht₂.1], ht₂.2⟩ (hQt₁.trans hQt₂.symm)
    linarith [ht₁.2, ht₂.1]
  have hW_fwd_pos : ∀ k, 0 < k → k < L_fwd → 0 < (W_fwd k).1 := by
    intro k hk0 hkL
    simp only [W_fwd, show k ≤ j_fwd by omega, ↓reduceIte]
    exact hj_fwd_pos k (by omega) (by omega)
  have hW_bwd_pos : ∀ k, 0 < k → k < L_bwd → 0 < (W_bwd k).1 := by
    intro k hk0 hkL
    simp only [W_bwd, hkL, ↓reduceIte]
    exact hj_bwd_pos (m - k) (by omega) (by omega)
  -- Shifted backward arc `W'_bwd = W_bwd - (0, 1)`.
  let W'_bwd : ℕ → Plane := fun j => W_bwd j - (0, 1)
  have hW'_bwd_0 : W'_bwd 0 = (0, 0) := by
    ext <;> simp [W'_bwd, W_bwd, show 0 < L_bwd by omega, hQ_m]
  have hW'_bwd_L : W'_bwd L_bwd = (0, H - 1) := by
    simp [W'_bwd, W_bwd, hQ_tbwd_eq]
  have hW'_bwd_1 : W'_bwd 1 = -z := by
    simp [W'_bwd, W_bwd, show 1 < L_bwd by omega, hQm1]
  have hW'_bwd_pos : ∀ k, 0 < k → k < L_bwd → 0 < (W'_bwd k).1 := by
    intro k hk0 hkL
    simpa [W'_bwd] using hW_bwd_pos k hk0 hkL
  have hW_fwd_0 : W_fwd 0 = (0, 0) := by simp [W_fwd, hQ_zero]
  have hW_fwd_L : W_fwd L_fwd = (0, P) := by simp [W_fwd, L_fwd, hQ_tfwd_eq]
  have hW_fwd_1 : W_fwd 1 = v := by simp [W_fwd, hj_fwd_ge1, hQ1]
  have hW_bwd_0 : W_bwd 0 = (0, 1) := by simp [W_bwd, show 0 < L_bwd by omega, hQ_m]
  have hW_bwd_L : W_bwd L_bwd = (0, H) := by simp [W_bwd, hQ_tbwd_eq]
  -- Obtain a positive-abscissa contact between `W_fwd` and `W'_bwd` in all 3 cases.
  have hcontact := rightArc_exists_shifted_contact (show 2 ≤ L_fwd by omega)
    (show 2 ≤ L_bwd by omega) hW_fwd_0 hW_fwd_L hW_fwd_1 hW_fwd_pos hW_bwd_0 hW_bwd_L hW_bwd_pos
    hW'_bwd_0 hW'_bwd_L hW'_bwd_1 hW'_bwd_pos hdisj_arcs hP_out hH_out hP_ne_H hdet_zv
  obtain ⟨j_c, hj_c, k_c, hk_c, x, hxB', hxF, hx_pos⟩ := hcontact
  have hxB : x + (0, 1) ∈ closedSeg (W_bwd j_c) (W_bwd (j_c + 1)) := by
    rcases hxB' with ⟨α, hα, rfl⟩
    refine ⟨α, hα, ?_⟩
    dsimp only [W'_bwd]; ext
    · simp
    · simp; ring
  obtain ⟨t₁, ht₁, hQt₁⟩ := hW_fwd_mem k_c hk_c x hxF
  obtain ⟨t₂, ht₂, hQt₂⟩ := hW_bwd_mem j_c hj_c (x + (0, 1)) hxB
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁.1 with rfl | h
    · rw [hQ_zero] at hQt₁; simp [← hQt₁] at hx_pos
    · exact h
  have ht₁_lt : t₁ < t_fwd := by
    rcases eq_or_lt_of_le ht₁.2 with rfl | h
    · rw [hQ_tfwd_eq] at hQt₁; simp [← hQt₁] at hx_pos
    · exact h
  have ht₂_gt : t_bwd < t₂ := by
    rcases eq_or_lt_of_le ht₂.1 with rfl | h
    · rw [hQ_tbwd_eq] at hQt₂
      have : (x + (0, 1)).1 = 0 := by rw [← hQt₂]
      simp at this; linarith
    · exact h
  have ht₂_lt : t₂ < m := by
    rcases eq_or_lt_of_le ht₂.2 with rfl | h
    · rw [hQ_m] at hQt₂
      have : (x + (0, 1)).1 = 0 := by rw [← hQt₂]
      simp at this; linarith
    · exact h
  refine ⟨t₁, t₂, ht₁_pos, by linarith only [ht₁_lt, htfwd_lt_tbwd, ht₂_gt], ht₂_lt, ?_, ?_⟩
  · intro k' hk' hor
    rcases hor with hk1 | hk2
    · have hkf : k'.val ≤ j_fwd := by
        have hlt : (k'.val : ℝ) < (j_fwd : ℝ) + 1 := by
          dsimp only [t_fwd] at ht₁_lt; linarith only [hk1, ht₁_lt, hα_fwd_le1]
        have : k'.val < j_fwd + 1 := by exact_mod_cast hlt
        omega
      have hk_pos : 1 ≤ k'.val := by
        have : k'.val ≠ 0 := fun h => hk' (Fin.ext h)
        omega
      rw [← hQ_nat k'.val k'.isLt.le]
      exact hj_fwd_pos k'.val hk_pos hkf
    · have hkb : j_bwd < k'.val := by
        have hgt : (j_bwd : ℝ) < (k'.val : ℝ) := by
          dsimp only [t_bwd] at ht₂_gt; linarith only [hk2, ht₂_gt, hα_bwd_nonneg]
        exact_mod_cast hgt
      rw [← hQ_nat k'.val k'.isLt.le]
      exact hj_bwd_pos k'.val hkb k'.isLt
  · have hq : Q t₂ = Q t₁ + (0, 1) := hQt₂.trans (by rw [hQt₁])
    dsimp only [Q] at hq
    rw [hu]
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h1 h2
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> linarith only [h1, h2]

private lemma normalized_nonsupporting_zero_lt {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hu : s.steps u = (0, -1))
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    (hgood : s.IsGoodPosCut u r 0)
    (hnonsup : ∃ j₀ : Fin m, (s.remPrefix u r j₀.val).1 < 0)
    {k' : Fin m} (hk' : k' ≠ 0)
    (hsimple' : s.IsSimpleWalk (insertStepPerm u r k')) :
    0 < (s.remPrefix u r k'.val).1 := by
  obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, ht₂_lt, hpos_out, hQrel⟩ :=
    normalized_exists_contact_times hm hu r hgood hnonsup
  by_cases hor : (k'.val : ℝ) < t₁ ∨ t₂ < (k'.val : ℝ)
  · exact hpos_out k' hk' hor
  · push Not at hor
    exfalso
    let s₁ : ℝ := t₂ - (k'.val : ℝ)
    let s₂ : ℝ := t₁ + (m : ℝ) - (k'.val : ℝ)
    have hs₁_0 : 0 ≤ s₁ := by dsimp only [s₁]; linarith
    have hs₁_le : s₁ ≤ ((m - k'.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub k'.isLt.le]; dsimp only [s₁]; linarith
    have hs₂_ge : ((m - k'.val : ℕ) : ℝ) ≤ s₂ := by
      rw [Nat.cast_sub k'.isLt.le]; dsimp only [s₂]; linarith
    have hs₂_le : s₂ ≤ (m : ℝ) := by dsimp only [s₂]; linarith
    have hw₁ := s.walk_shift_eq_zero_add u r k' hs₁_0 hs₁_le
    have hw₂ := s.walk_shift_eq_wrap u r k' hs₂_ge hs₂_le
    have hsame : s.walk (insertStepPerm u r k') (s₁ + 1) =
        s.walk (insertStepPerm u r k') (s₂ + 1) := by
      rw [hw₁, hw₂,
        show s₁ + k'.val + 1 = t₂ + 1 by dsimp only [s₁]; ring,
        show s₂ + k'.val - m + 1 = t₁ + 1 by dsimp only [s₂]; ring, hQrel]
    have hinj' := walk_injOn_Icc_one hsimple'
    have hmk_le : ((m - k'.val : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k'.val
    have hmk_nn : (0 : ℝ) ≤ ((m - k'.val : ℕ) : ℝ) := Nat.cast_nonneg _
    have heq_s := hinj' ⟨by linarith only [hs₁_0], by linarith only [hs₁_le, hmk_le]⟩
      ⟨by linarith only [hs₂_ge, hmk_nn], by linarith only [hs₂_le]⟩ hsame
    have hs_lt : s₁ < s₂ := by dsimp only [s₁, s₂]; linarith only [ht₁_pos, ht₂_lt]
    linarith only [heq_s, hs_lt]

/-- **Nonsupporting strict-minimum lemma (general-position-free)**:
if `k : Fin m` is a nonsupporting good positive-sign cut, then for every other cut `k' ≠ k`
yielding a simple polygon (including supporting cuts, cuts with tied unrelated abscissas, or cuts
at contact times), the cut abscissa `det2 (s.steps u) (s.remPrefix u r k')` is strictly greater
than `det2 (s.steps u) (s.remPrefix u r k)`. -/
theorem nonsupporting_cut_abscissa_lt {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    {k : Fin m} (hgood : s.IsGoodPosCut u r k)
    (hnonsup : ∃ j₀ : Fin m,
      det2 (s.steps u) (s.remPrefix u r j₀.val) < det2 (s.steps u) (s.remPrefix u r k.val))
    {k' : Fin m} (hk' : k' ≠ k)
    (hsimple' : s.IsSimpleWalk (insertStepPerm u r k')) :
    det2 (s.steps u) (s.remPrefix u r k.val) < det2 (s.steps u) (s.remPrefix u r k'.val) := by
  let A := normalizeU (s.steps u) (s.nonzero u)
  let s' := s.mapLinear A
  let r' := shiftRem r k
  have hu' : s'.steps u = (0, -1) := normalizeU_self (s.steps u) (s.nonzero u)
  have hfst : ∀ j : Fin m, (s'.remPrefix u r j.val).1 = det2 (s.steps u) (s.remPrefix u r j.val) :=
    fun j => by rw [remPrefix_mapLinear, normalizeU_fst]
  have hgood' : s'.IsGoodPosCut u r' 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [insertStepPerm_shiftRem, add_zero]
      exact (s.isSimpleWalk_mapLinear A (insertStepPerm u r k)).mpr hgood.1
    · simp only [r', shiftRem, Equiv.trans_apply, Equiv.coe_addLeft, add_zero]
      change 0 < det2 (A (s.steps u)) (A (s.steps (r k).val))
      rw [det2_normalizeU]; exact hgood.2.1
    · simp only [r', shiftRem, Equiv.trans_apply, Equiv.coe_addLeft, add_zero]
      have hsub : k + (0 - 1) = k - 1 := by abel
      rw [hsub]
      exact inOpenCone_mapLinear A hgood.2.2
  obtain ⟨j₀, hj₀⟩ := hnonsup
  have hnonsup' : ∃ j₁ : Fin m, (s'.remPrefix u r' j₁.val).1 < 0 := by
    refine ⟨j₀ - k, ?_⟩
    rw [remPrefix_shiftRem_fst hu' r k (j₀ - k), add_sub_cancel, hfst j₀, hfst k]
    linarith
  have hsimple'' : s'.IsSimpleWalk (insertStepPerm u r' (k' - k)) := by
    rw [insertStepPerm_shiftRem, add_sub_cancel]
    exact (s.isSimpleWalk_mapLinear A (insertStepPerm u r k')).mpr hsimple'
  have hne : k' - k ≠ 0 := sub_ne_zero.mpr hk'
  have hlt := normalized_nonsupporting_zero_lt hm hu' r' hgood' hnonsup' hne hsimple''
  rw [remPrefix_shiftRem_fst hu' r k (k' - k), add_sub_cancel, hfst k', hfst k] at hlt
  linarith

/-! ### Exposure-free unique-cut theorems (single-step and block versions) -/

/-- **Exposure-free unique-cut lemma (positive sign, sharpest abscissa hypothesis)**:
for a fixed label `u` and cyclic order `r` of the remaining `m ≥ 2` labels, two distinct cuts
`k₁, k₂` with distinct cut abscissas cannot both yield simple polygons with
`det2 (s.steps u) (s.steps v) > 0` and `-z ∈ cone°(u, v)` (including supporting cuts). -/
theorem unique_pos_cut_of_ne_abscissa {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    {k₁ k₂ : Fin m} (h₁ : s.IsGoodPosCut u r k₁) (h₂ : s.IsGoodPosCut u r k₂)
    (hne_x : k₁ ≠ k₂ →
      det2 (s.steps u) (s.remPrefix u r k₁.val) ≠ det2 (s.steps u) (s.remPrefix u r k₂.val)) :
    k₁ = k₂ := by
  by_contra hne
  by_cases h1 : ∃ j₀ : Fin m,
      det2 (s.steps u) (s.remPrefix u r j₀.val) < det2 (s.steps u) (s.remPrefix u r k₁.val)
  · have hlt12 := nonsupporting_cut_abscissa_lt hm r h₁ h1 (Ne.symm hne) h₂.1
    by_cases h2 : ∃ j₀ : Fin m,
        det2 (s.steps u) (s.remPrefix u r j₀.val) < det2 (s.steps u) (s.remPrefix u r k₂.val)
    · have hlt21 := nonsupporting_cut_abscissa_lt hm r h₂ h2 hne h₁.1
      linarith
    · push Not at h2
      linarith [h2 k₁]
  · push Not at h1
    by_cases h2 : ∃ j₀ : Fin m,
        det2 (s.steps u) (s.remPrefix u r j₀.val) < det2 (s.steps u) (s.remPrefix u r k₂.val)
    · have hlt21 := nonsupporting_cut_abscissa_lt hm r h₂ h2 hne h₁.1
      linarith [h1 k₂]
    · push Not at h2
      exact hne_x hne (le_antisymm (h1 k₂) (h2 k₁))

/-- **Exposure-free unique-cut lemma (positive sign)**:
under `HasDistinctCutAbscissas u` (in particular, under `IsGeneralPosition`), at most one
insertion `k : Fin m` of `u` yields a simple polygon with `det2 (s.steps u) (s.steps v) > 0`
and `-z ∈ cone°(u, v)`, including supporting cuts. -/
theorem unique_pos_cut {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) {k₁ k₂ : Fin m}
    (h₁ : s.IsGoodPosCut u r k₁) (h₂ : s.IsGoodPosCut u r k₂) : k₁ = k₂ :=
  unique_pos_cut_of_ne_abscissa hm r h₁ h₂
    (fun hne => hasDistinctCutAbscissas_remPrefix_ne hgp r hne)

/-- Cardinality form of the positive-sign exposure-free unique-cut lemma. -/
theorem card_goodPosCut_le_one {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun k : Fin m => s.IsGoodPosCut u r k).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  exact unique_pos_cut hm hgp r (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2

/-- Reflection `(x, y) ↦ (x, -y)` in `GL₂(ℝ)` (reverses `det2`). -/
private def reflectYCut : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' r p := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma det2_reflectYCut (p q : Plane) :
    det2 (reflectYCut p) (reflectYCut q) = -det2 p q := by
  simp only [reflectYCut, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, det2]; ring

/-- **Exposure-free unique-cut lemma (negative sign, sharpest abscissa hypothesis)**. -/
theorem unique_neg_cut_of_ne_abscissa {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    {k₁ k₂ : Fin m} (h₁ : s.IsGoodNegCut u r k₁) (h₂ : s.IsGoodNegCut u r k₂)
    (hne_x : k₁ ≠ k₂ →
      det2 (s.steps u) (s.remPrefix u r k₁.val) ≠ det2 (s.steps u) (s.remPrefix u r k₂.val)) :
    k₁ = k₂ := by
  let s' := s.mapLinear reflectYCut
  have h1' : s'.IsGoodPosCut u r k₁ :=
    ⟨(s.isSimpleWalk_mapLinear reflectYCut _).mpr h₁.1,
     by change 0 < det2 (reflectYCut (s.steps u)) (reflectYCut (s.steps (r k₁).val))
        rw [det2_reflectYCut]; linarith [h₁.2.1],
     inOpenCone_mapLinear reflectYCut h₁.2.2⟩
  have h2' : s'.IsGoodPosCut u r k₂ :=
    ⟨(s.isSimpleWalk_mapLinear reflectYCut _).mpr h₂.1,
     by change 0 < det2 (reflectYCut (s.steps u)) (reflectYCut (s.steps (r k₂).val))
        rw [det2_reflectYCut]; linarith [h₂.2.1],
     inOpenCone_mapLinear reflectYCut h₂.2.2⟩
  refine unique_pos_cut_of_ne_abscissa hm r h1' h2' (fun hne heq => hne_x hne ?_)
  change det2 (reflectYCut (s.steps u)) (s'.remPrefix u r k₁.val) =
      det2 (reflectYCut (s.steps u)) (s'.remPrefix u r k₂.val) at heq
  rw [remPrefix_mapLinear, remPrefix_mapLinear, det2_reflectYCut, det2_reflectYCut] at heq
  linarith

/-- **Exposure-free unique-cut lemma (negative sign)**:
under `HasDistinctCutAbscissas u`, at most one insertion `k : Fin m` of `u` yields a simple
polygon with `det2 (s.steps u) (s.steps v) < 0` and `-z ∈ cone°(u, v)`, including supporting
cuts. -/
theorem unique_neg_cut {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) {k₁ k₂ : Fin m}
    (h₁ : s.IsGoodNegCut u r k₁) (h₂ : s.IsGoodNegCut u r k₂) : k₁ = k₂ :=
  unique_neg_cut_of_ne_abscissa hm r h₁ h₂
    (fun hne => hasDistinctCutAbscissas_remPrefix_ne hgp r hne)

/-- Cardinality form of the negative-sign exposure-free unique-cut lemma. -/
theorem card_goodNegCut_le_one {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun k : Fin m => s.IsGoodNegCut u r k).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  exact unique_neg_cut hm hgp r (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2

/-- **Combined exposure-free unique-cut bound (both signs)**:
at most two insertions of `u` into the fixed cyclic order `r` can yield a simple polygon with
`-z ∈ cone°(u, v)` (at most one per sign of `det2 (s.steps u) (s.steps v)`). -/
theorem card_goodCut_le_two {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u}) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun k : Fin m => s.IsGoodCut u r k).card ≤ 2 := by
  classical
  have hsub : (Finset.univ.filter fun k : Fin m => s.IsGoodCut u r k) ⊆
      (Finset.univ.filter fun k : Fin m => s.IsGoodPosCut u r k) ∪
      (Finset.univ.filter fun k : Fin m => s.IsGoodNegCut u r k) := by
    intro k hk
    have hgood := (Finset.mem_filter.mp hk).2
    have hdet_ne : det2 (s.steps u) (s.steps (r k).val) ≠ 0 := by
      have hA : ({(r k).val} : Finset (Fin (m + 1))).Nonempty := Finset.singleton_nonempty _
      have huA : u ∉ ({(r k).val} : Finset (Fin (m + 1))) := by
        simp [(r k).property.symm]
      have hAu : insert u {(r k).val} ≠ Finset.univ := by
        intro htot
        have hcard := congrArg Finset.card htot
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        have hle : (insert u {(r k).val} : Finset (Fin (m + 1))).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      simpa using hgp {(r k).val} hA huA hAu
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood.1, hneg, hgood.2⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood.1, hpos, hgood.2⟩)
  calc (Finset.univ.filter fun k : Fin m => s.IsGoodCut u r k).card
      ≤ ((Finset.univ.filter fun k : Fin m => s.IsGoodPosCut u r k) ∪
          (Finset.univ.filter fun k : Fin m => s.IsGoodNegCut u r k)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun k : Fin m => s.IsGoodPosCut u r k).card +
          (Finset.univ.filter fun k : Fin m => s.IsGoodNegCut u r k).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (card_goodPosCut_le_one hm hgp r) (card_goodNegCut_le_one hm hgp r)
    _ = 2 := by norm_num

/-! ### Polygonal-block corollary (using actual individual flank steps) -/

/-- **Block unique-cut corollary (positive sign)**:
given a cyclic decomposition of the remaining `m ≥ 2` labels into `B` nonempty polygonal blocks
whose starting positions in the underlying individual-step cyclic order `r` are given by an
injective map `blockStart : Fin B → Fin m`, at most one inter-block cut `b : Fin B` yields a
simple polygon whose actual individual predecessor flank `(r (blockStart b - 1)).val` and actual
individual successor flank `(r (blockStart b)).val` satisfy `det2 u v > 0` and `-z ∈ cone°(u, v)`,
provided distinct block boundaries have distinct `u`-abscissas (in particular, under
`HasDistinctCutAbscissas u` or `IsGeneralPosition`). -/
theorem unique_pos_block_cut {m B : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    (blockStart : Fin B → Fin m) (hinj : Function.Injective blockStart)
    (hdist : ∀ b₁ b₂ : Fin B, b₁ ≠ b₂ →
      det2 (s.steps u) (s.remPrefix u r (blockStart b₁).val) ≠
      det2 (s.steps u) (s.remPrefix u r (blockStart b₂).val))
    {b₁ b₂ : Fin B}
    (h₁ : s.IsGoodPosCut u r (blockStart b₁)) (h₂ : s.IsGoodPosCut u r (blockStart b₂)) :
    b₁ = b₂ :=
  hinj (unique_pos_cut_of_ne_abscissa hm r h₁ h₂ (fun hne =>
    hdist b₁ b₂ (fun h => hne (congrArg blockStart h))))

/-- **Block unique-cut corollary (negative sign)** using actual individual flank steps. -/
theorem unique_neg_block_cut {m B : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    (blockStart : Fin B → Fin m) (hinj : Function.Injective blockStart)
    (hdist : ∀ b₁ b₂ : Fin B, b₁ ≠ b₂ →
      det2 (s.steps u) (s.remPrefix u r (blockStart b₁).val) ≠
      det2 (s.steps u) (s.remPrefix u r (blockStart b₂).val))
    {b₁ b₂ : Fin B}
    (h₁ : s.IsGoodNegCut u r (blockStart b₁)) (h₂ : s.IsGoodNegCut u r (blockStart b₂)) :
    b₁ = b₂ :=
  hinj (unique_neg_cut_of_ne_abscissa hm r h₁ h₂ (fun hne =>
    hdist b₁ b₂ (fun h => hne (congrArg blockStart h))))

/-- Cardinality form of the positive-sign block unique-cut corollary. -/
theorem card_goodPosBlockCut_le_one {m B : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    (blockStart : Fin B → Fin m) (hinj : Function.Injective blockStart) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun b : Fin B => s.IsGoodPosCut u r (blockStart b)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro b₁ hb₁ b₂ hb₂
  exact unique_pos_block_cut hm r blockStart hinj
    (fun c₁ c₂ hne => hasDistinctCutAbscissas_remPrefix_ne hgp r (fun h => hne (hinj h)))
    (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2

/-- Cardinality form of the negative-sign block unique-cut corollary. -/
theorem card_goodNegBlockCut_le_one {m B : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    (blockStart : Fin B → Fin m) (hinj : Function.Injective blockStart) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun b : Fin B => s.IsGoodNegCut u r (blockStart b)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro b₁ hb₁ b₂ hb₂
  exact unique_neg_block_cut hm r blockStart hinj
    (fun c₁ c₂ hne => hasDistinctCutAbscissas_remPrefix_ne hgp r (fun h => hne (hinj h)))
    (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2

/-- Combined two-sign cardinality form of the block unique-cut corollary. -/
theorem card_goodBlockCut_le_two {m B : ℕ} [NeZero m] (hm : 2 ≤ m)
    {s : StepList (m + 1)} {u : Fin (m + 1)} (hgp : s.HasDistinctCutAbscissas u)
    (r : Fin m ≃ {i : Fin (m + 1) // i ≠ u})
    (blockStart : Fin B → Fin m) (hinj : Function.Injective blockStart) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun b : Fin B => s.IsGoodCut u r (blockStart b)).card ≤ 2 := by
  classical
  have hcard : (Finset.univ.filter fun b : Fin B => s.IsGoodCut u r (blockStart b)).card ≤
      (Finset.univ.filter fun k : Fin m => s.IsGoodCut u r k).card := by
    rw [← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  exact le_trans hcard (card_goodCut_le_two hm hgp r)

end StepList

end Rwd
