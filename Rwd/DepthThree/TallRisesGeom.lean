/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.TallRisesComb
public import Rwd.Equivalences

/-!
# Elementary Affine Geometry for Tall-Rise Depth-3 Lists

This module proves the purely affine-geometric lemmas (no topology, no Jordan Curve Theorem)
underlying the all-`n`, arbitrary-direction tall-rise depth-3 theorem (`042`):

1. `seg_hits_vertical_axis` & `seg_hits_lineVal_strip`: explicit convex-combination crossing
   lemmas for segments crossing a vertical or sloped line inside a bounded height strip.
2. `singleton_defective_cross`: a singleton run `(b, t, c)` with `σ(t)` strictly between
   `σ(b)` and `σ(c)` has intersecting rises `b ∩ c ≠ ∅`.
3. `length2_not_isEmbedded_cross`: a length-2 run `(b, t₁, t₂, c)` violating `isEmbedded`
   has an intersection among its three non-adjacent edge pairs `(b, t₂)`, `(t₁, c)`, `(b, c)`.
-/

@[expose] public section

namespace Rwd

namespace TallRisesGeom

open TallRisesComb

/-- Inverse slope `x / y` of a planar vector. -/
noncomputable def slope (v : Plane) : ℝ := v.1 / v.2

/-- Linear functional `L_v(p) = p.1 - (v.1 / v.2) * p.2`, constant along lines parallel to `v`. -/
noncomputable def lineVal (v p : Plane) : ℝ := p.1 - slope v * p.2

lemma lineVal_add (v p q : Plane) : lineVal v (p + q) = lineVal v p + lineVal v q := by
  simp only [lineVal, Prod.fst_add, Prod.snd_add]; ring

lemma lineVal_sub (v p q : Plane) : lineVal v (p - q) = lineVal v p - lineVal v q := by
  simp only [lineVal, Prod.fst_sub, Prod.snd_sub]; ring

lemma lineVal_smul (v : Plane) (t : ℝ) (p : Plane) : lineVal v (t • p) = t * lineVal v p := by
  simp only [lineVal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma lineVal_self {v : Plane} (hv : v.2 ≠ 0) : lineVal v v = 0 := by
  simp only [lineVal, slope]
  field_simp [hv]
  ring

lemma lineVal_eq_mul_sub_slope {v w : Plane} (hw : w.2 ≠ 0) :
    lineVal v w = w.2 * (slope w - slope v) := by
  simp only [lineVal, slope]
  field_simp [hw]

/-! ### Section 1: Explicit Convex-Combination Segment Crossing Lemmas -/

/-- If `p, q` both have `y ∈ [-H, 0]` and `p.1, q.1` have opposite signs (weakly),
then `segment ℝ p q` meets the vertical segment `segment ℝ (0 : Plane) (0, -H)`. -/
lemma seg_hits_vertical_axis {H : ℝ} (hH : 0 < H) {p q : Plane}
    (hp : -H ≤ p.2 ∧ p.2 ≤ 0) (hq : -H ≤ q.2 ∧ q.2 ≤ 0)
    (hx : (p.1 ≤ 0 ∧ 0 ≤ q.1) ∨ (q.1 ≤ 0 ∧ 0 ≤ p.1)) :
    ∃ z : Plane, z ∈ segment ℝ p q ∧ z ∈ segment ℝ (0 : Plane) (0, -H) := by
  have hmem_axis : ∀ y : ℝ, -H ≤ y → y ≤ 0 →
      ((0 : ℝ), y) ∈ segment ℝ (0 : Plane) (0, -H) := fun y hy1 hy2 => by
    refine ⟨1 + y / H, -y / H, ?_, ?_, by ring, ?_⟩
    · have : -1 ≤ y / H := (le_div_iff₀ hH).mpr (by linarith)
      linarith
    · exact div_nonneg (by linarith) hH.le
    · ext <;> simp [div_mul_cancel₀ _ hH.ne']
  by_cases hpeq : p.1 = q.1
  · have hp0 : p.1 = 0 := by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    refine ⟨p, left_mem_segment ℝ p q, ?_⟩
    have hp_eq : p = (0, p.2) := Prod.ext hp0 rfl
    rw [hp_eq]
    exact hmem_axis p.2 hp.1 hp.2
  · let t : ℝ := -p.1 / (q.1 - p.1)
    have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hpeq)
    have ht0 : 0 ≤ t := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have ht1 : t ≤ 1 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpos : 0 < q.1 - p.1 := lt_of_le_of_ne (by linarith) hne.symm
        exact (div_le_one hpos).mpr (by linarith)
      · have hneg : q.1 - p.1 < 0 := lt_of_le_of_ne (by linarith) hne
        rw [div_le_iff_of_neg hneg]; linarith
    let z : Plane := (1 - t) • p + t • q
    have hz_seg : z ∈ segment ℝ p q := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hz1 : z.1 = 0 := by
      dsimp [z, t]
      field_simp [hne]
      ring
    have hz2_lo : -H ≤ z.2 := by dsimp [z]; nlinarith
    have hz2_hi : z.2 ≤ 0 := by dsimp [z]; nlinarith
    refine ⟨z, hz_seg, ?_⟩
    have hz_eq : z = (0, z.2) := Prod.ext hz1 rfl
    rw [hz_eq]
    exact hmem_axis z.2 hz2_lo hz2_hi

/-- If `b.2 > 0`, `a, c` both have `y ∈ [p₀.2, p₀.2 + b.2]`, and `lineVal b a`, `lineVal b c`
straddle `lineVal b p₀`, then `segment ℝ a c` meets `segment ℝ p₀ (p₀ + b)`. -/
lemma seg_hits_lineVal_strip {b p₀ a c : Plane} (hb : 0 < b.2)
    (ha : p₀.2 ≤ a.2 ∧ a.2 ≤ p₀.2 + b.2)
    (hc : p₀.2 ≤ c.2 ∧ c.2 ≤ p₀.2 + b.2)
    (hl : (lineVal b a ≤ lineVal b p₀ ∧ lineVal b p₀ ≤ lineVal b c) ∨
          (lineVal b c ≤ lineVal b p₀ ∧ lineVal b p₀ ≤ lineVal b a)) :
    ∃ z : Plane, z ∈ segment ℝ a c ∧ z ∈ segment ℝ p₀ (p₀ + b) := by
  have hmem_b : ∀ z : Plane, p₀.2 ≤ z.2 → z.2 ≤ p₀.2 + b.2 →
      lineVal b z = lineVal b p₀ → z ∈ segment ℝ p₀ (p₀ + b) := fun z hz1 hz2 hlv => by
    let s : ℝ := (z.2 - p₀.2) / b.2
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hb.le
    have hs1 : s ≤ 1 := (div_le_one hb).mpr (by linarith)
    refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have hlv' : z.1 - p₀.1 = slope b * (z.2 - p₀.2) := by
        simp only [lineVal] at hlv; linarith
      have hsb : s * b.1 = slope b * (z.2 - p₀.2) := by
        simp only [s, slope]; field_simp [hb.ne']
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
      field_simp [hb.ne']
      ring
  let la := lineVal b a - lineVal b p₀
  let lc := lineVal b c - lineVal b p₀
  by_cases hle : la = lc
  · have hla0 : la = 0 := by
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp [la, lc] at hle ⊢ <;> linarith
    exact ⟨a, left_mem_segment ℝ a c, hmem_b a ha.1 ha.2 (by dsimp [la] at hla0; linarith)⟩
  · let t : ℝ := -la / (lc - la)
    have hne : lc - la ≠ 0 := sub_ne_zero.mpr (Ne.symm hle)
    have ht0 : 0 ≤ t := by
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg (by dsimp [la]; linarith) (by dsimp [la, lc]; linarith)
      · exact div_nonneg_of_nonpos (by dsimp [la]; linarith) (by dsimp [la, lc]; linarith)
    have ht1 : t ≤ 1 := by
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpos : 0 < lc - la := lt_of_le_of_ne (by dsimp [la, lc]; linarith) hne.symm
        exact (div_le_one hpos).mpr (by dsimp [la, lc]; linarith)
      · have hneg : lc - la < 0 := lt_of_le_of_ne (by dsimp [la, lc]; linarith) hne
        rw [div_le_iff_of_neg hneg]; dsimp [la, lc]; linarith
    let z : Plane := (1 - t) • a + t • c
    have hz_seg : z ∈ segment ℝ a c := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hz_lv : lineVal b z = lineVal b p₀ := by
      have hlin : lineVal b z = (1 - t) * lineVal b a + t * lineVal b c := by
        rw [lineVal_add, lineVal_smul, lineVal_smul]
      rw [hlin]
      dsimp [t, la, lc] at hne ⊢
      field_simp [hne]
      ring
    exact ⟨z, hz_seg, hmem_b z (by dsimp [z]; nlinarith) (by dsimp [z]; nlinarith) hz_lv⟩

/-! ### Section 2: Defective Singleton and Length-2 Run Crossing Lemmas -/

/-- A singleton run `(b, t, c)` with `t.2 < 0`, `-t.2 < b.2`, `-t.2 < c.2`, and
`(slope t - slope b) * (slope t - slope c) < 0` has intersecting rises `b` and `c`. -/
lemma singleton_defective_cross {b t c Q₀ : Plane}
    (ht : t.2 < 0) (hb : -t.2 < b.2) (hc : -t.2 < c.2)
    (hbrk : (slope t - slope b) * (slope t - slope c) < 0) :
    ∃ z : Plane, z ∈ segment ℝ (Q₀ - b) Q₀ ∧ z ∈ segment ℝ (Q₀ + t) (Q₀ + t + c) := by
  have hb0 : 0 < b.2 := by linarith
  have hc0 : 0 < c.2 := by linarith
  let s : ℝ := -t.2 / c.2
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hc0.le
  have hs1 : s ≤ 1 := (div_le_one hc0).mpr (by linarith)
  let C₀ : Plane := (1 - s) • (Q₀ + t) + s • (Q₀ + t + c)
  have hC₀_y : C₀.2 = Q₀.2 := by
    simp only [C₀, s, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [hc0.ne']
    ring
  have hlv_Qt : lineVal b (Q₀ + t) - lineVal b (Q₀ - b) = (-t.2) * (slope b - slope t) := by
    rw [lineVal_add, lineVal_sub, lineVal_self hb0.ne', sub_zero]
    have h1 := lineVal_eq_mul_sub_slope (v := b) (w := t) ht.ne
    linarith
  have hlv_C₀ : lineVal b C₀ - lineVal b (Q₀ - b) = (-t.2) * (slope c - slope t) := by
    have hC₀_eq : C₀ = Q₀ + t + s • c := by
      ext <;> simp only [C₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    rw [hC₀_eq, lineVal_add, lineVal_add, lineVal_sub, lineVal_self hb0.ne', sub_zero,
      lineVal_smul]
    have h1 := lineVal_eq_mul_sub_slope (v := b) (w := t) ht.ne
    have h2 := lineVal_eq_mul_sub_slope (v := b) (w := c) hc0.ne'
    dsimp [s]
    rw [h1, h2]
    field_simp [hc0.ne']
    ring
  have hprod : (lineVal b (Q₀ + t) - lineVal b (Q₀ - b)) *
      (lineVal b C₀ - lineVal b (Q₀ - b)) < 0 := by
    rw [hlv_Qt, hlv_C₀]
    have hpos : 0 < (-t.2) ^ 2 := sq_pos_of_pos (by linarith)
    have : (-t.2) * (slope b - slope t) * ((-t.2) * (slope c - slope t)) =
        (-t.2) ^ 2 * ((slope t - slope b) * (slope t - slope c)) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg hpos hbrk
  have hstraddle :
      (lineVal b (Q₀ + t) ≤ lineVal b (Q₀ - b) ∧ lineVal b (Q₀ - b) ≤ lineVal b C₀) ∨
      (lineVal b C₀ ≤ lineVal b (Q₀ - b) ∧ lineVal b (Q₀ - b) ≤ lineVal b (Q₀ + t)) := by
    rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  have hsub_eq : Q₀ - b + b = Q₀ := sub_add_cancel Q₀ b
  obtain ⟨z, hz1, hz2⟩ := seg_hits_lineVal_strip (b := b) (p₀ := Q₀ - b)
    (a := Q₀ + t) (c := C₀) hb0
    ⟨by simp; linarith, by simp; linarith⟩
    ⟨by rw [hC₀_y]; simp; linarith, by rw [hC₀_y]; simp⟩
    hstraddle
  rw [hsub_eq] at hz2
  rcases hz1 with ⟨u, v, hu, hv, huv, rfl⟩
  have hu_eq : u = 1 - v := by linarith
  refine ⟨u • (Q₀ + t) + v • C₀, hz2, 1 - v * s, v * s, ?_, mul_nonneg hv hs0, by ring, ?_⟩
  · nlinarith
  · rw [hu_eq]
    ext <;> simp only [C₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

/-- A length-2 run `(b, t₁, t₂, c)` with `t₁.2 < 0`, `t₂.2 < 0`, `-(t₁.2 + t₂.2) < b.2, c.2`,
and distinct slopes that violates `isEmbedded` has an intersection among its three non-adjacent
edge pairs `(b, t₂)`, `(t₁, c)`, or `(b, c)`. -/
lemma length2_not_isEmbedded_cross {b t₁ t₂ c Q₀ : Plane}
    (ht₁ : t₁.2 < 0) (ht₂ : t₂.2 < 0)
    (hb : -(t₁.2 + t₂.2) < b.2) (hc : -(t₁.2 + t₂.2) < c.2)
    (hB1 : slope b ≠ slope t₁) (hBv : slope b ≠ slope (t₁ + t₂))
    (hC2 : slope c ≠ slope t₂) (hCv : slope c ≠ slope (t₁ + t₂))
    (hnot : ¬ isEmbedded (slope b) (slope c) (slope t₁) (slope t₂) (slope (t₁ + t₂))) :
    (∃ z, z ∈ segment ℝ (Q₀ - b) Q₀ ∧ z ∈ segment ℝ (Q₀ + t₁) (Q₀ + t₁ + t₂)) ∨
    (∃ z, z ∈ segment ℝ Q₀ (Q₀ + t₁) ∧ z ∈ segment ℝ (Q₀ + t₁ + t₂) (Q₀ + t₁ + t₂ + c)) ∨
    (∃ z, z ∈ segment ℝ (Q₀ - b) Q₀ ∧ z ∈ segment ℝ (Q₀ + t₁ + t₂) (Q₀ + t₁ + t₂ + c)) := by
  have hb0 : 0 < b.2 := by linarith
  have hc0 : 0 < c.2 := by linarith
  have ht12 : (t₁ + t₂).2 < 0 := by simp; linarith
  by_cases h1 : (slope t₁ - slope b) * (slope (t₁ + t₂) - slope b) < 0
  · left
    have hlv1 : lineVal b (Q₀ + t₁) - lineVal b (Q₀ - b) = t₁.2 * (slope t₁ - slope b) := by
      rw [lineVal_add, lineVal_sub, lineVal_self hb0.ne', sub_zero, add_sub_cancel_left]
      exact lineVal_eq_mul_sub_slope ht₁.ne
    have hlv2 : lineVal b (Q₀ + t₁ + t₂) - lineVal b (Q₀ - b) =
        (t₁ + t₂).2 * (slope (t₁ + t₂) - slope b) := by
      rw [add_assoc, lineVal_add, lineVal_sub, lineVal_self hb0.ne', sub_zero, add_sub_cancel_left]
      exact lineVal_eq_mul_sub_slope ht12.ne
    have hprod : (lineVal b (Q₀ + t₁) - lineVal b (Q₀ - b)) *
        (lineVal b (Q₀ + t₁ + t₂) - lineVal b (Q₀ - b)) < 0 := by
      rw [hlv1, hlv2]
      have hpos : 0 < t₁.2 * (t₁ + t₂).2 := mul_pos_of_neg_of_neg ht₁ ht12
      have : t₁.2 * (slope t₁ - slope b) * ((t₁ + t₂).2 * (slope (t₁ + t₂) - slope b)) =
          (t₁.2 * (t₁ + t₂).2) * ((slope t₁ - slope b) * (slope (t₁ + t₂) - slope b)) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg hpos h1
    have hstr :
        (lineVal b (Q₀ + t₁) ≤ lineVal b (Q₀ - b) ∧
          lineVal b (Q₀ - b) ≤ lineVal b (Q₀ + t₁ + t₂)) ∨
        (lineVal b (Q₀ + t₁ + t₂) ≤ lineVal b (Q₀ - b) ∧
          lineVal b (Q₀ - b) ≤ lineVal b (Q₀ + t₁)) := by
      rcases mul_neg_iff.mp hprod with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    obtain ⟨z, hz1, hz2⟩ := seg_hits_lineVal_strip (b := b) (p₀ := Q₀ - b)
      (a := Q₀ + t₁) (c := Q₀ + t₁ + t₂) hb0
      ⟨by simp; linarith, by simp; linarith⟩
      ⟨by simp; linarith, by simp; linarith⟩ hstr
    rw [sub_add_cancel] at hz2
    exact ⟨z, hz2, hz1⟩
  · by_cases h2 : (slope (t₁ + t₂) - slope c) * (slope t₂ - slope c) < 0
    · right; left
      have hlv0 : lineVal c Q₀ - lineVal c (Q₀ + t₁ + t₂) =
          -(t₁ + t₂).2 * (slope (t₁ + t₂) - slope c) := by
        rw [add_assoc, lineVal_add]
        have := lineVal_eq_mul_sub_slope (v := c) (w := t₁ + t₂) ht12.ne
        linarith
      have hlv1 : lineVal c (Q₀ + t₁) - lineVal c (Q₀ + t₁ + t₂) =
          -t₂.2 * (slope t₂ - slope c) := by
        rw [lineVal_add (p := Q₀ + t₁) (q := t₂)]
        have := lineVal_eq_mul_sub_slope (v := c) (w := t₂) ht₂.ne
        linarith
      have hprod : (lineVal c Q₀ - lineVal c (Q₀ + t₁ + t₂)) *
          (lineVal c (Q₀ + t₁) - lineVal c (Q₀ + t₁ + t₂)) < 0 := by
        rw [hlv0, hlv1]
        have hpos : 0 < (-(t₁ + t₂).2) * (-t₂.2) := mul_pos (by linarith) (by linarith)
        have : (-(t₁ + t₂).2 * (slope (t₁ + t₂) - slope c)) * (-t₂.2 * (slope t₂ - slope c)) =
            ((-(t₁ + t₂).2) * (-t₂.2)) * ((slope (t₁ + t₂) - slope c) * (slope t₂ - slope c)) := by
          ring
        rw [this]; exact mul_neg_of_pos_of_neg hpos h2
      have hstr :
          (lineVal c Q₀ ≤ lineVal c (Q₀ + t₁ + t₂) ∧
            lineVal c (Q₀ + t₁ + t₂) ≤ lineVal c (Q₀ + t₁)) ∨
          (lineVal c (Q₀ + t₁) ≤ lineVal c (Q₀ + t₁ + t₂) ∧
            lineVal c (Q₀ + t₁ + t₂) ≤ lineVal c Q₀) := by
        rcases mul_neg_iff.mp hprod with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      exact seg_hits_lineVal_strip (b := c) (p₀ := Q₀ + t₁ + t₂)
        (a := Q₀) (c := Q₀ + t₁) hc0
        ⟨by simp; linarith, by simp; linarith⟩
        ⟨by simp; linarith, by simp; linarith⟩ hstr
    · right; right
      have h3 : (slope (t₁ + t₂) - slope b) * (slope (t₁ + t₂) - slope c) < 0 := by
        have h1' : 0 < (slope t₁ - slope b) * (slope (t₁ + t₂) - slope b) :=
          lt_of_le_of_ne (not_lt.mp h1)
            (mul_ne_zero (sub_ne_zero.mpr hB1.symm) (sub_ne_zero.mpr hBv.symm)).symm
        have h2' : 0 < (slope (t₁ + t₂) - slope c) * (slope t₂ - slope c) :=
          lt_of_le_of_ne (not_lt.mp h2)
            (mul_ne_zero (sub_ne_zero.mpr hCv.symm) (sub_ne_zero.mpr hC2.symm)).symm
        by_contra h3n
        have h3' : 0 < (slope (t₁ + t₂) - slope b) * (slope (t₁ + t₂) - slope c) :=
          lt_of_le_of_ne (not_lt.mp h3n)
            (mul_ne_zero (sub_ne_zero.mpr hBv.symm) (sub_ne_zero.mpr hCv.symm)).symm
        apply hnot
        rcases lt_or_gt_of_ne hBv.symm with hvb | hvb
        · right
          have hvc : slope (t₁ + t₂) - slope c < 0 := by nlinarith
          have hx : slope t₁ - slope b < 0 := by nlinarith
          have hy : slope t₂ - slope c < 0 := by nlinarith
          exact ⟨hx, sub_neg.mpr hvb, hy, hvc⟩
        · left
          have hvb' : 0 < slope (t₁ + t₂) - slope b := sub_pos.mpr hvb
          have hvc : 0 < slope (t₁ + t₂) - slope c := by nlinarith
          have hx : 0 < slope t₁ - slope b := by nlinarith
          have hy : 0 < slope t₂ - slope c := by nlinarith
          exact ⟨hx, hvb', hy, hvc⟩
      simpa [add_assoc] using singleton_defective_cross (b := b) (t := t₁ + t₂) (c := c) (Q₀ := Q₀)
        ht12 (by simpa using hb) (by simpa using hc) h3

end TallRisesGeom

end Rwd
