/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Fiber.PeriodicLift

/-!
# Signed Distance-`(m - 1)` Zero-Sum Theorem (100% JCT-Free)

This module formalizes the purely algebraic **Signed Distance-`(m - 1)` Zero-Sum Theorem**
underlying Lemma 2 of Theorem 3 (`f_x = n - 3`, `n ≥ 6`):

1. `xIntercept`, `rhoZ`, `lamZ`, and `segInterZ`: elementary rightward/leftward horizontal
   ray-casting indicators and signed segment intersection number `I_ℤ([A, B], [C, D]) ∈ {-1, 0, 1}`.
2. `segCoboundary`: for any two generic directed segments `[A, B]` and `[C, D]`,
   `segInterZ A B C D = (rhoZ A C D - rhoZ B C D) + (lamZ C A B - lamZ D A B)`.
3. `lower_triangle_telescope`: summing `segCoboundary` over `0 ≤ j < i < m` for `E_i` and the
   perturbed translate `F_j = E_{j+m} + (ε², ε)` yields `if 0 < β then 1 else 0`.
4. `corner_term_eq`: when `E_0 ∩ E_{m-1} ≠ ∅` (so `α > β`), the corner term
   `segInterZ (P_{m-1}) (P_m) (Q_0) (Q_1)` also equals `if 0 < β then 1 else 0`.
5. `dist_m_sub_one_signed_sum_zero`: subtracting the corner term and killing all
   distance-`≤ (m - 2)` terms proves `∑ r ∈ range (m - 1), segInterZ E_{r+1} E_{r+m} = 0`,
   ruling out a unique second distance-`(m - 1)` crossing.
-/

@[expose] public section

namespace Rwd

namespace Fiber

section Coboundary

/-- The `x`-coordinate of the line through `a` and `b` at height `y`. -/
noncomputable def xIntercept (a b : Plane) (y : ℝ) : ℝ :=
  a.1 + (b.1 - a.1) / (b.2 - a.2) * (y - a.2)

lemma xIntercept_symm {a b : Plane} (hne : a.2 ≠ b.2) (y : ℝ) :
    xIntercept b a y = xIntercept a b y := by
  unfold xIntercept
  have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2 : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h1, h2]
  ring

lemma xIntercept_left {a b : Plane} : xIntercept a b a.2 = a.1 := by
  simp [xIntercept]

lemma xIntercept_right {a b : Plane} (hne : a.2 ≠ b.2) : xIntercept a b b.2 = b.1 := by
  unfold xIntercept
  have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [h1]
  ring

/-- Rightward signed horizontal ray-casting indicator `ρ_ℤ(p, [a, b])`. -/
noncomputable def rhoZ (p a b : Plane) : ℤ :=
  if a.2 < p.2 ∧ p.2 < b.2 ∧ p.1 < xIntercept a b p.2 then 1
  else if b.2 < p.2 ∧ p.2 < a.2 ∧ p.1 < xIntercept a b p.2 then -1
  else 0

/-- Leftward signed horizontal ray-casting indicator `λ_ℤ(p, [a, b])`. -/
noncomputable def lamZ (p a b : Plane) : ℤ :=
  if a.2 < p.2 ∧ p.2 < b.2 ∧ xIntercept a b p.2 < p.1 then 1
  else if b.2 < p.2 ∧ p.2 < a.2 ∧ xIntercept a b p.2 < p.1 then -1
  else 0

open Classical in
/-- Signed intersection number `I_ℤ([a, b], [c, d]) ∈ {-1, 0, 1}`. -/
noncomputable def segInterZ (a b c d : Plane) : ℤ :=
  if ¬ Disjoint (closedSeg a b) (closedSeg c d) then
    if 0 < det2 (b - a) (d - c) then 1
    else if det2 (b - a) (d - c) < 0 then -1
    else 0
  else 0

lemma rhoZ_swap (p a b : Plane) : rhoZ p b a = -rhoZ p a b := by
  unfold rhoZ
  by_cases hne : a.2 = b.2
  · rw [hne]; split_ifs <;> linarith
  · rw [xIntercept_symm hne]
    split_ifs <;> first | rfl | linarith

lemma lamZ_swap (p a b : Plane) : lamZ p b a = -lamZ p a b := by
  unfold lamZ
  by_cases hne : a.2 = b.2
  · rw [hne]; split_ifs <;> linarith
  · rw [xIntercept_symm hne]
    split_ifs <;> first | rfl | linarith

lemma segInterZ_swap_left (a b c d : Plane) : segInterZ b a c d = -segInterZ a b c d := by
  unfold segInterZ
  rw [closedSeg_symm b a]
  have hdet : det2 (a - b) (d - c) = -det2 (b - a) (d - c) := by
    rw [show a - b = -(b - a) by abel, det2_neg_left]
  rw [hdet]
  split_ifs <;> linarith

lemma segInterZ_swap_right (a b c d : Plane) : segInterZ a b d c = -segInterZ a b c d := by
  unfold segInterZ
  rw [closedSeg_symm d c]
  have hdet : det2 (b - a) (c - d) = -det2 (b - a) (d - c) := by
    rw [show c - d = -(d - c) by abel, det2_neg_right]
  rw [hdet]
  split_ifs <;> linarith

/-- A point `p` with `a.2 ≤ p.2 ≤ b.2` (`a.2 < b.2`) lies on `closedSeg a b` iff
`p.1 = xIntercept a b p.2`. -/
private lemma mem_closedSeg_iff_xIntercept {a b p : Plane} (hab : a.2 < b.2) :
    p ∈ closedSeg a b ↔ a.2 ≤ p.2 ∧ p.2 ≤ b.2 ∧ p.1 = xIntercept a b p.2 := by
  have hden : 0 < b.2 - a.2 := by linarith
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1, ht.2]
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1, ht.2]
    · unfold xIntercept
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hden.ne']
      ring
  · rintro ⟨hy1, hy2, hx⟩
    refine ⟨(p.2 - a.2) / (b.2 - a.2), ⟨div_nonneg (by linarith) hden.le,
      (div_le_one hden).mpr (by linarith)⟩, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      rw [hx]; unfold xIntercept; field_simp [hden.ne']
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      field_simp [hden.ne']; ring

/-- Core case of `segCoboundary`: `a.2 < b.2` and `c.2 < d.2`. -/
private lemma segCoboundary_up {a b c d : Plane}
    (hab : a.2 < b.2) (hcd : c.2 < d.2)
    (hac : a.2 ≠ c.2) (had : a.2 ≠ d.2) (hbc : b.2 ≠ c.2) (hbd : b.2 ≠ d.2)
    (ha_not : a ∉ closedSeg c d) (hb_not : b ∉ closedSeg c d)
    (hc_not : c ∉ closedSeg a b) (hd_not : d ∉ closedSeg a b) :
    segInterZ a b c d = (rhoZ a c d - rhoZ b c d) + (lamZ c a b - lamZ d a b) := by
  let yLo : ℝ := max a.2 c.2
  let yHi : ℝ := min b.2 d.2
  let h : ℝ → ℝ := fun y => xIntercept c d y - xIntercept a b y
  -- Case 1: disjoint `y`-intervals (`yHi < yLo`)
  by_cases hdisj_y : yHi < yLo
  · have hdisj : Disjoint (closedSeg a b) (closedSeg c d) := by
      rw [Set.disjoint_iff]
      rintro p ⟨hp1, hp2⟩
      rw [mem_closedSeg_iff_xIntercept hab] at hp1
      rw [mem_closedSeg_iff_xIntercept hcd] at hp2
      have : yLo ≤ p.2 := max_le hp1.1 hp2.1
      have : p.2 ≤ yHi := le_min hp1.2.1 hp2.2.1
      linarith
    have hr1 : rhoZ a c d = 0 := by
      unfold rhoZ; split_ifs with h1 h2 <;> [skip; linarith; rfl]
      have : yLo ≤ yHi := by
        dsimp [yLo, yHi]; exact max_le (le_min hab.le h1.2.1.le) (le_min (by linarith) hcd.le)
      linarith
    have hr2 : rhoZ b c d = 0 := by
      unfold rhoZ; split_ifs with h1 h2 <;> [skip; linarith; rfl]
      have : yLo ≤ yHi := by
        dsimp [yLo, yHi]; exact max_le (le_min hab.le (by linarith)) (le_min h1.1.le hcd.le)
      linarith
    have hl1 : lamZ c a b = 0 := by
      unfold lamZ; split_ifs with h1 h2 <;> [skip; linarith; rfl]
      have : yLo ≤ yHi := by
        dsimp [yLo, yHi]; exact max_le (le_min hab.le (by linarith)) (le_min h1.2.1.le hcd.le)
      linarith
    have hl2 : lamZ d a b = 0 := by
      unfold lamZ; split_ifs with h1 h2 <;> [skip; linarith; rfl]
      have : yLo ≤ yHi := by
        dsimp [yLo, yHi]; exact max_le (le_min hab.le h1.1.le) (le_min (by linarith) hcd.le)
      linarith
    simp [segInterZ, hdisj, hr1, hr2, hl1, hl2]
  · -- Case 2: overlapping `y`-intervals (`yLo < yHi`, strict since all 4 `y`-coords are distinct)
    have hy_lt : yLo < yHi := by
      have hle : yLo ≤ yHi := not_lt.mp hdisj_y
      refine lt_of_le_of_ne hle fun heq => ?_
      dsimp [yLo, yHi] at heq
      rcases max_choice a.2 c.2 with h1 | h1 <;> rcases min_choice b.2 d.2 with h2 | h2
      · exact hab.ne (by linarith)
      · exact had (by linarith)
      · exact hbc.symm (by linarith)
      · exact hcd.ne (by linarith)
    -- `h yLo ≠ 0` and `h yHi ≠ 0` (no endpoint on the opposite segment)
    have hLo_ne : h yLo ≠ 0 := by
      intro h0
      dsimp [h, yLo] at h0
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · rw [max_eq_right hlt.le, xIntercept_left] at h0
        have hc_in : c ∈ closedSeg a b := (mem_closedSeg_iff_xIntercept hab).mpr
          ⟨hlt.le, by
            have : c.2 < yHi := by dsimp [yLo, yHi] at hy_lt; linarith [le_max_right a.2 c.2]
            exact le_trans this.le (min_le_left _ _), by linarith⟩
        exact hc_not hc_in
      · rw [max_eq_left hgt.le, xIntercept_left] at h0
        have ha_in : a ∈ closedSeg c d := (mem_closedSeg_iff_xIntercept hcd).mpr
          ⟨hgt.le, by
            have : a.2 < yHi := by dsimp [yLo, yHi] at hy_lt; linarith [le_max_left a.2 c.2]
            exact le_trans this.le (min_le_right _ _), by linarith⟩
        exact ha_not ha_in
    have hHi_ne : h yHi ≠ 0 := by
      intro h0
      dsimp [h, yHi] at h0
      rcases lt_or_gt_of_ne hbd with hlt | hgt
      · rw [min_eq_left hlt.le, xIntercept_right hab.ne] at h0
        have hb_in : b ∈ closedSeg c d := (mem_closedSeg_iff_xIntercept hcd).mpr
          ⟨by have : yLo < b.2 := by dsimp [yLo, yHi] at hy_lt; linarith [min_le_left b.2 d.2]
              exact le_trans (le_max_right _ _) this.le, hlt.le, by linarith⟩
        exact hb_not hb_in
      · rw [min_eq_right hgt.le, xIntercept_right hcd.ne] at h0
        have hd_in : d ∈ closedSeg a b := (mem_closedSeg_iff_xIntercept hab).mpr
          ⟨by have : yLo < d.2 := by dsimp [yLo, yHi] at hy_lt; linarith [min_le_right b.2 d.2]
              exact le_trans (le_max_left _ _) this.le, hgt.le, by linarith⟩
        exact hd_not hd_in
    -- Evaluate `rhoZ a c d + lamZ c a b = if 0 < h yLo then 1 else 0`
    have hsum_lo : rhoZ a c d + lamZ c a b = if 0 < h yLo then 1 else 0 := by
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · have hr : rhoZ a c d = 0 := by unfold rhoZ; split_ifs <;> linarith
        have hcb : c.2 < b.2 :=
          lt_of_le_of_lt (le_max_right a.2 c.2) (lt_of_lt_of_le hy_lt (min_le_left _ _))
        have hyl : h yLo = c.1 - xIntercept a b c.2 := by
          dsimp [h, yLo]; rw [max_eq_right hlt.le, xIntercept_left]
        rw [hr, zero_add, hyl]
        unfold lamZ
        by_cases hpos : 0 < c.1 - xIntercept a b c.2
        · have h1 : a.2 < c.2 ∧ c.2 < b.2 ∧ xIntercept a b c.2 < c.1 := ⟨hlt, hcb, by linarith⟩
          simp [h1, hpos]
        · have h1 : ¬ (a.2 < c.2 ∧ c.2 < b.2 ∧ xIntercept a b c.2 < c.1) := by
            intro hx; linarith [hx.2.2]
          have h2 : ¬ (b.2 < c.2 ∧ c.2 < a.2 ∧ xIntercept a b c.2 < c.1) := by
            intro hx; linarith [hx.2.1]
          simp [h1, h2, hpos]
      · have hl : lamZ c a b = 0 := by unfold lamZ; split_ifs <;> linarith
        have had' : a.2 < d.2 :=
          lt_of_le_of_lt (le_max_left a.2 c.2) (lt_of_lt_of_le hy_lt (min_le_right _ _))
        have hyl : h yLo = xIntercept c d a.2 - a.1 := by
          dsimp [h, yLo]; rw [max_eq_left hgt.le, xIntercept_left]
        rw [hl, add_zero, hyl]
        unfold rhoZ
        by_cases hpos : 0 < xIntercept c d a.2 - a.1
        · have h1 : c.2 < a.2 ∧ a.2 < d.2 ∧ a.1 < xIntercept c d a.2 := ⟨hgt, had', by linarith⟩
          simp [h1, hpos]
        · have h1 : ¬ (c.2 < a.2 ∧ a.2 < d.2 ∧ a.1 < xIntercept c d a.2) := by
            intro hx; linarith [hx.2.2]
          have h2 : ¬ (d.2 < a.2 ∧ a.2 < c.2 ∧ a.1 < xIntercept c d a.2) := by
            intro hx; linarith [hx.2.1]
          simp [h1, h2, hpos]
    -- Evaluate `rhoZ b c d + lamZ d a b = if 0 < h yHi then 1 else 0`
    have hsum_hi : rhoZ b c d + lamZ d a b = if 0 < h yHi then 1 else 0 := by
      rcases lt_or_gt_of_ne hbd with hlt | hgt
      · have hl : lamZ d a b = 0 := by unfold lamZ; split_ifs <;> linarith
        have hcb : c.2 < b.2 :=
          lt_of_le_of_lt (le_max_right a.2 c.2) (lt_of_lt_of_le hy_lt (min_le_left _ _))
        have hyh : h yHi = xIntercept c d b.2 - b.1 := by
          dsimp [h, yHi]; rw [min_eq_left hlt.le, xIntercept_right hab.ne]
        rw [hl, add_zero, hyh]
        unfold rhoZ
        by_cases hpos : 0 < xIntercept c d b.2 - b.1
        · have h1 : c.2 < b.2 ∧ b.2 < d.2 ∧ b.1 < xIntercept c d b.2 := ⟨hcb, hlt, by linarith⟩
          simp [h1, hpos]
        · have h1 : ¬ (c.2 < b.2 ∧ b.2 < d.2 ∧ b.1 < xIntercept c d b.2) := by
            intro hx; linarith [hx.2.2]
          have h2 : ¬ (d.2 < b.2 ∧ b.2 < c.2 ∧ b.1 < xIntercept c d b.2) := by
            intro hx; linarith [hx.2.1]
          simp [h1, h2, hpos]
      · have hr : rhoZ b c d = 0 := by unfold rhoZ; split_ifs <;> linarith
        have had' : a.2 < d.2 :=
          lt_of_le_of_lt (le_max_left a.2 c.2) (lt_of_lt_of_le hy_lt (min_le_right _ _))
        have hyh : h yHi = d.1 - xIntercept a b d.2 := by
          dsimp [h, yHi]; rw [min_eq_right hgt.le, xIntercept_right hcd.ne]
        rw [hr, zero_add, hyh]
        unfold lamZ
        by_cases hpos : 0 < d.1 - xIntercept a b d.2
        · have h1 : a.2 < d.2 ∧ d.2 < b.2 ∧ xIntercept a b d.2 < d.1 := ⟨had', hgt, by linarith⟩
          simp [h1, hpos]
        · have h1 : ¬ (a.2 < d.2 ∧ d.2 < b.2 ∧ xIntercept a b d.2 < d.1) := by
            intro hx; linarith [hx.2.2]
          have h2 : ¬ (b.2 < d.2 ∧ d.2 < a.2 ∧ xIntercept a b d.2 < d.1) := by
            intro hx; linarith [hx.2.1]
          simp [h1, h2, hpos]
    -- Affine relation between `h yHi - h yLo` and `det2 (b - a) (d - c)`
    have hslope : h yHi - h yLo =
        -(yHi - yLo) * det2 (b - a) (d - c) / ((b.2 - a.2) * (d.2 - c.2)) := by
      have h1 : b.2 - a.2 ≠ 0 := (sub_pos.mpr hab).ne'
      have h2 : d.2 - c.2 ≠ 0 := (sub_pos.mpr hcd).ne'
      dsimp [h]; unfold xIntercept det2
      simp only [Prod.fst_sub, Prod.snd_sub]
      field_simp [h1, h2]
      ring
    have hden_pos : 0 < (b.2 - a.2) * (d.2 - c.2) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
    have haff : ∀ y, h y = ((yHi - y) * h yLo + (y - yLo) * h yHi) / (yHi - yLo) := by
      intro y
      have h1 : b.2 - a.2 ≠ 0 := (sub_pos.mpr hab).ne'
      have h2 : d.2 - c.2 ≠ 0 := (sub_pos.mpr hcd).ne'
      have h3 : yHi - yLo ≠ 0 := (sub_pos.mpr hy_lt).ne'
      dsimp [h]; unfold xIntercept
      field_simp [h1, h2, h3]
      ring
    have hrhs : (rhoZ a c d - rhoZ b c d) + (lamZ c a b - lamZ d a b) =
        (if 0 < h yLo then (1 : ℤ) else 0) - (if 0 < h yHi then 1 else 0) := by omega
    rw [hrhs]
    -- Compare the 4 sign combinations of `h yLo` and `h yHi`
    by_cases h1 : 0 < h yLo <;> by_cases h2 : 0 < h yHi
    · -- Both > 0 → `h y > 0` on `[yLo, yHi]` → disjoint!
      have hdisj : Disjoint (closedSeg a b) (closedSeg c d) := by
        rw [Set.disjoint_iff]
        rintro p ⟨hp1, hp2⟩
        rw [mem_closedSeg_iff_xIntercept hab] at hp1
        rw [mem_closedSeg_iff_xIntercept hcd] at hp2
        have hp_lo : yLo ≤ p.2 := max_le hp1.1 hp2.1
        have hp_hi : p.2 ≤ yHi := le_min hp1.2.1 hp2.2.1
        have hp_zero : h p.2 = 0 := by dsimp [h]; linarith [hp1.2.2, hp2.2.2]
        have hp_pos : 0 < h p.2 := by
          rw [haff]
          refine div_pos ?_ (sub_pos.mpr hy_lt)
          rcases eq_or_lt_of_le hp_lo with heq | hlt <;> nlinarith
        linarith
      simp [segInterZ, hdisj, h1, h2]
    · -- `h yLo > 0` and `h yHi < 0` → unique intersection & `det2 > 0`
      have h2' : h yHi < 0 := lt_of_le_of_ne (not_lt.mp h2) hHi_ne
      have hdet_pos : 0 < det2 (b - a) (d - c) := by
        have hneg : -(yHi - yLo) * det2 (b - a) (d - c) / ((b.2 - a.2) * (d.2 - c.2)) < 0 := by
          rw [← hslope]; linarith
        have hnum : -(yHi - yLo) * det2 (b - a) (d - c) < 0 :=
          (div_neg_iff.mp hneg).resolve_left (fun hc => by linarith [hc.2]) |>.1
        nlinarith [sub_pos.mpr hy_lt]
      have hinter : ¬ Disjoint (closedSeg a b) (closedSeg c d) := by
        rw [Set.not_disjoint_iff]
        let yStar : ℝ := (h yLo * yHi - h yHi * yLo) / (h yLo - h yHi)
        have hdy : 0 < h yLo - h yHi := by linarith
        have hy1 : yLo ≤ yStar := (le_div_iff₀ hdy).mpr (by nlinarith)
        have hy2 : yStar ≤ yHi := (div_le_iff₀ hdy).mpr (by nlinarith)
        have hzero : h yStar = 0 := by
          rw [haff]; dsimp [yStar]
          have h3 : yHi - yLo ≠ 0 := (sub_pos.mpr hy_lt).ne'
          field_simp [hdy.ne', h3]; ring
        refine ⟨(xIntercept a b yStar, yStar),
          (mem_closedSeg_iff_xIntercept hab).mpr
            ⟨le_trans (le_max_left _ _) hy1, le_trans hy2 (min_le_left _ _), rfl⟩,
          (mem_closedSeg_iff_xIntercept hcd).mpr
            ⟨le_trans (le_max_right _ _) hy1, le_trans hy2 (min_le_right _ _),
              by dsimp [h] at hzero; linarith⟩⟩
      simp only [segInterZ, hinter, hdet_pos, h1, h2, ↓reduceIte]; rfl
    · -- `h yLo < 0` and `h yHi > 0` → unique intersection & `det2 < 0`
      have h1' : h yLo < 0 := lt_of_le_of_ne (not_lt.mp h1) hLo_ne
      have hdet_neg : det2 (b - a) (d - c) < 0 := by
        have hpos : 0 < -(yHi - yLo) * det2 (b - a) (d - c) / ((b.2 - a.2) * (d.2 - c.2)) := by
          rw [← hslope]; linarith
        have hnum : 0 < -(yHi - yLo) * det2 (b - a) (d - c) :=
          (div_pos_iff.mp hpos).resolve_right (fun hc => by linarith [hc.2]) |>.1
        nlinarith [sub_pos.mpr hy_lt]
      have hinter : ¬ Disjoint (closedSeg a b) (closedSeg c d) := by
        rw [Set.not_disjoint_iff]
        let yStar : ℝ := (h yHi * yLo - h yLo * yHi) / (h yHi - h yLo)
        have hdy : 0 < h yHi - h yLo := by linarith
        have hy1 : yLo ≤ yStar := (le_div_iff₀ hdy).mpr (by nlinarith)
        have hy2 : yStar ≤ yHi := (div_le_iff₀ hdy).mpr (by nlinarith)
        have hzero : h yStar = 0 := by
          rw [haff]; dsimp [yStar]
          have h3 : yHi - yLo ≠ 0 := (sub_pos.mpr hy_lt).ne'
          field_simp [hdy.ne', h3]; ring
        refine ⟨(xIntercept a b yStar, yStar),
          (mem_closedSeg_iff_xIntercept hab).mpr
            ⟨le_trans (le_max_left _ _) hy1, le_trans hy2 (min_le_left _ _), rfl⟩,
          (mem_closedSeg_iff_xIntercept hcd).mpr
            ⟨le_trans (le_max_right _ _) hy1, le_trans hy2 (min_le_right _ _),
              by dsimp [h] at hzero; linarith⟩⟩
      have hnotpos : ¬ 0 < det2 (b - a) (d - c) := not_lt.mpr hdet_neg.le
      simp only [segInterZ, hinter, hnotpos, hdet_neg, h1, h2, ↓reduceIte]; rfl
    · -- Both < 0 → `h y < 0` on `[yLo, yHi]` → disjoint!
      have h1' : h yLo < 0 := lt_of_le_of_ne (not_lt.mp h1) hLo_ne
      have h2' : h yHi < 0 := lt_of_le_of_ne (not_lt.mp h2) hHi_ne
      have hdisj : Disjoint (closedSeg a b) (closedSeg c d) := by
        rw [Set.disjoint_iff]
        rintro p ⟨hp1, hp2⟩
        rw [mem_closedSeg_iff_xIntercept hab] at hp1
        rw [mem_closedSeg_iff_xIntercept hcd] at hp2
        have hp_lo : yLo ≤ p.2 := max_le hp1.1 hp2.1
        have hp_hi : p.2 ≤ yHi := le_min hp1.2.1 hp2.2.1
        have hp_zero : h p.2 = 0 := by dsimp [h]; linarith [hp1.2.2, hp2.2.2]
        have hp_neg : h p.2 < 0 := by
          rw [haff]
          refine div_neg_of_neg_of_pos ?_ (sub_pos.mpr hy_lt)
          rcases eq_or_lt_of_le hp_lo with heq | hlt <;> nlinarith
        linarith
      simp [segInterZ, hdisj, h1, h2]

/-- **2-Segment Signed Coboundary Identity**: for any two generic directed segments `[a, b]` and
`[c, d]` with pairwise distinct `y`-coordinates and no endpoint on the opposite segment,
`segInterZ a b c d = (rhoZ a c d - rhoZ b c d) + (lamZ c a b - lamZ d a b)`. -/
theorem segCoboundary {a b c d : Plane}
    (hab : a.2 ≠ b.2) (hcd : c.2 ≠ d.2)
    (hac : a.2 ≠ c.2) (had : a.2 ≠ d.2) (hbc : b.2 ≠ c.2) (hbd : b.2 ≠ d.2)
    (ha_not : a ∉ closedSeg c d) (hb_not : b ∉ closedSeg c d)
    (hc_not : c ∉ closedSeg a b) (hd_not : d ∉ closedSeg a b) :
    segInterZ a b c d = (rhoZ a c d - rhoZ b c d) + (lamZ c a b - lamZ d a b) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · exact segCoboundary_up h1 h2 hac had hbc hbd ha_not hb_not hc_not hd_not
  · have h := segCoboundary_up h1 h2 had hac hbd hbc
      (by rwa [closedSeg_symm]) (by rwa [closedSeg_symm]) hd_not hc_not
    rw [segInterZ_swap_right, rhoZ_swap a c d, rhoZ_swap b c d] at h
    omega
  · have h := segCoboundary_up h1 h2 hbc hbd hac had
      hb_not ha_not (by rwa [closedSeg_symm]) (by rwa [closedSeg_symm])
    rw [segInterZ_swap_left, lamZ_swap c a b, lamZ_swap d a b] at h
    omega
  · have h := segCoboundary_up h1 h2 hbd hbc had hac
      (by rwa [closedSeg_symm]) (by rwa [closedSeg_symm])
      (by rwa [closedSeg_symm]) (by rwa [closedSeg_symm])
    rw [segInterZ_swap_left, segInterZ_swap_right, rhoZ_swap a c d, rhoZ_swap b c d,
      lamZ_swap c a b, lamZ_swap d a b] at h
    omega

end Coboundary


section ZeroSum

/-- Telescoping sum `∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b` for `a ≤ b`. -/
private lemma sum_Ico_sub_succ (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]; ring
    · have ha : a = b + 1 := by omega
      subst ha; simp

/-- **Lower-Triangle Telescoping Identity (Step 4)**: summing `segInterZ` over `0 ≤ j < i < m`
over `0 ≤ j < i < m` for `Q_k = P_k + (1 + ε², ε)` equals `if 0 < β then 1 else 0`. -/
theorem lower_triangle_telescope {m : ℕ} (hm : 3 ≤ m) (P : ℕ → Plane)
    (hP0 : P 0 = 0) (hPm : P m = (1, 0))
    (hPos : ∀ k, 0 < k → k < m → 0 < (P k).2)
    (hDist : ∀ a b, a < m → b < m → a ≠ b → (P a).2 ≠ (P b).2)
    {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ∀ a b, a < m → b < m → (P a).2 < (P b).2 → (P a).2 + ε < (P b).2)
    (hε2 : ((P (m - 1)).1 - 1) / (P (m - 1)).2 ≠ 0 →
      ε < |((P (m - 1)).1 - 1) / (P (m - 1)).2|)
    (hε3 : ∀ k, k < m →
      |((P (k + 1)).1 - (P k).1) / ((P (k + 1)).2 - (P k).2)| * ε < 1 / 2)
    (hgen : ∀ j i, j < i → i < m →
      let Q : ℕ → Plane := fun k => P k + (1 + ε ^ 2, ε)
      P i ∉ closedSeg (Q j) (Q (j + 1)) ∧ P (i + 1) ∉ closedSeg (Q j) (Q (j + 1)) ∧
      Q j ∉ closedSeg (P i) (P (i + 1)) ∧ Q (j + 1) ∉ closedSeg (P i) (P (i + 1))) :
    let Q : ℕ → Plane := fun k => P k + (1 + ε ^ 2, ε)
    let β : ℝ := ((P (m - 1)).1 - 1) / (P (m - 1)).2
    ∑ j ∈ Finset.range (m - 1), ∑ i ∈ Finset.Ico (j + 1) m,
      segInterZ (P i) (P (i + 1)) (Q j) (Q (j + 1)) = if 0 < β then 1 else 0 := by
  intro Q β
  have hPy_ne : ∀ k, k < m → (P k).2 ≠ (P (k + 1)).2 := by
    intro k hk
    by_cases hk1 : k + 1 < m
    · exact hDist k (k + 1) hk hk1 (by omega)
    · have hkm : k + 1 = m := by omega
      rw [hkm, hPm]; exact (hPos k (by omega) hk).ne'
  have hQ_ne_P : ∀ a b, a ≤ m → b ≤ m → (P a).2 ≠ (Q b).2 := by
    intro a b ha hb heq
    have hP_mod : ∀ c, c ≤ m → ∃ c' < m, (P c).2 = (P c').2 := by
      intro c hc
      by_cases hlt : c < m
      · exact ⟨c, hlt, rfl⟩
      · exact ⟨0, by omega, by simp [show c = m by omega, hPm, hP0]⟩
    obtain ⟨a', ha', hea⟩ := hP_mod a ha
    obtain ⟨b', hb', heb⟩ := hP_mod b hb
    have hq : (Q b).2 = (P b').2 + ε := by dsimp [Q]; simp [heb]
    rw [hea, hq] at heq
    by_cases hab : a' = b'
    · subst hab; linarith
    · rcases lt_or_gt_of_ne (hDist a' b' ha' hb' hab) with hlt | hgt
      · linarith
      · linarith [hε1 b' a' hb' ha' hgt]
  -- Apply `segCoboundary` to every pair `j < i < m`
  have hstep : ∑ j ∈ Finset.range (m - 1), ∑ i ∈ Finset.Ico (j + 1) m,
      segInterZ (P i) (P (i + 1)) (Q j) (Q (j + 1)) =
      (∑ j ∈ Finset.range (m - 1), ∑ i ∈ Finset.Ico (j + 1) m,
        (rhoZ (P i) (Q j) (Q (j + 1)) - rhoZ (P (i + 1)) (Q j) (Q (j + 1)))) +
      (∑ j ∈ Finset.range (m - 1), ∑ i ∈ Finset.Ico (j + 1) m,
        (lamZ (Q j) (P i) (P (i + 1)) - lamZ (Q (j + 1)) (P i) (P (i + 1)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico] at hi
    obtain ⟨hg1, hg2, hg3, hg4⟩ := hgen j i (by omega) hi.2
    have hQy : (Q j).2 ≠ (Q (j + 1)).2 := by
      intro h; apply hPy_ne j (by omega); dsimp [Q] at h; simp at h; linarith
    exact segCoboundary (hPy_ne i hi.2) hQy
      (hQ_ne_P i j (by omega) (by omega)) (hQ_ne_P i (j + 1) (by omega) (by omega))
      (hQ_ne_P (i + 1) j (by omega) (by omega)) (hQ_ne_P (i + 1) (j + 1) (by omega) (by omega))
      hg1 hg2 hg3 hg4
  rw [hstep]
  -- 1. Telescope the `rhoZ` sum
  have hrho_sum : ∑ j ∈ Finset.range (m - 1), ∑ i ∈ Finset.Ico (j + 1) m,
      (rhoZ (P i) (Q j) (Q (j + 1)) - rhoZ (P (i + 1)) (Q j) (Q (j + 1))) =
      ∑ j ∈ Finset.range (m - 1), (if (P j).2 < (P (j + 1)).2 then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [sum_Ico_sub_succ (fun i => rhoZ (P i) (Q j) (Q (j + 1))) (by omega)]
    have hPm_zero : rhoZ (P m) (Q j) (Q (j + 1)) = 0 := by
      have hQj_pos : ε ≤ (Q j).2 := by
        dsimp [Q]
        by_cases hj0 : j = 0
        · rw [hj0, hP0]; simp
        · linarith [hPos j (by omega) (by omega)]
      have hQj1_pos : ε ≤ (Q (j + 1)).2 := by
        dsimp [Q]
        linarith [hPos (j + 1) (by omega) (by omega)]
      unfold rhoZ; rw [hPm]; split_ifs <;> linarith
    rw [hPm_zero, sub_zero]
    -- Evaluate `rhoZ (P (j + 1)) (Q j) (Q (j + 1))`
    have hQj1_gt : (P (j + 1)).2 < (Q (j + 1)).2 := by dsimp [Q]; simp; linarith
    have hx_gt : (P (j + 1)).1 < xIntercept (Q j) (Q (j + 1)) (P (j + 1)).2 := by
      have hden : (P (j + 1)).2 - (P j).2 ≠ 0 := sub_ne_zero.mpr (hPy_ne j (by omega)).symm
      have hcalc : xIntercept (Q j) (Q (j + 1)) (P (j + 1)).2 =
          (P (j + 1)).1 + 1 + ε ^ 2 -
            ((P (j + 1)).1 - (P j).1) / ((P (j + 1)).2 - (P j).2) * ε := by
        unfold xIntercept; dsimp [Q]
        have hsub : (P (j + 1)).2 + ε - ((P j).2 + ε) = (P (j + 1)).2 - (P j).2 := by ring
        rw [hsub]; field_simp [hden]; ring
      rw [hcalc]
      have hbd := hε3 j (by omega)
      have habs : ((P (j + 1)).1 - (P j).1) / ((P (j + 1)).2 - (P j).2) * ε ≤
          |((P (j + 1)).1 - (P j).1) / ((P (j + 1)).2 - (P j).2)| * ε :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le
      nlinarith [sq_nonneg ε]
    unfold rhoZ
    by_cases hup : (P j).2 < (P (j + 1)).2
    · have hQj_lt : (Q j).2 < (P (j + 1)).2 := by
        dsimp [Q]; exact hε1 j (j + 1) (by omega) (by omega) hup
      simp only [hup, ↓reduceIte]
      have hc : (Q j).2 < (P (j + 1)).2 ∧ (P (j + 1)).2 < (Q (j + 1)).2 ∧
          (P (j + 1)).1 < xIntercept (Q j) (Q (j + 1)) (P (j + 1)).2 := ⟨hQj_lt, hQj1_gt, hx_gt⟩
      simp only [hc, and_self, ↓reduceIte]
    · have hdn : (P (j + 1)).2 < (P j).2 :=
        lt_of_le_of_ne (not_lt.mp hup) (hPy_ne j (by omega)).symm
      have hQj_gt : (P (j + 1)).2 < (Q j).2 := by dsimp [Q]; linarith
      simp only [hup, ↓reduceIte]
      split_ifs <;> first | rfl | linarith
  -- 2. Swap order of summation and telescope the `lamZ` sum
  have hswap : ∑ j ∈ Finset.range (m - 1), ∑ i ∈ Finset.Ico (j + 1) m,
      (lamZ (Q j) (P i) (P (i + 1)) - lamZ (Q (j + 1)) (P i) (P (i + 1))) =
      ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range i,
        (lamZ (Q j) (P i) (P (i + 1)) - lamZ (Q (j + 1)) (P i) (P (i + 1))) := by
    trans (∑ p ∈ (Finset.range (m - 1)).sigma (fun j => Finset.Ico (j + 1) m),
      (lamZ (Q p.1) (P p.2) (P (p.2 + 1)) - lamZ (Q (p.1 + 1)) (P p.2) (P (p.2 + 1))))
    · exact (Finset.sum_sigma (Finset.range (m - 1)) (fun j => Finset.Ico (j + 1) m)
        (fun p => lamZ (Q p.1) (P p.2) (P (p.2 + 1)) -
          lamZ (Q (p.1 + 1)) (P p.2) (P (p.2 + 1)))).symm
    trans (∑ p ∈ (Finset.Ico 1 m).sigma (fun i => Finset.range i),
      (lamZ (Q p.2) (P p.1) (P (p.1 + 1)) - lamZ (Q (p.2 + 1)) (P p.1) (P (p.1 + 1))))
    · refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨j, i⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
      · rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp
        exact ⟨⟨j, i⟩,
          by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega, rfl⟩
      · rintro ⟨j, i⟩ _; rfl
    · exact Finset.sum_sigma (Finset.Ico 1 m) (fun i => Finset.range i)
        (fun p => lamZ (Q p.2) (P p.1) (P (p.1 + 1)) - lamZ (Q (p.2 + 1)) (P p.1) (P (p.1 + 1)))
  have hlam_sum : ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range i,
      (lamZ (Q j) (P i) (P (i + 1)) - lamZ (Q (j + 1)) (P i) (P (i + 1))) =
      (if β ≤ 0 then (-1 : ℤ) else 0) -
        ∑ i ∈ Finset.Ico 1 m, (if (P i).2 < (P (i + 1)).2 then (1 : ℤ) else 0) := by
    have hteles : ∀ i ∈ Finset.Ico 1 m,
        ∑ j ∈ Finset.range i,
          (lamZ (Q j) (P i) (P (i + 1)) - lamZ (Q (j + 1)) (P i) (P (i + 1))) =
        lamZ (Q 0) (P i) (P (i + 1)) - lamZ (Q i) (P i) (P (i + 1)) := by
      intro i hi
      rw [← Nat.Ico_zero_eq_range]
      exact sum_Ico_sub_succ (fun j => lamZ (Q j) (P i) (P (i + 1))) (Nat.zero_le i)
    rw [Finset.sum_congr rfl hteles, Finset.sum_sub_distrib]
    congr 1
    · -- `∑_{i=1}^{m-1} lamZ (Q 0) (P i) (P (i+1)) = if β ≤ 0 then -1 else 0`
      have hsplit : Finset.Ico 1 m = insert (m - 1) (Finset.Ico 1 (m - 1)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hzeros : ∑ i ∈ Finset.Ico 1 (m - 1), lamZ (Q 0) (P i) (P (i + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have h1 : (Q 0).2 < (P i).2 := by
          dsimp [Q]; rw [hP0]; simp
          have hp0 : (P 0).2 < (P i).2 := by rw [hP0]; exact hPos i hi.1 (by omega)
          simpa [hP0] using hε1 0 i (by omega) (by omega) hp0
        have h2 : (Q 0).2 < (P (i + 1)).2 := by
          dsimp [Q]; rw [hP0]; simp
          have hp' : (P 0).2 < (P (i + 1)).2 := by
            rw [hP0]; exact hPos (i + 1) (by omega) (by omega)
          simpa [hP0] using hε1 0 (i + 1) (by omega) (by omega) hp'
        unfold lamZ; split_ifs <;> linarith
      rw [hzeros, add_zero]
      -- Evaluate `lamZ (Q 0) (P (m - 1)) (P m)`
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq, hPm]
      have hPm1_pos : 0 < (P (m - 1)).2 := hPos (m - 1) (by omega) (by omega)
      have hQ0_y : (Q 0).2 = ε := by dsimp [Q]; rw [hP0]; simp
      have hQ0_x : (Q 0).1 = 1 + ε ^ 2 := by dsimp [Q]; rw [hP0]; simp
      have hQ0_lt : ε < (P (m - 1)).2 := by
        simpa [hP0] using hε1 0 (m - 1) (by omega) (by omega) (by rw [hP0]; exact hPm1_pos)
      have hx_eq : xIntercept (P (m - 1)) (1, 0) ε = 1 + β * ε := by
        unfold xIntercept; dsimp [β]
        have hne : (P (m - 1)).2 ≠ 0 := hPm1_pos.ne'
        field_simp [hne]; ring
      unfold lamZ
      rw [hQ0_y, hQ0_x, hx_eq]
      by_cases hβ : β ≤ 0
      · have hlt : 1 + β * ε < 1 + ε ^ 2 := by nlinarith [sq_pos_of_pos hε0]
        have hnot1 : ¬ (P (m - 1)).2 < ε := by linarith
        have hc2 : (1, 0).2 < ε ∧ ε < (P (m - 1)).2 ∧ 1 + β * ε < 1 + ε ^ 2 :=
          ⟨hε0, hQ0_lt, hlt⟩
        simp only [hβ, hnot1, false_and, hc2, and_self, ↓reduceIte]
      · have hβ_pos : 0 < β := not_le.mp hβ
        have hε_lt_β : ε < β := by
          have := hε2 hβ_pos.ne'; rwa [abs_of_pos hβ_pos] at this
        have hgt : 1 + ε ^ 2 < 1 + β * ε := by nlinarith
        have hc1 : ¬ ((P (m - 1)).2 < ε ∧ ε < (1, 0).2 ∧ 1 + β * ε < 1 + ε ^ 2) :=
          fun h => by linarith [h.2.2]
        have hc2 : ¬ ((1, 0).2 < ε ∧ ε < (P (m - 1)).2 ∧ 1 + β * ε < 1 + ε ^ 2) :=
          fun h => by linarith [h.2.2]
        simp only [hβ, hc1, hc2, ↓reduceIte]
    · -- `lamZ (Q i) (P i) (P (i + 1)) = if (P i).2 < (P (i + 1)).2 then 1 else 0`
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      have hQi_gt : (P i).2 < (Q i).2 := by dsimp [Q]; simp; linarith
      have hx_lt : xIntercept (P i) (P (i + 1)) (Q i).2 < (Q i).1 := by
        have hcalc : xIntercept (P i) (P (i + 1)) (Q i).2 =
            (P i).1 + ((P (i + 1)).1 - (P i).1) / ((P (i + 1)).2 - (P i).2) * ε := by
          unfold xIntercept; dsimp [Q]; simp only [add_sub_cancel_left]
        rw [hcalc]; dsimp [Q]
        have hbd := hε3 i hi.2
        have habs : ((P (i + 1)).1 - (P i).1) / ((P (i + 1)).2 - (P i).2) * ε ≤
            |((P (i + 1)).1 - (P i).1) / ((P (i + 1)).2 - (P i).2)| * ε :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le
        nlinarith [sq_nonneg ε]
      unfold lamZ
      by_cases hup : (P i).2 < (P (i + 1)).2
      · have hi1_lt : i + 1 < m := by
          by_contra hge
          have heq : i + 1 = m := by omega
          rw [heq, hPm] at hup; linarith [hPos i hi.1 hi.2]
        have hQi_lt : (Q i).2 < (P (i + 1)).2 := by
          dsimp [Q]; exact hε1 i (i + 1) hi.2 hi1_lt hup
        have hc : (P i).2 < (Q i).2 ∧ (Q i).2 < (P (i + 1)).2 ∧
            xIntercept (P i) (P (i + 1)) (Q i).2 < (Q i).1 := ⟨hQi_gt, hQi_lt, hx_lt⟩
        simp only [hup, hc, and_self, ↓reduceIte]
      · have hdn : (P (i + 1)).2 < (P i).2 :=
          lt_of_le_of_ne (not_lt.mp hup) (hPy_ne i hi.2).symm
        split_ifs <;> first | rfl | linarith
  -- 3. Combine and cancel `k = 1, ..., m - 2`
  rw [hrho_sum, hswap, hlam_sum]
  have hsplit1 : Finset.range (m - 1) = insert 0 (Finset.Ico 1 (m - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsplit2 : Finset.Ico 1 m = insert (m - 1) (Finset.Ico 1 (m - 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
  have h0_up : (P 0).2 < (P 1).2 := by rw [hP0]; exact hPos 1 (by omega) (by omega)
  have hm1_dn : ¬ (P (m - 1)).2 < (P (m - 1 + 1)).2 := by
    rw [show m - 1 + 1 = m by omega, hPm]; linarith [hPos (m - 1) (by omega) (by omega)]
  simp only [h0_up, hm1_dn, ↓reduceIte]
  by_cases hβ : 0 < β
  · have hβ' : ¬ β ≤ 0 := not_le.mpr hβ
    simp only [hβ, hβ', ↓reduceIte]; ring
  · have hβ' : β ≤ 0 := not_lt.mp hβ
    simp only [hβ, hβ', ↓reduceIte]; ring

/-- **Corner Term Evaluation (Step 5)**: when `α > β`,
`segInterZ (P (m - 1)) (P m) (Q 0) (Q 1) = if 0 < β then 1 else 0`. -/
theorem corner_term_eq {m : ℕ} (hm : 3 ≤ m) (P : ℕ → Plane)
    (hP0 : P 0 = 0) (hPm : P m = (1, 0))
    (hPos : ∀ k, 0 < k → k < m → 0 < (P k).2)
    {ε : ℝ} (hε0 : 0 < ε)
    (hαβ : ((P (m - 1)).1 - 1) / (P (m - 1)).2 < (P 1).1 / (P 1).2)
    (hε2 : ((P (m - 1)).1 - 1) / (P (m - 1)).2 ≠ 0 →
      ε < |((P (m - 1)).1 - 1) / (P (m - 1)).2|)
    (hε4 : ε + ε * |((P (m - 1)).1 - 1) / (P (m - 1)).2 - ε| /
      ((P 1).1 / (P 1).2 - ((P (m - 1)).1 - 1) / (P (m - 1)).2) <
      min (P (m - 1)).2 ((P 1).2 + ε)) :
    let Q : ℕ → Plane := fun k => P k + (1 + ε ^ 2, ε)
    let β : ℝ := ((P (m - 1)).1 - 1) / (P (m - 1)).2
    segInterZ (P (m - 1)) (P m) (Q 0) (Q 1) = if 0 < β then 1 else 0 := by
  intro Q β
  set α : ℝ := (P 1).1 / (P 1).2
  have hP1 : 0 < (P 1).2 := hPos 1 (by omega) (by omega)
  have hPm1 : 0 < (P (m - 1)).2 := hPos (m - 1) (by omega) (by omega)
  have hQ0 : Q 0 = (1 + ε ^ 2, ε) := by dsimp [Q]; rw [hP0]; simp
  have hQ1y : (Q 1).2 = (P 1).2 + ε := rfl
  have hQ1x : (Q 1).1 = (P 1).1 + 1 + ε ^ 2 := by dsimp [Q]; ring
  have hEm_up : (P m).2 < (P (m - 1)).2 := by rw [hPm]; exact hPm1
  have hF1_up : (Q 0).2 < (Q 1).2 := by rw [hQ0, hQ1y]; linarith
  have hx_Em : ∀ y, xIntercept (P m) (P (m - 1)) y = 1 + β * y := by
    intro y; unfold xIntercept; rw [hPm]; dsimp [β]
    field_simp [hPm1.ne']; ring
  have hx_F1 : ∀ y, xIntercept (Q 0) (Q 1) y = 1 + ε ^ 2 + α * (y - ε) := by
    intro y; unfold xIntercept; rw [hQ0, hQ1y, hQ1x]; dsimp [α]
    have hsub : (P 1).2 + ε - ε = (P 1).2 := by ring
    rw [hsub]; field_simp [hP1.ne']; ring
  by_cases hβ : 0 < β
  · have hε_lt_β : ε < β := by have := hε2 hβ.ne'; rwa [abs_of_pos hβ] at this
    let yStar : ℝ := ε + ε * (β - ε) / (α - β)
    have hy_gt : ε < yStar := by
      dsimp [yStar]
      have : 0 < ε * (β - ε) / (α - β) := div_pos (mul_pos hε0 (by linarith)) (by linarith)
      linarith
    have hy_lt : yStar < min (P (m - 1)).2 ((P 1).2 + ε) := by
      dsimp [yStar]; rwa [abs_of_pos (by linarith : 0 < β - ε)] at hε4
    have hx_eq : 1 + β * yStar = 1 + ε ^ 2 + α * (yStar - ε) := by
      dsimp [yStar]; have hne : α - β ≠ 0 := by linarith
      field_simp [hne]; ring
    have hinter : ¬ Disjoint (closedSeg (P (m - 1)) (P m)) (closedSeg (Q 0) (Q 1)) := by
      rw [closedSeg_symm (P (m - 1)) (P m), Set.not_disjoint_iff]
      refine ⟨(1 + β * yStar, yStar),
        (mem_closedSeg_iff_xIntercept hEm_up).mpr ⟨by rw [hPm]; linarith,
          le_trans hy_lt.le (min_le_left _ _), by rw [hx_Em]⟩,
        (mem_closedSeg_iff_xIntercept hF1_up).mpr ⟨by rw [hQ0]; linarith,
          by rw [hQ1y]; exact le_trans hy_lt.le (min_le_right _ _), by rw [hx_F1, hx_eq]⟩⟩
    have hdet_pos : 0 < det2 (P m - P (m - 1)) (Q 1 - Q 0) := by
      have hcalc : det2 (P m - P (m - 1)) (Q 1 - Q 0) = (P (m - 1)).2 * (P 1).2 * (α - β) := by
        unfold det2; rw [hPm, hQ0]; dsimp [Q, α, β]
        field_simp [hPm1.ne', hP1.ne']; ring
      rw [hcalc]; exact mul_pos (mul_pos hPm1 hP1) (by linarith)
    simp only [segInterZ, hinter, hdet_pos, hβ, ↓reduceIte]; rfl
  · have hdisj : Disjoint (closedSeg (P (m - 1)) (P m)) (closedSeg (Q 0) (Q 1)) := by
      rw [closedSeg_symm (P (m - 1)) (P m), Set.disjoint_iff]
      rintro p ⟨hp1, hp2⟩
      rw [mem_closedSeg_iff_xIntercept hEm_up, hx_Em] at hp1
      rw [mem_closedSeg_iff_xIntercept hF1_up, hx_F1] at hp2
      have hpy : ε ≤ p.2 := by rw [hQ0] at hp2; exact hp2.1
      have hβle : β ≤ 0 := not_lt.mp hβ
      nlinarith [sq_pos_of_pos hε0]
    simp only [segInterZ, hdisj, hβ, ↓reduceIte, not_true_eq_false]

/-- **Signed Distance-`(m - 1)` Zero-Sum Theorem (Step 6)**:
Under the perturbation assumptions of `lower_triangle_telescope` and `corner_term_eq`, if
`segInterZ (P_i, P_{i+1}, Q_j, Q_{j+1}) = segInterZ (P_i, P_{i+1}, P_{j+m}, P_{j+m+1})` for all
`0 ≤ j < i < m` with `(i, j) ≠ (m - 1, 0)` and no distance-`≤ (m - 2)` crossing exists among
those pairs (`2 ≤ i - j ≤ m - 2`), then
`∑ r ∈ Finset.range (m - 1), segInterZ (P (r + 1)) (P (r + 2)) (P (r + m)) (P (r + m + 1)) = 0`. -/
theorem dist_m_sub_one_signed_sum_zero {m : ℕ} (hm : 3 ≤ m) (P : ℕ → Plane)
    {ε : ℝ}
    (hteles : let Q : ℕ → Plane := fun k => P k + (1 + ε ^ 2, ε)
      let β : ℝ := ((P (m - 1)).1 - 1) / (P (m - 1)).2
      ∑ j ∈ Finset.range (m - 1), ∑ i ∈ Finset.Ico (j + 1) m,
        segInterZ (P i) (P (i + 1)) (Q j) (Q (j + 1)) = if 0 < β then 1 else 0)
    (hcorner : let Q : ℕ → Plane := fun k => P k + (1 + ε ^ 2, ε)
      let β : ℝ := ((P (m - 1)).1 - 1) / (P (m - 1)).2
      segInterZ (P (m - 1)) (P m) (Q 0) (Q 1) = if 0 < β then 1 else 0)
    (hstab : ∀ j i, j < i → i < m → ¬ (i = m - 1 ∧ j = 0) →
      let Q : ℕ → Plane := fun k => P k + (1 + ε ^ 2, ε)
      segInterZ (P i) (P (i + 1)) (Q j) (Q (j + 1)) =
        segInterZ (P i) (P (i + 1)) (P (j + m)) (P (j + m + 1)))
    (hnoshort : ∀ j i, j + 2 ≤ i → i < m → ¬ (i = m - 1 ∧ j = 0) →
      Disjoint (closedSeg (P i) (P (i + 1))) (closedSeg (P (j + m)) (P (j + m + 1)))) :
    ∑ r ∈ Finset.range (m - 1),
      segInterZ (P (r + 1)) (P (r + 2)) (P (r + m)) (P (r + m + 1)) = 0 := by
  let Q : ℕ → Plane := fun k => P k + (1 + ε ^ 2, ε)
  have hinner : ∀ j ∈ Finset.range (m - 1),
      ∑ i ∈ Finset.Ico (j + 1) m, segInterZ (P i) (P (i + 1)) (Q j) (Q (j + 1)) =
      segInterZ (P (j + 1)) (P (j + 2)) (P (j + m)) (P (j + m + 1)) +
        if j = 0 then segInterZ (P (m - 1)) (P m) (Q 0) (Q 1) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hsplit : Finset.Ico (j + 1) m = insert (j + 1) (Finset.Ico (j + 2) m) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hfirst : segInterZ (P (j + 1)) (P (j + 1 + 1)) (Q j) (Q (j + 1)) =
        segInterZ (P (j + 1)) (P (j + 2)) (P (j + m)) (P (j + m + 1)) := by
      have hne : ¬ (j + 1 = m - 1 ∧ j = 0) := by omega
      exact hstab j (j + 1) (by omega) (by omega) hne
    rw [hfirst]
    congr 1
    by_cases hj0 : j = 0
    · subst hj0
      have hsplit2 : Finset.Ico 2 m = insert (m - 1) (Finset.Ico 2 (m - 1)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      simp only [↓reduceIte]
      rw [hsplit2, Finset.sum_insert (by simp)]
      have hzeros : ∑ i ∈ Finset.Ico 2 (m - 1), segInterZ (P i) (P (i + 1)) (Q 0) (Q 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [hstab 0 i (by omega) (by omega) (by omega)]
        have hd := hnoshort 0 i (by omega) (by omega) (by omega)
        simp only [Nat.zero_add] at hd
        simp [segInterZ, hd]
      rw [hzeros, add_zero, show m - 1 + 1 = m by omega]
    · simp only [hj0, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hstab j i (by omega) hi.2 (by omega)]
      have hd := hnoshort j i hi.1 hi.2 (by omega)
      simp [segInterZ, hd]
  have hsum_eq := Finset.sum_congr rfl hinner
  rw [Finset.sum_add_distrib] at hsum_eq
  have hzero_term : ∑ j ∈ Finset.range (m - 1),
      (if j = 0 then segInterZ (P (m - 1)) (P m) (Q 0) (Q 1) else 0) =
      segInterZ (P (m - 1)) (P m) (Q 0) (Q 1) := by
    have h0mem : 0 ∈ Finset.range (m - 1) := Finset.mem_range.mpr (by omega)
    simp only [Finset.sum_ite_eq', h0mem, ↓reduceIte]
  rw [hzero_term] at hsum_eq
  dsimp only [Q] at hsum_eq
  linarith

/-- **No Unique Second Distance-`(m - 1)` Crossing**: if the signed sum over `r < m - 1` vanishes
and one index `r < m - 1` has `segInterZ ≠ 0`, then there exists a DIFFERENT index `r' < m - 1`
(`r' ≠ r`) where `E_{r'+1}` and `E_{r'+m}` also intersect. -/
theorem exists_other_dist_m_sub_one_crossing {m : ℕ} (P : ℕ → Plane)
    (hsum : ∑ r ∈ Finset.range (m - 1),
      segInterZ (P (r + 1)) (P (r + 2)) (P (r + m)) (P (r + m + 1)) = 0)
    {r : ℕ} (hr : r < m - 1)
    (hne : segInterZ (P (r + 1)) (P (r + 2)) (P (r + m)) (P (r + m + 1)) ≠ 0) :
    ∃ r' < m - 1, r' ≠ r ∧
      ¬ Disjoint (closedSeg (P (r' + 1)) (P (r' + 2)))
        (closedSeg (P (r' + m)) (P (r' + m + 1))) := by
  by_contra hall
  push Not at hall
  have hzeros : ∑ r' ∈ (Finset.range (m - 1)).erase r,
      segInterZ (P (r' + 1)) (P (r' + 2)) (P (r' + m)) (P (r' + m + 1)) = 0 := by
    refine Finset.sum_eq_zero fun r' hr' => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hr'
    have hd := hall r' hr'.2 hr'.1
    simp [segInterZ, hd]
  have htot := Finset.add_sum_erase (Finset.range (m - 1))
    (fun r' => segInterZ (P (r' + 1)) (P (r' + 2)) (P (r' + m)) (P (r' + m + 1)))
    (Finset.mem_range.mpr hr)
  rw [hzeros, add_zero, hsum] at htot
  exact hne htot

end ZeroSum

end Fiber

end Rwd
