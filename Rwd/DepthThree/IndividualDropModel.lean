/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.TallRisesWalk
public import Rwd.DepthTwo

/-!
# Normalized Individual-Drop Depth-3 Model & Raw-Deletion Bijection

This module sets up the normalized `NormIndDrop m` (`m ≥ 6`) step list, the 1D-IVT segment
crossing helper `seg_cross_of_x_le_ge` (wrapping `TallRisesGeom.seg_hits_lineVal_strip`), and the
exact raw-deletion bijection between rooted permutations `π : Equiv.Perm (Fin (m + 3))` (`π 0 = 0`)
and `(σ : ResOrder m) × Placement m × Fin (m + 2)`.
-/

@[expose] public section

namespace Rwd

namespace IndividualDropModel

open Finset TallRisesComb TallRisesGeom TallRisesWalk

/-! ### Section 1: Normalized Individual-Drop Structure -/

/-- A normalized generic individual-drop depth-3 step list of length `m + 3` (`m ≥ 6`). -/
structure NormIndDrop (m : ℕ) where
  hm : 6 ≤ m
  s : StepList (m + 3)
  hu_x : (s.steps ⟨0, by omega⟩).1 = 0
  hu_y : (s.steps ⟨0, by omega⟩).2 < 0
  ht1_y : (s.steps ⟨1, by omega⟩).2 < 0
  ht2_y : (s.steps ⟨2, by omega⟩).2 < 0
  hrise : ∀ j : Fin (m + 3), 3 ≤ j.val →
    max (-(s.steps ⟨1, by omega⟩).2) (-(s.steps ⟨2, by omega⟩).2) < (s.steps j).2
  hdist : ∀ i j : Fin (m + 3), i ≠ j → slope (s.steps i) ≠ slope (s.steps j)
  hsubsum_x : ∀ S : Finset (Fin (m + 3)), S.Nonempty → S ⊂ Finset.univ.erase ⟨0, by omega⟩ →
    (∑ i ∈ S, (s.steps i).1) ≠ 0
  hnotDepth2 : ¬ s.HasClosedDepthTwo

namespace NormIndDrop

variable {m : ℕ} (T : NormIndDrop m)

def uIdx (_T : NormIndDrop m) : Fin (m + 3) := ⟨0, by omega⟩
def t1Idx (_T : NormIndDrop m) : Fin (m + 3) := ⟨1, by omega⟩
def t2Idx (_T : NormIndDrop m) : Fin (m + 3) := ⟨2, by omega⟩
def riseIdx (_T : NormIndDrop m) (i : Fin m) : Fin (m + 3) := ⟨3 + i.val, by omega⟩

noncomputable def H (T : NormIndDrop m) : ℝ := -(T.s.steps T.uIdx).2
noncomputable def δ₁ (T : NormIndDrop m) : ℝ := -(T.s.steps T.t1Idx).2
noncomputable def δ₂ (T : NormIndDrop m) : ℝ := -(T.s.steps T.t2Idx).2

lemma H_pos : 0 < T.H := neg_pos.mpr T.hu_y
lemma δ₁_pos : 0 < T.δ₁ := neg_pos.mpr T.ht1_y
lemma δ₂_pos : 0 < T.δ₂ := neg_pos.mpr T.ht2_y

lemma rise_y_gt_max (i : Fin m) : max T.δ₁ T.δ₂ < (T.s.steps (T.riseIdx i)).2 :=
  T.hrise (T.riseIdx i) (by simp [riseIdx])

lemma rise_y_pos (i : Fin m) : 0 < (T.s.steps (T.riseIdx i)).2 :=
  lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) (T.rise_y_gt_max i)

lemma rise_x_ne_zero (i : Fin m) : (T.s.steps (T.riseIdx i)).1 ≠ 0 := by
  intro hx
  have hne : slope (T.s.steps (T.riseIdx i)) ≠ slope (T.s.steps T.uIdx) :=
    T.hdist (T.riseIdx i) T.uIdx (Fin.ne_of_val_ne (by simp [riseIdx, uIdx]))
  apply hne
  simp only [slope, hx, zero_div, uIdx]
  rw [T.hu_x, zero_div]

/-- Sum of `y`-coordinates of all `m` rises equals `H + δ₁ + δ₂`. -/
lemma sum_rise_y : (∑ i : Fin m, (T.s.steps (T.riseIdx i)).2) = T.H + T.δ₁ + T.δ₂ := by
  have hsum := congrArg Prod.snd T.s.sum_eq_zero
  simp only [Prod.snd_sum] at hsum
  have hsplit : ∑ j : Fin (m + 3), (T.s.steps j).2 =
      (T.s.steps ⟨0, by omega⟩).2 + (T.s.steps ⟨1, by omega⟩).2 +
      (T.s.steps ⟨2, by omega⟩).2 + ∑ i : Fin m, (T.s.steps (T.riseIdx i)).2 := by
    have h0 : (Finset.univ : Finset (Fin (m + 3))) =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩
          (Finset.univ.image T.riseIdx))) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff,
        Fin.ext_iff]
      by_cases hj0 : j.val = 0
      · exact Or.inl hj0
      · by_cases hj1 : j.val = 1
        · exact Or.inr (Or.inl hj1)
        · by_cases hj2 : j.val = 2
          · exact Or.inr (Or.inr (Or.inl hj2))
          · refine Or.inr (Or.inr (Or.inr ⟨⟨j.val - 3, by omega⟩, ?_⟩))
            simp [riseIdx]; omega
    rw [h0]
    rw [Finset.sum_insert (by simp [riseIdx, Fin.ext_iff])]
    rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff,
        riseIdx]
      rintro (h | ⟨x, hx⟩) <;> omega)]
    rw [Finset.sum_insert (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, riseIdx]
      rintro ⟨x, hx⟩; omega)]
    rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by
      have := congrArg Fin.val h; simp [riseIdx] at this; omega))]
    ring
  rw [hsplit] at hsum
  have hsum' : (T.s.steps ⟨0, by omega⟩).2 + (T.s.steps ⟨1, by omega⟩).2 +
      (T.s.steps ⟨2, by omega⟩).2 + ∑ i : Fin m, (T.s.steps (T.riseIdx i)).2 = 0 := hsum
  unfold H δ₁ δ₂ uIdx t1Idx t2Idx
  linarith

/-- Since `m ≥ 6`, `H > 4 * max δ₁ δ₂ > 2 * (δ₁ + δ₂)`. -/
lemma H_gt_two_D : 2 * (T.δ₁ + T.δ₂) < T.H := by
  have hm0 : 0 < m := by have := T.hm; omega
  have hge : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast T.hm
  have hsum_gt : (m : ℝ) * max T.δ₁ T.δ₂ < ∑ i : Fin m, (T.s.steps (T.riseIdx i)).2 := by
    have h1 : ∑ _i : Fin m, max T.δ₁ T.δ₂ < ∑ i : Fin m, (T.s.steps (T.riseIdx i)).2 :=
      Finset.sum_lt_sum (fun i _ => (T.rise_y_gt_max i).le)
        ⟨⟨0, hm0⟩, Finset.mem_univ _, T.rise_y_gt_max _⟩
    simpa using h1
  rw [T.sum_rise_y] at hsum_gt
  have hmax_pos : 0 < max T.δ₁ T.δ₂ := lt_max_iff.mpr (Or.inl T.δ₁_pos)
  nlinarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]

end NormIndDrop

/-! ### Section 2: 1D-IVT Segment Crossing Helper -/

/-- `x`-coordinate of the unique point on `[p₁, p₂]` at height `y` (when `p₁.2 ≠ p₂.2`). -/
noncomputable def segXAt (p₁ p₂ : Plane) (y : ℝ) : ℝ :=
  p₁.1 + ((y - p₁.2) / (p₂.2 - p₁.2)) * (p₂.1 - p₁.1)

lemma segXAt_left {p₁ p₂ : Plane} : segXAt p₁ p₂ p₁.2 = p₁.1 := by
  simp [segXAt]

lemma segXAt_right {p₁ p₂ : Plane} (h : p₁.2 ≠ p₂.2) : segXAt p₁ p₂ p₂.2 = p₂.1 := by
  simp [segXAt, div_self (sub_ne_zero.mpr h.symm)]

lemma segXAt_mem_segment {p₁ p₂ : Plane} {y : ℝ} (hy1 : p₁.2 ≤ y) (hy2 : y ≤ p₂.2)
    (h12 : p₁.2 < p₂.2) : (segXAt p₁ p₂ y, y) ∈ segment ℝ p₁ p₂ := by
  let t : ℝ := (y - p₁.2) / (p₂.2 - p₁.2)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, segXAt, t]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
    have hne : p₂.2 - p₁.2 ≠ 0 := by linarith
    field_simp [hne]; ring

private lemma mem_segment_trans {p q a c z : Plane}
    (ha : a ∈ segment ℝ p q) (hc : c ∈ segment ℝ p q) (hz : z ∈ segment ℝ a c) :
    z ∈ segment ℝ p q := by
  rcases ha with ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩
  rcases hc with ⟨u₂, v₂, hu₂, hv₂, huv₂, rfl⟩
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨s * u₁ + t * u₂, s * v₁ + t * v₂, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- 1D IVT for `y`-monotone segments: if `p₁.2 < p₂.2`, `q₁.2 ≤ p₁.2`, `p₂.2 ≤ q₂.2`, and
`segXAt q₁ q₂` straddles `p₁.1, p₂.1` at `p₁.2, p₂.2`, then `segment ℝ p₁ p₂` meets
`segment ℝ q₁ q₂`. -/
lemma seg_cross_of_x_le_ge {p₁ p₂ q₁ q₂ : Plane}
    (hp : p₁.2 < p₂.2) (hq1 : q₁.2 ≤ p₁.2) (hq2 : p₂.2 ≤ q₂.2)
    (hstr : (p₁.1 ≤ segXAt q₁ q₂ p₁.2 ∧ segXAt q₁ q₂ p₂.2 ≤ p₂.1) ∨
            (segXAt q₁ q₂ p₁.2 ≤ p₁.1 ∧ p₂.1 ≤ segXAt q₁ q₂ p₂.2)) :
    ∃ z : Plane, z ∈ segment ℝ p₁ p₂ ∧ z ∈ segment ℝ q₁ q₂ := by
  let b : Plane := p₂ - p₁
  have hb : 0 < b.2 := by simp [b]; linarith
  let a : Plane := (segXAt q₁ q₂ p₁.2, p₁.2)
  let c : Plane := (segXAt q₁ q₂ p₂.2, p₂.2)
  have ha_seg : a ∈ segment ℝ q₁ q₂ := segXAt_mem_segment hq1 (by linarith) (by linarith)
  have hc_seg : c ∈ segment ℝ q₁ q₂ := segXAt_mem_segment (by linarith) hq2 (by linarith)
  have hline : (lineVal b a ≤ lineVal b p₁ ∧ lineVal b p₁ ≤ lineVal b c) ∨
      (lineVal b c ≤ lineVal b p₁ ∧ lineVal b p₁ ≤ lineVal b a) := by
    have hval_a : lineVal b a - lineVal b p₁ = a.1 - p₁.1 := by
      simp [lineVal, a]
    have hval_c : lineVal b c - lineVal b p₁ = c.1 - p₂.1 := by
      simp only [lineVal, slope, b, c, Prod.fst_sub, Prod.snd_sub]
      have hne : p₂.2 - p₁.2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rcases hstr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
  have hbp : p₁.2 + b.2 = p₂.2 := by simp [b]
  obtain ⟨z, hz_ac, hz_p⟩ := seg_hits_lineVal_strip (b := b) (p₀ := p₁) (a := a) (c := c) hb
    ⟨le_rfl, by simp [a, b]; linarith⟩ ⟨hp.le, by simp [c, b]⟩ hline
  have hz_p' : z ∈ segment ℝ p₁ p₂ := by simpa [b, add_sub_cancel] using hz_p
  exact ⟨z, hz_p', mem_segment_trans ha_seg hc_seg hz_ac⟩

/-! ### Section 3: Raw-Deletion Cycle & Bijection onto Rooted Permutations -/

/-- Residual cycle of length `m + 2` for `(σ, pl)`. -/
def resCycle {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) : List (Fin (m + 3)) :=
  (List.finRange m).flatMap fun g => ⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g

private lemma finRange_sum_eq {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ g : Fin m, f g := by
  have h1 : ∑ g : Fin m, f g = ((List.finRange m).map f).sum := by
    rw [← List.sum_toFinset _ (List.nodup_finRange m)]
    congr 1
    ext x; simp
  exact h1.symm

lemma resCycle_length {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) :
    (resCycle σ pl).length = m + 2 := by
  simp only [resCycle, List.length_flatMap]
  have hmap : ((List.finRange m).map
      (fun g => (⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g).length)) =
      (List.finRange m).map (fun g => 1 + (gapRun pl g).length) := by
    refine List.map_congr_left fun g _ => ?_
    simp [add_comm]
  change ((List.finRange m).map
      (fun g => (⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g).length)).sum = m + 2
  rw [hmap, finRange_sum_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  have hgaps : ∑ g : Fin m, (gapRun pl g).length = 2 := by
    cases pl with
    | tog12 g₀ =>
      simp only [gapRun]
      have : ∑ g : Fin m, (if g = g₀ then [(⟨1, by omega⟩ : Fin (m + 3)), ⟨2, by omega⟩]
          else []).length = ∑ g : Fin m, if g = g₀ then 2 else 0 :=
        Finset.sum_congr rfl fun g _ => by split_ifs <;> rfl
      rw [this, Finset.sum_ite_eq']; simp [Finset.mem_univ]
    | tog21 g₀ =>
      simp only [gapRun]
      have : ∑ g : Fin m, (if g = g₀ then [(⟨2, by omega⟩ : Fin (m + 3)), ⟨1, by omega⟩]
          else []).length = ∑ g : Fin m, if g = g₀ then 2 else 0 :=
        Finset.sum_congr rfl fun g _ => by split_ifs <;> rfl
      rw [this, Finset.sum_ite_eq']; simp [Finset.mem_univ]
    | dist g₁ g₂ hne =>
      simp only [gapRun]
      have : ∑ g : Fin m, ((if g = g₁ then [(⟨1, by omega⟩ : Fin (m + 3))] else []) ++
          (if g = g₂ then [(⟨2, by omega⟩ : Fin (m + 3))] else [])).length =
          (∑ g : Fin m, if g = g₁ then 1 else 0) + ∑ g : Fin m, if g = g₂ then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [List.length_append]
        split_ifs <;> simp
      rw [this, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp [Finset.mem_univ]
  omega

/-- Raw insertion of label `0` at slot `k : Fin (m + 2)` in `resCycle σ pl`. -/
def rawInsert {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) :
    List (Fin (m + 3)) :=
  ⟨0, by omega⟩ :: ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val)

lemma rawInsert_length {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) :
    (rawInsert σ pl k).length = m + 3 := by
  simp only [rawInsert, List.length_cons, List.length_append, List.length_drop, List.length_take,
    resCycle_length]
  have hk := k.isLt
  omega

private lemma resCycle_nodup {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) :
    (resCycle σ pl).Nodup := by
  change ((List.finRange m).flatMap fun g => ⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g).Nodup
  rw [List.nodup_flatMap]
  refine ⟨fun g _ => ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ?_⟩
    · have := mem_gapRun_lt_three pl g hmem
      have h3 : (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3)).val ≥ 3 := by dsimp; omega
      omega
    · cases pl with
      | tog12 g₀ => simp only [gapRun]; split_ifs <;> simp [Fin.ext_iff]
      | tog21 g₀ => simp only [gapRun]; split_ifs <;> simp [Fin.ext_iff]
      | dist g₁ g₂ hne =>
        simp only [gapRun]
        by_cases h1 : g = g₁ <;> by_cases h2 : g = g₂
        · exact absurd (h1.symm.trans h2) hne
        · simp [h1, hne]
        · simp [h2, hne.symm]
        · simp [h1, h2]
  · refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange m)).imp ?_
    intro g₁ g₂ hne x hx1 hx2
    simp only [List.mem_cons] at hx1 hx2
    rcases hx1 with rfl | hx1 <;> rcases hx2 with heq | hx2
    · have hval := congrArg Fin.val heq
      have hσ : σ.val g₁ = σ.val g₂ := Fin.ext (by dsimp at hval; omega)
      exact hne (σ.val.injective hσ)
    · have := mem_gapRun_lt_three pl g₂ hx2
      have hval : (⟨3 + (σ.val g₁).val, by omega⟩ : Fin (m + 3)).val ≥ 3 := by dsimp; omega
      omega
    · have := mem_gapRun_lt_three pl g₁ hx1
      have hval := congrArg Fin.val heq
      dsimp at hval; omega
    · cases pl with
      | tog12 g₀ =>
        simp only [gapRun] at hx1 hx2
        split_ifs at hx1 <;> split_ifs at hx2 <;> simp_all
      | tog21 g₀ =>
        simp only [gapRun] at hx1 hx2
        split_ifs at hx1 <;> split_ifs at hx2 <;> simp_all
      | dist ga gb hab =>
        simp only [gapRun] at hx1 hx2
        by_cases ha1 : g₁ = ga <;> by_cases hb1 : g₁ = gb <;>
          by_cases ha2 : g₂ = ga <;> by_cases hb2 : g₂ = gb <;>
          simp_all [Fin.ext_iff]

private lemma resCycle_perm_tail {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) :
    (resCycle σ pl).Perm ((List.finRange (m + 3)).tail) := by
  have hnodup_res := resCycle_nodup σ pl
  have hnodup_tail : ((List.finRange (m + 3)).tail).Nodup :=
    (List.nodup_finRange (m + 3)).tail
  rw [List.perm_ext_iff_of_nodup hnodup_res hnodup_tail]
  intro x
  have hx_mem : x ∈ (List.finRange (m + 3)).tail ↔ x.val ≠ 0 := by
    have hcons : List.finRange (m + 3) = ⟨0, by omega⟩ :: (List.finRange (m + 3)).tail := by
      cases h : List.finRange (m + 3) with
      | nil => have := congrArg List.length h; simp at this
      | cons a t =>
        have ha : a = ⟨0, by omega⟩ := by
          have := congrArg (fun l => l[0]?) h; simp at this; exact this.symm
        rw [ha]; rfl
    have hmem : x ∈ List.finRange (m + 3) := List.mem_finRange x
    rw [hcons, List.mem_cons] at hmem
    constructor
    · intro ht h0
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext h0
      rw [hx0] at ht
      have hnd := List.nodup_finRange (m + 3)
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 ht
    · intro hne
      rcases hmem with rfl | ht
      · exact absurd rfl hne
      · exact ht
  rw [hx_mem]
  simp only [resCycle, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
  constructor
  · rintro ⟨g, rfl | hg⟩
    · dsimp; omega
    · rcases mem_gapRun_lt_three pl g hg with h1 | h2 <;> omega
  · intro hx0
    by_cases hx3 : 3 ≤ x.val
    · let r : Fin m := ⟨x.val - 3, by omega⟩
      refine ⟨σ.val.symm r, Or.inl (Fin.ext ?_)⟩
      simp [r]; omega
    · have hx12 : x.val = 1 ∨ x.val = 2 := by omega
      cases pl with
      | tog12 g₀ =>
        refine ⟨g₀, Or.inr ?_⟩
        simp only [gapRun, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rcases hx12 with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext h2)
      | tog21 g₀ =>
        refine ⟨g₀, Or.inr ?_⟩
        simp only [gapRun, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rcases hx12 with h1 | h2
        · exact Or.inr (Fin.ext h1)
        · exact Or.inl (Fin.ext h2)
      | dist ga gb hab =>
        rcases hx12 with h1 | h2
        · refine ⟨ga, Or.inr ?_⟩
          simp only [gapRun, ↓reduceIte, List.mem_append, List.mem_singleton]
          exact Or.inl (Fin.ext h1)
        · refine ⟨gb, Or.inr ?_⟩
          simp only [gapRun, ↓reduceIte, List.mem_append, List.mem_singleton]
          exact Or.inr (Fin.ext h2)

lemma rawInsert_perm {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)) :
    (rawInsert σ pl k).Perm (List.finRange (m + 3)) := by
  have hcons : List.finRange (m + 3) = ⟨0, by omega⟩ :: (List.finRange (m + 3)).tail := by
    cases h : List.finRange (m + 3) with
    | nil => have := congrArg List.length h; simp at this
    | cons a t =>
      have ha : a = ⟨0, by omega⟩ := by
        have := congrArg (fun l => l[0]?) h; simp at this; exact this.symm
      rw [ha]; rfl
  rw [hcons]
  refine List.Perm.cons _ ?_
  have hrot : ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val).Perm (resCycle σ pl) := by
    rw [List.perm_comm]
    have h1 : resCycle σ pl = (resCycle σ pl).take k.val ++ (resCycle σ pl).drop k.val :=
      (List.take_append_drop k.val (resCycle σ pl)).symm
    have h2 : ((resCycle σ pl).take k.val ++ (resCycle σ pl).drop k.val).Perm
        ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val) := List.perm_append_comm
    rwa [← h1] at h2
  exact hrot.trans (resCycle_perm_tail σ pl)

/-- Full permutation list `(π 0, π 1, ..., π (m + 2))`. -/
def permList {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) : List (Fin (m + 3)) :=
  (List.finRange (m + 3)).map π

lemma permList_eq_iff {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin (m + 3))) :
    permList π₁ = permList π₂ ↔ π₁ = π₂ := by
  constructor
  · intro h; ext i
    have hi : (permList π₁)[i.val]? = (permList π₂)[i.val]? := congrArg (fun l => l[i.val]?) h
    simp only [permList, List.getElem?_map,
      List.getElem?_eq_getElem (by simp : i.val < (List.finRange (m + 3)).length),
      List.getElem_finRange, Option.map_some, Option.some.injEq] at hi
    exact congrArg Fin.val hi
  · rintro rfl; rfl

/-- Construct the rooted permutation `π` (`π 0 = 0`) corresponding to `rawInsert σ pl k`. -/
noncomputable def rawInsertPerm {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m)
    (k : Fin (m + 2)) :
    {π : Equiv.Perm (Fin (m + 3)) // π (0 : Fin (m + 3)) = (0 : Fin (m + 3))} :=
  let l := rawInsert σ pl k
  have hlen : l.length = m + 3 := rawInsert_length σ pl k
  have hnd : l.Nodup := (rawInsert_perm σ pl k).nodup_iff.mpr (List.nodup_finRange (m + 3))
  let f : Fin (m + 3) → Fin (m + 3) := fun i => l[i.val]'(by omega)
  have hf : Function.Injective f := fun a b hab => Fin.ext (hnd.getElem_inj_iff.mp hab)
  let π : Equiv.Perm (Fin (m + 3)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  ⟨π, rfl⟩

lemma permList_rawInsertPerm {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m)
    (k : Fin (m + 2)) :
    permList (rawInsertPerm σ pl k).val = rawInsert σ pl k := by
  apply List.ext_getElem
  · simp [permList, rawInsert_length]
  · intro i h1 h2
    simp [permList, rawInsertPerm]

private lemma resCycle_head {m : ℕ} [NeZero m] (σ : ResOrder m) (pl : Placement m) :
    (resCycle σ pl)[0]'(by rw [resCycle_length]; omega) = ⟨3, by omega⟩ := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k =>
    have h0 : (List.finRange (k + 1)) = 0 :: (List.finRange (k + 1)).tail := by
      cases h : List.finRange (k + 1) with
      | nil => have := congrArg List.length h; simp at this
      | cons a t =>
        have ha : a = 0 := by
          have := congrArg (fun l => l[0]?) h
          simp only [List.getElem?_eq_getElem (by simp : 0 < (List.finRange (k + 1)).length),
            List.getElem_finRange, List.getElem?_cons_zero, Option.some.injEq] at this
          exact this.symm
        rw [ha]; rfl
    have hflat : resCycle σ pl =
        (⟨3 + (σ.val 0).val, by omega⟩ :: gapRun pl 0) ++
        ((List.finRange (k + 1)).tail.flatMap fun g =>
          ⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g) := by
      unfold resCycle
      conv_lhs => rw [h0]
      rw [List.flatMap_cons]
    have hidx : (resCycle σ pl)[0]'(by rw [resCycle_length]; omega) =
        ⟨3 + (σ.val 0).val, by omega⟩ := by
      simp only [hflat, List.cons_append, List.getElem_cons_zero]
    rw [hidx]
    apply Fin.ext
    dsimp
    rw [σ.property]
    simp

private lemma resCycle_injective {m : ℕ} [NeZero m] :
    Function.Injective (fun p : ResOrder m × Placement m => resCycle p.1 p.2) := by
  rintro ⟨σ₁, pl₁⟩ ⟨σ₂, pl₂⟩ heq
  have hrises : ∀ (σ : ResOrder m) (pl : Placement m),
      (resCycle σ pl).filterMap
        (fun x => if h : 3 ≤ x.val then some (⟨x.val - 3, by omega⟩ : Fin m) else none) =
      (List.finRange m).map σ.val := fun σ pl => by
    simp only [resCycle, List.filterMap_flatMap]
    have h1 : ∀ g : Fin m, (⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g).filterMap
        (fun x => if h : 3 ≤ x.val then some (⟨x.val - 3, by omega⟩ : Fin m) else none) =
        [σ.val g] := by
      intro g
      rw [List.filterMap_cons]
      simp only [show 3 ≤ (⟨3 + (σ.val g).val, by omega⟩ : Fin (m + 3)).val by dsimp; omega,
        ↓reduceDIte]
      have hnil : (gapRun pl g).filterMap
          (fun x => if h : 3 ≤ x.val then some (⟨x.val - 3, by omega⟩ : Fin m) else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        rcases mem_gapRun_lt_three pl g hx with h | h <;> simp [h]
      rw [hnil]
      simp
    have hflat : ((List.finRange m).flatMap fun g =>
        (⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g).filterMap
          (fun x => if h : 3 ≤ x.val then some (⟨x.val - 3, by omega⟩ : Fin m) else none)) =
        (List.finRange m).flatMap (fun g => [σ.val g]) := by
      congr 1; funext g; exact h1 g
    change ((List.finRange m).flatMap fun g =>
        (⟨3 + (σ.val g).val, by omega⟩ :: gapRun pl g).filterMap
          (fun x => if h : 3 ≤ x.val then some (⟨x.val - 3, by omega⟩ : Fin m) else none)) =
        (List.finRange m).map σ.val
    rw [hflat]
    induction (List.finRange m) with
    | nil => simp
    | cons a t ih => simp [ih]
  have hσ_eq : σ₁ = σ₂ := by
    have hfm := congrArg (List.filterMap
      fun x : Fin (m + 3) => if h : 3 ≤ x.val then some (⟨x.val - 3, by omega⟩ : Fin m) else none)
      heq
    rw [hrises σ₁ pl₁, hrises σ₂ pl₂] at hfm
    apply Subtype.ext; ext g
    have hg := congrArg (fun l => l[g.val]?) hfm
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by simp : g.val < (List.finRange m).length),
      List.getElem_finRange, Option.map_some, Option.some.injEq] at hg
    exact congrArg Fin.val hg
  subst hσ_eq
  have hgap_eq : ∀ g : Fin m, gapRun pl₁ g = gapRun pl₂ g := by
    have hgen : ∀ (l : List (Fin m)) (f₁ f₂ : Fin m → List (Fin (m + 3))),
        l.Nodup →
        (∀ a x, x ∈ f₁ a → x.val < 3) →
        (∀ a x, x ∈ f₂ a → x.val < 3) →
        (l.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₁ g) =
        (l.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₂ g) →
        ∀ g ∈ l, f₁ g = f₂ g := by
      intro l f₁ f₂ hnd hf1 hf2 heq_l
      induction l with
      | nil => intro g hg; simp at hg
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons] at heq_l
        have heq_l' : f₁ a ++ (t.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₁ g) =
            f₂ a ++ (t.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₂ g) := by
          simpa using heq_l
        have hsplit : f₁ a = f₂ a ∧
            (t.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₁ g) =
            (t.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₂ g) := by
          clear ih
          have haux : ∀ (l₁ l₂ : List (Fin (m + 3))),
              (∀ x ∈ l₁, x.val < 3) → (∀ x ∈ l₂, x.val < 3) →
              l₁ ++ (t.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₁ g) =
              l₂ ++ (t.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₂ g) →
              l₁ = l₂ ∧
              (t.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₁ g) =
              (t.flatMap fun g => ⟨3 + (σ₁.val g).val, by omega⟩ :: f₂ g) := by
            intro l₁
            induction l₁ with
            | nil =>
              intro l₂ _ hl2 heq2
              cases l₂ with
              | nil => exact ⟨rfl, by simpa using heq2⟩
              | cons y ys =>
                exfalso
                cases t with
                | nil => simp at heq2
                | cons b t' =>
                  simp only [List.nil_append, List.flatMap_cons, List.cons_append,
                    List.cons_eq_cons] at heq2
                  have hy := hl2 y (by simp)
                  have h3 : (⟨3 + (σ₁.val b).val, by omega⟩ : Fin (m + 3)).val ≥ 3 := by
                    dsimp; omega
                  rw [heq2.1] at h3; omega
            | cons x xs ihx =>
              intro l₂ hl1 hl2 heq2
              cases l₂ with
              | nil =>
                exfalso
                cases t with
                | nil => simp at heq2
                | cons b t' =>
                  simp only [List.nil_append, List.flatMap_cons, List.cons_append,
                    List.cons_eq_cons] at heq2
                  have hx := hl1 x (by simp)
                  have h3 : (⟨3 + (σ₁.val b).val, by omega⟩ : Fin (m + 3)).val ≥ 3 := by
                    dsimp; omega
                  rw [← heq2.1] at h3; omega
              | cons y ys =>
                simp only [List.cons_append, List.cons_eq_cons] at heq2
                rcases ihx ys (fun z hz => hl1 z (by simp [hz]))
                  (fun z hz => hl2 z (by simp [hz])) heq2.2 with ⟨rfl, htail⟩
                exact ⟨by rw [heq2.1], htail⟩
          exact haux (f₁ a) (f₂ a) (hf1 a) (hf2 a) heq_l'
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hsplit.1
        · exact ih hnd.2 hsplit.2 g hg
    exact fun g => hgen (List.finRange m) (gapRun pl₁) (gapRun pl₂) (List.nodup_finRange m)
      (fun a x hx => by rcases mem_gapRun_lt_three pl₁ a hx with h | h <;> omega)
      (fun a x hx => by rcases mem_gapRun_lt_three pl₂ a hx with h | h <;> omega)
      heq g (List.mem_finRange g)
  have hpl_eq : pl₁ = pl₂ := by
    cases pl₁ with
    | tog12 g₁ =>
      have h1 := hgap_eq g₁
      simp only [gapRun, ↓reduceIte] at h1
      cases pl₂ with
      | tog12 g₂ =>
        dsimp only [gapRun] at h1
        split_ifs at h1 with h
        · rw [h]
      | tog21 g₂ =>
        dsimp only [gapRun] at h1
        split_ifs at h1
        have := congrArg Fin.val (List.cons.inj h1).1; simp at this
      | dist ga gb hab =>
        dsimp only [gapRun] at h1
        have hlen := congrArg List.length h1
        by_cases ha : g₁ = ga <;> by_cases hb : g₁ = gb
        · exact absurd (ha.symm.trans hb) hab
        · simp [ha, hab] at hlen
        · simp [hb, hab.symm] at hlen
        · simp [ha, hb] at hlen
    | tog21 g₁ =>
      have h1 := hgap_eq g₁
      simp only [gapRun, ↓reduceIte] at h1
      cases pl₂ with
      | tog12 g₂ =>
        dsimp only [gapRun] at h1
        split_ifs at h1
        have := congrArg Fin.val (List.cons.inj h1).1; simp at this
      | tog21 g₂ =>
        dsimp only [gapRun] at h1
        split_ifs at h1 with h
        · rw [h]
      | dist ga gb hab =>
        dsimp only [gapRun] at h1
        have hlen := congrArg List.length h1
        by_cases ha : g₁ = ga <;> by_cases hb : g₁ = gb
        · exact absurd (ha.symm.trans hb) hab
        · simp [ha, hab] at hlen
        · simp [hb, hab.symm] at hlen
        · simp [ha, hb] at hlen
    | dist ga₁ gb₁ hab₁ =>
      have h1 := hgap_eq ga₁
      have h2 := hgap_eq gb₁
      simp only [gapRun, ↓reduceIte, hab₁, hab₁.symm, List.append_nil, List.nil_append] at h1 h2
      cases pl₂ with
      | tog12 g₂ =>
        dsimp only [gapRun] at h1
        have hlen := congrArg List.length h1
        split_ifs at hlen; simp at hlen
      | tog21 g₂ =>
        dsimp only [gapRun] at h1
        have hlen := congrArg List.length h1
        split_ifs at hlen; simp at hlen
      | dist ga₂ gb₂ hab₂ =>
        dsimp only [gapRun] at h1 h2
        have ha : ga₁ = ga₂ := by
          by_cases h1a : ga₁ = ga₂ <;> by_cases h1b : ga₁ = gb₂
          · exact h1a
          · exact h1a
          · simp [h1b, hab₂.symm] at h1
          · simp [h1a, h1b] at h1
        have hb : gb₁ = gb₂ := by
          by_cases h2a : gb₁ = ga₂ <;> by_cases h2b : gb₁ = gb₂
          · exact h2b
          · simp [h2a, hab₂] at h2
          · exact h2b
          · simp [h2a, h2b] at h2
        subst ha hb; rfl
  rw [hpl_eq]

/-- Injectivity of `(σ, pl, k) ↦ rawInsertPerm σ pl k`. -/
lemma rawInsertPerm_injective {m : ℕ} [NeZero m] :
    Function.Injective (fun p : ResOrder m × Placement m × Fin (m + 2) =>
      rawInsertPerm p.1 p.2.1 p.2.2) := by
  rintro ⟨σ₁, pl₁, k₁⟩ ⟨σ₂, pl₂, k₂⟩ heq
  have hlist : rawInsert σ₁ pl₁ k₁ = rawInsert σ₂ pl₂ k₂ := by
    rw [← permList_rawInsertPerm, ← permList_rawInsertPerm, congrArg Subtype.val heq]
  simp only [rawInsert, List.cons_eq_cons, true_and] at hlist
  have hidx_eq : ∀ (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2)),
      ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val)[(m + 2 - k.val) % (m + 2)]'(by
        simp only [List.length_append, List.length_drop, List.length_take, resCycle_length]
        have := k.isLt
        rw [Nat.min_eq_left this.le, show m + 2 - k.val + k.val = m + 2 by omega]
        exact Nat.mod_lt _ (by omega)) = ⟨3, by omega⟩ := by
    intro σ pl k
    have hlen : (resCycle σ pl).length = m + 2 := resCycle_length σ pl
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have h0 : ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val)[0]'(by
          simp [hlen]) = ⟨3, by omega⟩ := by
        simp only [hk0, List.drop_zero, List.take_zero, List.append_nil]
        exact resCycle_head σ pl
      convert h0 using 2
      rw [hk0]; simp
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hdroplen : ((resCycle σ pl).drop k.val).length = m + 2 - k.val := by
        simp [hlen]
      have hget : ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val)[m + 2 - k.val]'(by
          simp only [List.length_append, List.length_drop, List.length_take, hlen,
            Nat.min_eq_left hk.le]
          omega) =
          ((resCycle σ pl).take k.val)[0]'(by
            simp only [List.length_take, hlen, Nat.min_eq_left hk.le]; omega) := by
        rw [List.getElem_append_right hdroplen.le]
        simp only [hdroplen, Nat.sub_self]
      have hget0 : ((resCycle σ pl).drop k.val ++ (resCycle σ pl).take k.val)[m + 2 - k.val]'(by
          simp only [List.length_append, List.length_drop, List.length_take, hlen,
            Nat.min_eq_left hk.le]
          omega) = ⟨3, by omega⟩ := by
        rw [hget, List.getElem_take]
        exact resCycle_head σ pl
      convert hget0 using 2
      exact Nat.mod_eq_of_lt (by omega)
  have hk_eq : k₁ = k₂ := by
    have h3₁ := hidx_eq σ₁ pl₁ k₁
    have h3₂ := hidx_eq σ₂ pl₂ k₂
    have hnd : ((resCycle σ₂ pl₂).drop k₂.val ++ (resCycle σ₂ pl₂).take k₂.val).Nodup := by
      have hrot : ((resCycle σ₂ pl₂).drop k₂.val ++ (resCycle σ₂ pl₂).take k₂.val).Perm
          (resCycle σ₂ pl₂) := by
        rw [List.perm_comm]
        have h1 : resCycle σ₂ pl₂ =
            (resCycle σ₂ pl₂).take k₂.val ++ (resCycle σ₂ pl₂).drop k₂.val :=
          (List.take_append_drop k₂.val (resCycle σ₂ pl₂)).symm
        have h2 : ((resCycle σ₂ pl₂).take k₂.val ++ (resCycle σ₂ pl₂).drop k₂.val).Perm
            ((resCycle σ₂ pl₂).drop k₂.val ++ (resCycle σ₂ pl₂).take k₂.val) :=
          List.perm_append_comm
        rwa [← h1] at h2
      exact hrot.nodup_iff.mpr (resCycle_nodup σ₂ pl₂)
    have h3₁' :
        ((resCycle σ₂ pl₂).drop k₂.val ++ (resCycle σ₂ pl₂).take k₂.val)[
          (m + 2 - k₁.val) % (m + 2)]'(by
          rw [← hlist]
          simp only [List.length_append, List.length_drop, List.length_take, resCycle_length]
          have := k₁.isLt
          rw [Nat.min_eq_left this.le, show m + 2 - k₁.val + k₁.val = m + 2 by omega]
          exact Nat.mod_lt _ (by omega)) = ⟨3, by omega⟩ := by
      convert h3₁ using 2
      exact hlist.symm
    have hmod_eq := hnd.getElem_inj_iff.mp (h3₁'.trans h3₂.symm)
    apply Fin.ext
    have h1 := k₁.isLt; have h2 := k₂.isLt
    by_cases hk1 : k₁.val = 0 <;> by_cases hk2 : k₂.val = 0
    · omega
    · rw [hk1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    · rw [hk2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
  subst hk_eq
  have hres_eq : resCycle σ₁ pl₁ = resCycle σ₂ pl₂ := by
    have hlen1 : (resCycle σ₁ pl₁).length = m + 2 := resCycle_length σ₁ pl₁
    have hlen2 : (resCycle σ₂ pl₂).length = m + 2 := resCycle_length σ₂ pl₂
    have hk := k₁.isLt
    have hrot_inv : ∀ l : List (Fin (m + 3)), l.length = m + 2 →
        (l.drop k₁.val ++ l.take k₁.val).drop (m + 2 - k₁.val) ++
        (l.drop k₁.val ++ l.take k₁.val).take (m + 2 - k₁.val) = l := fun l hl => by
      have hdl : (l.drop k₁.val).length = m + 2 - k₁.val := by simp [hl]
      rw [List.drop_append, List.take_append, hdl, Nat.sub_self, List.drop_zero,
        List.take_zero, List.append_nil]
      have hdrop_nil : (l.drop k₁.val).drop (m + 2 - k₁.val) = [] :=
        List.drop_eq_nil_of_le hdl.le
      have htake_self : (l.drop k₁.val).take (m + 2 - k₁.val) = l.drop k₁.val :=
        List.take_of_length_le hdl.le
      rw [hdrop_nil, List.nil_append, htake_self, List.take_append_drop]
    rw [← hrot_inv (resCycle σ₁ pl₁) hlen1, ← hrot_inv (resCycle σ₂ pl₂) hlen2, hlist]
  have hp := resCycle_injective (show (fun p : ResOrder m × Placement m => resCycle p.1 p.2)
    (σ₁, pl₁) = (fun p : ResOrder m × Placement m => resCycle p.1 p.2) (σ₂, pl₂) from hres_eq)
  rcases Prod.ext_iff.mp hp with ⟨rfl, rfl⟩
  rfl

noncomputable def placementEquiv (m : ℕ) :
    Placement m ≃ (Fin m ⊕ Fin m ⊕ {p : Fin m × Fin m // p.1 ≠ p.2}) where
  toFun pl := match pl with
    | .tog12 g => Sum.inl g
    | .tog21 g => Sum.inr (Sum.inl g)
    | .dist g₁ g₂ h => Sum.inr (Sum.inr ⟨(g₁, g₂), h⟩)
  invFun x := match x with
    | Sum.inl g => .tog12 g
    | Sum.inr (Sum.inl g) => .tog21 g
    | Sum.inr (Sum.inr ⟨(g₁, g₂), h⟩) => .dist g₁ g₂ h
  left_inv pl := by cases pl <;> rfl
  right_inv x := by rcases x with g | g | ⟨⟨g₁, g₂⟩, h⟩ <;> rfl

noncomputable instance instFintypePlacement (m : ℕ) : Fintype (Placement m) :=
  Fintype.ofEquiv _ (placementEquiv m).symm

/-- Bijectivity of `(σ, pl, k) ↦ rawInsertPerm σ pl k` onto rooted permutations. -/
lemma rawInsertPerm_bijective {m : ℕ} [NeZero m] :
    Function.Bijective (fun p : ResOrder m × Placement m × Fin (m + 2) =>
      rawInsertPerm p.1 p.2.1 p.2.2) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨rawInsertPerm_injective, ?_⟩
  have hpl : Fintype.card (Placement m) = m * (m + 1) := by
    rw [Fintype.card_congr (placementEquiv m), Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    have hdist : Fintype.card {p : Fin m × Fin m // p.1 ≠ p.2} = m * (m - 1) := by
      have he2 : {p : Fin m × Fin m // p.1 ≠ p.2} ≃
          (g₁ : Fin m) × {g₂ : Fin m // g₂ ∈ Finset.univ.erase g₁} :=
        { toFun := fun ⟨(g₁, g₂), h⟩ => ⟨g₁, ⟨g₂, Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩⟩⟩
          invFun := fun ⟨g₁, ⟨g₂, h⟩⟩ => ⟨(g₁, g₂), (Finset.mem_erase.mp h).1.symm⟩
          left_inv := fun ⟨(g₁, g₂), _⟩ => rfl
          right_inv := fun ⟨g₁, ⟨g₂, _⟩⟩ => rfl }
      rw [Fintype.card_congr he2, Fintype.card_sigma]
      simp only [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.sum_const, smul_eq_mul]
    rw [hdist]
    cases m with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ k => simp; ring
  have hroot : Fintype.card
      {π : Equiv.Perm (Fin (m + 3)) // π (0 : Fin (m + 3)) = (0 : Fin (m + 3))} =
      (m + 2).factorial := by
    let e : {π : Equiv.Perm (Fin (m + 3)) // π (0 : Fin (m + 3)) = (0 : Fin (m + 3))} ≃
        Equiv.Perm (Fin (m + 2)) :=
      { toFun := fun π =>
          { toFun := fun i =>
              let y := π.val ⟨i.val + 1, by omega⟩
              ⟨y.val - 1, by
                have hne : y ≠ (0 : Fin (m + 3)) := fun h => by
                  have := π.val.injective (h.trans π.property.symm)
                  have := congrArg Fin.val this; simp at this
                have hpos : 0 < y.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
                omega⟩
            invFun := fun i =>
              let y := π.val.symm ⟨i.val + 1, by omega⟩
              ⟨y.val - 1, by
                have h0 : π.val.symm (0 : Fin (m + 3)) = (0 : Fin (m + 3)) := by
                  apply π.val.injective; rw [Equiv.apply_symm_apply, π.property]
                have hne : y ≠ (0 : Fin (m + 3)) := fun h => by
                  have := π.val.symm.injective (h.trans h0.symm)
                  have := congrArg Fin.val this; simp at this
                have hpos : 0 < y.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
                omega⟩
            left_inv := fun i => by
              apply Fin.ext; dsimp
              have hne : π.val ⟨i.val + 1, by omega⟩ ≠ (0 : Fin (m + 3)) := fun h => by
                have := π.val.injective (h.trans π.property.symm)
                have := congrArg Fin.val this; simp at this
              have hpos : 0 < (π.val ⟨i.val + 1, by omega⟩).val :=
                Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
              have hfin : (⟨(π.val ⟨i.val + 1, by omega⟩).val - 1 + 1, by omega⟩ :
                  Fin (m + 3)) = π.val ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin, Equiv.symm_apply_apply]; simp
            right_inv := fun i => by
              apply Fin.ext; dsimp
              have h0 : π.val.symm (0 : Fin (m + 3)) = (0 : Fin (m + 3)) := by
                apply π.val.injective; rw [Equiv.apply_symm_apply, π.property]
              have hne : π.val.symm ⟨i.val + 1, by omega⟩ ≠ (0 : Fin (m + 3)) := fun h => by
                have := π.val.symm.injective (h.trans h0.symm)
                have := congrArg Fin.val this; simp at this
              have hpos : 0 < (π.val.symm ⟨i.val + 1, by omega⟩).val :=
                Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
              have hfin : (⟨(π.val.symm ⟨i.val + 1, by omega⟩).val - 1 + 1, by omega⟩ :
                  Fin (m + 3)) = π.val.symm ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin, Equiv.apply_symm_apply]; simp }
        invFun := fun τ =>
          ⟨{ toFun := fun i =>
              if h : i.val = 0 then (0 : Fin (m + 3))
              else ⟨(τ ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
             invFun := fun i =>
              if h : i.val = 0 then (0 : Fin (m + 3))
              else ⟨(τ.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
             left_inv := fun i => by
              by_cases h : i.val = 0
              · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
              · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  add_tsub_cancel_right, Fin.eta, Equiv.symm_apply_apply]
                apply Fin.ext; dsimp; omega
             right_inv := fun i => by
              by_cases h : i.val = 0
              · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
              · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  add_tsub_cancel_right, Fin.eta, Equiv.apply_symm_apply]
                apply Fin.ext; dsimp; omega }, by simp⟩
        left_inv := fun π => by
          apply Subtype.ext; ext i
          by_cases h : i.val = 0
          · have hi : i = (0 : Fin (m + 3)) := Fin.ext h
            subst hi; simp [π.property]
          · simp only [Equiv.coe_fn_mk, h, ↓reduceDIte]
            have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 3)) = i := Fin.ext (by dsimp; omega)
            rw [hfin]
            have hne : π.val i ≠ (0 : Fin (m + 3)) := fun h0 => by
              have := π.val.injective (h0.trans π.property.symm)
              exact h (congrArg Fin.val this)
            have hpos : 0 < (π.val i).val := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
            omega
        right_inv := fun τ => by ext i; simp }
    rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_prod, card_resOrder, hpl, Fintype.card_fin, hroot]
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => simp [Nat.factorial_succ]; ring

/-- Number of valid `u`-slots for `(σ, pl)`. -/
noncomputable def validSlots {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) : Finset (Fin (m + 2)) := by
  classical
  exact Finset.univ.filter fun k => T.s.IsSimpleWalk (rawInsertPerm σ pl k).val

/-- If the sum of `validSlots` over all `(σ, pl)` is at most `2 * (m + 1)!`, then
`T.s.treatProb ≤ 2 / ((m + 3 : ℕ) - 1)`. -/
lemma treatProb_le_of_sum_validSlots_le {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (hsum : ∑ σ : ResOrder m, ∑ pl : Placement m, (validSlots T σ pl).card ≤
      2 * (m + 1).factorial) :
    T.s.treatProb ≤ 2 / (((m + 3 : ℕ) : ℝ) - 1) := by
  classical
  let Sroot : Finset (Equiv.Perm (Fin (m + 3))) :=
    Finset.univ.filter fun π => T.s.IsSimpleWalk π ∧ π (0 : Fin (m + 3)) = (0 : Fin (m + 3))
  let SrootSub : Finset {π : Equiv.Perm (Fin (m + 3)) // π (0 : Fin (m + 3)) = (0 : Fin (m + 3))} :=
    Finset.univ.filter fun π => T.s.IsSimpleWalk π.val
  have hSroot_eq : Sroot.card = SrootSub.card := by
    refine Finset.card_bij (fun π hπ => ⟨π, (Finset.mem_filter.mp hπ).2.2⟩) ?_ ?_ ?_
    · intro π hπ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.1⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨π, h0⟩ hπ
      exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2, h0⟩, rfl⟩
  have hSrootSub_eq : SrootSub.card =
      ∑ σ : ResOrder m, ∑ pl : Placement m, (validSlots T σ pl).card := by
    have hbij : SrootSub.card =
        (Finset.univ.filter fun p : ResOrder m × Placement m × Fin (m + 2) =>
          T.s.IsSimpleWalk (rawInsertPerm p.1 p.2.1 p.2.2).val).card := by
      refine (Finset.card_bij (fun p _ => rawInsertPerm p.1 p.2.1 p.2.2) ?_ ?_ ?_).symm
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro a _ b _ h; exact rawInsertPerm_injective h
      · intro π hπ
        obtain ⟨p, hp_eq⟩ := (rawInsertPerm_bijective (m := m)).surjective π
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp_eq⟩
        change T.s.IsSimpleWalk ((fun q : ResOrder m × Placement m × Fin (m + 2) =>
          rawInsertPerm q.1 q.2.1 q.2.2) p).val
        rw [hp_eq]; exact (Finset.mem_filter.mp hπ).2
    rw [hbij]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pl _ => ?_
    rw [← Finset.card_filter]
    rfl
  have hSroot_card : Sroot.card ≤ 2 * (m + 1).factorial := by
    rw [hSroot_eq, hSrootSub_eq]; exact hsum
  let Sall : Finset (Equiv.Perm (Fin (m + 3))) :=
    Finset.univ.filter fun π => T.s.IsSimpleWalk π
  have hshift_simp : ∀ (π : Equiv.Perm (Fin (m + 3))) (k : ℕ),
      T.s.IsSimpleWalk (π * (cyclicShift (m + 3)) ^ k) ↔ T.s.IsSimpleWalk π := by
    intro π k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, T.s.isSimpleWalk_comp_cyclicShift, ih]
  have hshift_apply : ∀ (k : ℕ) (i : Fin (m + 3)),
      ((cyclicShift (m + 3)) ^ k) i = i + Fin.ofNat (m + 3) k := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ, Equiv.Perm.mul_apply, cyclicShift_apply, ih (i + 1)]
      rw [Fin.ofNat_eq_cast, Fin.ofNat_eq_cast, add_assoc]
      congr 1; apply Fin.ext
      simp [Fin.val_add, Fin.val_natCast, Nat.add_comm, Nat.add_mod]
  have hSall_eq : Sall.card = (m + 3) * Sroot.card := by
    have hbij : Sall.card = (Sroot ×ˢ (Finset.univ : Finset (Fin (m + 3)))).card := by
      refine Finset.card_bij (fun π _ =>
        let k : Fin (m + 3) := π.symm 0
        (π * (cyclicShift (m + 3)) ^ k.val, k)) ?_ ?_ ?_
      · intro π hπ
        have hsimp := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_univ _⟩
        · exact (hshift_simp π _).mpr hsimp
        · simp only [Equiv.Perm.mul_apply, hshift_apply]
          have hfin : Fin.ofNat (m + 3) (π.symm 0).val = π.symm 0 :=
            Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (π.symm _).isLt])
          rw [hfin, zero_add, Equiv.apply_symm_apply]
      · intro π₁ _ π₂ _ heq
        have hk : π₁.symm 0 = π₂.symm 0 := congrArg Prod.snd heq
        have hm' : π₁ * (cyclicShift (m + 3)) ^ (π₁.symm 0).val =
            π₂ * (cyclicShift (m + 3)) ^ (π₂.symm 0).val := congrArg Prod.fst heq
        rw [hk] at hm'
        exact mul_right_cancel hm'
      · intro ⟨π, k⟩ hpk
        have hmem := (Finset.mem_product.mp hpk).1
        obtain ⟨hsimp, h0⟩ := (Finset.mem_filter.mp hmem).2
        dsimp only at hsimp h0
        let k' : Fin (m + 3) := -k
        refine ⟨π * (cyclicShift (m + 3)) ^ k'.val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hshift_simp π k'.val).mpr hsimp⟩, ?_⟩
        have hsymm : (π * (cyclicShift (m + 3)) ^ k'.val).symm 0 = k := by
          apply (π * (cyclicShift (m + 3)) ^ k'.val).injective
          rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, hshift_apply]
          have hfin : Fin.ofNat (m + 3) k'.val = k' :=
            Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt k'.isLt])
          rw [hfin, show k + k' = 0 from add_neg_cancel k, h0]
        ext1
        · dsimp only
          rw [hsymm, mul_assoc, ← pow_add]
          have hpow : (cyclicShift (m + 3)) ^ (k'.val + k.val) = 1 := by
            ext i
            rw [hshift_apply, Equiv.Perm.one_apply]
            have hsum : Fin.ofNat (m + 3) (k'.val + k.val) = 0 := by
              have : Fin.ofNat (m + 3) (k'.val + k.val) = k' + k := by
                apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
              rw [this]; exact neg_add_cancel k
            rw [hsum, add_zero]
          rw [hpow, mul_one]
        · exact hsymm
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hcard_nat : Nat.card {π : Equiv.Perm (Fin (m + 3)) // T.s.IsSimpleWalk π} = Sall.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold StepList.treatProb
  rw [hcard_nat, hSall_eq]
  have hden_pos : (0 : ℝ) < ((m + 3).factorial : ℝ) := by positivity
  have hden2_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) - 1 := by
    have : (8 : ℕ) ≤ m + 3 := by have := T.hm; omega
    have : (8 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  rw [div_le_div_iff₀ hden_pos hden2_pos]
  have hfac_eq : (((m + 3).factorial : ℕ) : ℝ) =
      ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * ((m + 1).factorial : ℝ) := by
    have hnat : (m + 3).factorial = (m + 3) * (m + 2) * (m + 1).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    have hcast : (((m + 3).factorial : ℕ) : ℝ) =
        ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    have hsub : ((m + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [hsub]
  rw [hfac_eq]
  have hle_real : (Sroot.card : ℝ) ≤ 2 * ((m + 1).factorial : ℝ) := by exact_mod_cast hSroot_card
  have hprod_nonneg : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) :=
    mul_nonneg (by positivity) hden2_pos.le
  calc (((m + 3) * Sroot.card : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1)
      = ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * (Sroot.card : ℝ) := by push_cast; ring
    _ ≤ ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * (2 * ((m + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_real hprod_nonneg
    _ = 2 * (((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * ((m + 1).factorial : ℝ)) := by ring

end IndividualDropModel

end Rwd
