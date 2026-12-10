/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.TallRisesGeom
public import Rwd.Symmetries

/-!
# Run-Reversal Walk Decomposition & Slab Dichotomy for Tall-Rise Depth-3 Lists

This module provides the walk-level slab separation, `L_b`/`L_c` monotonicity, and cyclic-order /
placement primitives for normalized generic tall-rise depth-3 step lists (`042`).
-/

@[expose] public section

namespace Rwd

namespace TallRisesWalk

open Finset TallRisesComb TallRisesGeom

/-- A normalized generic tall-rise depth-3 step list of length `m + 3` (`m ≥ 2`). -/
structure NormTallRise (m : ℕ) where
  hm : 2 ≤ m
  s : StepList (m + 3)
  hu_x : (s.steps ⟨0, by omega⟩).1 = 0
  hu_y : (s.steps ⟨0, by omega⟩).2 < 0
  ht1_y : (s.steps ⟨1, by omega⟩).2 < 0
  ht2_y : (s.steps ⟨2, by omega⟩).2 < 0
  hrise : ∀ j : Fin (m + 3), 3 ≤ j.val →
    -((s.steps ⟨1, by omega⟩).2 + (s.steps ⟨2, by omega⟩).2) < (s.steps j).2
  hdist : ∀ i j : Fin (m + 3), i ≠ j → slope (s.steps i) ≠ slope (s.steps j)
  hsum_ne : ∀ j : Fin (m + 3), 3 ≤ j.val →
    slope (s.steps j) ≠ slope (s.steps ⟨1, by omega⟩ + s.steps ⟨2, by omega⟩)
  ht1_lo : ∃ j : Fin (m + 3), 3 ≤ j.val ∧ slope (s.steps j) < slope (s.steps ⟨1, by omega⟩)
  ht1_hi : ∃ j : Fin (m + 3), 3 ≤ j.val ∧ slope (s.steps ⟨1, by omega⟩) < slope (s.steps j)
  ht2_lo : ∃ j : Fin (m + 3), 3 ≤ j.val ∧ slope (s.steps j) < slope (s.steps ⟨2, by omega⟩)
  ht2_hi : ∃ j : Fin (m + 3), 3 ≤ j.val ∧ slope (s.steps ⟨2, by omega⟩) < slope (s.steps j)

namespace NormTallRise

variable {m : ℕ} (T : NormTallRise m)

def uIdx (_T : NormTallRise m) : Fin (m + 3) := ⟨0, by omega⟩
def t1Idx (_T : NormTallRise m) : Fin (m + 3) := ⟨1, by omega⟩
def t2Idx (_T : NormTallRise m) : Fin (m + 3) := ⟨2, by omega⟩
def riseIdx (_T : NormTallRise m) (i : Fin m) : Fin (m + 3) := ⟨3 + i.val, by omega⟩

lemma t1Idx_ne_t2Idx : T.t1Idx ≠ T.t2Idx := fun h => by
  have := congrArg Fin.val h; simp [t1Idx, t2Idx] at this

noncomputable def H (T : NormTallRise m) : ℝ := -(T.s.steps T.uIdx).2
noncomputable def D (T : NormTallRise m) : ℝ := -((T.s.steps T.t1Idx).2 + (T.s.steps T.t2Idx).2)

lemma H_pos : 0 < T.H := neg_pos.mpr T.hu_y
lemma D_pos : 0 < T.D := by unfold D t1Idx t2Idx; linarith [T.ht1_y, T.ht2_y]

lemma rise_y_gt_D (i : Fin m) : T.D < (T.s.steps (T.riseIdx i)).2 :=
  T.hrise (T.riseIdx i) (by simp [riseIdx])

lemma rise_y_pos (i : Fin m) : 0 < (T.s.steps (T.riseIdx i)).2 :=
  lt_trans T.D_pos (T.rise_y_gt_D i)

/-- The weighted slope `σ(t₁ + t₂)` lies strictly between `σ(t₁)` and `σ(t₂)`. -/
lemma sum_slope_between :
    (slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t1Idx + T.s.steps T.t2Idx) ∧
     slope (T.s.steps T.t1Idx + T.s.steps T.t2Idx) < slope (T.s.steps T.t2Idx)) ∨
    (slope (T.s.steps T.t2Idx) < slope (T.s.steps T.t1Idx + T.s.steps T.t2Idx) ∧
     slope (T.s.steps T.t1Idx + T.s.steps T.t2Idx) < slope (T.s.steps T.t1Idx)) := by
  set a := T.s.steps T.t1Idx
  set b := T.s.steps T.t2Idx
  have ha : a.2 < 0 := T.ht1_y
  have hb : b.2 < 0 := T.ht2_y
  have hab : (a + b).2 < 0 := by simp; linarith
  have hne : slope a ≠ slope b := T.hdist T.t1Idx T.t2Idx T.t1Idx_ne_t2Idx
  have h1 : slope (a + b) - slope a = (b.2 / (a + b).2) * (slope b - slope a) := by
    simp only [slope, Prod.fst_add, Prod.snd_add]
    have ha' : a.2 ≠ 0 := ha.ne
    have hb' : b.2 ≠ 0 := hb.ne
    have hab' : a.2 + b.2 ≠ 0 := by linarith
    field_simp [ha', hb', hab']; ring
  have h2 : slope b - slope (a + b) = (a.2 / (a + b).2) * (slope b - slope a) := by
    simp only [slope, Prod.fst_add, Prod.snd_add]
    have ha' : a.2 ≠ 0 := ha.ne
    have hb' : b.2 ≠ 0 := hb.ne
    have hab' : a.2 + b.2 ≠ 0 := by linarith
    field_simp [ha', hb', hab']; ring
  have hpa : 0 < a.2 / (a + b).2 := div_pos_of_neg_of_neg ha hab
  have hpb : 0 < b.2 / (a + b).2 := div_pos_of_neg_of_neg hb hab
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; exact ⟨by nlinarith, by nlinarith⟩
  · right; exact ⟨by nlinarith, by nlinarith⟩

/-! ### Section 1: Height Bounds & Central-Arc Dichotomy -/

lemma waypoint_zero_eq (π : Equiv.Perm (Fin (m + 3))) : T.s.waypoint π 0 = 0 :=
  T.s.waypoint_zero π

lemma waypoint_end_eq (π : Equiv.Perm (Fin (m + 3))) : T.s.waypoint π (m + 3) = 0 := by
  unfold StepList.waypoint
  have huniv : (Finset.univ.filter fun j : Fin (m + 3) => j.val < m + 3) = Finset.univ := by
    ext j; simp
  rw [huniv, Equiv.sum_comp π T.s.steps, T.s.sum_eq_zero]

lemma waypoint_one_eq (π : Equiv.Perm (Fin (m + 3))) (h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    T.s.waypoint π 1 = (0, -T.H) := by
  have h1 := T.s.waypoint_succ π ⟨0, by omega⟩
  dsimp only at h1
  rw [zero_add, T.s.waypoint_zero, zero_add, h0] at h1
  rw [h1]
  ext
  · exact T.hu_x
  · simp [H, uIdx]

lemma closedStepSeg_eq_segment (π : Equiv.Perm (Fin (m + 3))) (j : Fin (m + 3)) :
    T.s.closedStepSeg π j = segment ℝ (T.s.waypoint π j.val) (T.s.waypoint π (j.val + 1)) :=
  closedSeg_eq_segment _ _

lemma closedStepSeg_zero_eq (π : Equiv.Perm (Fin (m + 3))) (h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    T.s.closedStepSeg π ⟨0, by omega⟩ = segment ℝ (0 : Plane) (0, -T.H) := by
  rw [T.closedStepSeg_eq_segment]
  dsimp only
  rw [zero_add, T.s.waypoint_zero, T.waypoint_one_eq π h0]

/-- Sum of `y`-coordinates of any subset of `{1, ..., m + 2}` is at least `-T.D`. -/
lemma sum_desc_y_ge (S : Finset (Fin (m + 3)))
    (hS : ∀ i ∈ S, i.val ≠ 0) :
    -T.D ≤ ∑ i ∈ S, (T.s.steps i).2 := by
  have hsub : S.filter (fun i => i.val < 3) ⊆ {T.t1Idx, T.t2Idx} := by
    intro i hi
    have h1 := (Finset.mem_filter.mp hi).1
    have h2 := (Finset.mem_filter.mp hi).2
    have h0 := hS i h1
    simp only [Finset.mem_insert, Finset.mem_singleton, t1Idx, t2Idx]
    have : i.val = 1 ∨ i.val = 2 := by omega
    rcases this with h | h <;> [left; right] <;> exact Fin.ext h
  have hpos_rest : 0 ≤ ∑ i ∈ S.filter (fun i => ¬ i.val < 3), (T.s.steps i).2 :=
    Finset.sum_nonneg fun i hi => by
      have hge : 3 ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
      have hgt : T.D < (T.s.steps i).2 := T.hrise i hge
      linarith [T.D_pos]
  have hneg_le : -T.D ≤ ∑ i ∈ S.filter (fun i => i.val < 3), (T.s.steps i).2 := by
    have hsum_pair : ∑ i ∈ ({T.t1Idx, T.t2Idx} : Finset (Fin (m + 3))), (T.s.steps i).2 = -T.D := by
      rw [Finset.sum_pair T.t1Idx_ne_t2Idx]
      unfold D; ring
    rw [← hsum_pair]
    have hdiff_nonpos : ∑ i ∈ ({T.t1Idx, T.t2Idx} : Finset (Fin (m + 3))) \
        S.filter (fun i => i.val < 3), (T.s.steps i).2 ≤ 0 :=
      Finset.sum_nonpos fun i hi => by
        have hm := (Finset.mem_sdiff.mp hi).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact T.ht1_y.le
        · exact T.ht2_y.le
    rw [← Finset.sum_sdiff hsub]
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i.val < 3)]
  linarith

/-- Every interior vertex `k` (`2 + p ≤ k ≤ m + 2 - q`) of the middle block `M` lies strictly
inside the horizontal slab `-T.H < y < 0`. -/
lemma waypoint_y_in_slab (π : Equiv.Perm (Fin (m + 3)))
    (h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩)
    {p q : ℕ} (hpq : p + q ≤ 2)
    (hc : 3 ≤ (π ⟨1 + p, by have := T.hm; omega⟩).val)
    (hb : 3 ≤ (π ⟨m + 2 - q, by have := T.hm; omega⟩).val)
    {k : ℕ} (hk1 : 2 + p ≤ k) (hk2 : k ≤ m + 2 - q) :
    -T.H < (T.s.waypoint π k).2 ∧ (T.s.waypoint π k).2 < 0 := by
  have hm := T.hm
  have hwp : ∀ r ≤ m + 3, (T.s.waypoint π r).2 =
      ∑ j : Fin (m + 3) with j.val < r, (T.s.steps (π j)).2 := fun r _ => by
    unfold StepList.waypoint
    rw [Prod.snd_sum]
  let jc : Fin (m + 3) := ⟨1 + p, by omega⟩
  let jb : Fin (m + 3) := ⟨m + 2 - q, by omega⟩
  have h_lo : -T.H < (T.s.waypoint π k).2 := by
    rw [hwp k (by omega)]
    let I := Finset.univ.filter fun j : Fin (m + 3) => j.val < k
    have h0_mem : (⟨0, by omega⟩ : Fin (m + 3)) ∈ I := by simp [I]; omega
    have hc_mem : jc ∈ I.erase ⟨0, by omega⟩ := by
      simp [I, jc, Fin.ext_iff]; omega
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hc_mem]
    have hstep0 : (T.s.steps (π ⟨0, by omega⟩)).2 = -T.H := by rw [h0]; simp [H, uIdx]
    have hstepc : T.D < (T.s.steps (π jc)).2 := T.hrise (π jc) hc
    let R := ((I.erase ⟨0, by omega⟩).erase jc).image π
    have hsumR : ∑ j ∈ (I.erase ⟨0, by omega⟩).erase jc, (T.s.steps (π j)).2 =
        ∑ i ∈ R, (T.s.steps i).2 := by
      rw [Finset.sum_image (fun a _ b _ h => π.injective h)]
    have hR0 : ∀ i ∈ R, i.val ≠ 0 := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      intro hval
      exact hj0 (π.injective (Fin.ext hval |>.trans h0.symm))
    have hge := T.sum_desc_y_ge R hR0
    rw [hstep0, hsumR]
    linarith
  have h_hi : (T.s.waypoint π k).2 < 0 := by
    have htot : (T.s.waypoint π (m + 3)).2 = 0 := by rw [T.waypoint_end_eq π]; rfl
    rw [hwp (m + 3) le_rfl] at htot
    rw [hwp k (by omega)]
    have hcomp : (∑ j : Fin (m + 3) with j.val < k, (T.s.steps (π j)).2) +
        (∑ j : Fin (m + 3) with k ≤ j.val, (T.s.steps (π j)).2) = 0 := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (m + 3) => j.val < k)
          (Finset.univ.filter fun j : Fin (m + 3) => k ≤ j.val) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; omega
      rw [← Finset.sum_union hdisj]
      have hunion : (Finset.univ.filter fun j : Fin (m + 3) => j.val < k) ∪
          (Finset.univ.filter fun j : Fin (m + 3) => k ≤ j.val) =
          Finset.univ.filter fun j : Fin (m + 3) => j.val < m + 3 := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have := j.isLt; omega
      rw [hunion]; exact htot
    let J := Finset.univ.filter fun j : Fin (m + 3) => k ≤ j.val
    have hb_mem : jb ∈ J := by simp [J, jb]; omega
    have hJpos : 0 < ∑ j ∈ J, (T.s.steps (π j)).2 := by
      rw [← Finset.add_sum_erase _ _ hb_mem]
      have hstepb : T.D < (T.s.steps (π jb)).2 := T.hrise (π jb) hb
      let R := (J.erase jb).image π
      have hsumR : ∑ j ∈ J.erase jb, (T.s.steps (π j)).2 =
          ∑ i ∈ R, (T.s.steps i).2 := by
        rw [Finset.sum_image (fun a _ b _ h => π.injective h)]
      have hR0 : ∀ i ∈ R, i.val ≠ 0 := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        have hjk : k ≤ j.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        intro hval
        have hj0 : j = ⟨0, by omega⟩ := π.injective (Fin.ext hval |>.trans h0.symm)
        have : j.val = 0 := congrArg Fin.val hj0
        omega
      have hge := T.sum_desc_y_ge R hR0
      rw [hsumR]
      linarith
    linarith
  exact ⟨h_lo, h_hi⟩

/-- **Central-Arc Sign Dichotomy**: On any simple walk `π` with `π 0 = 0`, all interior vertices
`2 + p ≤ k ≤ m + 2 - q` lie strictly in `{x > 0}` or all lie strictly in `{x < 0}`. -/
lemma centralArc_sign_dichotomy (π : Equiv.Perm (Fin (m + 3)))
    (h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩) (hsimp : T.s.IsSimpleWalk π)
    {p q : ℕ} (hpq : p + q ≤ 2)
    (hc : 3 ≤ (π ⟨1 + p, by have := T.hm; omega⟩).val)
    (hb : 3 ≤ (π ⟨m + 2 - q, by have := T.hm; omega⟩).val) :
    (∀ k : ℕ, 2 + p ≤ k → k ≤ m + 2 - q → 0 < (T.s.waypoint π k).1) ∨
    (∀ k : ℕ, 2 + p ≤ k → k ≤ m + 2 - q → (T.s.waypoint π k).1 < 0) := by
  have hm := T.hm
  have hseg := (T.s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp
  have hne0 : ∀ k : ℕ, 2 + p ≤ k → k ≤ m + 2 - q → (T.s.waypoint π k).1 ≠ 0 := by
    intro k hk1 hk2 hx0
    have hslab := T.waypoint_y_in_slab π h0 hpq hc hb hk1 hk2
    have hmem_axis : T.s.waypoint π k ∈ segment ℝ (0 : Plane) (0, -T.H) := by
      have := seg_hits_vertical_axis T.H_pos
        ⟨hslab.1.le, hslab.2.le⟩ ⟨hslab.1.le, hslab.2.le⟩ (Or.inl ⟨hx0.le, hx0.ge⟩)
      rcases this with ⟨z, hz1, hz2⟩
      rw [segment_same] at hz1
      rwa [Set.mem_singleton_iff.mp hz1] at hz2
    have hmem0 : T.s.waypoint π k ∈ T.s.closedStepSeg π ⟨0, by omega⟩ := by
      rw [T.closedStepSeg_zero_eq π h0]; exact hmem_axis
    have hmemk : T.s.waypoint π k ∈ T.s.closedStepSeg π ⟨k - 1, by omega⟩ := by
      rw [T.closedStepSeg_eq_segment]
      have hk_eq : k - 1 + 1 = k := by omega
      dsimp only
      rw [hk_eq]
      exact right_mem_segment ℝ _ _
    have hlt : (⟨0, by omega⟩ : Fin (m + 3)) < ⟨k - 1, by omega⟩ := by
      simp [Fin.lt_def]; omega
    have hinter := hseg ⟨0, by omega⟩ ⟨k - 1, by omega⟩ hlt
    have h1 : T.s.waypoint π k ∈ T.s.closedStepSeg π ⟨0, by omega⟩ ∩
        T.s.closedStepSeg π ⟨k - 1, by omega⟩ := ⟨hmem0, hmemk⟩
    rw [hinter] at h1
    by_cases hk2' : k - 1 = 1
    · simp only [hk2', ↓reduceIte, Set.mem_singleton_iff] at h1
      have hy1 : (T.s.waypoint π 1).2 = -T.H := by rw [T.waypoint_one_eq π h0]
      have hyk := congrArg Prod.snd h1
      linarith [hslab.1]
    · have hk_nl : k - 1 + 1 ≠ m + 3 := by omega
      simp only [hk2', hk_nl, and_false, ↓reduceIte, Set.mem_empty_iff_false] at h1
  have hsame : ∀ k : ℕ, 2 + p ≤ k → k + 1 ≤ m + 2 - q →
      (0 < (T.s.waypoint π k).1 ↔ 0 < (T.s.waypoint π (k + 1)).1) := by
    intro k hk1 hk2
    have hs1 := T.waypoint_y_in_slab π h0 hpq hc hb hk1 (by omega)
    have hs2 := T.waypoint_y_in_slab π h0 hpq hc hb (by omega) hk2
    have hno_cross : ¬ (((T.s.waypoint π k).1 ≤ 0 ∧ 0 ≤ (T.s.waypoint π (k + 1)).1) ∨
        ((T.s.waypoint π (k + 1)).1 ≤ 0 ∧ 0 ≤ (T.s.waypoint π k).1)) := by
      intro hstr
      obtain ⟨z, hz1, hz2⟩ := seg_hits_vertical_axis T.H_pos
        ⟨hs1.1.le, hs1.2.le⟩ ⟨hs2.1.le, hs2.2.le⟩ hstr
      have hmem0 : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ := by
        rw [T.closedStepSeg_zero_eq π h0]; exact hz2
      have hmemk : z ∈ T.s.closedStepSeg π ⟨k, by omega⟩ := by
        rw [T.closedStepSeg_eq_segment]; exact hz1
      have hlt : (⟨0, by omega⟩ : Fin (m + 3)) < ⟨k, by omega⟩ := by
        simp [Fin.lt_def]; omega
      have hinter := hseg ⟨0, by omega⟩ ⟨k, by omega⟩ hlt
      have h1 : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ ∩ T.s.closedStepSeg π ⟨k, by omega⟩ :=
        ⟨hmem0, hmemk⟩
      rw [hinter] at h1
      have hk_ne1 : k ≠ 1 := by omega
      have hk_nl : k + 1 ≠ m + 3 := by omega
      simp only [hk_ne1, hk_nl, and_false, ↓reduceIte, Set.mem_empty_iff_false] at h1
    have hne1 := hne0 k hk1 (by omega)
    have hne2 := hne0 (k + 1) (by omega) hk2
    constructor <;> intro hpos
    · by_contra hle; exact hno_cross (Or.inr ⟨not_lt.mp hle, hpos.le⟩)
    · by_contra hle; exact hno_cross (Or.inl ⟨not_lt.mp hle, hpos.le⟩)
  have hfirst_ne := hne0 (2 + p) le_rfl (by omega)
  rcases lt_or_gt_of_ne hfirst_ne with hneg0 | hpos0
  · right
    intro k hk1 hk2
    have hnotpos : ¬ (0 < (T.s.waypoint π k).1) := by
      induction k with
      | zero => omega
      | succ r ih =>
        by_cases hr : 2 + p = r + 1
        · rw [← hr]; exact not_lt_of_gt hneg0
        · exact fun h => ih (by omega) (by omega) ((hsame r (by omega) hk2).mpr h)
    exact lt_of_le_of_ne (not_lt.mp hnotpos) (hne0 k hk1 hk2)
  · left
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases hr : 2 + p = r + 1
      · rw [← hr]; exact hpos0
      · exact (hsame r (by omega) hk2).mp (ih (by omega) (by omega))

/-- **Trailing-Suffix `L_b` Monotonicity**: In left sense (`0 < x(v_{m+2-q})`), every suffix
vertex `k ∈ (m + 3 - q, m + 3]` satisfies `lineVal b v_k < lineVal b v_{m+3-q}` (and reversed
in right sense). -/
lemma suffix_lb_ineq (π : Equiv.Perm (Fin (m + 3)))
    (h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩) (hsimp : T.s.IsSimpleWalk π)
    {p q : ℕ} (hpq : p + q ≤ 2)
    (hc : 3 ≤ (π ⟨1 + p, by have := T.hm; omega⟩).val)
    (hb : 3 ≤ (π ⟨m + 2 - q, by have := T.hm; omega⟩).val)
    (hS : ∀ k : ℕ, m + 3 - q ≤ k → (hk : k < m + 3) →
      (π ⟨k, hk⟩).val = 1 ∨ (π ⟨k, hk⟩).val = 2) :
    let b := T.s.steps (π ⟨m + 2 - q, by have := T.hm; omega⟩)
    (0 < (T.s.waypoint π (m + 2 - q)).1 →
      ∀ k : ℕ, m + 3 - q < k → k ≤ m + 3 →
        lineVal b (T.s.waypoint π k) < lineVal b (T.s.waypoint π (m + 3 - q))) ∧
    ((T.s.waypoint π (m + 2 - q)).1 < 0 →
      ∀ k : ℕ, m + 3 - q < k → k ≤ m + 3 →
        lineVal b (T.s.waypoint π (m + 3 - q)) < lineVal b (T.s.waypoint π k)) := by
  have hm := T.hm
  set jb : Fin (m + 3) := ⟨m + 2 - q, by omega⟩
  set b := T.s.steps (π jb)
  have hb_y : T.D < b.2 := T.hrise (π jb) hb
  have hb0 : 0 < b.2 := lt_trans T.D_pos hb_y
  have hseg := (T.s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp
  have hvb_eq : T.s.waypoint π (m + 3 - q) = T.s.waypoint π (m + 2 - q) + b := by
    have h1 := T.s.waypoint_succ π jb
    have hidx : jb.val + 1 = m + 3 - q := by simp [jb]; omega
    rwa [hidx] at h1
  have hslab_b := T.waypoint_y_in_slab π h0 hpq hc hb (k := m + 2 - q) (by omega) le_rfl
  have hS_neg : ∀ k : ℕ, (hk1 : m + 3 - q ≤ k) → (hk2 : k < m + 3) →
      (T.s.steps (π ⟨k, hk2⟩)).2 < 0 := fun k hk1 hk2 => by
    rcases hS k hk1 hk2 with h1 | h2
    · have : π ⟨k, hk2⟩ = T.t1Idx := Fin.ext h1
      rw [this]; exact T.ht1_y
    · have : π ⟨k, hk2⟩ = T.t2Idx := Fin.ext h2
      rw [this]; exact T.ht2_y
  have hv_nonneg : ∀ k : ℕ, m + 3 - q ≤ k → k ≤ m + 3 → 0 ≤ (T.s.waypoint π k).2 := by
    intro k hk1 hk2
    have hdiff : (T.s.waypoint π (m + 3)).2 - (T.s.waypoint π k).2 =
        ∑ j : Fin (m + 3) with k ≤ j.val, (T.s.steps (π j)).2 := by
      unfold StepList.waypoint; rw [Prod.snd_sum, Prod.snd_sum]
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (m + 3) => j.val < k)
          (Finset.univ.filter fun j : Fin (m + 3) => k ≤ j.val) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by simp only [Finset.mem_filter] at h1 h2; omega
      have hunion : (Finset.univ.filter fun j : Fin (m + 3) => j.val < k) ∪
          (Finset.univ.filter fun j : Fin (m + 3) => k ≤ j.val) =
          Finset.univ.filter fun j : Fin (m + 3) => j.val < m + 3 := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have := j.isLt; omega
      rw [← hunion, Finset.sum_union hdisj]; ring
    have hnonpos : ∑ j : Fin (m + 3) with k ≤ j.val, (T.s.steps (π j)).2 ≤ 0 :=
      Finset.sum_nonpos fun j hj => by
        have hjk := (Finset.mem_filter.mp hj).2
        exact (hS_neg j.val (by omega) j.isLt).le
    have hend : (T.s.waypoint π (m + 3)).2 = 0 := by rw [T.waypoint_end_eq π]; rfl
    linarith
  have hBstar_mem : (lineVal b (T.s.waypoint π (m + 3 - q)), (0 : ℝ)) ∈
      segment ℝ (T.s.waypoint π (m + 2 - q)) (T.s.waypoint π (m + 3 - q)) := by
    have hv0 : 0 ≤ (T.s.waypoint π (m + 3 - q)).2 := hv_nonneg (m + 3 - q) le_rfl (by omega)
    let s : ℝ := -(T.s.waypoint π (m + 2 - q)).2 / b.2
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hslab_b.2]) hb0.le
    have hs1 : s ≤ 1 := by
      have : -(T.s.waypoint π (m + 2 - q)).2 ≤ b.2 := by
        have hy : (T.s.waypoint π (m + 3 - q)).2 = (T.s.waypoint π (m + 2 - q)).2 + b.2 := by
          rw [hvb_eq]; rfl
        linarith
      exact (div_le_one hb0).mpr this
    refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
    rw [hvb_eq]
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, smul_eq_mul, lineVal, slope, s]
      field_simp [hb0.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
      field_simp [hb0.ne']; ring
  have hBstar_sign_pos : 0 < (T.s.waypoint π (m + 2 - q)).1 → 1 ≤ q →
      0 < lineVal b (T.s.waypoint π (m + 3 - q)) := by
    intro hxpos hq1
    by_contra hle; push Not at hle
    obtain ⟨z, hz1, hz2⟩ := seg_hits_vertical_axis T.H_pos
      (p := T.s.waypoint π (m + 2 - q)) (q := (lineVal b (T.s.waypoint π (m + 3 - q)), 0))
      ⟨hslab_b.1.le, hslab_b.2.le⟩ ⟨by linarith [T.H_pos], le_rfl⟩ (Or.inr ⟨hle, hxpos.le⟩)
    have hz_b : z ∈ T.s.closedStepSeg π jb := by
      rw [T.closedStepSeg_eq_segment]
      have hidx : jb.val + 1 = m + 3 - q := by simp [jb]; omega
      rw [hidx]
      rcases hz1 with ⟨u, v, hu, hv, huv, rfl⟩
      rcases hBstar_mem with ⟨u', v', hu', hv', huv', hB⟩
      rw [← hB]
      refine ⟨u + v * u', v * v', by nlinarith, mul_nonneg hv hv', by nlinarith, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    have hz_0 : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ := by
      rw [T.closedStepSeg_zero_eq π h0]; exact hz2
    have hlt : (⟨0, by omega⟩ : Fin (m + 3)) < jb := by simp [Fin.lt_def, jb]; omega
    have hinter := hseg ⟨0, by omega⟩ jb hlt
    have hmem : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ ∩ T.s.closedStepSeg π jb := ⟨hz_0, hz_b⟩
    rw [hinter] at hmem
    have h1 : jb.val ≠ 1 := by simp [jb]; omega
    have h2 : jb.val + 1 ≠ m + 3 := by simp [jb]; omega
    simp only [h1, h2, and_false, ↓reduceIte, Set.mem_empty_iff_false] at hmem
  have hBstar_sign_neg : (T.s.waypoint π (m + 2 - q)).1 < 0 → 1 ≤ q →
      lineVal b (T.s.waypoint π (m + 3 - q)) < 0 := by
    intro hxneg hq1
    by_contra hge; push Not at hge
    obtain ⟨z, hz1, hz2⟩ := seg_hits_vertical_axis T.H_pos
      (p := T.s.waypoint π (m + 2 - q)) (q := (lineVal b (T.s.waypoint π (m + 3 - q)), 0))
      ⟨hslab_b.1.le, hslab_b.2.le⟩ ⟨by linarith [T.H_pos], le_rfl⟩ (Or.inl ⟨hxneg.le, hge⟩)
    have hz_b : z ∈ T.s.closedStepSeg π jb := by
      rw [T.closedStepSeg_eq_segment]
      have hidx : jb.val + 1 = m + 3 - q := by simp [jb]; omega
      rw [hidx]
      rcases hz1 with ⟨u, v, hu, hv, huv, rfl⟩
      rcases hBstar_mem with ⟨u', v', hu', hv', huv', hB⟩
      rw [← hB]
      refine ⟨u + v * u', v * v', by nlinarith, mul_nonneg hv hv', by nlinarith, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    have hz_0 : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ := by
      rw [T.closedStepSeg_zero_eq π h0]; exact hz2
    have hlt : (⟨0, by omega⟩ : Fin (m + 3)) < jb := by simp [Fin.lt_def, jb]; omega
    have hinter := hseg ⟨0, by omega⟩ jb hlt
    have hmem : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ ∩ T.s.closedStepSeg π jb := ⟨hz_0, hz_b⟩
    rw [hinter] at hmem
    have h1 : jb.val ≠ 1 := by simp [jb]; omega
    have h2 : jb.val + 1 ≠ m + 3 := by simp [jb]; omega
    simp only [h1, h2, and_false, ↓reduceIte, Set.mem_empty_iff_false] at hmem
  have hmid_no_cross : q = 2 →
      ¬ ((lineVal b (T.s.waypoint π (m + 2)) ≤ lineVal b (T.s.waypoint π (m + 1)) ∧
          lineVal b (T.s.waypoint π (m + 1)) ≤ 0) ∨
         (0 ≤ lineVal b (T.s.waypoint π (m + 1)) ∧
          lineVal b (T.s.waypoint π (m + 1)) ≤ lineVal b (T.s.waypoint π (m + 2)))) := by
    intro hq2 hstr
    have hjb_val : jb.val = m := by simp [jb]; omega
    have hvb_eq' : T.s.waypoint π (m + 1) = T.s.waypoint π m + b := by
      have h1' : m + 3 - q = m + 1 := by omega
      have h2' : m + 2 - q = m := by omega
      simpa [h1', h2'] using hvb_eq
    have hlv_eq : lineVal b (T.s.waypoint π (m + 1)) = lineVal b (T.s.waypoint π m) := by
      rw [hvb_eq', lineVal_add, lineVal_self hb0.ne', add_zero]
    have hy_m : (T.s.waypoint π m).2 < 0 := by
      have h := hslab_b.2
      have h2' : m + 2 - q = m := by omega
      rwa [h2'] at h
    have hy_m2_lo : (T.s.waypoint π m).2 ≤ (T.s.waypoint π (m + 2)).2 := by
      have := hv_nonneg (m + 2) (by omega) (by omega); linarith
    have hy_m2_hi : (T.s.waypoint π (m + 2)).2 ≤ (T.s.waypoint π m).2 + b.2 := by
      have h1 := T.s.waypoint_succ π ⟨m + 1, by omega⟩
      have hneg := hS_neg (m + 1) (by omega) (by omega)
      have hy1 : (T.s.waypoint π (m + 1)).2 = (T.s.waypoint π m).2 + b.2 := by rw [hvb_eq']; rfl
      have hy2 : (T.s.waypoint π (m + 2)).2 =
          (T.s.waypoint π (m + 1)).2 + (T.s.steps (π ⟨m + 1, by omega⟩)).2 := by
        rw [h1]; rfl
      linarith
    have hlv_end : lineVal b (T.s.waypoint π (m + 3)) = 0 := by
      rw [T.waypoint_end_eq π]; simp [lineVal]
    have hy_end_hi : (T.s.waypoint π (m + 3)).2 ≤ (T.s.waypoint π m).2 + b.2 := by
      have h0' : (T.s.waypoint π (m + 3)).2 = 0 := by rw [T.waypoint_end_eq π]; rfl
      have h1' := hv_nonneg (m + 1) (by omega) (by omega)
      have hy1 : (T.s.waypoint π (m + 1)).2 = (T.s.waypoint π m).2 + b.2 := by rw [hvb_eq']; rfl
      linarith
    rw [hlv_eq, ← hlv_end] at hstr
    obtain ⟨z, hz1, hz2⟩ := seg_hits_lineVal_strip (b := b) (p₀ := T.s.waypoint π m)
      (a := T.s.waypoint π (m + 2)) (c := T.s.waypoint π (m + 3)) hb0
      ⟨hy_m2_lo, hy_m2_hi⟩
      ⟨by rw [T.waypoint_end_eq π]; exact hy_m.le, hy_end_hi⟩ hstr
    have hz_b : z ∈ T.s.closedStepSeg π jb := by
      rw [T.closedStepSeg_eq_segment, hjb_val, hvb_eq']; exact hz2
    have hz_last : z ∈ T.s.closedStepSeg π ⟨m + 2, by omega⟩ := by
      rw [T.closedStepSeg_eq_segment]; exact hz1
    have hlt : jb < ⟨m + 2, by omega⟩ := by simp [Fin.lt_def, hjb_val]
    have hinter := hseg jb ⟨m + 2, by omega⟩ hlt
    have hmem : z ∈ T.s.closedStepSeg π jb ∩ T.s.closedStepSeg π ⟨m + 2, by omega⟩ :=
      ⟨hz_b, hz_last⟩
    rw [hinter] at hmem
    have h1 : m + 2 ≠ jb.val + 1 := by omega
    have h2 : jb.val ≠ 0 := by omega
    simp only [h1, h2, false_and, ↓reduceIte, Set.mem_empty_iff_false] at hmem
  constructor
  · intro hxpos k hk1 hk2
    have hq1 : 1 ≤ q := by omega
    have hpos_end := hBstar_sign_pos hxpos hq1
    by_cases hke : k = m + 3
    · rw [hke, T.waypoint_end_eq π]; simpa [lineVal] using hpos_end
    · have hq2 : q = 2 := by omega
      have hkm2 : k = m + 2 := by omega
      have hmq : m + 3 - q = m + 1 := by omega
      rw [hkm2, hmq]
      by_contra hge; push Not at hge
      rw [hmq] at hpos_end
      exact hmid_no_cross hq2 (Or.inr ⟨hpos_end.le, hge⟩)
  · intro hxneg k hk1 hk2
    have hq1 : 1 ≤ q := by omega
    have hneg_end := hBstar_sign_neg hxneg hq1
    by_cases hke : k = m + 3
    · rw [hke, T.waypoint_end_eq π]; simpa [lineVal] using hneg_end
    · have hq2 : q = 2 := by omega
      have hkm2 : k = m + 2 := by omega
      have hmq : m + 3 - q = m + 1 := by omega
      rw [hkm2, hmq]
      by_contra hle; push Not at hle
      rw [hmq] at hneg_end
      exact hmid_no_cross hq2 (Or.inl ⟨hle, hneg_end.le⟩)

/-- **Leading-Prefix `L_c` Monotonicity**: In left sense (`0 < x(v_{2+p})`), every prefix
vertex `k ∈ [1, 1 + p)` satisfies `lineVal c v_k < lineVal c v_{1+p}` (and reversed in right
sense). -/
lemma prefix_lc_ineq (π : Equiv.Perm (Fin (m + 3)))
    (h0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩) (hsimp : T.s.IsSimpleWalk π)
    {p q : ℕ} (hpq : p + q ≤ 2)
    (hc : 3 ≤ (π ⟨1 + p, by have := T.hm; omega⟩).val)
    (hb : 3 ≤ (π ⟨m + 2 - q, by have := T.hm; omega⟩).val)
    (hP : ∀ k : ℕ, 1 ≤ k → k < 1 + p → (hk : k < m + 3) →
      (π ⟨k, hk⟩).val = 1 ∨ (π ⟨k, hk⟩).val = 2) :
    let c := T.s.steps (π ⟨1 + p, by have := T.hm; omega⟩)
    (0 < (T.s.waypoint π (2 + p)).1 →
      ∀ k : ℕ, 1 ≤ k → k < 1 + p →
        lineVal c (T.s.waypoint π k) < lineVal c (T.s.waypoint π (1 + p))) ∧
    ((T.s.waypoint π (2 + p)).1 < 0 →
      ∀ k : ℕ, 1 ≤ k → k < 1 + p →
        lineVal c (T.s.waypoint π (1 + p)) < lineVal c (T.s.waypoint π k)) := by
  have hm := T.hm
  set jc : Fin (m + 3) := ⟨1 + p, by omega⟩
  set c := T.s.steps (π jc)
  have hc_y : T.D < c.2 := T.hrise (π jc) hc
  have hc0 : 0 < c.2 := lt_trans T.D_pos hc_y
  have hseg := (T.s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp
  have hvc_eq : T.s.waypoint π (2 + p) = T.s.waypoint π (1 + p) + c := by
    have h1 := T.s.waypoint_succ π jc
    have hidx : jc.val + 1 = 2 + p := by simp [jc]; omega
    rwa [hidx] at h1
  have hslab_c := T.waypoint_y_in_slab π h0 hpq hc hb (k := 2 + p) le_rfl (by omega)
  have hP_neg : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk2 : k < 1 + p) →
      (T.s.steps (π ⟨k, by omega⟩)).2 < 0 := fun k hk1 hk2 => by
    rcases hP k hk1 hk2 (by omega) with h1 | h2
    · have : π ⟨k, by omega⟩ = T.t1Idx := Fin.ext h1
      rw [this]; exact T.ht1_y
    · have : π ⟨k, by omega⟩ = T.t2Idx := Fin.ext h2
      rw [this]; exact T.ht2_y
  have hv_le_H : ∀ k : ℕ, 1 ≤ k → k ≤ 1 + p → (T.s.waypoint π k).2 ≤ -T.H := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; rw [T.waypoint_one_eq π h0]
      · have h1 := T.s.waypoint_succ π ⟨r, by omega⟩
        have hy : (T.s.waypoint π (r + 1)).2 =
            (T.s.waypoint π r).2 + (T.s.steps (π ⟨r, by omega⟩)).2 := by rw [h1]; rfl
        linarith [ih (by omega) (by omega), hP_neg r (by omega) (by omega)]
  have hCstar_mem : (lineVal c (T.s.waypoint π (1 + p)) - lineVal c (T.s.waypoint π 1), -T.H) ∈
      segment ℝ (T.s.waypoint π (1 + p)) (T.s.waypoint π (2 + p)) := by
    have hvH : (T.s.waypoint π (1 + p)).2 ≤ -T.H := hv_le_H (1 + p) (by omega) le_rfl
    let s : ℝ := (-T.H - (T.s.waypoint π (1 + p)).2) / c.2
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hc0.le
    have hs1 : s ≤ 1 := by
      have hy : (T.s.waypoint π (2 + p)).2 = (T.s.waypoint π (1 + p)).2 + c.2 := by rw [hvc_eq]; rfl
      exact (div_le_one hc0).mpr (by linarith [hslab_c.1])
    refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
    rw [hvc_eq, T.waypoint_one_eq π h0]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, lineVal, slope, s]
      field_simp [hc0.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
      field_simp [hc0.ne']; ring
  have hCstar_pos : 0 < (T.s.waypoint π (2 + p)).1 → 1 ≤ p →
      lineVal c (T.s.waypoint π 1) < lineVal c (T.s.waypoint π (1 + p)) := by
    intro hxpos hp1
    by_contra hle; push Not at hle
    have hcx : lineVal c (T.s.waypoint π (1 + p)) - lineVal c (T.s.waypoint π 1) ≤ 0 := by linarith
    obtain ⟨z, hz1, hz2⟩ := seg_hits_vertical_axis T.H_pos
      (p := (lineVal c (T.s.waypoint π (1 + p)) - lineVal c (T.s.waypoint π 1), -T.H))
      (q := T.s.waypoint π (2 + p))
      ⟨le_rfl, by linarith [T.H_pos]⟩ ⟨hslab_c.1.le, hslab_c.2.le⟩ (Or.inl ⟨hcx, hxpos.le⟩)
    have hz_c : z ∈ T.s.closedStepSeg π jc := by
      rw [T.closedStepSeg_eq_segment]
      have hidx : jc.val + 1 = 2 + p := by simp [jc]; omega
      rw [hidx]
      rcases hz1 with ⟨u, v, hu, hv, huv, rfl⟩
      rcases hCstar_mem with ⟨u', v', hu', hv', huv', hC⟩
      rw [← hC]
      refine ⟨u * u', u * v' + v, mul_nonneg hu hu', by nlinarith, by nlinarith, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    have hz_0 : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ := by
      rw [T.closedStepSeg_zero_eq π h0]; exact hz2
    have hlt : (⟨0, by omega⟩ : Fin (m + 3)) < jc := by simp [Fin.lt_def, jc]
    have hinter := hseg ⟨0, by omega⟩ jc hlt
    have hmem : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ ∩ T.s.closedStepSeg π jc := ⟨hz_0, hz_c⟩
    rw [hinter] at hmem
    have h1 : jc.val ≠ 1 := by simp [jc]; omega
    have h2 : jc.val + 1 ≠ m + 3 := by simp [jc]; omega
    simp only [h1, h2, and_false, ↓reduceIte, Set.mem_empty_iff_false] at hmem
  have hCstar_neg : (T.s.waypoint π (2 + p)).1 < 0 → 1 ≤ p →
      lineVal c (T.s.waypoint π (1 + p)) < lineVal c (T.s.waypoint π 1) := by
    intro hxneg hp1
    by_contra hge; push Not at hge
    have hcx : 0 ≤ lineVal c (T.s.waypoint π (1 + p)) - lineVal c (T.s.waypoint π 1) := by linarith
    obtain ⟨z, hz1, hz2⟩ := seg_hits_vertical_axis T.H_pos
      (p := (lineVal c (T.s.waypoint π (1 + p)) - lineVal c (T.s.waypoint π 1), -T.H))
      (q := T.s.waypoint π (2 + p))
      ⟨le_rfl, by linarith [T.H_pos]⟩ ⟨hslab_c.1.le, hslab_c.2.le⟩ (Or.inr ⟨hxneg.le, hcx⟩)
    have hz_c : z ∈ T.s.closedStepSeg π jc := by
      rw [T.closedStepSeg_eq_segment]
      have hidx : jc.val + 1 = 2 + p := by simp [jc]; omega
      rw [hidx]
      rcases hz1 with ⟨u, v, hu, hv, huv, rfl⟩
      rcases hCstar_mem with ⟨u', v', hu', hv', huv', hC⟩
      rw [← hC]
      refine ⟨u * u', u * v' + v, mul_nonneg hu hu', by nlinarith, by nlinarith, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    have hz_0 : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ := by
      rw [T.closedStepSeg_zero_eq π h0]; exact hz2
    have hlt : (⟨0, by omega⟩ : Fin (m + 3)) < jc := by simp [Fin.lt_def, jc]
    have hinter := hseg ⟨0, by omega⟩ jc hlt
    have hmem : z ∈ T.s.closedStepSeg π ⟨0, by omega⟩ ∩ T.s.closedStepSeg π jc := ⟨hz_0, hz_c⟩
    rw [hinter] at hmem
    have h1 : jc.val ≠ 1 := by simp [jc]; omega
    have h2 : jc.val + 1 ≠ m + 3 := by simp [jc]; omega
    simp only [h1, h2, and_false, ↓reduceIte, Set.mem_empty_iff_false] at hmem
  have hmid_no_cross : p = 2 →
      ¬ ((lineVal c (T.s.waypoint π 1) ≤ lineVal c (T.s.waypoint π 3) ∧
          lineVal c (T.s.waypoint π 3) ≤ lineVal c (T.s.waypoint π 2)) ∨
         (lineVal c (T.s.waypoint π 2) ≤ lineVal c (T.s.waypoint π 3) ∧
          lineVal c (T.s.waypoint π 3) ≤ lineVal c (T.s.waypoint π 1))) := by
    intro hp2 hstr
    have hjc_val : jc.val = 3 := by simp [jc]; omega
    have hvc_eq' : T.s.waypoint π 4 = T.s.waypoint π 3 + c := by
      have h1' : 1 + p = 3 := by omega
      have h2' : 2 + p = 4 := by omega
      simpa [h1', h2'] using hvc_eq
    have hy1_hi : (T.s.waypoint π 1).2 ≤ (T.s.waypoint π 3).2 + c.2 := by
      have h1_y : (T.s.waypoint π 1).2 = -T.H := by rw [T.waypoint_one_eq π h0]
      have hy4 : (T.s.waypoint π 4).2 = (T.s.waypoint π 3).2 + c.2 := by rw [hvc_eq']; rfl
      have h4_gt : -T.H < (T.s.waypoint π 4).2 := by
        have h := hslab_c.1
        have h2' : 2 + p = 4 := by omega
        rwa [h2'] at h
      linarith
    have hy2_lo : (T.s.waypoint π 3).2 ≤ (T.s.waypoint π 2).2 := by
      have h2 := T.s.waypoint_succ π ⟨2, by omega⟩
      have hneg := hP_neg 2 (by omega) (by omega)
      have hy3 : (T.s.waypoint π 3).2 =
          (T.s.waypoint π 2).2 + (T.s.steps (π ⟨2, by omega⟩)).2 := by rw [h2]; rfl
      linarith
    have hy1_lo : (T.s.waypoint π 3).2 ≤ (T.s.waypoint π 1).2 := by
      have h1 := T.s.waypoint_succ π ⟨1, by omega⟩
      have hneg := hP_neg 1 (by omega) (by omega)
      have hy2 : (T.s.waypoint π 2).2 =
          (T.s.waypoint π 1).2 + (T.s.steps (π ⟨1, by omega⟩)).2 := by rw [h1]; rfl
      linarith
    have hy2_hi : (T.s.waypoint π 2).2 ≤ (T.s.waypoint π 3).2 + c.2 := by
      have h1 := T.s.waypoint_succ π ⟨1, by omega⟩
      have hneg := hP_neg 1 (by omega) (by omega)
      have hy2 : (T.s.waypoint π 2).2 =
          (T.s.waypoint π 1).2 + (T.s.steps (π ⟨1, by omega⟩)).2 := by rw [h1]; rfl
      linarith
    obtain ⟨z, hz1, hz2⟩ := seg_hits_lineVal_strip (b := c) (p₀ := T.s.waypoint π 3)
      (a := T.s.waypoint π 1) (c := T.s.waypoint π 2) hc0
      ⟨hy1_lo, hy1_hi⟩ ⟨hy2_lo, hy2_hi⟩ hstr
    have hz_c : z ∈ T.s.closedStepSeg π jc := by
      rw [T.closedStepSeg_eq_segment, hjc_val, show 3 + 1 = 4 by rfl, hvc_eq']; exact hz2
    have hz_1 : z ∈ T.s.closedStepSeg π ⟨1, by omega⟩ := by
      rw [T.closedStepSeg_eq_segment]; exact hz1
    have hlt : (⟨1, by omega⟩ : Fin (m + 3)) < jc := by simp [Fin.lt_def, hjc_val]
    have hinter := hseg ⟨1, by omega⟩ jc hlt
    have hmem : z ∈ T.s.closedStepSeg π ⟨1, by omega⟩ ∩ T.s.closedStepSeg π jc := ⟨hz_1, hz_c⟩
    rw [hinter] at hmem
    have h1 : jc.val ≠ 2 := by omega
    have h2 : (1 : ℕ) ≠ 0 := by omega
    simp only [h1, h2, false_and, ↓reduceIte, Set.mem_empty_iff_false] at hmem
  constructor
  · intro hxpos k hk1 hk2
    have hp1 : 1 ≤ p := by omega
    have hpos1 := hCstar_pos hxpos hp1
    by_cases hk_one : k = 1
    · rwa [hk_one]
    · have hp2 : p = 2 := by omega
      have hk_two : k = 2 := by omega
      have h1p : 1 + p = 3 := by omega
      rw [hk_two, h1p]
      by_contra hge; push Not at hge
      rw [h1p] at hpos1
      exact hmid_no_cross hp2 (Or.inl ⟨hpos1.le, hge⟩)
  · intro hxneg k hk1 hk2
    have hp1 : 1 ≤ p := by omega
    have hneg1 := hCstar_neg hxneg hp1
    by_cases hk_one : k = 1
    · rwa [hk_one]
    · have hp2 : p = 2 := by omega
      have hk_two : k = 2 := by omega
      have h1p : 1 + p = 3 := by omega
      rw [hk_two, h1p]
      by_contra hle; push Not at hle
      rw [h1p] at hneg1
      exact hmid_no_cross hp2 (Or.inr ⟨hle, hneg1.le⟩)

end NormTallRise

/-! ### Section 2: Cyclic Orders, Placements, and Forward Reconstruction -/

/-- A rising cyclic order of `m` rises, rooted with rise `0` at position `0`. -/
abbrev ResOrder (m : ℕ) [NeZero m] := {σ : Equiv.Perm (Fin m) // σ 0 = 0}

/-- A placement of `{t₁, t₂}` into the `m` cyclic gaps of a rising cyclic order. -/
inductive Placement (m : ℕ) where
  | tog12 (g : Fin m)
  | tog21 (g : Fin m)
  | dist (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂)
  deriving DecidableEq

/-- The list of descending labels (`1` and/or `2`) placed in gap `g`. -/
def gapRun {m : ℕ} (pl : Placement m) (g : Fin m) : List (Fin (m + 3)) :=
  match pl with
  | .tog12 g₀ => if g = g₀ then [⟨1, by omega⟩, ⟨2, by omega⟩] else []
  | .tog21 g₀ => if g = g₀ then [⟨2, by omega⟩, ⟨1, by omega⟩] else []
  | .dist g₁ g₂ _ =>
      (if g = g₁ then [⟨1, by omega⟩] else []) ++
      (if g = g₂ then [⟨2, by omega⟩] else [])

lemma gapRun_length_le_two {m : ℕ} (pl : Placement m) (g : Fin m) :
    (gapRun pl g).length ≤ 2 := by
  cases pl with
  | tog12 g₀ => simp only [gapRun]; split_ifs <;> simp
  | tog21 g₀ => simp only [gapRun]; split_ifs <;> simp
  | dist g₁ g₂ hne =>
    simp only [gapRun]
    by_cases h1 : g = g₁ <;> by_cases h2 : g = g₂
    · exact absurd (h1.symm.trans h2) hne
    · simp [h1, hne]
    · simp [h2, hne.symm]
    · simp [h1, h2]

lemma mem_gapRun_lt_three {m : ℕ} (pl : Placement m) (g : Fin m) {x : Fin (m + 3)}
    (hx : x ∈ gapRun pl g) : x.val = 1 ∨ x.val = 2 := by
  cases pl with
  | tog12 g₀ =>
    simp only [gapRun] at hx
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp
    · simp at hx
  | tog21 g₀ =>
    simp only [gapRun] at hx
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp
    · simp at hx
  | dist g₁ g₂ hne =>
    simp only [gapRun] at hx
    by_cases h1 : g = g₁ <;> by_cases h2 : g = g₂
    · exact absurd (h1.symm.trans h2) hne
    · subst h1
      simp only [↓reduceIte, hne, List.append_nil, List.mem_singleton] at hx
      rw [hx]; simp
    · subst h2
      simp only [hne.symm, ↓reduceIte, List.nil_append, List.mem_singleton] at hx
      rw [hx]; simp
    · simp [h1, h2] at hx

/-- For a rising cyclic order `σ`, any secondary slope `τ` strictly between two rising slopes
is strictly bracketed by at least `2` gaps of `σ`. -/
lemma card_bracketGaps_ge_two {m : ℕ} [NeZero m]
    (r : Fin m → ℝ) (τ : ℝ)
    (hne : ∀ g : Fin m, r g ≠ τ)
    (hlo : ∃ g : Fin m, r g < τ)
    (hhi : ∃ g : Fin m, τ < r g) :
    2 ≤ (Finset.univ.filter fun g : Fin m => (τ - r g) * (τ - r (g + 1)) < 0).card := by
  obtain ⟨g₀, hg₀⟩ := hlo
  obtain ⟨g₁, hg₁⟩ := hhi
  have hup : ∃ a : Fin m, r a < τ ∧ τ < r (a + 1) := by
    by_contra hall; push Not at hall
    have hstep : ∀ k : ℕ, r (g₀ + Fin.ofNat m k) < τ := by
      intro k
      induction k with
      | zero => simpa using hg₀
      | succ k ih =>
        have hle := hall (g₀ + Fin.ofNat m k) ih
        have hlt : r (g₀ + Fin.ofNat m k + 1) < τ := lt_of_le_of_ne hle (hne _)
        have heq : g₀ + Fin.ofNat m (k + 1) = g₀ + Fin.ofNat m k + 1 := by
          apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_assoc]
        rwa [heq]
    have hk := hstep ((g₁ - g₀).val)
    have heq : g₀ + Fin.ofNat m (g₁ - g₀).val = g₁ := by
      have : Fin.ofNat m (g₁ - g₀).val = g₁ - g₀ :=
        Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (g₁ - g₀).isLt])
      rw [this, add_sub_cancel]
    rw [heq] at hk; linarith
  have hdn : ∃ b : Fin m, τ < r b ∧ r (b + 1) < τ := by
    by_contra hall; push Not at hall
    have hstep : ∀ k : ℕ, τ < r (g₁ + Fin.ofNat m k) := by
      intro k
      induction k with
      | zero => simpa using hg₁
      | succ k ih =>
        have hge := hall (g₁ + Fin.ofNat m k) ih
        have hgt : τ < r (g₁ + Fin.ofNat m k + 1) := lt_of_le_of_ne hge (hne _).symm
        have heq : g₁ + Fin.ofNat m (k + 1) = g₁ + Fin.ofNat m k + 1 := by
          apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_assoc]
        rwa [heq]
    have hk := hstep ((g₀ - g₁).val)
    have heq : g₁ + Fin.ofNat m (g₀ - g₁).val = g₀ := by
      have : Fin.ofNat m (g₀ - g₁).val = g₀ - g₁ :=
        Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (g₀ - g₁).isLt])
      rw [this, add_sub_cancel]
    rw [heq] at hk; linarith
  obtain ⟨a, ha1, ha2⟩ := hup
  obtain ⟨b, hb1, hb2⟩ := hdn
  have hab : a ≠ b := fun h => by subst h; linarith
  have ha_mem : a ∈ Finset.univ.filter fun g : Fin m => (τ - r g) * (τ - r (g + 1)) < 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hb_mem : b ∈ Finset.univ.filter fun g : Fin m => (τ - r g) * (τ - r (g + 1)) < 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hsub : ({a, b} : Finset (Fin m)) ⊆
      Finset.univ.filter fun g : Fin m => (τ - r g) * (τ - r (g + 1)) < 0 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({a, b} : Finset (Fin m)).card := (Finset.card_pair hab).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Number of rising cyclic orders `ResOrder m` equals `(m - 1)!`. -/
lemma card_resOrder {m : ℕ} [NeZero m] : Fintype.card (ResOrder m) = (m - 1).factorial := by
  classical
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  let e : ResOrder m ≃ Equiv.Perm (Fin (m - 1)) :=
    { toFun := fun σ =>
        { toFun := fun i =>
            let y := σ.val ⟨i.val + 1, by omega⟩
            ⟨y.val - 1, by
              have hne : y ≠ 0 := fun h => by
                have := σ.val.injective (h.trans σ.property.symm)
                have := congrArg Fin.val this; simp at this
              have : 0 < y.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
              omega⟩
          invFun := fun i =>
            let y := σ.val.symm ⟨i.val + 1, by omega⟩
            ⟨y.val - 1, by
              have h0 : σ.val.symm 0 = 0 := by
                apply σ.val.injective; rw [Equiv.apply_symm_apply, σ.property]
              have hne : y ≠ 0 := fun h => by
                have := σ.val.symm.injective (h.trans h0.symm)
                have := congrArg Fin.val this; simp at this
              have : 0 < y.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
              omega⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp
            have hne : σ.val ⟨i.val + 1, by omega⟩ ≠ 0 := fun h => by
              have := σ.val.injective (h.trans σ.property.symm)
              have := congrArg Fin.val this; simp at this
            have hpos : 0 < (σ.val ⟨i.val + 1, by omega⟩).val :=
              Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
            have hfin : (⟨(σ.val ⟨i.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin m) =
                σ.val ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin, Equiv.symm_apply_apply]; simp
          right_inv := fun i => by
            apply Fin.ext; dsimp
            have h0 : σ.val.symm 0 = 0 := by
              apply σ.val.injective; rw [Equiv.apply_symm_apply, σ.property]
            have hne : σ.val.symm ⟨i.val + 1, by omega⟩ ≠ 0 := fun h => by
              have := σ.val.symm.injective (h.trans h0.symm)
              have := congrArg Fin.val this; simp at this
            have hpos : 0 < (σ.val.symm ⟨i.val + 1, by omega⟩).val :=
              Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
            have hfin : (⟨(σ.val.symm ⟨i.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin m) =
                σ.val.symm ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin, Equiv.apply_symm_apply]; simp }
      invFun := fun τ =>
        ⟨{ toFun := fun i =>
            if h : i.val = 0 then 0 else ⟨(τ ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
           invFun := fun i =>
            if h : i.val = 0 then 0 else ⟨(τ.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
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
      left_inv := fun σ => by
        apply Subtype.ext; ext i
        by_cases h : i.val = 0
        · have hi : i = 0 := Fin.ext h
          subst hi; simp [σ.property]
        · simp only [Equiv.coe_fn_mk, h, ↓reduceDIte]
          have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rw [hfin]
          have hne : σ.val i ≠ 0 := fun h0 => by
            have := σ.val.injective (h0.trans σ.property.symm)
            exact h (congrArg Fin.val this)
          have hpos : 0 < (σ.val i).val := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
          omega
      right_inv := fun τ => by
        ext i; simp }
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

end TallRisesWalk

end Rwd
