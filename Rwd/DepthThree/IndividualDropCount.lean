/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.IndividualDropTypeBounds

/-!
# Depth-Three Individual-Drop Theorem: Permutation Counting (Lemma 5)

Proves `treatProb_le_of_normIndDrop`: for every `T : NormIndDrop m` (`m ≥ 6`),
`T.s.treatProb ≤ 2 / ((m + 3 : ℝ) - 1)`, by combining Lemmas 1–4 (`IndividualDropSep`,
`IndividualDropTogBounds`, `IndividualDropTypeBounds`) with exact permutation counting
over `σ : ResOrder m`.
-/

@[expose] public section

namespace Rwd.IndividualDropCount

open Rwd.TallRisesGeom Rwd.TallRisesWalk Rwd.IndividualDropModel Rwd.IndividualDropSep
  Rwd.IndividualDropTog Rwd.IndividualDropTogBounds Rwd.IndividualDropTypeBounds

/-! ## Section 1: Slope condition for every together placement with `card ≥ 3` -/

/-- If `vSlot g 0` and `vSlot g 2` are both `IsTogLeft`, then
`slope t_a < slope R_i ∧ slope R_{i+1} < slope t_b`. -/
lemma tog_v1_slope_of_v0_v2_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hL0 : IsTogLeft T σ g ord (vSlot g 0))
    (hL2 : IsTogLeft T σ g ord (vSlot g 2)) :
    slope (resStep T σ (togPl g ord) (modFin m (togP g))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g - 1))) ∧
    slope (resStep T σ (togPl g ord) (modFin m (togP g + 2))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g + 1))) := by
  set pl := togPl g ord
  set p := togP g
  have hm := T.hm
  have hyo := tog_y_order T σ g ord
  set Ri := resStep T σ pl (modFin m (p - 1))
  set ta := resStep T σ pl (modFin m p)
  set tb := resStep T σ pl (modFin m (p + 1))
  set Ri1 := resStep T σ pl (modFin m (p + 2))
  have hRi_pos : 0 < Ri.2 := by
    have h := resStep_y_of_isRise T σ pl _
      (tog_isRise_of_range σ g ord (d := m + 1) (by omega) le_rfl)
    have hmod : modFin m (togP g + ((m + 1 : ℕ) : ℤ)) = modFin m (p - 1) := by
      rw [modFin_eq_iff]
      have : togP g + ((m + 1 : ℕ) : ℤ) = (p - 1) + 1 * ((m + 2 : ℕ) : ℤ) := by
        dsimp only [p]; omega
      rw [this, Int.add_mul_emod_self_right]
    rw [hmod] at h
    exact lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) h
  have hRi1_pos : 0 < Ri1.2 :=
    lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos))
      (resStep_y_of_isRise T σ pl _ (tog_isRise_of_range σ g ord (d := 2) le_rfl (by omega)))
  have hta_neg : ta.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ (tog_isDrop_zero σ g ord)
  have htb_neg : tb.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ (tog_isDrop_one σ g ord)
  have hv0_eq : liftVert T σ pl p = liftVert T σ pl (p - 1) + Ri := by
    have h := liftVert_succ T σ pl (p - 1); rwa [show p - 1 + 1 = p by ring] at h
  have hv1_eq : liftVert T σ pl (p + 1) = liftVert T σ pl p + ta := liftVert_succ T σ pl p
  have hv2_eq : liftVert T σ pl (p + 2) = liftVert T σ pl (p + 1) + tb := by
    have h := liftVert_succ T σ pl (p + 1); rwa [show p + 1 + 1 = p + 2 by ring] at h
  have hv3_eq : liftVert T σ pl (p + 3) = liftVert T σ pl (p + 2) + Ri1 := by
    have h := liftVert_succ T σ pl (p + 2); rwa [show p + 2 + 1 = p + 3 by ring] at h
  constructor
  · -- Part 1: `slope ta < slope Ri`, else `leftRise` crosses `tb`, killing `v_2`.
    by_contra hle; push Not at hle
    have hne : slope ta ≠ slope Ri := by
      unfold ta Ri resStep
      apply T.hdist
      intro heq
      have hdrop : isDrop σ pl p := tog_isDrop_zero σ g ord
      have hrise : isRise σ pl (p - 1) := by
        have h := tog_isRise_of_range σ g ord (d := m + 1) (by omega) le_rfl
        have hmod : modFin m (togP g + ((m + 1 : ℕ) : ℤ)) = modFin m (p - 1) := by
          rw [modFin_eq_iff]
          have : togP g + ((m + 1 : ℕ) : ℤ) = (p - 1) + 1 * ((m + 2 : ℕ) : ℤ) := by
            dsimp only [p]; omega
          rw [this, Int.add_mul_emod_self_right]
        unfold isRise at h ⊢
        rwa [resIdx_congr_modFin σ pl hmod.symm]
      unfold isDrop at hdrop; unfold isRise at hrise
      have h1 : resIdx σ pl p = (resCycle σ pl)[(modFin m p).val]'(by
          rw [resCycle_length]; exact (modFin m _).isLt) := rfl
      have h2 : resIdx σ pl (p - 1) = (resCycle σ pl)[(modFin m (p - 1)).val]'(by
          rw [resCycle_length]; exact (modFin m _).isLt) := rfl
      rw [h1, heq] at hdrop; rw [h2] at hrise
      omega
    have hlt : slope Ri < slope ta := lt_of_le_of_ne hle (Ne.symm hne)
    have hL_y1 : (liftVert T σ pl (p + 1)).1 <
        leftRiseX T σ g ord (liftVert T σ pl (p + 1)).2 := by
      rw [leftRiseX_of_ge T σ g ord hyo.2.1.le]
      have hcalc : segXAt (liftVert T σ pl (p - 1)) (liftVert T σ pl p)
          (liftVert T σ pl (p + 1)).2 - (liftVert T σ pl (p + 1)).1 =
          (-ta.2) * (slope ta - slope Ri) := by
        unfold segXAt slope
        rw [hv1_eq, hv0_eq]; simp only [Prod.fst_add, Prod.snd_add]
        have h1 : Ri.2 ≠ 0 := hRi_pos.ne'; have h2 : ta.2 ≠ 0 := hta_neg.ne
        field_simp [h1, h2]; ring
      have hpos : 0 < (-ta.2) * (slope ta - slope Ri) := mul_pos (by linarith) (by linarith)
      linarith
    have hL_y2 : leftRiseX T σ g ord (liftVert T σ pl (p + 2)).2 <
        (liftVert T σ pl (p + 2)).1 :=
      leftRiseX_lt_of_togLeft T σ g ord (d := 2) (Or.inr rfl) hL2
    have htb_lo : segXAt (liftVert T σ pl (p + 2)) (liftVert T σ pl (p + 1))
        (liftVert T σ pl (p + 2)).2 = (liftVert T σ pl (p + 2)).1 := by simp [segXAt]
    have htb_hi : segXAt (liftVert T σ pl (p + 2)) (liftVert T σ pl (p + 1))
        (liftVert T σ pl (p + 1)).2 = (liftVert T σ pl (p + 1)).1 := by
      unfold segXAt
      have hne' : (liftVert T σ pl (p + 1)).2 - (liftVert T σ pl (p + 2)).2 ≠ 0 := by
        linarith [hyo.2.2.2.1]
      field_simp [hne']; ring
    obtain ⟨a, ha, z, hz1, hz2⟩ := leftRise_cross_seg T σ g ord
      (q₁ := liftVert T σ pl (p + 2)) (q₂ := liftVert T σ pl (p + 1))
      hyo.2.2.2.1 hyo.2.2.2.2.1.le (by linarith [hyo.2.2.1]) le_rfl le_rfl
      (Or.inl ⟨by rw [htb_lo]; exact hL_y2.le, by rw [htb_hi]; exact hL_y1.le⟩)
    have ha_rng : -2 ≤ a ∧ a ≤ -1 := by rcases ha with rfl | rfl <;> omega
    have hcross : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ pl (p + a)) (liftVert T σ pl (p + a + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ pl (p + 1)) (liftVert T σ pl (p + 1 + 1)) := by
      refine ⟨z, hz1, ?_⟩
      rw [show p + (1 : ℤ) + 1 = p + 2 by ring, segment_symm]; exact hz2
    exact tog_not_valid_of_local_edge_cross T σ g ord (a := a) (b := 1)
      (by omega) (by omega) (by omega) hcross (vSlot g 2)
      (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
        rw [abs_of_pos (by omega)]; omega)) hL2.1
  · -- Part 2: `slope Ri1 < slope tb`, else `rightRise` crosses `ta`, killing `v_0`.
    by_contra hle; push Not at hle
    have hne : slope Ri1 ≠ slope tb := by
      unfold Ri1 tb resStep
      apply T.hdist
      intro heq
      have hdrop : isDrop σ pl (p + 1) := tog_isDrop_one σ g ord
      have hrise : isRise σ pl (p + 2) := tog_isRise_of_range σ g ord (d := 2) le_rfl (by omega)
      unfold isDrop at hdrop; unfold isRise at hrise
      have h1 : resIdx σ pl (p + 1) = (resCycle σ pl)[(modFin m (p + 1)).val]'(by
          rw [resCycle_length]; exact (modFin m _).isLt) := rfl
      have h2 : resIdx σ pl (p + 2) = (resCycle σ pl)[(modFin m (p + 2)).val]'(by
          rw [resCycle_length]; exact (modFin m _).isLt) := rfl
      rw [h1, ← heq] at hdrop; rw [h2] at hrise
      omega
    have hlt : slope tb < slope Ri1 := lt_of_le_of_ne hle (Ne.symm hne)
    have hR_y1 : (liftVert T σ pl (p + 1)).1 <
        rightRiseX T σ g ord (liftVert T σ pl (p + 1)).2 := by
      rw [rightRiseX_of_le T σ g ord hyo.2.2.2.2.2.1.le]
      have hcalc : segXAt (liftVert T σ pl (p + 2)) (liftVert T σ pl (p + 3))
          (liftVert T σ pl (p + 1)).2 - (liftVert T σ pl (p + 1)).1 =
          (-tb.2) * (slope Ri1 - slope tb) := by
        unfold segXAt slope
        rw [hv3_eq, hv2_eq]; simp only [Prod.fst_add, Prod.snd_add]
        have h1 : Ri1.2 ≠ 0 := hRi1_pos.ne'; have h2 : tb.2 ≠ 0 := htb_neg.ne
        field_simp [h1, h2]; ring
      have hpos : 0 < (-tb.2) * (slope Ri1 - slope tb) := mul_pos (by linarith) (by linarith)
      linarith
    have hR_y0 : rightRiseX T σ g ord (liftVert T σ pl p).2 <
        (liftVert T σ pl p).1 := by
      have h := rightRiseX_lt_of_togLeft T σ g ord (d := 0) (Or.inr (Or.inl rfl))
        (by rw [add_zero]; linarith [hyo.2.2.1, hyo.2.2.2.1]) hL0
      simpa using h
    have hta_lo : segXAt (liftVert T σ pl (p + 1)) (liftVert T σ pl p)
        (liftVert T σ pl (p + 1)).2 = (liftVert T σ pl (p + 1)).1 := by simp [segXAt]
    have hta_hi : segXAt (liftVert T σ pl (p + 1)) (liftVert T σ pl p)
        (liftVert T σ pl p).2 = (liftVert T σ pl p).1 := by
      unfold segXAt
      have hne' : (liftVert T σ pl p).2 - (liftVert T σ pl (p + 1)).2 ≠ 0 := by
        linarith [hyo.2.2.1]
      field_simp [hne']; ring
    obtain ⟨b, hb, z, hz1, hz2⟩ := rightRise_cross_seg T σ g ord
      (q₁ := liftVert T σ pl (p + 1)) (q₂ := liftVert T σ pl p)
      hyo.2.2.1 hyo.2.2.2.1.le hyo.2.2.2.2.2.2.le le_rfl le_rfl
      (Or.inr ⟨by rw [hta_lo]; exact hR_y1.le, by rw [hta_hi]; exact hR_y0.le⟩)
    have hb_rng : 2 ≤ b ∧ b ≤ 3 := by rcases hb with rfl | rfl <;> omega
    have hcross : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ pl (p + 0)) (liftVert T σ pl (p + 0 + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ pl (p + b)) (liftVert T σ pl (p + b + 1)) := by
      refine ⟨z, ?_, hz1⟩
      rw [add_zero, segment_symm]; exact hz2
    exact tog_not_valid_of_local_edge_cross T σ g ord (a := 0) (b := b)
      (by omega) (by omega) (by omega) hcross (vSlot g 0)
      (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
        rw [abs_of_neg (by omega)]; omega)) hL0.1

/-- Every together placement with `card ≥ 3` and all valid slots `IsTogLeft` satisfies
`slope t_a < slope R_i ∧ slope R_{i+1} < slope t_b`. -/
lemma tog_slope_of_card_ge_three_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hcard : 3 ≤ (validSlots T σ (togPl g ord)).card)
    (hall : ∀ k ∈ validSlots T σ (togPl g ord), IsTogLeft T σ g ord k) :
    slope (resStep T σ (togPl g ord) (modFin m (togP g))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g - 1))) ∧
    slope (resStep T σ (togPl g ord) (modFin m (togP g + 2))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g + 1))) := by
  by_cases h1 : vSlot g 1 ∈ validSlots T σ (togPl g ord)
  · exact tog_v1_slope_left T σ g ord (hall _ h1)
  · -- If `v_1 ∉ S`, then `S ⊆ {v_{-1}, v_0, v_2, v_3}` and `¬ (v_{-1} ∈ S ∧ v_3 ∈ S)`,
    -- so `S.card ≥ 3` forces BOTH `v_0 ∈ S` and `v_2 ∈ S`!
    set S := validSlots T σ (togPl g ord)
    have hW5 : S ⊆ {vSlot g (-1), vSlot g 0, vSlot g 1, vSlot g 2, vSlot g 3} := by
      intro k hk
      rcases mem_remoteU_or_W5 T g k with hU | hW
      · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have ha := tog_remoteU_unique_left T σ g ord hU (hall k hk) (hall k₁ hk₁)
        have hb := tog_remoteU_unique_left T σ g ord hU (hall k hk) (hall k₂ hk₂)
        exact absurd (ha.trans hb.symm) hne
      · rcases hW with rfl | rfl | rfl | rfl | rfl <;> simp
    have h0 : vSlot g 0 ∈ S := by
      by_contra h0
      have hsub : S ⊆ {vSlot g (-1), vSlot g 2, vSlot g 3} := by
        intro k hk
        have h5 := hW5 hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
        rcases h5 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hk h0
        · exact absurd hk h1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      by_cases hm1 : vSlot g (-1) ∈ S
      · have hsub2 : S ⊆ {vSlot g (-1), vSlot g 2} := by
          intro k hk
          have := hsub hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (hall _ hk) (fun h3 => not_togLeft_vm1_and_v3 T σ g ord (hall _ hm1) h3)
        have hc := Finset.card_le_card hsub2
        have hc2 : ({vSlot g (-1), vSlot g 2} : Finset _).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
      · have hsub2 : S ⊆ {vSlot g 2, vSlot g 3} := by
          intro k hk
          have := hsub hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd hk hm1
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hc := Finset.card_le_card hsub2
        have hc2 : ({vSlot g 2, vSlot g 3} : Finset _).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
    have h2 : vSlot g 2 ∈ S := by
      by_contra h2
      have hsub : S ⊆ {vSlot g (-1), vSlot g 0, vSlot g 3} := by
        intro k hk
        have h5 := hW5 hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
        rcases h5 with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hk h1
        · exact absurd hk h2
        · exact Or.inr (Or.inr rfl)
      by_cases hm1 : vSlot g (-1) ∈ S
      · have hsub2 : S ⊆ {vSlot g (-1), vSlot g 0} := by
          intro k hk
          have := hsub hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (hall _ hk) (fun h3 => not_togLeft_vm1_and_v3 T σ g ord (hall _ hm1) h3)
        have hc := Finset.card_le_card hsub2
        have hc2 : ({vSlot g (-1), vSlot g 0} : Finset _).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
      · have hsub2 : S ⊆ {vSlot g 0, vSlot g 3} := by
          intro k hk
          have := hsub hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd hk hm1
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hc := Finset.card_le_card hsub2
        have hc2 : ({vSlot g 0, vSlot g 3} : Finset _).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
    exact tog_v1_slope_of_v0_v2_left T σ g ord (hall _ h0) (hall _ h2)

/-- Right-side mirror of `tog_slope_of_card_ge_three_left`. -/
lemma tog_slope_of_card_ge_three_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hcard : 3 ≤ (validSlots T σ (togPl g ord)).card)
    (hall : ∀ k ∈ validSlots T σ (togPl g ord), IsTogRight T σ g ord k) :
    slope (resStep T σ (togPl g ord) (modFin m (togP g - 1))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g))) ∧
    slope (resStep T σ (togPl g ord) (modFin m (togP g + 1))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g + 2))) := by
  have h := tog_slope_of_card_ge_three_left T.reflectX σ g ord
    (by rwa [reflectX_validSlots])
    (fun k hk => (isTogRight_iff_isTogLeft_reflectX T σ g ord k).mp
      (hall k (by rwa [← reflectX_validSlots T σ _])))
  simp only [reflectX_resStep_slope, neg_lt_neg_iff] at h
  exact h

/-! ## Section 2: Per-`σ` Type I cancellation & non-neighbor separated deficit -/

/-- Non-neighboring ordered pairs of gaps `(g₁, g₂)` in `Fin m`. -/
def nonNbrPairs (m : ℕ) [NeZero m] : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ p.2 ≠ nextGap p.1 ∧ p.1 ≠ nextGap p.2

/-- Total deficit `∑ (2 - |validSlots|)` over all non-neighboring separated placements. -/
noncomputable def nonNbrDeficit {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) : ℕ :=
  ∑ p ∈ nonNbrPairs m,
    if h : p.1 ≠ p.2 then 2 - (validSlots T σ (.dist p.1 p.2 h)).card else 0

/-- Left Type II excess of `(g, ord)`: `card - 2` when `3 ≤ card`, all valid slots are Left,
and `(g, ord)` is neither Type I-R Left nor Type I-L Left. -/
noncomputable def typeIIExcessLTerm {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) : ℕ :=
  by
    classical
    exact if 3 ≤ (validSlots T σ (togPl g ord)).card ∧
        (∀ k ∈ validSlots T σ (togPl g ord), IsTogLeft T σ g ord k) ∧
        ¬ IsTogTypeIRLeft T σ g ord ∧ ¬ IsTogTypeILLeft T σ g ord
      then (validSlots T σ (togPl g ord)).card - 2 else 0

/-- Total Left Type II excess for `σ`. -/
noncomputable def typeIIExcessL {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) : ℕ :=
  ∑ g : Fin m, ∑ ord : Bool, typeIIExcessLTerm T σ g ord

/-- Total Right Type II excess for `σ` (exact `reflectX` mirror of `typeIIExcessL`). -/
noncomputable def typeIIExcessR {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) : ℕ :=
  typeIIExcessL T.reflectX σ

/-- Helper: `typeIIExcessLTerm T σ g ord ≤ 2` always (by Lemma 2 `tog_valid_le_four`). -/
lemma typeIIExcessLTerm_le_two {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    typeIIExcessLTerm T σ g ord ≤ 2 := by
  classical
  unfold typeIIExcessLTerm
  split_ifs
  · have := tog_valid_le_four T σ g ord; omega
  · omega

/-- Helper: if `0 < typeIIExcessLTerm T σ g ord`, then `IsTogTypeIILeft T σ g ord` AND
`3 ≤ card` AND all valid slots are `IsTogLeft`. -/
lemma typeIIExcessLTerm_pos_imp {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hpos : 0 < typeIIExcessLTerm T σ g ord) :
    3 ≤ (validSlots T σ (togPl g ord)).card ∧
    (∀ k ∈ validSlots T σ (togPl g ord), IsTogLeft T σ g ord k) ∧
    IsTogTypeIILeft T σ g ord := by
  classical
  unfold typeIIExcessLTerm at hpos
  split_ifs at hpos with h
  · rcases h with ⟨h3, hall, hnIR, hnIL⟩
    refine ⟨h3, hall, ?_⟩
    rcases tog_classify_ge_three_left T σ g ord h3 hall with hIR | hIL | hII
    · exact absurd hIR hnIR
    · exact absurd hIL hnIL
    · exact hII
  · omega

/-- Pointwise Type II bound: `typeIIExcessL T σ ≤ 4` for every `σ` (by Lemma 4). -/
lemma typeIIExcessL_le_four {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) : typeIIExcessL T σ ≤ 4 := by
  classical
  unfold typeIIExcessL
  by_cases hex : ∃ g : Fin m, ∃ ord : Bool, 0 < typeIIExcessLTerm T σ g ord
  · rcases hex with ⟨g₀, ord₀, hpos₀⟩
    have hII₀ := (typeIIExcessLTerm_pos_imp T σ g₀ ord₀ hpos₀).2.2
    have hzero : ∀ g : Fin m, g ≠ g₀ → ∑ ord : Bool, typeIIExcessLTerm T σ g ord = 0 := by
      intro g hne
      apply Finset.sum_eq_zero
      intro ord _
      by_contra hne0
      have hII := (typeIIExcessLTerm_pos_imp T σ g ord (Nat.pos_of_ne_zero hne0)).2.2
      exact hne (typeII_gap_unique_left T σ hII hII₀)
    rw [Finset.sum_eq_single g₀ (fun g _ hne => hzero g hne)
      (fun h => absurd (Finset.mem_univ _) h)]
    have h1 := typeIIExcessLTerm_le_two T σ g₀ false
    have h2 := typeIIExcessLTerm_le_two T σ g₀ true
    simp only [Fintype.sum_bool]
    omega
  · push Not at hex
    have h0 : ∀ g : Fin m, ∑ ord : Bool, typeIIExcessLTerm T σ g ord = 0 := fun g =>
      Finset.sum_eq_zero fun ord _ => Nat.eq_zero_of_le_zero (hex g ord)
    rw [Finset.sum_eq_zero fun g _ => h0 g]; omega

/-- Pointwise Type II bound (Right): `typeIIExcessR T σ ≤ 4` for every `σ`. -/
lemma typeIIExcessR_le_four {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) : typeIIExcessR T σ ≤ 4 :=
  typeIIExcessL_le_four T.reflectX σ

/-- Helper: `nextGap (prevGap g) = g`. -/
lemma nextGap_prevGap {m : ℕ} [NeZero m] (g : Fin m) : nextGap (prevGap g) = g := by
  unfold nextGap prevGap
  ext; dsimp only
  have hm : 0 < m := NeZero.pos m
  by_cases hm1 : m = 1
  · subst hm1; omega
  · by_cases hg : g.val = 0
    · simp only [hg, zero_add]
      rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show g.val + m - 1 = (g.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : g.val - 1 < m), show g.val - 1 + 1 = g.val by omega,
        Nat.mod_eq_of_lt g.isLt]

/-- Helper: `nextGap` is a bijection on `Fin m`. -/
lemma nextGap_bijective {m : ℕ} [NeZero m] : Function.Bijective (@nextGap m _) :=
  ⟨fun _ _ h => by have := congrArg prevGap h; rwa [prevGap_nextGap, prevGap_nextGap] at this,
   fun g => ⟨prevGap g, nextGap_prevGap g⟩⟩

/-- Helper: `typeIRPair` is injective on `Fin m × Bool` (for `m ≥ 6`). -/
lemma typeIRPair_injective {m : ℕ} [NeZero m] (hm : 6 ≤ m) :
    Function.Injective (fun x : Fin m × Bool => typeIRPair hm x.1 x.2) := by
  have hno2 : ∀ a b : Fin m, nextGap a = b → nextGap b = a → False := by
    intro a b h1 h2
    have hv1 : (a.val + 1) % m = b.val := congrArg Fin.val h1
    have hv2 : (b.val + 1) % m = a.val := congrArg Fin.val h2
    by_cases ha : a.val + 1 < m <;> by_cases hb : b.val + 1 < m
    · rw [Nat.mod_eq_of_lt ha] at hv1; rw [Nat.mod_eq_of_lt hb] at hv2; omega
    · rw [Nat.mod_eq_of_lt ha] at hv1; rw [show b.val + 1 = m by omega, Nat.mod_self] at hv2; omega
    · rw [show a.val + 1 = m by omega, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt hb] at hv2; omega
    · rw [show a.val + 1 = m by omega, Nat.mod_self] at hv1
      rw [show b.val + 1 = m by omega, Nat.mod_self] at hv2; omega
  rintro ⟨g₁, b₁⟩ ⟨g₂, b₂⟩ heq
  unfold typeIRPair at heq
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at heq
  · injection heq with h1 h2
    exact Prod.ext h1 rfl
  · injection heq with h1 h2
    exact False.elim (hno2 g₁ g₂ h2 h1.symm)
  · injection heq with h1 h2
    exact False.elim (hno2 g₂ g₁ h2.symm h1)
  · injection heq with h1 h2
    exact Prod.ext (nextGap_bijective.1 h1) rfl

lemma nextGap_ne_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) (g : Fin m) : g ≠ nextGap g := by
  intro h
  have hv : g.val = (g.val + 1) % m := congrArg Fin.val h
  by_cases hg : g.val + 1 < m
  · rw [Nat.mod_eq_of_lt hg] at hv; omega
  · rw [show g.val + 1 = m by omega, Nat.mod_self] at hv; omega

lemma prevGap_ne_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) (g : Fin m) : g ≠ prevGap g := fun h =>
  nextGap_ne_self hm (prevGap g) (by rw [nextGap_prevGap]; exact h.symm)

lemma nextGap_ne_prevGap {m : ℕ} [NeZero m] (hm : 3 ≤ m) (g : Fin m) : nextGap g ≠ prevGap g := by
  intro h
  have hv : (g.val + 1) % m = (g.val + m - 1) % m := congrArg Fin.val h
  by_cases hg0 : g.val = 0
  · simp only [hg0, zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv; omega
  · by_cases hgm : g.val + 1 < m
    · rw [Nat.mod_eq_of_lt hgm, show g.val + m - 1 = (g.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show g.val + 1 = m by omega, Nat.mod_self,
        show g.val + m - 1 = (g.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- **Per-`σ` Exact Type I Cancellation**:
`∑ pl, (validSlots T σ pl).card + nonNbrDeficit T σ ≤`
`2 * m * (m + 1) + typeIIExcessL T σ + typeIIExcessR T σ`. -/
theorem sum_validSlots_le_typeII_sub_nonnbr {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) :
    (∑ pl : Placement m, (validSlots T σ pl).card) + nonNbrDeficit T σ ≤
      2 * m * (m + 1) + typeIIExcessL T σ + typeIIExcessR T σ := by
  classical
  have hm := T.hm
  -- Partition `Placement m` into together, neighbor sep, and non-neighbor sep.
  let S_tog : Finset (Placement m) :=
    Finset.univ.image fun x : Fin m × Bool => togPl x.1 x.2
  let S_nbr : Finset (Placement m) :=
    Finset.univ.image fun x : Fin m × Bool => typeIRPair hm x.1 x.2
  let S_non : Finset (Placement m) :=
    (nonNbrPairs m).attach.image fun p =>
      Placement.dist p.val.1 p.val.2 (Finset.mem_filter.mp p.property).2.1
  have hdisj_tn : Disjoint S_tog S_nbr := by
    rw [Finset.disjoint_left]
    intro pl h1 h2
    simp only [S_tog, S_nbr, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨⟨g₁, b₁⟩, rfl⟩
    rcases h2 with ⟨⟨g₂, b₂⟩, h2⟩
    unfold togPl typeIRPair at h2
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h2 <;>
      cases h2
  have hdisj_to : Disjoint S_tog S_non := by
    rw [Finset.disjoint_left]
    intro pl h1 h2
    simp only [S_tog, S_non, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨⟨g₁, b₁⟩, rfl⟩
    rcases h2 with ⟨⟨p, hp⟩, _, h2⟩
    unfold togPl at h2
    cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at h2 <;>
      cases h2
  have hdisj_no : Disjoint S_nbr S_non := by
    rw [Finset.disjoint_left]
    intro pl h1 h2
    simp only [S_nbr, S_non, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨⟨g, b⟩, rfl⟩
    rcases h2 with ⟨⟨⟨g₁, g₂⟩, hp⟩, _, h2⟩
    have hp' := (Finset.mem_filter.mp hp).2
    unfold typeIRPair at h2
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at h2
    · injection h2 with e1 e2; exact hp'.2.1 (e1.symm ▸ e2.symm ▸ rfl)
    · injection h2 with e1 e2; exact hp'.2.2 (e1.symm ▸ e2.symm ▸ rfl)
  have huniv : (Finset.univ : Finset (Placement m)) = S_tog ∪ S_nbr ∪ S_non := by
    ext pl; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    cases pl with
    | tog12 g =>
      left; left; exact Finset.mem_image.mpr ⟨(g, false), Finset.mem_univ _, rfl⟩
    | tog21 g =>
      left; left; exact Finset.mem_image.mpr ⟨(g, true), Finset.mem_univ _, rfl⟩
    | dist g₁ g₂ hne =>
      by_cases h1 : g₂ = nextGap g₁
      · left; right
        refine Finset.mem_image.mpr ⟨(g₁, false), Finset.mem_univ _, ?_⟩
        unfold typeIRPair; simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; exact h1.symm
      · by_cases h2 : g₁ = nextGap g₂
        · left; right
          refine Finset.mem_image.mpr ⟨(g₂, true), Finset.mem_univ _, ?_⟩
          unfold typeIRPair; simp only [↓reduceIte]; congr 1; exact h2.symm
        · right
          have hmem : (g₁, g₂) ∈ nonNbrPairs m :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h1, h2⟩
          exact Finset.mem_image.mpr ⟨⟨(g₁, g₂), hmem⟩, Finset.mem_attach _ _, rfl⟩
  -- Rewrite `∑ pl, ...` as sum over `S_tog`, `S_nbr`, `S_non`!
  have hsum_split : ∑ pl : Placement m, (validSlots T σ pl).card =
      (∑ g : Fin m, ∑ ord : Bool, (validSlots T σ (togPl g ord)).card) +
      (∑ g : Fin m, ∑ ord : Bool, (validSlots T σ (typeIRPair hm g ord)).card) +
      (∑ p ∈ nonNbrPairs m,
        if h : p.1 ≠ p.2 then (validSlots T σ (.dist p.1 p.2 h)).card else 0) := by
    rw [huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_to, hdisj_no⟩),
      Finset.sum_union hdisj_tn]
    congr 1
    · congr 1
      · rw [Finset.sum_image (fun x _ y _ h => by
          rcases x with ⟨g₁, b₁⟩; rcases y with ⟨g₂, b₂⟩
          unfold togPl at h
          cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h
          · injection h with e1; exact Prod.ext e1 rfl
          · cases h
          · cases h
          · injection h with e1; exact Prod.ext e1 rfl)]
        rw [Fintype.sum_prod_type]
      · rw [Finset.sum_image (fun x _ y _ h => typeIRPair_injective hm h)]
        rw [Fintype.sum_prod_type]
    · rw [Finset.sum_image (fun x _ y _ h => by
        rcases x with ⟨⟨a₁, b₁⟩, h₁⟩; rcases y with ⟨⟨a₂, b₂⟩, h₂⟩
        injection h with e1 e2; exact Subtype.ext (Prod.ext e1 e2))]
      rw [← Finset.sum_attach (nonNbrPairs m)]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hne : p.val.1 ≠ p.val.2 := (Finset.mem_filter.mp p.property).2.1
      rw [dite_eq_left hne]
  -- Non-neighbor sum + deficit = 2 * |nonNbrPairs m| = 2 * m * (m - 3)
  have hnon_sum :
      (∑ p ∈ nonNbrPairs m,
        if h : p.1 ≠ p.2 then (validSlots T σ (.dist p.1 p.2 h)).card else 0) +
      nonNbrDeficit T σ = 2 * (nonNbrPairs m).card := by
    unfold nonNbrDeficit
    rw [← Finset.sum_add_distrib]
    trans ∑ _p ∈ nonNbrPairs m, 2
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
      rw [dite_eq_left hne, dite_eq_left hne]
      have hle := separated_valid_le_two T σ p.1 p.2 hne
      omega
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hnon_card : (nonNbrPairs m).card = m * (m - 3) := by
    -- For each `g₁ : Fin m`, `g₂ ∉ {g₁, nextGap g₁, prevGap g₁}` has `m - 3` choices!
    have h1 : nonNbrPairs m = Finset.univ.biUnion fun g₁ : Fin m =>
        (Finset.univ.filter fun g₂ : Fin m =>
          g₁ ≠ g₂ ∧ g₂ ≠ nextGap g₁ ∧ g₁ ≠ nextGap g₂).image (fun g₂ => (g₁, g₂)) := by
      ext ⟨a, b⟩
      simp [nonNbrPairs]
    rw [h1, Finset.card_biUnion]
    · trans ∑ _g₁ : Fin m, (m - 3)
      · refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have hfilt : (Finset.univ.filter fun g₂ : Fin m =>
            g₁ ≠ g₂ ∧ g₂ ≠ nextGap g₁ ∧ g₁ ≠ nextGap g₂) =
            Finset.univ \ {g₁, nextGap g₁, prevGap g₁} := by
          ext g₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨Ne.symm h1, h2, fun h => h3 ?_⟩
            rw [h, nextGap_prevGap]
          · rintro ⟨h1, h2, h3⟩
            refine ⟨Ne.symm h1, h2, fun h => h3 ?_⟩
            have := congrArg prevGap h; rw [prevGap_nextGap] at this; exact this.symm
        rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have h3 : ({g₁, nextGap g₁, prevGap g₁} : Finset (Fin m)).card = 3 := by
          have hne1 : g₁ ≠ nextGap g₁ := nextGap_ne_self (by omega) g₁
          have hne2 : g₁ ≠ prevGap g₁ := prevGap_ne_self (by omega) g₁
          have hne3 : nextGap g₁ ≠ prevGap g₁ := nextGap_ne_prevGap (by omega) g₁
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
        rw [h3]
      · simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  -- Now bound `tog + nbr` by `4 * m * 2 + typeIIExcessL + typeIIExcessR`!
  -- Specifically, for each `(g, ord)`:
  -- Type I-R and Type I-L indicator flags.
  let irFlag : Fin m → Bool → ℕ := fun g ord =>
    if IsTogTypeIRLeft T σ g ord ∨ IsTogTypeIRLeft T.reflectX σ g ord then 1 else 0
  let ilFlag : Fin m → Bool → ℕ := fun g ord =>
    if IsTogTypeILLeft T σ g ord ∨ IsTogTypeILLeft T.reflectX σ g ord then 1 else 0
  -- Pointwise together bound:
  have htog_pt : ∀ g : Fin m, ∀ ord : Bool,
      (validSlots T σ (togPl g ord)).card ≤
        2 + irFlag g ord + ilFlag g ord +
        typeIIExcessLTerm T σ g ord + typeIIExcessLTerm T.reflectX σ g ord := by
    intro g ord
    by_cases h3 : 3 ≤ (validSlots T σ (togPl g ord)).card
    · have h4 := tog_valid_le_four T σ g ord
      -- All valid slots are either all Left or all Right.
      have hLR : (∀ k ∈ validSlots T σ (togPl g ord), IsTogLeft T σ g ord k) ∨
          (∀ k ∈ validSlots T σ (togPl g ord), IsTogRight T σ g ord k) := by
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨⟨k₁, hk₁, hnotL⟩, ⟨k₂, hk₂, hnotR⟩⟩
        have hR1 : IsTogRight T σ g ord k₁ :=
          (tog_valid_left_or_right T σ g ord k₁ hk₁).resolve_left hnotL
        have hL2 : IsTogLeft T σ g ord k₂ :=
          (tog_valid_left_or_right T σ g ord k₂ hk₂).resolve_right hnotR
        -- Pick a 3rd valid slot `k₃ ≠ k₁, k₂`: it's either Left (2 Lefts + 1 Right → contra)
        -- or Right (2 Rights + 1 Left → contra)!
        have hgt2 : 2 < (validSlots T σ (togPl g ord)).card := by omega
        have hsub : ¬ validSlots T σ (togPl g ord) ⊆ {k₁, k₂} := by
          intro hs
          have hc := Finset.card_le_card hs
          have hc2 : ({k₁, k₂} : Finset _).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          omega
        rw [Finset.not_subset] at hsub
        rcases hsub with ⟨k₃, hk₃, hk3not⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk3not
        rcases tog_valid_left_or_right T σ g ord k₃ hk₃ with hL3 | hR3
        · exact tog_no_right_of_two_left T σ g ord (Ne.symm hk3not.2) hL2 hL3 hR1
        · exact tog_no_left_of_two_right T σ g ord (Ne.symm hk3not.1) hR1 hR3 hL2
      rcases hLR with hL | hR
      · by_cases hIR : IsTogTypeIRLeft T σ g ord
        · have hcard3 : (validSlots T σ (togPl g ord)).card = 3 := by
            rw [hIR.1]
            have hne1 : vSlot g 1 ≠ vSlot g 2 :=
              vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
            have hne2 : vSlot g 1 ≠ vSlot g 3 :=
              vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
            have hne3 : vSlot g 2 ≠ vSlot g 3 :=
              vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
          have hir : irFlag g ord = 1 := ite_eq_left (Or.inl hIR)
          omega
        · by_cases hIL : IsTogTypeILLeft T σ g ord
          · have hcard3 : (validSlots T σ (togPl g ord)).card = 3 := by
              rw [hIL.1]
              have hne1 : vSlot g (-1) ≠ vSlot g 0 :=
                vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
              have hne2 : vSlot g (-1) ≠ vSlot g 1 :=
                vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
              have hne3 : vSlot g 0 ≠ vSlot g 1 :=
                vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
              rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
                Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
            have hil : ilFlag g ord = 1 := ite_eq_left (Or.inl hIL)
            omega
          · have ht2 : typeIIExcessLTerm T σ g ord = (validSlots T σ (togPl g ord)).card - 2 := by
              unfold typeIIExcessLTerm; exact ite_eq_left ⟨h3, hL, hIR, hIL⟩
            omega
      · have hL' : ∀ k ∈ validSlots T.reflectX σ (togPl g ord), IsTogLeft T.reflectX σ g ord k :=
          fun k hk => (isTogRight_iff_isTogLeft_reflectX T σ g ord k).mp
            (hR k (by rwa [← reflectX_validSlots T σ _]))
        have h3' : 3 ≤ (validSlots T.reflectX σ (togPl g ord)).card := by rwa [reflectX_validSlots]
        by_cases hIR : IsTogTypeIRLeft T.reflectX σ g ord
        · have hcard3 : (validSlots T σ (togPl g ord)).card = 3 := by
            rw [← reflectX_validSlots, hIR.1]
            have hne1 : vSlot g 1 ≠ vSlot g 2 :=
              vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
            have hne2 : vSlot g 1 ≠ vSlot g 3 :=
              vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
            have hne3 : vSlot g 2 ≠ vSlot g 3 :=
              vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
          have hir : irFlag g ord = 1 := ite_eq_left (Or.inr hIR)
          omega
        · by_cases hIL : IsTogTypeILLeft T.reflectX σ g ord
          · have hcard3 : (validSlots T σ (togPl g ord)).card = 3 := by
              rw [← reflectX_validSlots, hIL.1]
              have hne1 : vSlot g (-1) ≠ vSlot g 0 :=
                vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
              have hne2 : vSlot g (-1) ≠ vSlot g 1 :=
                vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
              have hne3 : vSlot g 0 ≠ vSlot g 1 :=
                vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega)
              rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
                Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
            have hil : ilFlag g ord = 1 := ite_eq_left (Or.inr hIL)
            omega
          · have ht2 : typeIIExcessLTerm T.reflectX σ g ord =
                (validSlots T σ (togPl g ord)).card - 2 := by
              unfold typeIIExcessLTerm
              rw [ite_eq_left ⟨h3', hL', hIR, hIL⟩, reflectX_validSlots]
            omega
    · omega
  -- Pointwise neighbor separated bound (Lemma 3 + Collision Zero!):
  have hnbr_pt : ∀ g : Fin m, ∀ ord : Bool,
      (validSlots T σ (typeIRPair hm g ord)).card + irFlag g ord + ilFlag (nextGap g) ord ≤ 2 := by
    intro g ord
    have hsep_le2 : (validSlots T σ (typeIRPair hm g ord)).card ≤ 2 := by
      unfold typeIRPair; cases ord <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact separated_valid_le_two T σ _ _ _
      · exact separated_valid_le_two T σ _ _ _
    dsimp only [irFlag, ilFlag]
    split_ifs with hIR hIL hIL'
    · -- BOTH Type I-R at `g` and Type I-L at `nextGap g` → Collision Zero!
      have hempty : validSlots T σ (typeIRPair hm g ord) = ∅ := by
        rcases hIR with hIRL | hIRR <;> rcases hIL with hILL | hILR
        · exact absurd hILL (fun h => typeIR_typeIL_same_side_impossible T σ g ord hIRL h)
        · exact typeIR_typeIL_collision_zero_left T σ g ord hIRL hILR
        · exact typeIR_typeIL_collision_zero_right T σ g ord hIRR hILL
        · exact absurd hILR (fun h =>
            typeIR_typeIL_same_side_impossible T.reflectX σ g ord hIRR h)
      rw [hempty, Finset.card_empty]
    · -- Only Type I-R at `g` → Lemma 3 gives `card ≤ 1`!
      have h1 : (validSlots T σ (typeIRPair hm g ord)).card ≤ 1 := by
        rcases hIR with hIRL | hIRR
        · exact typeIR_sep_le_one_left T σ g ord hIRL
        · exact typeIR_sep_le_one_right T σ g ord hIRR
      omega
    · -- Only Type I-L at `nextGap g` → Lemma 3 gives `card ≤ 1`!
      have h1 : (validSlots T σ (typeIRPair hm g ord)).card ≤ 1 := by
        rw [← typeILPair_nextGap hm g ord]
        rcases hIL' with hILL | hILR
        · exact typeIL_sep_le_one_left T σ (nextGap g) ord hILL
        · exact typeIL_sep_le_one_right T σ (nextGap g) ord hILR
      omega
    · omega
  -- Sum `htog_pt` and `hnbr_pt` over `g : Fin m, ord : Bool`!
  have hsum_il_shift : ∀ ord : Bool,
      ∑ g : Fin m, ilFlag (nextGap g) ord = ∑ g : Fin m, ilFlag g ord := by
    intro ord
    exact Fintype.sum_bijective nextGap nextGap_bijective _ _ fun _ => rfl
  have hsum_tog :
      ∑ g : Fin m, ∑ ord : Bool, (validSlots T σ (togPl g ord)).card ≤
      4 * m + (∑ g : Fin m, ∑ ord : Bool, irFlag g ord) +
      (∑ g : Fin m, ∑ ord : Bool, ilFlag g ord) +
      typeIIExcessL T σ + typeIIExcessR T σ := by
    have h1 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun ord (_ : ord ∈ Finset.univ) => htog_pt g ord
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul] at h1
    unfold typeIIExcessL typeIIExcessR typeIIExcessL
    linarith
  have hsum_nbr :
      (∑ g : Fin m, ∑ ord : Bool, (validSlots T σ (typeIRPair hm g ord)).card) +
      (∑ g : Fin m, ∑ ord : Bool, irFlag g ord) +
      (∑ g : Fin m, ∑ ord : Bool, ilFlag g ord) ≤ 4 * m := by
    have h1 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      Finset.sum_le_sum fun ord (_ : ord ∈ Finset.univ) => hnbr_pt g ord
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul] at h1
    have hshift : (∑ g : Fin m, ∑ ord : Bool, ilFlag (nextGap g) ord) =
        ∑ g : Fin m, ∑ ord : Bool, ilFlag g ord := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun g ord => ilFlag g ord)]
      exact Finset.sum_congr rfl fun ord _ => hsum_il_shift ord
    rw [hshift] at h1; linarith
  -- Combine `hsum_split`, `hnon_sum`, `hnon_card`, `hsum_tog`, `hsum_nbr`!
  rw [hsum_split]
  have harith : 4 * m + 4 * m + 2 * (m * (m - 3)) = 2 * m * (m + 1) := by
    zify [show 3 ≤ m by omega]; ring
  omega


/-! ## Section 3: Exact Uniformity of 4-Tuples & 2-Tuples over `ResOrder m` -/

/-- The ordered 4-tuple of rises flanking a non-neighboring pair of gaps `(g₁, g₂)`. -/
def quadOf {m : ℕ} [NeZero m] (σ : ResOrder m) (p : Fin m × Fin m) :
    Fin m × Fin m × Fin m × Fin m :=
  (σ.val p.1, σ.val (nextGap p.1), σ.val p.2, σ.val (nextGap p.2))

/-- Helper: cyclic rotation of `Fin m` by `s : Fin m`. -/
def rotFin {m : ℕ} [NeZero m] (s : Fin m) : Equiv.Perm (Fin m) :=
  Equiv.addRight s

lemma nextGap_eq_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (g : Fin m) :
    nextGap g = g + 1 := by
  ext
  simp only [nextGap, Fin.val_add]
  have h1 : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]

/-- Exact cardinality of permutations `τ : Equiv.Perm (Fin m)` matching 4 distinct positions
`(a₁, a₂, a₃, a₄)` to 4 distinct targets `(i₁, i₂, i₃, i₄)` is `(m - 4).factorial`. -/
lemma card_perm_match_four {m : ℕ} (a₁ a₂ a₃ a₄ i₁ i₂ i₃ i₄ : Fin m)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha14 : a₁ ≠ a₄)
    (ha23 : a₂ ≠ a₃) (ha24 : a₂ ≠ a₄) (ha34 : a₃ ≠ a₄)
    (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi14 : i₁ ≠ i₄)
    (hi23 : i₂ ≠ i₃) (hi24 : i₂ ≠ i₄) (hi34 : i₃ ≠ i₄) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
      τ a₁ = i₁ ∧ τ a₂ = i₂ ∧ τ a₃ = i₃ ∧ τ a₄ = i₄).card = (m - 4).factorial := by
  classical
  let A : Finset (Fin m) := {a₁, a₂, a₃, a₄}
  let I : Finset (Fin m) := {i₁, i₂, i₃, i₄}
  have hA_card : A.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ha12, ha13, ha14]),
      Finset.card_insert_of_notMem (by simp [ha23, ha24]),
      Finset.card_insert_of_notMem (by simp [ha34]), Finset.card_singleton]
  have hI_card : I.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hi12, hi13, hi14]),
      Finset.card_insert_of_notMem (by simp [hi23, hi24]),
      Finset.card_insert_of_notMem (by simp [hi34]), Finset.card_singleton]
  -- Pick one fixed bijection `τ₀ : Equiv.Perm (Fin m)` sending `a_r ↦ i_r`!
  have hAc_card : (Finset.univ \ A).card = (Finset.univ \ I).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, hA_card, hI_card]
  obtain ⟨eRest⟩ := Fintype.card_eq.mp (by
    simp only [Fintype.card_coe]; exact hAc_card :
    Fintype.card ↥(Finset.univ \ A) = Fintype.card ↥(Finset.univ \ I))
  let f : Fin m → Fin m := fun x =>
    if hx1 : x = a₁ then i₁
    else if hx2 : x = a₂ then i₂
    else if hx3 : x = a₃ then i₃
    else if hx4 : x = a₄ then i₄
    else (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp [A, hx1, hx2, hx3, hx4]⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy with x1 x2 x3 x4 y1 y2 y3 y4
    all_goals first
      | (subst_vars; rfl)
      | exact absurd hxy hi12
      | exact absurd hxy hi13
      | exact absurd hxy hi14
      | exact absurd hxy hi23
      | exact absurd hxy hi24
      | exact absurd hxy hi34
      | exact absurd hxy.symm hi12
      | exact absurd hxy.symm hi13
      | exact absurd hxy.symm hi14
      | exact absurd hxy.symm hi23
      | exact absurd hxy.symm hi24
      | exact absurd hxy.symm hi34
      | (have := eRest.injective (Subtype.ext hxy); exact congrArg Subtype.val this)
      | (exfalso
         first
         | (have hy : y ∉ A := by simp [A, *]
            exact (Finset.mem_sdiff.mp
              (eRest ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).property).2
              (by simp [I, ← hxy]))
         | (have hx : x ∉ A := by simp [A, *]
            exact (Finset.mem_sdiff.mp
              (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).property).2
              (by simp [I, hxy])))
  let τ₀ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hτ₀ : τ₀ a₁ = i₁ ∧ τ₀ a₂ = i₂ ∧ τ₀ a₃ = i₃ ∧ τ₀ a₄ = i₄ := by
    refine ⟨by simp [τ₀, f], by simp [τ₀, f, Ne.symm ha12],
      by simp [τ₀, f, Ne.symm ha13, Ne.symm ha23],
      by simp [τ₀, f, Ne.symm ha14, Ne.symm ha24, Ne.symm ha34]⟩
  -- Bijection with `Equiv.Perm {x : Fin m // x ∈ Finset.univ \ A}` via `τ ↦ τ₀⁻¹ * τ`!
  let S := Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
    τ a₁ = i₁ ∧ τ a₂ = i₂ ∧ τ a₃ = i₃ ∧ τ a₄ = i₄
  let Sfix := Finset.univ.filter fun ρ : Equiv.Perm (Fin m) =>
    ∀ x ∈ A, ρ x = x
  have hcard1 : S.card = Sfix.card := by
    refine Finset.card_bij (fun τ _ => τ₀⁻¹ * τ) ?_ ?_ ?_
    · intro τ hτ
      have ht := (Finset.mem_filter.mp hτ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [Equiv.Perm.mul_apply, ht.1, ← hτ₀.1]
      · simp [Equiv.Perm.mul_apply, ht.2.1, ← hτ₀.2.1]
      · simp [Equiv.Perm.mul_apply, ht.2.2.1, ← hτ₀.2.2.1]
      · simp [Equiv.Perm.mul_apply, ht.2.2.2, ← hτ₀.2.2.2]
    · intro τ₁ _ τ₂ _ h; exact mul_left_cancel h
    · intro ρ hρ
      have hr := (Finset.mem_filter.mp hρ).2
      refine ⟨τ₀ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, by simp⟩
      · simp [Equiv.Perm.mul_apply, hr a₁ (by simp [A]), hτ₀.1]
      · simp [Equiv.Perm.mul_apply, hr a₂ (by simp [A]), hτ₀.2.1]
      · simp [Equiv.Perm.mul_apply, hr a₃ (by simp [A]), hτ₀.2.2.1]
      · simp [Equiv.Perm.mul_apply, hr a₄ (by simp [A]), hτ₀.2.2.2]
  have hcard2 : Sfix.card = Fintype.card (Equiv.Perm ↥(Finset.univ \ A)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun ρ hρ =>
      Equiv.ofBijective (fun x : ↥(Finset.univ \ A) =>
        ⟨ρ x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
          have hr := (Finset.mem_filter.mp hρ).2
          have h1 : ρ (ρ x.val) = ρ x.val := hr (ρ x.val) hmem
          have h2 : ρ x.val = x.val := ρ.injective h1
          exact (Finset.mem_sdiff.mp x.property).2 (h2 ▸ hmem)⟩⟩)
        (Finite.injective_iff_bijective.mp fun x y hxy =>
          Subtype.ext (ρ.injective (congrArg Subtype.val hxy)))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ρ₁ hρ₁ ρ₂ hρ₂ h
      ext x
      by_cases hx : x ∈ A
      · rw [(Finset.mem_filter.mp hρ₁).2 x hx, (Finset.mem_filter.mp hρ₂).2 x hx]
      · have hx' : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        exact congrArg Fin.val (congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx'⟩))
    · intro π _
      let g : Fin m → Fin m := fun x =>
        if hx : x ∈ A then x
        else (π ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val
      have hg_inj : Function.Injective g := by
        intro x y hxy
        dsimp only [g] at hxy
        split_ifs at hxy with hx hy hy
        · exact hxy
        · exfalso; exact (Finset.mem_sdiff.mp (π _).property).2 (hxy ▸ hx)
        · exfalso; exact (Finset.mem_sdiff.mp (π _).property).2 (hxy.symm ▸ hy)
        · exact congrArg Subtype.val (π.injective (Subtype.ext hxy))
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [g, hx]⟩, ?_⟩
      ext ⟨x, hx⟩
      have hna : x ∉ A := (Finset.mem_sdiff.mp hx).2
      simp [g, hna]
  rw [hcard1, hcard2, Fintype.card_perm, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, hA_card]

/-- **Exact 4-tuple uniformity**: for any pairwise distinct `(i₁, i₂, i₃, i₄) : (Fin m)^4`
(`m ≥ 6`), the number of `(σ, p) ∈ ResOrder m × nonNbrPairs m` with
`quadOf σ p = (i₁, i₂, i₃, i₄)` is `(m - 3).factorial`. -/
theorem card_quadOf_eq {m : ℕ} [NeZero m] (hm : 6 ≤ m) (i₁ i₂ i₃ i₄ : Fin m)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄) :
    ((Finset.univ ×ˢ nonNbrPairs m).filter fun x : ResOrder m × (Fin m × Fin m) =>
      quadOf x.1 x.2 = (i₁, i₂, i₃, i₄)).card = (m - 3).factorial := by
  classical
  let LHS := (Finset.univ ×ˢ nonNbrPairs m).filter fun x : ResOrder m × (Fin m × Fin m) =>
    quadOf x.1 x.2 = (i₁, i₂, i₃, i₄)
  let RHS := (Finset.univ ×ˢ nonNbrPairs m).filter fun x : Equiv.Perm (Fin m) × (Fin m × Fin m) =>
    (x.1 x.2.1, x.1 (nextGap x.2.1), x.1 x.2.2, x.1 (nextGap x.2.2)) = (i₁, i₂, i₃, i₄)
  have hrot : ∀ (s x : Fin m), rotFin s x = x + s := fun _ _ => rfl
  have hmul : LHS.card * m = RHS.card := by
    have hcard_prod : (LHS ×ˢ (Finset.univ : Finset (Fin m))).card = LHS.card * m := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_prod]
    refine Finset.card_bij (fun x _ => (x.1.1.val * rotFin (-x.2), (x.1.2.1 + x.2, x.1.2.2 + x.2)))
      ?_ ?_ ?_
    · rintro ⟨⟨σ, ⟨g₁, g₂⟩⟩, s⟩ hx
      have h1 := (Finset.mem_product.mp hx).1
      have hp := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      have hq := (Finset.mem_filter.mp h1).2
      have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro h; exact hp'.1 (add_right_cancel h)
        · intro h; rw [nextGap_eq_add_one (by omega)] at h
          exact hp'.2.1 (by rw [nextGap_eq_add_one (by omega)]; exact add_right_cancel (by
            rwa [add_right_comm] at h))
        · intro h; rw [nextGap_eq_add_one (by omega)] at h
          exact hp'.2.2 (by rw [nextGap_eq_add_one (by omega)]; exact add_right_cancel (by
            rwa [add_right_comm] at h))
      · simp only [Equiv.Perm.mul_apply, hrot, nextGap_eq_add_one (by omega : 2 ≤ m),
          add_neg_cancel_right]
        rw [show g₁ + s + 1 + -s = g₁ + 1 by abel, show g₂ + s + 1 + -s = g₂ + 1 by abel]
        simpa [quadOf, nextGap_eq_add_one (by omega : 2 ≤ m)] using hq
    · rintro ⟨⟨σ₁, ⟨a₁, b₁⟩⟩, s₁⟩ _ ⟨⟨σ₂, ⟨a₂, b₂⟩⟩, s₂⟩ _ h
      have hτ := (Prod.mk.inj h).1
      have hp := (Prod.mk.inj h).2
      have hs : s₁ = s₂ := by
        have h0 := Equiv.congr_fun hτ s₁
        simp only [Equiv.Perm.mul_apply, hrot, add_neg_cancel, σ₁.prop] at h0
        have h0' : σ₂.val (s₁ + -s₂) = σ₂.val 0 := by rw [← h0, σ₂.prop]
        have := σ₂.val.injective h0'
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      subst hs
      have hσ : σ₁ = σ₂ := Subtype.ext (mul_right_cancel hτ)
      have ha : a₁ = a₂ := add_right_cancel (Prod.mk.inj hp).1
      have hb : b₁ = b₂ := add_right_cancel (Prod.mk.inj hp).2
      subst hσ; subst ha; subst hb; rfl
    · rintro ⟨τ, ⟨g₁, g₂⟩⟩ hτ
      have hp := (Finset.mem_product.mp (Finset.mem_filter.mp hτ).1).2
      have hq := (Finset.mem_filter.mp hτ).2
      have hp' := (Finset.mem_filter.mp hp).2
      let s : Fin m := τ.symm 0
      let σ : ResOrder m := ⟨τ * rotFin s, by
        simp [Equiv.Perm.mul_apply, rotFin, s]⟩
      refine ⟨((σ, (g₁ - s, g₂ - s)), s), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩, ?_⟩,
          Finset.mem_univ _⟩
        · intro h; exact hp'.1 (sub_left_inj.mp h)
        · intro h; rw [nextGap_eq_add_one (by omega)] at h
          exact hp'.2.1 (by rw [nextGap_eq_add_one (by omega)]; exact sub_left_inj.mp (by
            rwa [sub_add_eq_add_sub] at h))
        · intro h; rw [nextGap_eq_add_one (by omega)] at h
          exact hp'.2.2 (by rw [nextGap_eq_add_one (by omega)]; exact sub_left_inj.mp (by
            rwa [sub_add_eq_add_sub] at h))
        · simp only [quadOf, σ, Equiv.Perm.mul_apply, hrot, nextGap_eq_add_one (by omega : 2 ≤ m),
            sub_add_cancel]
          rw [show g₁ - s + 1 + s = g₁ + 1 by abel, show g₂ - s + 1 + s = g₂ + 1 by abel]
          simpa [nextGap_eq_add_one (by omega : 2 ≤ m)] using hq
      · refine Prod.ext ?_ (Prod.ext (sub_add_cancel g₁ s) (sub_add_cancel g₂ s))
        ext x; simp [σ, Equiv.Perm.mul_apply, rotFin]
  -- Compute `RHS.card = (nonNbrPairs m).card * (m - 4).factorial = m * (m - 3).factorial`!
  have hRHS : RHS.card = m * (m - 3).factorial := by
    have hsplit : RHS.card = ∑ p ∈ nonNbrPairs m,
        (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
          τ p.1 = i₁ ∧ τ (nextGap p.1) = i₂ ∧ τ p.2 = i₃ ∧ τ (nextGap p.2) = i₄).card := by
      have hbi : RHS = (nonNbrPairs m).biUnion fun p =>
          (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
            τ p.1 = i₁ ∧ τ (nextGap p.1) = i₂ ∧ τ p.2 = i₃ ∧ τ (nextGap p.2) = i₄).image
            fun τ => (τ, p) := by
        ext ⟨τ, p⟩
        simp only [RHS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hp, hq⟩; exact ⟨p, hp, τ, hq, rfl, rfl⟩
        · rintro ⟨p', hp', τ', hq, rfl, rfl⟩; exact ⟨hp', hq⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ => ?_
        exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
      · intro a _ b _ hab
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro x h1 h2; simp only [Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        exact hab (Prod.mk.inj h).2.symm
    rw [hsplit]
    have hterm : ∀ p ∈ nonNbrPairs m,
        (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
          τ p.1 = i₁ ∧ τ (nextGap p.1) = i₂ ∧ τ p.2 = i₃ ∧ τ (nextGap p.2) = i₄).card =
        (m - 4).factorial := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hne1 : p.1 ≠ nextGap p.1 := nextGap_ne_self (by omega) p.1
      have hne2 : p.2 ≠ nextGap p.2 := nextGap_ne_self (by omega) p.2
      have hne3 : nextGap p.1 ≠ nextGap p.2 := fun h => hp'.1 (nextGap_bijective.1 h)
      exact card_perm_match_four p.1 (nextGap p.1) p.2 (nextGap p.2) i₁ i₂ i₃ i₄
        hne1 hp'.1 hp'.2.2 (Ne.symm hp'.2.1) hne3 hne2 h12 h13 h14 h23 h24 h34
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hnon_card : (nonNbrPairs m).card = m * (m - 3) := by
      -- Reuse exact same cardinality
      have h1 : nonNbrPairs m = Finset.univ.biUnion fun g₁ : Fin m =>
          (Finset.univ.filter fun g₂ : Fin m =>
            g₁ ≠ g₂ ∧ g₂ ≠ nextGap g₁ ∧ g₁ ≠ nextGap g₂).image (fun g₂ => (g₁, g₂)) := by
        ext ⟨a, b⟩; simp [nonNbrPairs]
      rw [h1, Finset.card_biUnion]
      · trans ∑ _g₁ : Fin m, (m - 3)
        · refine Finset.sum_congr rfl fun g₁ _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          have hfilt : (Finset.univ.filter fun g₂ : Fin m =>
              g₁ ≠ g₂ ∧ g₂ ≠ nextGap g₁ ∧ g₁ ≠ nextGap g₂) =
              Finset.univ \ {g₁, nextGap g₁, prevGap g₁} := by
            ext g₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨h1, h2, h3⟩; refine ⟨Ne.symm h1, h2, fun h => h3 ?_⟩; rw [h, nextGap_prevGap]
            · rintro ⟨h1, h2, h3⟩; refine ⟨Ne.symm h1, h2, fun h => h3 ?_⟩
              have := congrArg prevGap h; rw [prevGap_nextGap] at this; exact this.symm
          rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have h3 : ({g₁, nextGap g₁, prevGap g₁} : Finset (Fin m)).card = 3 := by
            have hne1 : g₁ ≠ nextGap g₁ := nextGap_ne_self (by omega) g₁
            have hne2 : g₁ ≠ prevGap g₁ := prevGap_ne_self (by omega) g₁
            have hne3 : nextGap g₁ ≠ prevGap g₁ := nextGap_ne_prevGap (by omega) g₁
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
          rw [h3]
        · simp
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
        exact hab (Prod.mk.inj h).1.symm
    rw [hnon_card, mul_assoc, show (m - 3) * (m - 4).factorial = (m - 3).factorial by
      rw [show m - 3 = (m - 4) + 1 by omega]; exact Nat.factorial_succ (m - 4) |>.symm]
  have hm0 : 0 < m := by omega
  exact Nat.eq_of_mul_eq_mul_right hm0 (by rw [hmul, hRHS, mul_comm])

/-- Exact cardinality of permutations `τ : Equiv.Perm (Fin m)` matching 2 distinct positions
`(a₁, a₂)` to 2 distinct targets `(i₁, i₂)` is `(m - 2).factorial`. -/
lemma card_perm_match_two {m : ℕ} (a₁ a₂ i₁ i₂ : Fin m) (ha : a₁ ≠ a₂) (hi : i₁ ≠ i₂) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin m) => τ a₁ = i₁ ∧ τ a₂ = i₂).card =
      (m - 2).factorial := by
  classical
  let A : Finset (Fin m) := {a₁, a₂}
  let I : Finset (Fin m) := {i₁, i₂}
  have hA_card : A.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [ha]), Finset.card_singleton]
  have hI_card : I.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hi]), Finset.card_singleton]
  have hAc_card : (Finset.univ \ A).card = (Finset.univ \ I).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, hA_card, hI_card]
  obtain ⟨eRest⟩ := Fintype.card_eq.mp (by
    simp only [Fintype.card_coe]; exact hAc_card :
    Fintype.card ↥(Finset.univ \ A) = Fintype.card ↥(Finset.univ \ I))
  let f : Fin m → Fin m := fun x =>
    if hx1 : x = a₁ then i₁
    else if hx2 : x = a₂ then i₂
    else (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [A, hx1, hx2]⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy; dsimp only [f] at hxy
    split_ifs at hxy with x1 x2 y1 y2
    all_goals first
      | (subst_vars; rfl)
      | exact absurd hxy hi
      | exact absurd hxy.symm hi
      | (have := eRest.injective (Subtype.ext hxy); exact congrArg Subtype.val this)
      | (exfalso
         first
         | (have hy : y ∉ A := by simp [A, *]
            exact (Finset.mem_sdiff.mp
              (eRest ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).property).2
              (by simp [I, ← hxy]))
         | (have hx : x ∉ A := by simp [A, *]
            exact (Finset.mem_sdiff.mp
              (eRest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).property).2
              (by simp [I, hxy])))
  let τ₀ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hτ₀ : τ₀ a₁ = i₁ ∧ τ₀ a₂ = i₂ := by
    exact ⟨by simp [τ₀, f], by simp [τ₀, f, Ne.symm ha]⟩
  let S := Finset.univ.filter fun τ : Equiv.Perm (Fin m) => τ a₁ = i₁ ∧ τ a₂ = i₂
  let Sfix := Finset.univ.filter fun ρ : Equiv.Perm (Fin m) => ∀ x ∈ A, ρ x = x
  have hcard1 : S.card = Sfix.card := by
    refine Finset.card_bij (fun τ _ => τ₀⁻¹ * τ) ?_ ?_ ?_
    · intro τ hτ
      have ht := (Finset.mem_filter.mp hτ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [Equiv.Perm.mul_apply, ht.1, ← hτ₀.1]
      · simp [Equiv.Perm.mul_apply, ht.2, ← hτ₀.2]
    · intro τ₁ _ τ₂ _ h; exact mul_left_cancel h
    · intro ρ hρ
      have hr := (Finset.mem_filter.mp hρ).2
      refine ⟨τ₀ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · simp [Equiv.Perm.mul_apply, hr a₁ (by simp [A]), hτ₀.1]
      · simp [Equiv.Perm.mul_apply, hr a₂ (by simp [A]), hτ₀.2]
  have hcard2 : Sfix.card = Fintype.card (Equiv.Perm ↥(Finset.univ \ A)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun ρ hρ =>
      Equiv.ofBijective (fun x : ↥(Finset.univ \ A) =>
        ⟨ρ x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
          have hr := (Finset.mem_filter.mp hρ).2
          have h2 : ρ x.val = x.val := ρ.injective (hr (ρ x.val) hmem)
          exact (Finset.mem_sdiff.mp x.property).2 (h2 ▸ hmem)⟩⟩)
        (Finite.injective_iff_bijective.mp fun x y hxy =>
          Subtype.ext (ρ.injective (congrArg Subtype.val hxy)))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ρ₁ hρ₁ ρ₂ hρ₂ h; ext x
      by_cases hx : x ∈ A
      · rw [(Finset.mem_filter.mp hρ₁).2 x hx, (Finset.mem_filter.mp hρ₂).2 x hx]
      · exact congrArg Fin.val (congrArg Subtype.val
          (Equiv.congr_fun h ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩))
    · intro π _
      let g : Fin m → Fin m := fun x =>
        if hx : x ∈ A then x
        else (π ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val
      have hg_inj : Function.Injective g := by
        intro x y hxy; dsimp only [g] at hxy
        split_ifs at hxy with hx hy hy
        · exact hxy
        · exfalso; exact (Finset.mem_sdiff.mp (π _).property).2 (hxy ▸ hx)
        · exfalso; exact (Finset.mem_sdiff.mp (π _).property).2 (hxy.symm ▸ hy)
        · exact congrArg Subtype.val (π.injective (Subtype.ext hxy))
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [g, hx]⟩, ?_⟩
      ext ⟨x, hx⟩; simp [g, (Finset.mem_sdiff.mp hx).2]
  rw [hcard1, hcard2, Fintype.card_perm, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, hA_card]

/-- **Exact 2-tuple uniformity**: for any distinct `(i₁, i₂) : Fin m × Fin m` (`m ≥ 2`),
the number of `(σ, g) ∈ ResOrder m × Fin m` with `(σ.val g, σ.val (nextGap g)) = (i₁, i₂)`
is `(m - 2).factorial`. -/
theorem card_pairOf_eq {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i₁ i₂ : Fin m) (hne : i₁ ≠ i₂) :
    ((Finset.univ : Finset (ResOrder m × Fin m)).filter fun x =>
      x.1.val x.2 = i₁ ∧ x.1.val (nextGap x.2) = i₂).card = (m - 2).factorial := by
  classical
  let LHS := (Finset.univ : Finset (ResOrder m × Fin m)).filter fun x =>
    x.1.val x.2 = i₁ ∧ x.1.val (nextGap x.2) = i₂
  let RHS := (Finset.univ : Finset (Equiv.Perm (Fin m) × Fin m)).filter fun x =>
    x.1 x.2 = i₁ ∧ x.1 (nextGap x.2) = i₂
  have hrot : ∀ (s x : Fin m), rotFin s x = x + s := fun _ _ => rfl
  have hmul : LHS.card * m = RHS.card := by
    have hcard_prod : (LHS ×ˢ (Finset.univ : Finset (Fin m))).card = LHS.card * m := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_prod]
    refine Finset.card_bij (fun x _ => (x.1.1.val * rotFin (-x.2), x.1.2 + x.2)) ?_ ?_ ?_
    · rintro ⟨⟨σ, g⟩, s⟩ hx
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [Equiv.Perm.mul_apply, hrot, h1.1]
      · simp only [Equiv.Perm.mul_apply, hrot, nextGap_eq_add_one hm]
        rw [show g + s + 1 + -s = g + 1 by abel]
        simpa [nextGap_eq_add_one hm] using h1.2
    · rintro ⟨⟨σ₁, g₁⟩, s₁⟩ _ ⟨⟨σ₂, g₂⟩, s₂⟩ _ h
      have hτ := (Prod.mk.inj h).1; have hg := (Prod.mk.inj h).2
      have hs : s₁ = s₂ := by
        have h0 := Equiv.congr_fun hτ s₁
        simp only [Equiv.Perm.mul_apply, hrot, add_neg_cancel, σ₁.prop] at h0
        have h0' : σ₂.val (s₁ + -s₂) = σ₂.val 0 := by rw [← h0, σ₂.prop]
        have := σ₂.val.injective h0'
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      subst hs
      have hσ : σ₁ = σ₂ := Subtype.ext (mul_right_cancel hτ)
      have hg' : g₁ = g₂ := add_right_cancel hg
      subst hσ; subst hg'; rfl
    · rintro ⟨τ, g⟩ hτ
      have h1 := (Finset.mem_filter.mp hτ).2
      let s : Fin m := τ.symm 0
      let σ : ResOrder m := ⟨τ * rotFin s, by simp [Equiv.Perm.mul_apply, hrot, s]⟩
      refine ⟨((σ, g - s), s), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_univ _⟩, ?_⟩
      · simp [σ, Equiv.Perm.mul_apply, hrot, h1.1]
      · simp only [σ, Equiv.Perm.mul_apply, hrot, nextGap_eq_add_one hm]
        rw [show g - s + 1 + s = g + 1 by abel]
        simpa [nextGap_eq_add_one hm] using h1.2
      · refine Prod.ext ?_ (sub_add_cancel g s)
        ext x; simp [σ, Equiv.Perm.mul_apply, rotFin]
  have hRHS : RHS.card = m * (m - 2).factorial := by
    have hbi : RHS = (Finset.univ : Finset (Fin m)).biUnion fun g =>
        (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
          τ g = i₁ ∧ τ (nextGap g) = i₂).image fun τ => (τ, g) := by
      ext ⟨τ, g⟩
      simp [RHS]
    rw [hbi, Finset.card_biUnion]
    · trans ∑ _g : Fin m, (m - 2).factorial
      · refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
        have hng : g ≠ nextGap g := nextGap_ne_self hm g
        exact card_perm_match_two g (nextGap g) i₁ i₂ hng hne
      · simp
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x h1 h2; simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).2.symm
  have hm0 : 0 < m := by omega
  exact Nat.eq_of_mul_eq_mul_right hm0 (by rw [hmul, hRHS, mul_comm])


/-! ## Section 4: Slope-Rank Bounds from `¬ HasClosedDepthTwo` & Crossing Deficit Bridges -/

/-- Rises with slope strictly less than `slope (T.s.steps T.t1Idx)`. -/
noncomputable def belowT1 {m : ℕ} (T : NormIndDrop m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i =>
    slope (T.s.steps (T.riseIdx i)) < slope (T.s.steps T.t1Idx)

/-- Rises with slope strictly greater than `slope (T.s.steps T.t1Idx)`. -/
noncomputable def aboveT1 {m : ℕ} (T : NormIndDrop m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i =>
    slope (T.s.steps T.t1Idx) < slope (T.s.steps (T.riseIdx i))

/-- Rises with slope strictly less than `slope (T.s.steps T.t2Idx)`. -/
noncomputable def belowT2 {m : ℕ} (T : NormIndDrop m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i =>
    slope (T.s.steps (T.riseIdx i)) < slope (T.s.steps T.t2Idx)

/-- Rises with slope strictly greater than `slope (T.s.steps T.t2Idx)`. -/
noncomputable def aboveT2 {m : ℕ} (T : NormIndDrop m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i =>
    slope (T.s.steps T.t2Idx) < slope (T.s.steps (T.riseIdx i))

/-- Rises with strictly negative `x`-coordinate. -/
noncomputable def negRises {m : ℕ} (T : NormIndDrop m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => (T.s.steps (T.riseIdx i)).1 < 0

lemma rise_y_pos {m : ℕ} (T : NormIndDrop m) (i : Fin m) :
    0 < (T.s.steps (T.riseIdx i)).2 :=
  lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos))
    (T.hrise (T.riseIdx i) (by simp [NormIndDrop.riseIdx]))

lemma rise_x_ne_zero {m : ℕ} (T : NormIndDrop m) (i : Fin m) :
    (T.s.steps (T.riseIdx i)).1 ≠ 0 := by
  have hm := T.hm
  have hsub : ({T.riseIdx i} : Finset (Fin (m + 3))) ⊂ Finset.univ.erase ⟨0, by omega⟩ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact Finset.mem_erase.mpr ⟨by simp [NormIndDrop.riseIdx, Fin.ext_iff], Finset.mem_univ _⟩
    · intro heq
      have h1 := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at h1
      omega
  simpa using T.hsubsum_x {T.riseIdx i} (Finset.singleton_nonempty _) hsub

lemma rise_slope_neg_iff {m : ℕ} (T : NormIndDrop m) (i : Fin m) :
    slope (T.s.steps (T.riseIdx i)) < 0 ↔ (T.s.steps (T.riseIdx i)).1 < 0 := by
  unfold slope
  exact div_neg_iff.trans (by
    have hy := rise_y_pos T i
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact h1
    · intro h1; exact Or.inr ⟨h1, hy⟩)

lemma rise_slope_pos_iff {m : ℕ} (T : NormIndDrop m) (i : Fin m) :
    0 < slope (T.s.steps (T.riseIdx i)) ↔ 0 < (T.s.steps (T.riseIdx i)).1 := by
  unfold slope
  exact div_pos_iff.trans (by
    have hy := rise_y_pos T i
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact h1
      · linarith
    · intro h1; exact Or.inl ⟨h1, hy⟩)

/-- Helper: constructing `HasClosedDepthTwo` from a linear functional `ℓ` that is `≤ 0` on all
steps except `{a, b}`, and strictly `< 0` on at least one step. -/
lemma hasClosedDepthTwo_of_le_zero_except {m : ℕ} (T : NormIndDrop m)
    (a b : Fin (m + 3)) (ℓ : Plane →ₗ[ℝ] ℝ)
    (hle : ∀ j : Fin (m + 3), j ≠ a → j ≠ b → ℓ (T.s.steps j) ≤ 0)
    (hneg : ∃ j : Fin (m + 3), j ≠ a ∧ j ≠ b ∧ ℓ (T.s.steps j) < 0) :
    T.s.HasClosedDepthTwo := by
  have hsum0 : ∑ j : Fin (m + 3), ℓ (T.s.steps j) = 0 := by
    rw [← map_sum, T.s.sum_eq_zero, map_zero]
  by_cases ha : 0 < ℓ (T.s.steps a)
  · exact ⟨a, b, ℓ, ha, hle⟩
  · by_cases hb : 0 < ℓ (T.s.steps b)
    · exact ⟨b, a, ℓ, hb, fun j hj1 hj2 => hle j hj2 hj1⟩
    · exfalso
      push Not at ha hb
      rcases hneg with ⟨j₀, hj₀a, hj₀b, hj₀lt⟩
      have hall : ∀ j : Fin (m + 3), ℓ (T.s.steps j) ≤ 0 := fun j => by
        by_cases h1 : j = a
        · rwa [h1]
        · by_cases h2 : j = b
          · rwa [h2]
          · exact hle j h1 h2
      have hlt : ∑ j : Fin (m + 3), ℓ (T.s.steps j) < ∑ _j : Fin (m + 3), (0 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => hall j) ⟨j₀, Finset.mem_univ _, hj₀lt⟩
      simp only [Finset.sum_const_zero] at hlt
      linarith

/-- Linear functional `ℓ(x, y) = c * y - x`. -/
def slopeLin (c : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun p := c * p.2 - p.1
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

lemma card_belowT1_add_aboveT1 {m : ℕ} (T : NormIndDrop m) :
    (belowT1 T).card + (aboveT1 T).card = m := by
  classical
  have hdisj : Disjoint (belowT1 T) (aboveT1 T) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [belowT1, aboveT1, Finset.mem_filter] at h1 h2; linarith
  have hunion : belowT1 T ∪ aboveT1 T = Finset.univ := by
    ext i; simp only [belowT1, aboveT1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_gt_of_ne (T.hdist (T.riseIdx i) T.t1Idx (by
      simp [NormIndDrop.riseIdx, NormIndDrop.t1Idx, Fin.ext_iff]; omega))
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma card_belowT2_add_aboveT2 {m : ℕ} (T : NormIndDrop m) :
    (belowT2 T).card + (aboveT2 T).card = m := by
  classical
  have hdisj : Disjoint (belowT2 T) (aboveT2 T) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [belowT2, aboveT2, Finset.mem_filter] at h1 h2; linarith
  have hunion : belowT2 T ∪ aboveT2 T = Finset.univ := by
    ext i; simp only [belowT2, aboveT2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact lt_or_gt_of_ne (T.hdist (T.riseIdx i) T.t2Idx (by
      simp [NormIndDrop.riseIdx, NormIndDrop.t2Idx, Fin.ext_iff]; omega))
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- From `¬ T.s.HasClosedDepthTwo`: `belowT1, aboveT1, belowT2, aboveT2` are all nonempty. -/
lemma slope_ranks_pos {m : ℕ} (T : NormIndDrop m) :
    1 ≤ (belowT1 T).card ∧ 1 ≤ (aboveT1 T).card ∧
    1 ≤ (belowT2 T).card ∧ 1 ≤ (aboveT2 T).card := by
  have hm := T.hm
  have hgen : ∀ (q : Fin (m + 3)), q = T.t1Idx ∨ q = T.t2Idx →
      (∃ i : Fin m, slope (T.s.steps (T.riseIdx i)) < slope (T.s.steps q)) ∧
      (∃ i : Fin m, slope (T.s.steps q) < slope (T.s.steps (T.riseIdx i))) := by
    intro q hq
    let other : Fin (m + 3) := if q = T.t1Idx then T.t2Idx else T.t1Idx
    have hqy : (T.s.steps q).2 ≠ 0 := by
      rcases hq with rfl | rfl
      · exact T.ht1_y.ne
      · exact T.ht2_y.ne
    have hge3 : ∀ j : Fin (m + 3), j ≠ T.uIdx → j ≠ other → j ≠ q → 3 ≤ j.val := by
      intro j hju hjo hjq
      rcases hq with rfl | rfl
      · have ho : other = T.t2Idx := by simp [other]
        rw [ho] at hjo
        have h0 : j.val ≠ 0 := fun h => hju (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hjq (Fin.ext h)
        have h2 : j.val ≠ 2 := fun h => hjo (Fin.ext h)
        omega
      · have ho : other = T.t1Idx := by
          simp [other, NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff]
        rw [ho] at hjo
        have h0 : j.val ≠ 0 := fun h => hju (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hjo (Fin.ext h)
        have h2 : j.val ≠ 2 := fun h => hjq (Fin.ext h)
        omega
    let i0 : Fin m := ⟨0, by omega⟩
    have hi0_ne_u : T.riseIdx i0 ≠ T.uIdx := by
      simp [NormIndDrop.riseIdx, NormIndDrop.uIdx, Fin.ext_iff]
    have hi0_ne_o : T.riseIdx i0 ≠ other := by
      dsimp only [other]; split_ifs <;>
        (simp [NormIndDrop.riseIdx, NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff]; omega)
    have hi0_ne_q : T.riseIdx i0 ≠ q := by
      rcases hq with rfl | rfl <;>
        (simp [NormIndDrop.riseIdx, NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff]; omega)
    constructor
    · by_contra hno; push Not at hno
      apply T.hnotDepth2
      refine hasClosedDepthTwo_of_le_zero_except T T.uIdx other (slopeLin (slope (T.s.steps q)))
        ?_ ?_
      · intro j hju hjo
        by_cases hjq : j = q
        · subst hjq; unfold slopeLin slope; simp only [LinearMap.coe_mk, AddHom.coe_mk]
          have : (T.s.steps j).1 / (T.s.steps j).2 * (T.s.steps j).2 - (T.s.steps j).1 = 0 := by
            field_simp [hqy]; ring
          linarith
        · have hj3 := hge3 j hju hjo hjq
          let i : Fin m := ⟨j.val - 3, by omega⟩
          have hji : T.riseIdx i = j := Fin.ext (by simp [NormIndDrop.riseIdx, i]; omega)
          have hge := hno i; rw [hji] at hge
          have hy := rise_y_pos T i; rw [hji] at hy
          unfold slopeLin; simp only [LinearMap.coe_mk, AddHom.coe_mk]
          have hmul : slope (T.s.steps q) * (T.s.steps j).2 ≤ (T.s.steps j).1 := by
            unfold slope at hge; exact (le_div_iff₀ hy).mp hge
          linarith
      · refine ⟨T.riseIdx i0, hi0_ne_u, hi0_ne_o, ?_⟩
        have hlt : slope (T.s.steps q) < slope (T.s.steps (T.riseIdx i0)) :=
          lt_of_le_of_ne (hno i0) (T.hdist q (T.riseIdx i0) hi0_ne_q.symm)
        have hy := rise_y_pos T i0
        unfold slopeLin; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hmul : slope (T.s.steps q) * (T.s.steps (T.riseIdx i0)).2 <
            (T.s.steps (T.riseIdx i0)).1 := by
          unfold slope at hlt; exact (lt_div_iff₀ hy).mp hlt
        linarith
    · by_contra hno; push Not at hno
      apply T.hnotDepth2
      refine hasClosedDepthTwo_of_le_zero_except T T.uIdx other (-slopeLin (slope (T.s.steps q)))
        ?_ ?_
      · intro j hju hjo
        by_cases hjq : j = q
        · subst hjq; unfold slopeLin slope
          simp only [LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
          have : (T.s.steps j).1 / (T.s.steps j).2 * (T.s.steps j).2 - (T.s.steps j).1 = 0 := by
            field_simp [hqy]; ring
          linarith
        · have hj3 := hge3 j hju hjo hjq
          let i : Fin m := ⟨j.val - 3, by omega⟩
          have hji : T.riseIdx i = j := Fin.ext (by simp [NormIndDrop.riseIdx, i]; omega)
          have hle := hno i; rw [hji] at hle
          have hy := rise_y_pos T i; rw [hji] at hy
          unfold slopeLin; simp only [LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
          have hmul : (T.s.steps j).1 ≤ slope (T.s.steps q) * (T.s.steps j).2 := by
            unfold slope at hle; exact (div_le_iff₀ hy).mp hle
          linarith
      · refine ⟨T.riseIdx i0, hi0_ne_u, hi0_ne_o, ?_⟩
        have hlt : slope (T.s.steps (T.riseIdx i0)) < slope (T.s.steps q) :=
          lt_of_le_of_ne (hno i0) (T.hdist (T.riseIdx i0) q hi0_ne_q)
        have hy := rise_y_pos T i0
        unfold slopeLin; simp only [LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hmul : (T.s.steps (T.riseIdx i0)).1 <
            slope (T.s.steps q) * (T.s.steps (T.riseIdx i0)).2 := by
          unfold slope at hlt; exact (div_lt_iff₀ hy).mp hlt
        linarith
  have h1 := hgen T.t1Idx (Or.inl rfl)
  have h2 := hgen T.t2Idx (Or.inr rfl)
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h1.1 with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · rcases h1.2 with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · rcases h2.1 with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · rcases h2.2 with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- From `¬ T.s.HasClosedDepthTwo`: when `slope t1 < slope t2`, we cannot have
`(belowT1 T).card = 1 ∧ (belowT2 T).card = 1`. -/
lemma not_same_tail_one_one {m : ℕ} (T : NormIndDrop m)
    (hsl : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx)) :
    ¬ ((belowT1 T).card = 1 ∧ (belowT2 T).card = 1) := by
  classical
  rintro ⟨_, h2⟩
  have hm := T.hm
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h2
  apply T.hnotDepth2
  refine hasClosedDepthTwo_of_le_zero_except T T.uIdx (T.riseIdx i₀)
    (slopeLin (slope (T.s.steps T.t2Idx))) ?_ ?_
  · intro j hju hji
    by_cases hj2 : j = T.t2Idx
    · subst hj2; unfold slopeLin slope; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hne : (T.s.steps T.t2Idx).2 ≠ 0 := T.ht2_y.ne
      have : (T.s.steps T.t2Idx).1 / (T.s.steps T.t2Idx).2 * (T.s.steps T.t2Idx).2 -
          (T.s.steps T.t2Idx).1 = 0 := by field_simp [hne]; ring
      linarith
    · by_cases hj1 : j = T.t1Idx
      · subst hj1; unfold slopeLin; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hy : (T.s.steps T.t1Idx).2 < 0 := T.ht1_y
        have hcalc : slope (T.s.steps T.t2Idx) * (T.s.steps T.t1Idx).2 - (T.s.steps T.t1Idx).1 =
            (T.s.steps T.t1Idx).2 * (slope (T.s.steps T.t2Idx) - slope (T.s.steps T.t1Idx)) := by
          unfold slope; have hne := hy.ne; field_simp [hne]
        have hneg : (T.s.steps T.t1Idx).2 *
            (slope (T.s.steps T.t2Idx) - slope (T.s.steps T.t1Idx)) < 0 :=
          mul_neg_of_neg_of_pos hy (by linarith)
        linarith
      · have hj3 : 3 ≤ j.val := by
          have h0 : j.val ≠ 0 := fun h => hju (Fin.ext h)
          have h1' : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
          have h2' : j.val ≠ 2 := fun h => hj2 (Fin.ext h)
          omega
        let i : Fin m := ⟨j.val - 3, by omega⟩
        have hjeq : T.riseIdx i = j := Fin.ext (by simp [NormIndDrop.riseIdx, i]; omega)
        have hine : i ≠ i₀ := fun h => hji (by rw [← hjeq, h])
        have hnot : i ∉ belowT2 T := by rw [hi₀]; simp [hine]
        simp only [belowT2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have hy := rise_y_pos T i; rw [hjeq] at hy hnot
        unfold slopeLin; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hmul : slope (T.s.steps T.t2Idx) * (T.s.steps j).2 ≤ (T.s.steps j).1 := by
          unfold slope at hnot; exact (le_div_iff₀ hy).mp hnot
        linarith
  · refine ⟨T.t1Idx, by simp [NormIndDrop.t1Idx, NormIndDrop.uIdx],
      by simp [NormIndDrop.t1Idx, NormIndDrop.riseIdx, Fin.ext_iff]; omega, ?_⟩
    unfold slopeLin; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hy : (T.s.steps T.t1Idx).2 < 0 := T.ht1_y
    have hcalc : slope (T.s.steps T.t2Idx) * (T.s.steps T.t1Idx).2 - (T.s.steps T.t1Idx).1 =
        (T.s.steps T.t1Idx).2 * (slope (T.s.steps T.t2Idx) - slope (T.s.steps T.t1Idx)) := by
      unfold slope; have hne := hy.ne; field_simp [hne]
    have hneg : (T.s.steps T.t1Idx).2 *
        (slope (T.s.steps T.t2Idx) - slope (T.s.steps T.t1Idx)) < 0 :=
      mul_neg_of_neg_of_pos hy (by linarith)
    linarith

/-- Swap `t₁` and `t₂` (`1 ↔ 2`) in `T : NormIndDrop m`, preserving `treatProb`. -/
noncomputable def swapT1T2 {m : ℕ} (T : NormIndDrop m) : NormIndDrop m where
  hm := T.hm
  s := T.s.relabel (Equiv.swap T.t1Idx T.t2Idx)
  hu_x := by
    have h0 : Equiv.swap T.t1Idx T.t2Idx ⟨0, by have := T.hm; omega⟩ =
        ⟨0, by have := T.hm; omega⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne <;>
        simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff]
    change (T.s.steps (Equiv.swap T.t1Idx T.t2Idx ⟨0, by have := T.hm; omega⟩)).1 = 0
    rw [h0]; exact T.hu_x
  hu_y := by
    have h0 : Equiv.swap T.t1Idx T.t2Idx ⟨0, by have := T.hm; omega⟩ =
        ⟨0, by have := T.hm; omega⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne <;>
        simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff]
    change (T.s.steps (Equiv.swap T.t1Idx T.t2Idx ⟨0, by have := T.hm; omega⟩)).2 < 0
    rw [h0]; exact T.hu_y
  ht1_y := by
    have h1 : Equiv.swap T.t1Idx T.t2Idx ⟨1, by have := T.hm; omega⟩ = T.t2Idx :=
      Equiv.swap_apply_left _ _
    change (T.s.steps (Equiv.swap T.t1Idx T.t2Idx ⟨1, by have := T.hm; omega⟩)).2 < 0
    rw [h1]; exact T.ht2_y
  ht2_y := by
    have h2 : Equiv.swap T.t1Idx T.t2Idx ⟨2, by have := T.hm; omega⟩ = T.t1Idx :=
      Equiv.swap_apply_right _ _
    change (T.s.steps (Equiv.swap T.t1Idx T.t2Idx ⟨2, by have := T.hm; omega⟩)).2 < 0
    rw [h2]; exact T.ht1_y
  hrise := by
    intro j hj
    have hsw : Equiv.swap T.t1Idx T.t2Idx j = j := by
      apply Equiv.swap_apply_of_ne_of_ne <;>
        (simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff]; omega)
    have h1 : Equiv.swap T.t1Idx T.t2Idx ⟨1, by have := T.hm; omega⟩ = T.t2Idx :=
      Equiv.swap_apply_left _ _
    have h2 : Equiv.swap T.t1Idx T.t2Idx ⟨2, by have := T.hm; omega⟩ = T.t1Idx :=
      Equiv.swap_apply_right _ _
    simp only [StepList.relabel, hsw, h1, h2]
    rw [max_comm]; exact T.hrise j hj
  hdist := fun i j hij => T.hdist _ _ ((Equiv.swap T.t1Idx T.t2Idx).injective.ne hij)
  hsubsum_x := by
    intro S hne hsub
    let e := Equiv.swap T.t1Idx T.t2Idx
    have h0 : e ⟨0, by have := T.hm; omega⟩ = ⟨0, by have := T.hm; omega⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne <;>
        simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff]
    have hsum : ∑ i ∈ S, (T.s.steps (e i)).1 = ∑ j ∈ S.image e, (T.s.steps j).1 := by
      rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    rw [show (∑ i ∈ S, ((T.s.relabel e).steps i).1) = ∑ i ∈ S, (T.s.steps (e i)).1 from rfl, hsum]
    apply T.hsubsum_x (S.image e) (hne.image e)
    rw [Finset.ssubset_iff_subset_ne] at hsub ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hy' := Finset.mem_erase.mp (hsub.1 hy)
      exact Finset.mem_erase.mpr ⟨fun h => hy'.1 (e.injective (h.trans h0.symm)), Finset.mem_univ _⟩
    · intro heq
      apply hsub.2
      have hc := congrArg Finset.card heq
      rw [Finset.card_image_of_injective _ e.injective] at hc
      exact Finset.eq_of_subset_of_card_le hsub.1 hc.ge
  hnotDepth2 := by
    rintro ⟨a, b, ℓ, ha, hle⟩
    let e := Equiv.swap T.t1Idx T.t2Idx
    apply T.hnotDepth2
    refine ⟨e a, e b, ℓ, ha, fun j hja hjb => ?_⟩
    have h1 := hle (e.symm j) (fun h => hja (by rw [← h]; simp)) (fun h => hjb (by rw [← h]; simp))
    simpa [StepList.relabel, e] using h1

lemma swapT1T2_treatProb {m : ℕ} (T : NormIndDrop m) :
    (swapT1T2 T).s.treatProb = T.s.treatProb :=
  T.s.treatProb_relabel (Equiv.swap T.t1Idx T.t2Idx)

/-! ### Bridge from `quadOf σ p` to non-neighbor separated deficits -/

/-- Closed-form indexing of `resCycle σ (.dist g₁ g₂ hne)`! -/
lemma resCycle_dist_getElem {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (j : Fin (m + 2)) :
    (resCycle σ (.dist g₁ g₂ hne))[j.val]'(by rw [resCycle_length]; exact j.isLt) =
      if g₁.val < g₂.val then
        if h1 : j.val ≤ g₁.val then T.riseIdx (σ.val ⟨j.val, by omega⟩)
        else if h2 : j.val = g₁.val + 1 then T.t1Idx
        else if h3 : j.val ≤ g₂.val + 1 then T.riseIdx (σ.val ⟨j.val - 1, by omega⟩)
        else if _h4 : j.val = g₂.val + 2 then T.t2Idx
        else T.riseIdx (σ.val ⟨j.val - 2, by have := j.isLt; omega⟩)
      else
        if h1 : j.val ≤ g₂.val then T.riseIdx (σ.val ⟨j.val, by omega⟩)
        else if h2 : j.val = g₂.val + 1 then T.t2Idx
        else if h3 : j.val ≤ g₁.val + 1 then T.riseIdx (σ.val ⟨j.val - 1, by omega⟩)
        else if _h4 : j.val = g₁.val + 2 then T.t1Idx
        else T.riseIdx (σ.val ⟨j.val - 2, by have := j.isLt; omega⟩) := by
  have hm := T.hm
  set pl := Placement.dist g₁ g₂ hne
  have hpref : ∀ k : ℕ, k ≤ m →
      ((List.finRange m).take k).flatMap (fun i =>
        T.riseIdx (σ.val i) :: gapRun pl i) =
      if g₁.val < g₂.val then
        if k ≤ g₁.val then
          ((List.finRange m).take k).map fun i => T.riseIdx (σ.val i)
        else if k ≤ g₂.val then
          ((List.finRange m).take (g₁.val + 1)).map (fun i => T.riseIdx (σ.val i)) ++
          [T.t1Idx] ++
          (((List.finRange m).drop (g₁.val + 1)).take (k - (g₁.val + 1))).map
            (fun i => T.riseIdx (σ.val i))
        else
          ((List.finRange m).take (g₁.val + 1)).map (fun i => T.riseIdx (σ.val i)) ++
          [T.t1Idx] ++
          (((List.finRange m).drop (g₁.val + 1)).take (g₂.val - g₁.val)).map
            (fun i => T.riseIdx (σ.val i)) ++
          [T.t2Idx] ++
          (((List.finRange m).drop (g₂.val + 1)).take (k - (g₂.val + 1))).map
            (fun i => T.riseIdx (σ.val i))
      else
        if k ≤ g₂.val then
          ((List.finRange m).take k).map fun i => T.riseIdx (σ.val i)
        else if k ≤ g₁.val then
          ((List.finRange m).take (g₂.val + 1)).map (fun i => T.riseIdx (σ.val i)) ++
          [T.t2Idx] ++
          (((List.finRange m).drop (g₂.val + 1)).take (k - (g₂.val + 1))).map
            (fun i => T.riseIdx (σ.val i))
        else
          ((List.finRange m).take (g₂.val + 1)).map (fun i => T.riseIdx (σ.val i)) ++
          [T.t2Idx] ++
          (((List.finRange m).drop (g₂.val + 1)).take (g₁.val - g₂.val)).map
            (fun i => T.riseIdx (σ.val i)) ++
          [T.t1Idx] ++
          (((List.finRange m).drop (g₁.val + 1)).take (k - (g₁.val + 1))).map
            (fun i => T.riseIdx (σ.val i)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < m := by omega
      have htake : (List.finRange m).take (k + 1) =
          (List.finRange m).take k ++ [⟨k, hklt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hklt])]; simp
      rw [htake, List.flatMap_append, ih (by omega), List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hgap : gapRun pl ⟨k, hklt⟩ =
          if k = g₁.val then [T.t1Idx]
          else if k = g₂.val then [T.t2Idx] else [] := by
        unfold pl gapRun
        by_cases h1 : (⟨k, hklt⟩ : Fin m) = g₁
        · have hk1 : k = g₁.val := congrArg Fin.val h1
          have h2 : (⟨k, hklt⟩ : Fin m) ≠ g₂ := fun h => hne (h1.symm.trans h)
          simp [hk1, hne, NormIndDrop.t1Idx]
        · have hk1 : k ≠ g₁.val := fun h => h1 (Fin.ext h)
          by_cases h2 : (⟨k, hklt⟩ : Fin m) = g₂
          · have hk2 : k = g₂.val := congrArg Fin.val h2
            simp [hk2, Ne.symm hne, Fin.val_ne_of_ne (Ne.symm hne), NormIndDrop.t2Idx]
          · have hk2 : k ≠ g₂.val := fun h => h2 (Fin.ext h)
            simp only [h1, h2, hk1, hk2, ↓reduceIte, List.nil_append]
      rw [hgap]
      have htake_drop : ∀ (a b : ℕ) (hab : a + b < m),
          ((List.finRange m).drop a).take (b + 1) =
          ((List.finRange m).drop a).take b ++ [⟨a + b, hab⟩] := by
        intro a b hab
        rw [List.take_add_one, List.getElem?_eq_getElem (by
          rw [List.length_drop, List.length_finRange]; omega)]
        simp
      by_cases hlt : g₁.val < g₂.val
      · simp only [hlt, ↓reduceIte]
        by_cases c1 : k < g₁.val
        · have c1' : k ≤ g₁.val := by omega
          have c2' : k + 1 ≤ g₁.val := by omega
          have ne1 : k ≠ g₁.val := by omega
          have ne2 : k ≠ g₂.val := by omega
          simp only [c1', c2', ne1, ne2, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        · by_cases c2 : k = g₁.val
          · have c1' : k ≤ g₁.val := by omega
            have c2' : ¬ k + 1 ≤ g₁.val := by omega
            have c3' : k + 1 ≤ g₂.val := by omega
            rw [show g₁.val + 1 = k + 1 by omega, htake]
            simp only [c1', c2', c3', ↓reduceIte]
            simp only [c2, ↓reduceIte, Nat.sub_self, List.take_zero, List.map_nil,
              List.append_nil, List.map_append, List.map_cons, List.append_assoc]; rfl
          · by_cases c3 : k < g₂.val
            · have c1' : ¬ k ≤ g₁.val := by omega
              have c2' : ¬ k + 1 ≤ g₁.val := by omega
              have c3' : k ≤ g₂.val := by omega
              have c4' : k + 1 ≤ g₂.val := by omega
              have ne1 : k ≠ g₁.val := by omega
              have ne2 : k ≠ g₂.val := by omega
              simp only [c1', c2', c3', c4', ne1, ne2, ↓reduceIte]
              rw [show k + 1 - (g₁.val + 1) = (k - (g₁.val + 1)) + 1 by omega,
                htake_drop (g₁.val + 1) (k - (g₁.val + 1)) (by omega),
                List.map_append, List.map_cons, List.map_nil, List.append_assoc]
              congr 2; congr 1; congr 1; congr 1; ext; dsimp only; omega
            · by_cases c4 : k = g₂.val
              · have c1' : ¬ k ≤ g₁.val := by omega
                have c2' : ¬ k + 1 ≤ g₁.val := by omega
                have c3' : k ≤ g₂.val := by omega
                have c4' : ¬ k + 1 ≤ g₂.val := by omega
                have ne1 : k ≠ g₁.val := by omega
                simp only [c1', c2', c3', c4', ne1, ↓reduceIte]
                simp only [c4, ↓reduceIte, Nat.sub_self, List.take_zero,
                  List.map_nil, List.append_nil]
                rw [show g₂.val - g₁.val = (g₂.val - (g₁.val + 1)) + 1 by omega,
                  htake_drop (g₁.val + 1) (g₂.val - (g₁.val + 1)) (by omega),
                  List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                  List.append_assoc]
                have hfin : (⟨g₁.val + 1 + (g₂.val - (g₁.val + 1)), by omega⟩ : Fin m) =
                    ⟨g₂.val, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hfin]; simp only [List.append_assoc, List.cons_append, List.nil_append]
              · have c1' : ¬ k ≤ g₁.val := by omega
                have c2' : ¬ k + 1 ≤ g₁.val := by omega
                have c3' : ¬ k ≤ g₂.val := by omega
                have c4' : ¬ k + 1 ≤ g₂.val := by omega
                have ne1 : k ≠ g₁.val := by omega
                have ne2 : k ≠ g₂.val := by omega
                simp only [c1', c2', c3', c4', ne1, ne2, ↓reduceIte]
                rw [show k + 1 - (g₂.val + 1) = (k - (g₂.val + 1)) + 1 by omega,
                  htake_drop (g₂.val + 1) (k - (g₂.val + 1)) (by omega),
                  List.map_append, List.map_cons, List.map_nil, List.append_assoc]
                congr 2; congr 1; congr 1; congr 1; ext; dsimp only; omega
      · have hgt : g₂.val < g₁.val := by have := Fin.val_ne_of_ne hne; omega
        simp only [hlt, ↓reduceIte]
        by_cases c1 : k < g₂.val
        · have c1' : k ≤ g₂.val := by omega
          have c2' : k + 1 ≤ g₂.val := by omega
          have ne1 : k ≠ g₁.val := by omega
          have ne2 : k ≠ g₂.val := by omega
          simp only [c1', c2', ne1, ne2, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        · by_cases c2 : k = g₂.val
          · have c1' : k ≤ g₂.val := by omega
            have c2' : ¬ k + 1 ≤ g₂.val := by omega
            have c3' : k + 1 ≤ g₁.val := by omega
            have ne1 : k ≠ g₁.val := by omega
            rw [show g₂.val + 1 = k + 1 by omega, htake]
            simp only [c1', c2', c3', ne1, ↓reduceIte]
            simp only [c2, ↓reduceIte, Nat.sub_self, List.take_zero,
              List.map_nil, List.append_nil, List.map_append, List.map_cons, List.append_assoc]; rfl
          · by_cases c3 : k < g₁.val
            · have c1' : ¬ k ≤ g₂.val := by omega
              have c2' : ¬ k + 1 ≤ g₂.val := by omega
              have c3' : k ≤ g₁.val := by omega
              have c4' : k + 1 ≤ g₁.val := by omega
              have ne1 : k ≠ g₁.val := by omega
              have ne2 : k ≠ g₂.val := by omega
              simp only [c1', c2', c3', c4', ne1, ne2, ↓reduceIte]
              rw [show k + 1 - (g₂.val + 1) = (k - (g₂.val + 1)) + 1 by omega,
                htake_drop (g₂.val + 1) (k - (g₂.val + 1)) (by omega),
                List.map_append, List.map_cons, List.map_nil, List.append_assoc]
              congr 2; congr 1; congr 1; congr 1; ext; dsimp only; omega
            · by_cases c4 : k = g₁.val
              · have c1' : ¬ k ≤ g₂.val := by omega
                have c2' : ¬ k + 1 ≤ g₂.val := by omega
                have c3' : k ≤ g₁.val := by omega
                have c4' : ¬ k + 1 ≤ g₁.val := by omega
                simp only [c1', c2', c3', c4', ↓reduceIte]
                simp only [c4, ↓reduceIte, Nat.sub_self, List.take_zero,
                  List.map_nil, List.append_nil]
                rw [show g₁.val - g₂.val = (g₁.val - (g₂.val + 1)) + 1 by omega,
                  htake_drop (g₂.val + 1) (g₁.val - (g₂.val + 1)) (by omega),
                  List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                  List.append_assoc]
                have hfin : (⟨g₂.val + 1 + (g₁.val - (g₂.val + 1)), by omega⟩ : Fin m) =
                    ⟨g₁.val, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hfin]; simp only [List.append_assoc, List.cons_append, List.nil_append]
              · have c1' : ¬ k ≤ g₂.val := by omega
                have c2' : ¬ k + 1 ≤ g₂.val := by omega
                have c3' : ¬ k ≤ g₁.val := by omega
                have c4' : ¬ k + 1 ≤ g₁.val := by omega
                have ne1 : k ≠ g₁.val := by omega
                have ne2 : k ≠ g₂.val := by omega
                simp only [c1', c2', c3', c4', ne1, ne2, ↓reduceIte]
                rw [show k + 1 - (g₁.val + 1) = (k - (g₁.val + 1)) + 1 by omega,
                  htake_drop (g₁.val + 1) (k - (g₁.val + 1)) (by omega),
                  List.map_append, List.map_cons, List.map_nil, List.append_assoc]
                congr 2; congr 1; congr 1; congr 1; ext; dsimp only; omega
  have hfull := hpref m le_rfl
  have htake_m : (List.finRange m).take m = List.finRange m := by simp
  rw [htake_m] at hfull
  have hres_eq : resCycle σ (.dist g₁ g₂ hne) =
      (List.finRange m).flatMap fun i => T.riseIdx (σ.val i) :: gapRun pl i := rfl
  simp only [hres_eq]
  by_cases hlt : g₁.val < g₂.val
  · simp only [hlt, ↓reduceIte] at hfull ⊢
    have h1 : ¬ m ≤ g₁.val := by omega
    have h2 : ¬ m ≤ g₂.val := by omega
    simp only [h1, h2, ↓reduceIte] at hfull
    simp only [hfull]
    by_cases c1 : j.val ≤ g₁.val
    · rw [dite_eq_left c1]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · by_cases c2 : j.val = g₁.val + 1
      · rw [dite_eq_right c1, dite_eq_left c2]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [c2]
      · by_cases c3 : j.val ≤ g₂.val + 1
        · rw [dite_eq_right c1, dite_eq_right c2, dite_eq_left c3]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
            List.getElem_finRange, List.length_append, List.length_map, List.length_take,
            List.length_finRange, List.length_cons, List.length_nil]
          congr 1; congr 1; ext; simp only [Fin.val_cast]; omega
        · by_cases c4 : j.val = g₂.val + 2
          · rw [dite_eq_right c1, dite_eq_right c2, dite_eq_right c3, dite_eq_left c4]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [c4, show min (g₂.val - g₁.val) (m - (g₁.val + 1)) = g₂.val - g₁.val by omega]
          · rw [dite_eq_right c1, dite_eq_right c2, dite_eq_right c3, dite_eq_right c4]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
              List.getElem_finRange, List.length_append, List.length_map, List.length_take,
              List.length_drop, List.length_finRange, List.length_cons, List.length_nil]
            congr 1; congr 1; ext; simp only [Fin.val_cast]; omega
  · have hgt : g₂.val < g₁.val := by have := Fin.val_ne_of_ne hne; omega
    simp only [hlt, ↓reduceIte] at hfull ⊢
    have h1 : ¬ m ≤ g₂.val := by omega
    have h2 : ¬ m ≤ g₁.val := by omega
    simp only [h1, h2, ↓reduceIte] at hfull
    simp only [hfull]
    by_cases c1 : j.val ≤ g₂.val
    · rw [dite_eq_left c1]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · by_cases c2 : j.val = g₂.val + 1
      · rw [dite_eq_right c1, dite_eq_left c2]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [c2]
      · by_cases c3 : j.val ≤ g₁.val + 1
        · rw [dite_eq_right c1, dite_eq_right c2, dite_eq_left c3]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
            List.getElem_finRange, List.length_append, List.length_map, List.length_take,
            List.length_finRange, List.length_cons, List.length_nil]
          congr 1; congr 1; ext; simp only [Fin.val_cast]; omega
        · by_cases c4 : j.val = g₁.val + 2
          · rw [dite_eq_right c1, dite_eq_right c2, dite_eq_right c3, dite_eq_left c4]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [c4, show min (g₁.val - g₂.val) (m - (g₂.val + 1)) = g₁.val - g₂.val by omega]
          · rw [dite_eq_right c1, dite_eq_right c2, dite_eq_right c3, dite_eq_right c4]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
              List.getElem_finRange, List.length_append, List.length_map, List.length_take,
              List.length_drop, List.length_finRange, List.length_cons, List.length_nil]
            congr 1; congr 1; ext; simp only [Fin.val_cast]; omega

/-- Exact position of `t₁` and `t₂` in `resCycle σ (.dist g₁ g₂ hne)` and their flanking rises! -/
lemma dist_drop_positions {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂)
    (hnn1 : g₂ ≠ nextGap g₁) (hnn2 : g₁ ≠ nextGap g₂) :
    ∃ (k₁ k₂ : Fin (m + 2)),
      k₁ ≠ k₂ ∧
      isDrop σ (.dist g₁ g₂ hne) (k₁.val : ℤ) ∧
      isDrop σ (.dist g₁ g₂ hne) (k₂.val : ℤ) ∧
      resStep T σ (.dist g₁ g₂ hne) (modFin m ((k₁.val : ℤ) - 1)) =
        T.s.steps (T.riseIdx (σ.val g₁)) ∧
      resStep T σ (.dist g₁ g₂ hne) (modFin m (k₁.val : ℤ)) = T.s.steps T.t1Idx ∧
      resStep T σ (.dist g₁ g₂ hne) (modFin m ((k₁.val : ℤ) + 1)) =
        T.s.steps (T.riseIdx (σ.val (nextGap g₁))) ∧
      resStep T σ (.dist g₁ g₂ hne) (modFin m ((k₂.val : ℤ) - 1)) =
        T.s.steps (T.riseIdx (σ.val g₂)) ∧
      resStep T σ (.dist g₁ g₂ hne) (modFin m (k₂.val : ℤ)) = T.s.steps T.t2Idx ∧
      resStep T σ (.dist g₁ g₂ hne) (modFin m ((k₂.val : ℤ) + 1)) =
        T.s.steps (T.riseIdx (σ.val (nextGap g₂))) := by
  have hm := T.hm
  have hcyc := resCycle_dist_getElem T σ g₁ g₂ hne
  have hng1 : (nextGap g₁).val = if g₁.val + 1 = m then 0 else g₁.val + 1 := by
    unfold nextGap
    by_cases h : g₁.val + 1 = m
    · simp [h]
    · simp [h, Nat.mod_eq_of_lt (by omega : g₁.val + 1 < m)]
  have hng2 : (nextGap g₂).val = if g₂.val + 1 = m then 0 else g₂.val + 1 := by
    unfold nextGap
    by_cases h : g₂.val + 1 = m
    · simp [h]
    · simp [h, Nat.mod_eq_of_lt (by omega : g₂.val + 1 < m)]
  have hmod_sub1 : ∀ k : Fin (m + 2), 1 ≤ k.val →
      (modFin m ((k.val : ℤ) - 1)).val = k.val - 1 := by
    intro k hk; change (((k.val : ℤ) - 1) % ((m + 2 : ℕ) : ℤ)).toNat = k.val - 1
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hmod_add1 : ∀ k : Fin (m + 2),
      (modFin m ((k.val : ℤ) + 1)).val = if k.val + 1 = m + 2 then 0 else k.val + 1 := by
    intro k; change (((k.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat = _
    by_cases h : k.val + 1 = m + 2
    · simp only [h, ↓reduceIte]
      rw [show (k.val : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by omega, Int.emod_self]; rfl
    · simp only [h, ↓reduceIte]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  by_cases hlt : g₁.val < g₂.val
  · have hgap12 : g₁.val + 1 < g₂.val := by
      have := Fin.val_ne_of_ne hnn1; rw [hng1] at this
      split_ifs at this <;> omega
    set k₁ : Fin (m + 2) := ⟨g₁.val + 1, by omega⟩
    set k₂ : Fin (m + 2) := ⟨g₂.val + 2, by omega⟩
    have hm1_k1 : (modFin m ((k₁.val : ℤ) - 1)).val = g₁.val := by
      rw [hmod_sub1 k₁ (by dsimp [k₁]; omega)]; rfl
    have hp1_k1 : (modFin m ((k₁.val : ℤ) + 1)).val = g₁.val + 2 := by
      rw [hmod_add1 k₁]; dsimp [k₁]; split_ifs <;> omega
    have hm1_k2 : (modFin m ((k₂.val : ℤ) - 1)).val = g₂.val + 1 := by
      rw [hmod_sub1 k₂ (by dsimp [k₂]; omega)]; rfl
    have hp1_k2 : (modFin m ((k₂.val : ℤ) + 1)).val =
        if g₂.val + 1 = m then 0 else g₂.val + 3 := by
      have := hmod_add1 k₂; dsimp [k₂] at this
      by_cases hgm : g₂.val + 1 = m
      · simp only [hgm, ↓reduceIte]
        rw [ite_eq_left (by omega)] at this; exact this
      · simp only [hgm, ↓reduceIte]
        rw [ite_eq_right (by omega)] at this; exact this
    refine ⟨k₁, k₂, Fin.ne_of_val_ne (by dsimp [k₁, k₂]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold isDrop resIdx
      rw [hcyc (modFin m (k₁.val : ℤ)), modFin_val_self]
      simp [hlt, k₁, NormIndDrop.t1Idx]
    · unfold isDrop resIdx
      rw [hcyc (modFin m (k₂.val : ℤ)), modFin_val_self]
      simp [hlt, k₂, show ¬ g₂.val + 2 ≤ g₁.val by omega, show ¬ g₂.val + 2 = g₁.val + 1 by omega,
        show ¬ g₂.val + 2 ≤ g₂.val + 1 by omega, NormIndDrop.t2Idx]
    · unfold resStep; rw [hcyc]; congr 1
      simp only [hlt, ↓reduceIte]; rw [dite_eq_left (by omega)]
      congr 2; ext; dsimp only; omega
    · unfold resStep; rw [modFin_val_self, hcyc k₁]; congr 1
      simp [hlt, k₁]
    · unfold resStep; rw [hcyc]; congr 1
      simp only [hlt, ↓reduceIte]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 2; ext; dsimp only; split_ifs at hng1 <;> omega
    · unfold resStep; rw [hcyc]; congr 1
      simp only [hlt, ↓reduceIte]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 2; ext; dsimp only; omega
    · unfold resStep; rw [modFin_val_self, hcyc k₂]; congr 1
      simp [hlt, k₂, show ¬ g₂.val + 2 ≤ g₁.val by omega, show ¬ g₂.val + 2 = g₁.val + 1 by omega,
        show ¬ g₂.val + 2 ≤ g₂.val + 1 by omega]
    · unfold resStep; rw [hcyc]; congr 1
      simp only [hlt, ↓reduceIte]
      by_cases hgm : g₂.val + 1 = m
      · simp only [hgm, ↓reduceIte] at hp1_k2 hng2
        rw [dite_eq_left (by omega)]
        congr 2; ext; dsimp only; omega
      · simp only [hgm, ↓reduceIte] at hp1_k2 hng2
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 2; ext; dsimp only; omega
  · have hgt : g₂.val < g₁.val := by have := Fin.val_ne_of_ne hne; omega
    have hgap21 : g₂.val + 1 < g₁.val := by
      have := Fin.val_ne_of_ne hnn2; rw [hng2] at this
      split_ifs at this <;> omega
    set k₁ : Fin (m + 2) := ⟨g₁.val + 2, by omega⟩
    set k₂ : Fin (m + 2) := ⟨g₂.val + 1, by omega⟩
    have hm1_k1 : (modFin m ((k₁.val : ℤ) - 1)).val = g₁.val + 1 := by
      rw [hmod_sub1 k₁ (by dsimp [k₁]; omega)]; rfl
    have hp1_k1 : (modFin m ((k₁.val : ℤ) + 1)).val =
        if g₁.val + 1 = m then 0 else g₁.val + 3 := by
      have := hmod_add1 k₁; dsimp [k₁] at this
      by_cases hgm : g₁.val + 1 = m
      · simp only [hgm, ↓reduceIte]; rw [ite_eq_left (by omega)] at this; exact this
      · simp only [hgm, ↓reduceIte]; rw [ite_eq_right (by omega)] at this; exact this
    have hm1_k2 : (modFin m ((k₂.val : ℤ) - 1)).val = g₂.val := by
      rw [hmod_sub1 k₂ (by dsimp [k₂]; omega)]; rfl
    have hp1_k2 : (modFin m ((k₂.val : ℤ) + 1)).val = g₂.val + 2 := by
      rw [hmod_add1 k₂]; dsimp [k₂]; split_ifs <;> omega
    refine ⟨k₁, k₂, Fin.ne_of_val_ne (by dsimp [k₁, k₂]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold isDrop resIdx
      rw [hcyc (modFin m (k₁.val : ℤ)), modFin_val_self]
      simp [hlt, k₁, show ¬ g₁.val + 2 ≤ g₂.val by omega, show ¬ g₁.val + 2 = g₂.val + 1 by omega,
        show ¬ g₁.val + 2 ≤ g₁.val + 1 by omega, NormIndDrop.t1Idx]
    · unfold isDrop resIdx
      rw [hcyc (modFin m (k₂.val : ℤ)), modFin_val_self]
      simp [hlt, k₂, NormIndDrop.t2Idx]
    · unfold resStep; rw [hcyc]; congr 1
      simp only [hlt, ↓reduceIte]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 2; ext; dsimp only; omega
    · unfold resStep; rw [modFin_val_self, hcyc k₁]; congr 1
      simp [hlt, k₁, show ¬ g₁.val + 2 ≤ g₂.val by omega, show ¬ g₁.val + 2 = g₂.val + 1 by omega,
        show ¬ g₁.val + 2 ≤ g₁.val + 1 by omega]
    · unfold resStep; rw [hcyc]; congr 1
      simp only [hlt, ↓reduceIte]
      by_cases hgm : g₁.val + 1 = m
      · simp only [hgm, ↓reduceIte] at hp1_k1 hng1
        rw [dite_eq_left (by omega)]
        congr 2; ext; dsimp only; omega
      · simp only [hgm, ↓reduceIte] at hp1_k1 hng1
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 2; ext; dsimp only; omega
    · unfold resStep; rw [hcyc]; congr 1
      simp only [hlt, ↓reduceIte]; rw [dite_eq_left (by omega)]
      congr 2; ext; dsimp only; omega
    · unfold resStep; rw [modFin_val_self, hcyc k₂]; congr 1
      simp [hlt, k₂]
    · unfold resStep; rw [hcyc]; congr 1
      simp only [hlt, ↓reduceIte]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 2; ext; dsimp only; split_ifs at hng2 <;> omega

/-- Double-crossing zero at a non-neighboring pair `p ∈ nonNbrPairs m`. -/
lemma nonNbr_zero_of_double_cross {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (p : Fin m × Fin m) (hp : p ∈ nonNbrPairs m)
    (hc1 : (σ.val p.1 ∈ belowT1 T ∧ σ.val (nextGap p.1) ∈ aboveT1 T) ∨
           (σ.val p.1 ∈ aboveT1 T ∧ σ.val (nextGap p.1) ∈ belowT1 T))
    (hc2 : (σ.val p.2 ∈ belowT2 T ∧ σ.val (nextGap p.2) ∈ aboveT2 T) ∨
           (σ.val p.2 ∈ aboveT2 T ∧ σ.val (nextGap p.2) ∈ belowT2 T)) :
    (validSlots T σ (.dist p.1 p.2 (Finset.mem_filter.mp hp).2.1)).card = 0 := by
  classical
  have hp' := (Finset.mem_filter.mp hp).2
  obtain ⟨k₁, k₂, hne12, hd1, hd2, ha1, ht1, hb1, ha2, ht2, hb2⟩ :=
    dist_drop_positions T σ p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
  have hsub1 : ∀ k' ∈ validSlots T σ (.dist p.1 p.2 hp'.1),
      k' = k₁ ∨ k' = modFin m ((k₁.val : ℤ) + 1) := by
    rcases hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [belowT1, aboveT1, Finset.mem_filter] at h1 h2
      exact (sep_cross_of_slope_lt_lt T σ p.1 p.2 hp'.1 k₁ hd1
        (by rw [ha1, ht1]; exact h1.2) (by rw [ht1, hb1]; exact h2.2)).1
    · simp only [belowT1, aboveT1, Finset.mem_filter] at h1 h2
      exact (sep_cross_of_slope_gt_gt T σ p.1 p.2 hp'.1 k₁ hd1
        (by rw [hb1, ht1]; exact h2.2) (by rw [ht1, ha1]; exact h1.2)).1
  have hsub2 : ∀ k' ∈ validSlots T σ (.dist p.1 p.2 hp'.1),
      k' = k₂ ∨ k' = modFin m ((k₂.val : ℤ) + 1) := by
    rcases hc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [belowT2, aboveT2, Finset.mem_filter] at h1 h2
      exact (sep_cross_of_slope_lt_lt T σ p.1 p.2 hp'.1 k₂ hd2
        (by rw [ha2, ht2]; exact h1.2) (by rw [ht2, hb2]; exact h2.2)).1
    · simp only [belowT2, aboveT2, Finset.mem_filter] at h1 h2
      exact (sep_cross_of_slope_gt_gt T σ p.1 p.2 hp'.1 k₂ hd2
        (by rw [hb2, ht2]; exact h2.2) (by rw [ht2, ha2]; exact h1.2)).1
  exact sep_zero_of_double_cross T σ p.1 p.2 hp'.1 k₁ k₂ hd1 hd2 hne12 hsub1 hsub2

/-- Single-crossing deficit `≥ 1` at `t₁` for a non-neighboring pair `p ∈ nonNbrPairs m`. -/
lemma nonNbr_le_one_of_t1_cross_neg {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (p : Fin m × Fin m) (hp : p ∈ nonNbrPairs m)
    (hc1 : (σ.val p.1 ∈ belowT1 T ∧ σ.val (nextGap p.1) ∈ aboveT1 T ∧
              σ.val (nextGap p.1) ∈ negRises T) ∨
           (σ.val p.1 ∈ aboveT1 T ∧ σ.val (nextGap p.1) ∈ belowT1 T ∧
              σ.val p.1 ∈ negRises T)) :
    (validSlots T σ (.dist p.1 p.2 (Finset.mem_filter.mp hp).2.1)).card ≤ 1 := by
  classical
  have hp' := (Finset.mem_filter.mp hp).2
  obtain ⟨k₁, _, _, hd1, _, ha1, ht1, hb1, _, _, _⟩ :=
    dist_drop_positions T σ p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
  rcases hc1 with ⟨h1, h2, hn⟩ | ⟨h1, h2, hn⟩
  · simp only [belowT1, aboveT1, negRises, Finset.mem_filter] at h1 h2 hn
    exact (sep_deficit_of_slope_lt_lt T σ p.1 p.2 hp'.1 k₁ hd1
      (by rw [ha1, ht1]; exact h1.2) (by rw [ht1, hb1]; exact h2.2)).2.1
      (by rw [hb1]; exact hn.2)
  · simp only [belowT1, aboveT1, negRises, Finset.mem_filter] at h1 h2 hn
    exact (sep_deficit_of_slope_gt_gt T σ p.1 p.2 hp'.1 k₁ hd1
      (by rw [hb1, ht1]; exact h2.2) (by rw [ht1, ha1]; exact h1.2)).1
      (by rw [ha1]; exact hn.2)

lemma nonNbr_le_one_of_t2_cross_neg {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (p : Fin m × Fin m) (hp : p ∈ nonNbrPairs m)
    (hc2 : (σ.val p.2 ∈ belowT2 T ∧ σ.val (nextGap p.2) ∈ aboveT2 T ∧
              σ.val (nextGap p.2) ∈ negRises T) ∨
           (σ.val p.2 ∈ aboveT2 T ∧ σ.val (nextGap p.2) ∈ belowT2 T ∧
              σ.val p.2 ∈ negRises T)) :
    (validSlots T σ (.dist p.1 p.2 (Finset.mem_filter.mp hp).2.1)).card ≤ 1 := by
  classical
  have hp' := (Finset.mem_filter.mp hp).2
  obtain ⟨_, k₂, _, _, hd2, _, _, _, ha2, ht2, hb2⟩ :=
    dist_drop_positions T σ p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
  rcases hc2 with ⟨h1, h2, hn⟩ | ⟨h1, h2, hn⟩
  · simp only [belowT2, aboveT2, negRises, Finset.mem_filter] at h1 h2 hn
    exact (sep_deficit_of_slope_lt_lt T σ p.1 p.2 hp'.1 k₂ hd2
      (by rw [ha2, ht2]; exact h1.2) (by rw [ht2, hb2]; exact h2.2)).2.1
      (by rw [hb2]; exact hn.2)
  · simp only [belowT2, aboveT2, negRises, Finset.mem_filter] at h1 h2 hn
    exact (sep_deficit_of_slope_gt_gt T σ p.1 p.2 hp'.1 k₂ hd2
      (by rw [hb2, ht2]; exact h2.2) (by rw [ht2, ha2]; exact h1.2)).1
      (by rw [ha2]; exact hn.2)

lemma nonNbr_le_one_of_t2_cross_pos {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (p : Fin m × Fin m) (hp : p ∈ nonNbrPairs m)
    (hc2 : (σ.val p.2 ∈ belowT2 T ∧ σ.val (nextGap p.2) ∈ aboveT2 T ∧
              0 < (T.s.steps (T.riseIdx (σ.val p.2))).1) ∨
           (σ.val p.2 ∈ aboveT2 T ∧ σ.val (nextGap p.2) ∈ belowT2 T ∧
              0 < (T.s.steps (T.riseIdx (σ.val (nextGap p.2)))).1)) :
    (validSlots T σ (.dist p.1 p.2 (Finset.mem_filter.mp hp).2.1)).card ≤ 1 := by
  classical
  have hp' := (Finset.mem_filter.mp hp).2
  obtain ⟨_, k₂, _, _, hd2, _, _, _, ha2, ht2, hb2⟩ :=
    dist_drop_positions T σ p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
  rcases hc2 with ⟨h1, h2, hpos⟩ | ⟨h1, h2, hpos⟩
  · simp only [belowT2, aboveT2, Finset.mem_filter] at h1 h2
    exact (sep_deficit_of_slope_lt_lt T σ p.1 p.2 hp'.1 k₂ hd2
      (by rw [ha2, ht2]; exact h1.2) (by rw [ht2, hb2]; exact h2.2)).1
      (by rw [ha2]; exact hpos)
  · simp only [belowT2, aboveT2, Finset.mem_filter] at h1 h2
    exact (sep_deficit_of_slope_gt_gt T σ p.1 p.2 hp'.1 k₂ hd2
      (by rw [hb2, ht2]; exact h2.2) (by rw [ht2, ha2]; exact h1.2)).2.1
      (by rw [hb2]; exact hpos)

/-! ## Section 5: All-Regime Permutation Counting & `treatProb_le_of_normIndDrop` -/

/-- Exact cardinality of `ResOrder m`: `(m - 1).factorial`. -/
lemma card_resOrder {m : ℕ} [NeZero m] :
    Fintype.card (ResOrder m) = (m - 1).factorial := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let S : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter fun τ => τ 0 = 0
  have h1 : Fintype.card (ResOrder m) = S.card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun σ _ => σ.val)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.prop⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun τ hτ => ⟨⟨τ, (Finset.mem_filter.mp hτ).2⟩, Finset.mem_univ _, rfl⟩)
  have h2 : S.card = Fintype.card (Equiv.Perm ↥(Finset.univ.erase (0 : Fin m))) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun τ hτ =>
      Equiv.ofBijective (fun x : ↥(Finset.univ.erase (0 : Fin m)) =>
        ⟨τ x.val, Finset.mem_erase.mpr ⟨fun h0 =>
          (Finset.mem_erase.mp x.property).1
            (τ.injective (h0.trans (Finset.mem_filter.mp hτ).2.symm)),
          Finset.mem_univ _⟩⟩)
        (Finite.injective_iff_bijective.mp fun x y hxy =>
          Subtype.ext (τ.injective (congrArg Subtype.val hxy))))
      (fun _ _ => Finset.mem_univ _)
      (fun τ₁ hτ₁ τ₂ hτ₂ h => by
        ext x
        by_cases hx : x = 0
        · subst hx; rw [(Finset.mem_filter.mp hτ₁).2, (Finset.mem_filter.mp hτ₂).2]
        · exact congrArg Fin.val (congrArg Subtype.val
            (Equiv.congr_fun h ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩)))
      (fun π _ => by
        let g : Fin m → Fin m := fun x =>
          if hx : x = 0 then 0
          else (π ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩).val
        have hginj : Function.Injective g := by
          intro x y hxy
          dsimp only [g] at hxy
          split_ifs at hxy with hx hy hy
          · exact hx.trans hy.symm
          · exfalso; exact (Finset.mem_erase.mp (π _).property).1 hxy.symm
          · exfalso; exact (Finset.mem_erase.mp (π _).property).1 hxy
          · exact congrArg Subtype.val (π.injective (Subtype.ext hxy))
        refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g]⟩, ?_⟩
        ext ⟨x, hx⟩
        simp [g, (Finset.mem_erase.mp hx).1])
  rw [h1, h2, Fintype.card_perm, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Predicate that a 4-tuple of rise indices has all 4 components pairwise distinct. -/
def IsDistinctQuad {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m) : Prop :=
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
  q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2

/-- **Two-tier 4-tuple deficit counting bridge**: given disjoint sets `Q₂, Q₁` of pairwise-distinct
4-tuples such that every `(σ, p)` landing in `Q₂` has `validSlots.card = 0` (deficit `2`) and
every `(σ, p)` landing in `Q₁` has `validSlots.card ≤ 1` (deficit `≥ 1`), the total non-neighboring
deficit across `ResOrder m` is at least `(2 * Q₂.card + Q₁.card) * (m - 3).factorial`. -/
lemma sum_nonNbrDeficit_ge_two_tier {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (Q₂ Q₁ : Finset (Fin m × Fin m × Fin m × Fin m))
    (hdisj : Disjoint Q₂ Q₁)
    (hdist₂ : ∀ q ∈ Q₂, IsDistinctQuad q)
    (hdist₁ : ∀ q ∈ Q₁, IsDistinctQuad q)
    (hQ₂ : ∀ (σ : ResOrder m) (p : Fin m × Fin m) (hp : p ∈ nonNbrPairs m),
      quadOf σ p ∈ Q₂ →
      (validSlots T σ (.dist p.1 p.2 (Finset.mem_filter.mp hp).2.1)).card = 0)
    (hQ₁ : ∀ (σ : ResOrder m) (p : Fin m × Fin m) (hp : p ∈ nonNbrPairs m),
      quadOf σ p ∈ Q₁ →
      (validSlots T σ (.dist p.1 p.2 (Finset.mem_filter.mp hp).2.1)).card ≤ 1) :
    (2 * Q₂.card + Q₁.card) * (m - 3).factorial ≤
      ∑ σ : ResOrder m, nonNbrDeficit T σ := by
  classical
  have hm := T.hm
  let U : Finset (ResOrder m × (Fin m × Fin m)) :=
    (Finset.univ : Finset (ResOrder m)) ×ˢ nonNbrPairs m
  let S₂ := U.filter fun x => quadOf x.1 x.2 ∈ Q₂
  let S₁ := U.filter fun x => quadOf x.1 x.2 ∈ Q₁
  have hSdisj : Disjoint S₂ S₁ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcardS₂ : S₂.card = Q₂.card * (m - 3).factorial := by
    have hfib : S₂.card = ∑ q ∈ Q₂, (S₂.filter fun x => quadOf x.1 x.2 = q).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [S₂]
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
        intro x h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    trans ∑ _q ∈ Q₂, (m - 3).factorial
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hd := hdist₂ q hq
      have heq : (S₂.filter fun x => quadOf x.1 x.2 = q) =
          U.filter fun x => quadOf x.1 x.2 = q := by
        ext x; simp only [S₂, Finset.mem_filter]
        exact ⟨fun ⟨⟨hx, _⟩, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨⟨hx, he ▸ hq⟩, he⟩⟩
      rw [heq]
      exact card_quadOf_eq hm q.1 q.2.1 q.2.2.1 q.2.2.2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
        hd.2.2.2.2.1 hd.2.2.2.2.2
    · simp
  have hcardS₁ : S₁.card = Q₁.card * (m - 3).factorial := by
    have hfib : S₁.card = ∑ q ∈ Q₁, (S₁.filter fun x => quadOf x.1 x.2 = q).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [S₁]
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
        intro x h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    trans ∑ _q ∈ Q₁, (m - 3).factorial
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hd := hdist₁ q hq
      have heq : (S₁.filter fun x => quadOf x.1 x.2 = q) =
          U.filter fun x => quadOf x.1 x.2 = q := by
        ext x; simp only [S₁, Finset.mem_filter]
        exact ⟨fun ⟨⟨hx, _⟩, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨⟨hx, he ▸ hq⟩, he⟩⟩
      rw [heq]
      exact card_quadOf_eq hm q.1 q.2.1 q.2.2.1 q.2.2.2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
        hd.2.2.2.2.1 hd.2.2.2.2.2
    · simp
  -- Rewrite `∑ σ, nonNbrDeficit T σ` as a sum over `U`!
  let defTerm : ResOrder m × (Fin m × Fin m) → ℕ := fun x =>
    if hp : x.2 ∈ nonNbrPairs m then
      2 - (validSlots T x.1 (.dist x.2.1 x.2.2 (Finset.mem_filter.mp hp).2.1)).card
    else 0
  have hsumU : ∑ σ : ResOrder m, nonNbrDeficit T σ = ∑ x ∈ U, defTerm x := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold nonNbrDeficit
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
    simp [defTerm, hp, hne]
  rw [hsumU]
  have hsub : S₂ ∪ S₁ ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle1 : ∑ x ∈ S₂ ∪ S₁, defTerm x ≤ ∑ x ∈ U, defTerm x :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_union hSdisj] at hle1
  have hge2 : 2 * S₂.card ≤ ∑ x ∈ S₂, defTerm x := by
    rw [show 2 * S₂.card = ∑ _x ∈ S₂, 2 by simp [mul_comm]]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxU := (Finset.mem_filter.mp hx).1
    have hp : x.2 ∈ nonNbrPairs m := (Finset.mem_product.mp hxU).2
    have hq := (Finset.mem_filter.mp hx).2
    simp only [defTerm, hp, ↓reduceDIte, hQ₂ x.1 x.2 hp hq, Nat.sub_zero, le_refl]
  have hge1 : S₁.card ≤ ∑ x ∈ S₁, defTerm x := by
    rw [show S₁.card = ∑ _x ∈ S₁, 1 by simp]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxU := (Finset.mem_filter.mp hx).1
    have hp : x.2 ∈ nonNbrPairs m := (Finset.mem_product.mp hxU).2
    have hq := (Finset.mem_filter.mp hx).2
    simp only [defTerm, hp, ↓reduceDIte]
    have hc := hQ₁ x.1 x.2 hp hq
    omega
  calc (2 * Q₂.card + Q₁.card) * (m - 3).factorial
      = 2 * (Q₂.card * (m - 3).factorial) + Q₁.card * (m - 3).factorial := by ring
    _ = 2 * S₂.card + S₁.card := by rw [hcardS₂, hcardS₁]
    _ ≤ ∑ x ∈ S₂, defTerm x + ∑ x ∈ S₁, defTerm x := Nat.add_le_add hge2 hge1
    _ ≤ ∑ x ∈ U, defTerm x := hle1

lemma slope_rise_ne_t1 {m : ℕ} (T : NormIndDrop m) (i : Fin m) :
    slope (T.s.steps (T.riseIdx i)) ≠ slope (T.s.steps T.t1Idx) :=
  T.hdist _ _ (by simp [NormIndDrop.riseIdx, NormIndDrop.t1Idx, Fin.ext_iff]; omega)

lemma slope_rise_ne_t2 {m : ℕ} (T : NormIndDrop m) (i : Fin m) :
    slope (T.s.steps (T.riseIdx i)) ≠ slope (T.s.steps T.t2Idx) :=
  T.hdist _ _ (by simp [NormIndDrop.riseIdx, NormIndDrop.t2Idx, Fin.ext_iff]; omega)

/-- The 4 steps around the drop pair in `togPl g ord`. -/
lemma togPl_flank_steps {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    resStep T σ (togPl g ord) (modFin m (togP g - 1)) = T.s.steps (T.riseIdx (σ.val g)) ∧
    resStep T σ (togPl g ord) (modFin m (togP g)) =
      T.s.steps (if ord then T.t2Idx else T.t1Idx) ∧
    resStep T σ (togPl g ord) (modFin m (togP g + 1)) =
      T.s.steps (if ord then T.t1Idx else T.t2Idx) ∧
    resStep T σ (togPl g ord) (modFin m (togP g + 2)) =
      T.s.steps (T.riseIdx (σ.val (nextGap g))) := by
  have hm := T.hm
  have hg : g.val < m := g.isLt
  have h1 : modFin m (togP g - 1) = ⟨g.val, by omega⟩ := by
    apply Fin.ext; change ((togP g - 1) % ((m + 2 : ℕ) : ℤ)).toNat = g.val
    unfold togP; rw [show (g.val : ℤ) + 1 - 1 = (g.val : ℤ) by ring,
      Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have h2 : modFin m (togP g) = ⟨g.val + 1, by omega⟩ := by
    apply Fin.ext; change ((togP g) % ((m + 2 : ℕ) : ℤ)).toNat = g.val + 1
    unfold togP; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have h3 : modFin m (togP g + 1) = ⟨g.val + 2, by omega⟩ := by
    apply Fin.ext; change ((togP g + 1) % ((m + 2 : ℕ) : ℤ)).toNat = g.val + 2
    unfold togP; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have h4 : modFin m (togP g + 2) =
      if hgm : g.val + 1 = m then ⟨0, by omega⟩ else ⟨g.val + 3, by omega⟩ := by
    by_cases hgm : g.val + 1 = m
    · simp only [hgm, ↓reduceDIte]; apply Fin.ext
      change ((togP g + 2) % ((m + 2 : ℕ) : ℤ)).toNat = 0
      unfold togP
      rw [show (g.val : ℤ) + 1 + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; omega, Int.emod_self]; rfl
    · simp only [hgm, ↓reduceDIte]; apply Fin.ext
      change ((togP g + 2) % ((m + 2 : ℕ) : ℤ)).toNat = g.val + 3
      unfold togP; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold resStep; rw [h1, resCycle_togPl_getElem]; simp [NormIndDrop.riseIdx]
  · unfold resStep; rw [h2, resCycle_togPl_getElem]
    simp only [show ¬ g.val + 1 ≤ g.val by omega, ↓reduceDIte]
    cases ord <;> simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx]
  · unfold resStep; rw [h3, resCycle_togPl_getElem]
    simp only [show ¬ g.val + 2 ≤ g.val by omega,
      show ¬ g.val + 2 = g.val + 1 by omega, ↓reduceDIte]
    cases ord <;> simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx]
  · unfold resStep; rw [h4]
    by_cases hgm : g.val + 1 = m
    · simp only [hgm, ↓reduceDIte]
      have hget := resCycle_togPl_getElem σ g ord ⟨0, by omega⟩
      simp only [Nat.zero_le, ↓reduceDIte] at hget
      rw [hget]; congr 1; ext; simp [NormIndDrop.riseIdx, nextGap, hgm]
    · simp only [hgm, ↓reduceDIte]
      have hget := resCycle_togPl_getElem σ g ord ⟨g.val + 3, by omega⟩
      simp only [show ¬ g.val + 3 ≤ g.val by omega, show ¬ g.val + 3 = g.val + 1 by omega,
        show ¬ g.val + 3 = g.val + 2 by omega, ↓reduceDIte] at hget
      rw [hget]; congr 1; ext
      simp only [NormIndDrop.riseIdx, nextGap, Nat.mod_eq_of_lt (by omega : g.val + 1 < m)]
      have hsub : g.val + 3 - 2 = g.val + 1 := by omega
      simp [hsub]

/-- Set of all pairwise-distinct double-crossing 4-tuples `(i₁, i₂, i₃, i₄)`. -/
noncomputable def dcQuads {m : ℕ} (T : NormIndDrop m) :
    Finset (Fin m × Fin m × Fin m × Fin m) := by
  classical
  exact Finset.univ.filter fun q =>
    IsDistinctQuad q ∧
    ((q.1 ∈ belowT1 T ∧ q.2.1 ∈ aboveT1 T) ∨ (q.1 ∈ aboveT1 T ∧ q.2.1 ∈ belowT1 T)) ∧
    ((q.2.2.1 ∈ belowT2 T ∧ q.2.2.2 ∈ aboveT2 T) ∨ (q.2.2.1 ∈ aboveT2 T ∧ q.2.2.2 ∈ belowT2 T))

/-- Exact lower bound on `(dcQuads T).card` when `slope t1 < slope t2`. -/
lemma dcQuads_card_ge {m : ℕ} (T : NormIndDrop m)
    (h12 : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx)) :
    let a₁ := (belowT1 T).card
    let b₁ := (aboveT1 T).card
    let a₂ := (belowT2 T).card
    let b₂ := (aboveT2 T).card
    4 * a₁ * b₂ * ((a₁ - 1) * (b₁ - 1) + (a₂ - a₁) * (b₁ - 2)) ≤ (dcQuads T).card := by
  classical
  dsimp only
  have hB1_sub_B2 : belowT1 T ⊆ belowT2 T := fun i hi => by
    simp only [belowT1, belowT2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    linarith
  have hA2_sub_A1 : aboveT2 T ⊆ aboveT1 T := fun i hi => by
    simp only [aboveT1, aboveT2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    linarith
  have hdisj1 : Disjoint (belowT1 T) (aboveT1 T) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [belowT1, aboveT1, Finset.mem_filter] at h1 h2; linarith
  have hdisj2 : Disjoint (belowT2 T) (aboveT2 T) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [belowT2, aboveT2, Finset.mem_filter] at h1 h2; linarith
  have hdisj12 : Disjoint (belowT1 T) (aboveT2 T) :=
    Finset.disjoint_of_subset_left hB1_sub_B2 hdisj2
  have hM_sub_A1 : belowT2 T \ belowT1 T ⊆ aboveT1 T := fun i hi => by
    rw [Finset.mem_sdiff] at hi
    simp only [belowT1, aboveT1, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hne := slope_rise_ne_t1 T i
    push Not at hi
    exact lt_of_le_of_ne hi.2 (Ne.symm hne)
  -- Build the subset of `dcQuads T` indexed by `(b1_dir, b2_dir, x, y, z, w)` with
  -- `x ∈ belowT1 T`, `y ∈ aboveT2 T`, `z ∈ (belowT2 T).erase x`, `w ∈ (aboveT1 T).erase y \ {z}`.
  let orient : Bool → Bool → Fin m × Fin m × Fin m × Fin m → Fin m × Fin m × Fin m × Fin m :=
    fun o1 o2 t =>
      let p1 := if o1 then (t.2.2.2, t.1) else (t.1, t.2.2.2)
      let p2 := if o2 then (t.2.1, t.2.2.1) else (t.2.2.1, t.2.1)
      (p1.1, p1.2, p2.1, p2.2)
  let base : Finset (Fin m × Fin m × Fin m × Fin m) :=
    (belowT1 T).biUnion fun x =>
      (aboveT2 T).biUnion fun y =>
        ((belowT2 T).erase x).biUnion fun z =>
          (((aboveT1 T).erase y).erase z).image fun w => (x, y, z, w)
  have hbase_mem : ∀ t ∈ base,
      t.1 ∈ belowT1 T ∧ t.2.1 ∈ aboveT2 T ∧ t.2.2.1 ∈ belowT2 T ∧ t.2.2.2 ∈ aboveT1 T ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro ⟨x, y, z, w⟩ ht
    simp only [base, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq] at ht
    rcases ht with ⟨x', hx', y', hy', z', ⟨hzx, hz'⟩, w', ⟨hwz, hwy, hw'⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨hx', hy', hz', hw', ?_, Ne.symm hzx, ?_, ?_, Ne.symm hwy, Ne.symm hwz⟩
    · intro h; dsimp only at h; exact Finset.disjoint_left.mp hdisj12 hx' (h ▸ hy')
    · intro h; dsimp only at h; exact Finset.disjoint_left.mp hdisj1 hx' (h ▸ hw')
    · intro h; dsimp only at h; exact Finset.disjoint_left.mp hdisj2 hz' (h ▸ hy')
  let img := (Finset.univ : Finset (Bool × Bool)).biUnion fun o =>
    base.image (orient o.1 o.2)
  have himg_sub : img ⊆ dcQuads T := by
    intro q hq
    simp only [img, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨o1, o2⟩, t, ht, rfl⟩
    obtain ⟨hx, hy, hz, hw, hxy, hxz, hxw, hyz, hyw, hzw⟩ := hbase_mem t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · cases o1 <;> cases o2 <;>
        exact ⟨by simp [orient, hxw, Ne.symm hxw],
          by simp [orient, hxz, hxy, Ne.symm hzw, Ne.symm hyw],
          by simp [orient, hxy, hxz, Ne.symm hyw, Ne.symm hzw],
          by simp [orient, hxz, hxy, Ne.symm hzw, Ne.symm hyw],
          by simp [orient, hxy, hxz, Ne.symm hyw, Ne.symm hzw],
          by simp [orient, hyz, Ne.symm hyz]⟩
    · cases o1 <;> simp [orient, hx, hw]
    · cases o2 <;> simp [orient, hz, hy]
  have horient_inj : ∀ o1 o2, Set.InjOn (orient o1 o2) (base : Set _) := by
    intro o1 o2 t₁ _ t₂ _ h
    cases o1 <;> cases o2 <;> simp only [orient, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at h
    · rcases h with ⟨h1, h2, h3, h4⟩; exact Prod.ext h1 (Prod.ext h4 (Prod.ext h3 h2))
    · rcases h with ⟨h1, h2, h3, h4⟩; exact Prod.ext h1 (Prod.ext h3 (Prod.ext h4 h2))
    · rcases h with ⟨h1, h2, h3, h4⟩; exact Prod.ext h2 (Prod.ext h4 (Prod.ext h3 h1))
    · rcases h with ⟨h1, h2, h3, h4⟩; exact Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h1))
  have himg_card : img.card = 4 * base.card := by
    rw [Finset.card_biUnion]
    · trans ∑ _o : Bool × Bool, base.card
      · refine Finset.sum_congr rfl fun o _ => Finset.card_image_of_injOn (horient_inj o.1 o.2)
      · simp
    · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ hab
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_image] at hq1 hq2
      rcases hq1 with ⟨t₁, ht₁, rfl⟩; rcases hq2 with ⟨t₂, ht₂, heq⟩
      obtain ⟨hx1, hy1, hz1, hw1, _⟩ := hbase_mem t₁ ht₁
      obtain ⟨hx2, hy2, hz2, hw2, _⟩ := hbase_mem t₂ ht₂
      have ho1 : a1 = b1 := by
        cases a1 <;> cases b1 <;>
          simp only [orient, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
        · rfl
        · exfalso; exact Finset.disjoint_left.mp hdisj1 hx1 (heq.1 ▸ hw2)
        · exfalso; exact Finset.disjoint_left.mp hdisj1 hx2 (heq.1.symm ▸ hw1)
        · rfl
      have ho2 : a2 = b2 := by
        cases a2 <;> cases b2 <;>
          simp only [orient, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
        · rfl
        · exfalso; exact Finset.disjoint_left.mp hdisj2 hz1 (heq.2.2.1 ▸ hy2)
        · exfalso; exact Finset.disjoint_left.mp hdisj2 hz2 (heq.2.2.1.symm ▸ hy1)
        · rfl
      exact hab (Prod.ext ho1 ho2)
  have hbase_card : base.card =
      (belowT1 T).card * (aboveT2 T).card *
        (((belowT1 T).card - 1) * ((aboveT1 T).card - 1) +
         ((belowT2 T).card - (belowT1 T).card) * ((aboveT1 T).card - 2)) := by
    rw [Finset.card_biUnion]
    · trans ∑ x ∈ belowT1 T, (aboveT2 T).card *
          (((belowT1 T).card - 1) * ((aboveT1 T).card - 1) +
           ((belowT2 T).card - (belowT1 T).card) * ((aboveT1 T).card - 2))
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.card_biUnion]
        · trans ∑ y ∈ aboveT2 T,
              (((belowT1 T).card - 1) * ((aboveT1 T).card - 1) +
               ((belowT2 T).card - (belowT1 T).card) * ((aboveT1 T).card - 2))
          · refine Finset.sum_congr rfl fun y hy => ?_
            rw [Finset.card_biUnion]
            · have hsplit : (belowT2 T).erase x =
                  ((belowT1 T).erase x) ∪ (belowT2 T \ belowT1 T) := by
                ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
                constructor
                · rintro ⟨hzx, hz2⟩
                  by_cases hz1 : z ∈ belowT1 T
                  · exact Or.inl ⟨hzx, hz1⟩
                  · exact Or.inr ⟨hz2, hz1⟩
                · rintro (⟨hzx, hz1⟩ | ⟨hz2, hz1⟩)
                  · exact ⟨hzx, hB1_sub_B2 hz1⟩
                  · exact ⟨fun h => hz1 (h ▸ hx), hz2⟩
              have hd_split : Disjoint ((belowT1 T).erase x) (belowT2 T \ belowT1 T) := by
                rw [Finset.disjoint_left]; intro z h1 h2
                exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
              rw [hsplit, Finset.sum_union hd_split]
              congr 1
              · trans ∑ _z ∈ (belowT1 T).erase x, ((aboveT1 T).card - 1)
                · refine Finset.sum_congr rfl fun z hz => ?_
                  rw [Finset.card_image_of_injective _ (fun _ _ h => by
                    simp only [Prod.mk.injEq] at h; exact h.2.2.2)]
                  have hz_not_A1 : z ∉ (aboveT1 T).erase y := fun hm =>
                    Finset.disjoint_left.mp hdisj1 (Finset.mem_erase.mp hz).2
                      (Finset.mem_erase.mp hm).2
                  rw [Finset.erase_eq_of_notMem hz_not_A1,
                    Finset.card_erase_of_mem (hA2_sub_A1 hy)]
                · rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx]
              · trans ∑ _z ∈ belowT2 T \ belowT1 T, ((aboveT1 T).card - 2)
                · refine Finset.sum_congr rfl fun z hz => ?_
                  rw [Finset.card_image_of_injective _ (fun _ _ h => by
                    simp only [Prod.mk.injEq] at h; exact h.2.2.2)]
                  have hz_ne_y : z ≠ y := fun h =>
                    Finset.disjoint_left.mp hdisj2 (Finset.mem_sdiff.mp hz).1 (h ▸ hy)
                  have hz_mem : z ∈ (aboveT1 T).erase y :=
                    Finset.mem_erase.mpr ⟨hz_ne_y, hM_sub_A1 hz⟩
                  rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem (hA2_sub_A1 hy)]
                  omega
                · rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hB1_sub_B2]
            · intro z₁ _ z₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q h1 h2
              simp only [Finset.mem_image] at h1 h2
              rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
              simp only [Prod.mk.injEq] at h; exact hne h.2.2.1.symm
          · simp
        · intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q h1 h2
          simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
          rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, h⟩
          simp only [Prod.mk.injEq] at h; exact hne h.2.1.symm
      · simp [mul_assoc]
    · intro x₁ _ x₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, _, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, _, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hle := Finset.card_le_card himg_sub
  rw [himg_card, hbase_card] at hle
  linarith

/-- For a fixed `ord : Bool`, at most one gap `g` has `typeIIExcessLTerm T σ g ord > 0`, and its
value is at most `2`. -/
lemma sum_typeIIExcessLTerm_le_two {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (ord : Bool) :
    ∑ g : Fin m, typeIIExcessLTerm T σ g ord ≤ 2 := by
  classical
  have huniq : ∀ g₁ g₂ : Fin m,
      typeIIExcessLTerm T σ g₁ ord ≠ 0 → typeIIExcessLTerm T σ g₂ ord ≠ 0 → g₁ = g₂ := by
    intro g₁ g₂ h1 h2
    have hL1 : 3 ≤ (validSlots T σ (togPl g₁ ord)).card ∧
        (∀ k ∈ validSlots T σ (togPl g₁ ord), IsTogLeft T σ g₁ ord k) ∧
        ¬ IsTogTypeIRLeft T σ g₁ ord ∧ ¬ IsTogTypeILLeft T σ g₁ ord := by
      unfold typeIIExcessLTerm at h1
      split_ifs at h1 with hc
      · exact hc
      · exact absurd rfl h1
    have hL2 : 3 ≤ (validSlots T σ (togPl g₂ ord)).card ∧
        (∀ k ∈ validSlots T σ (togPl g₂ ord), IsTogLeft T σ g₂ ord k) ∧
        ¬ IsTogTypeIRLeft T σ g₂ ord ∧ ¬ IsTogTypeILLeft T σ g₂ ord := by
      unfold typeIIExcessLTerm at h2
      split_ifs at h2 with hc
      · exact hc
      · exact absurd rfl h2
    have hII1 : IsTogTypeIILeft T σ g₁ ord :=
      ((tog_classify_ge_three_left T σ g₁ ord hL1.1 hL1.2.1).resolve_left hL1.2.2.1).resolve_left
        hL1.2.2.2
    have hII2 : IsTogTypeIILeft T σ g₂ ord :=
      ((tog_classify_ge_three_left T σ g₂ ord hL2.1 hL2.2.1).resolve_left hL2.2.2.1).resolve_left
        hL2.2.2.2
    exact typeII_gap_unique_left T σ hII1 hII2
  by_cases hex : ∃ g : Fin m, typeIIExcessLTerm T σ g ord ≠ 0
  · rcases hex with ⟨g₀, hg₀⟩
    rw [Finset.sum_eq_single g₀]
    · unfold typeIIExcessLTerm; split_ifs
      · have h4 := tog_valid_le_four T σ g₀ ord; omega
      · omega
    · intro g _ hne
      by_contra hnz; exact hne (huniq g g₀ hnz hg₀)
    · intro h; exact absurd (Finset.mem_univ g₀) h
  · push Not at hex
    simp [hex]

/-- **Improved Type II sum bound when `a₁ = 1` and `slope t1 < slope t2`**:
`∑ σ, (typeIIExcessL T σ + typeIIExcessR T σ) ≤ 4 * (m - 1)! + 4 * b₂ * (m - 2)!`. -/
lemma sum_typeII_le_of_a1_eq_one {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (h12 : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx))
    (ha1 : (belowT1 T).card = 1) :
    ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      4 * (m - 1).factorial + 4 * (aboveT2 T).card * (m - 2).factorial := by
  classical
  have hm := T.hm
  have hL_split : ∀ σ : ResOrder m, typeIIExcessL T σ =
      (∑ g : Fin m, typeIIExcessLTerm T σ g false) +
      (∑ g : Fin m, typeIIExcessLTerm T σ g true) := fun σ => by
    unfold typeIIExcessL
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => by simp [add_comm]
  have hR_split : ∀ σ : ResOrder m, typeIIExcessR T σ =
      (∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g false) +
      (∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g true) := fun σ => by
    unfold typeIIExcessR typeIIExcessL
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => by simp [add_comm]
  have hL_false : ∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T σ g false ≤
      2 * (m - 1).factorial := by
    calc ∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T σ g false
        ≤ ∑ _σ : ResOrder m, 2 :=
          Finset.sum_le_sum fun σ _ => sum_typeIIExcessLTerm_le_two T σ false
      _ = 2 * (m - 1).factorial := by simp [card_resOrder, mul_comm]
  have hR_true : ∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g true ≤
      2 * (m - 1).factorial := by
    calc ∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g true
        ≤ ∑ _σ : ResOrder m, 2 :=
          Finset.sum_le_sum fun σ _ => sum_typeIIExcessLTerm_le_two T.reflectX σ true
      _ = 2 * (m - 1).factorial := by simp [card_resOrder, mul_comm]
  have hdisj12 : Disjoint (belowT1 T) (aboveT2 T) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [belowT1, aboveT2, Finset.mem_filter] at h1 h2; linarith
  -- Bound `L_true`: `typeIIExcessLTerm T σ g true > 0` ⇒ `σ g ∈ aboveT2 ∧ σ (nextGap g) ∈ belowT1`.
  let P_L : Finset (Fin m × Fin m) := aboveT2 T ×ˢ belowT1 T
  let U2 : Finset (ResOrder m × Fin m) := Finset.univ ×ˢ Finset.univ
  have hL_true : ∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T σ g true ≤
      2 * (aboveT2 T).card * (m - 2).factorial := by
    have h1 : ∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T σ g true =
        ∑ x ∈ U2, typeIIExcessLTerm T x.1 x.2 true := by
      rw [Finset.sum_product]
    rw [h1]
    let S := U2.filter fun x => (x.1.val x.2, x.1.val (nextGap x.2)) ∈ P_L
    have hzero : ∀ x ∈ U2, x ∉ S → typeIIExcessLTerm T x.1 x.2 true = 0 := by
      intro ⟨σ, g⟩ _ hnot
      by_contra hnz
      apply hnot
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      have hc : 3 ≤ (validSlots T σ (togPl g true)).card ∧
          (∀ k ∈ validSlots T σ (togPl g true), IsTogLeft T σ g true k) := by
        unfold typeIIExcessLTerm at hnz
        split_ifs at hnz with hcond
        · exact ⟨hcond.1, hcond.2.1⟩
        · exact absurd rfl hnz
      have hsl := tog_slope_of_card_ge_three_left T σ g true hc.1 hc.2
      obtain ⟨hf1, hf2, hf3, hf4⟩ := togPl_flank_steps T σ g true
      simp only [↓reduceIte] at hf2 hf3
      rw [hf1, hf2, hf3, hf4] at hsl
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsl.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsl.2⟩⟩
    have hsumS : ∑ x ∈ U2, typeIIExcessLTerm T x.1 x.2 true =
        ∑ x ∈ S, typeIIExcessLTerm T x.1 x.2 true :=
      (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
    rw [hsumS]
    have hle2 : ∑ x ∈ S, typeIIExcessLTerm T x.1 x.2 true ≤ 2 * S.card := by
      rw [show 2 * S.card = ∑ _x ∈ S, 2 by simp [mul_comm]]
      refine Finset.sum_le_sum fun x _ => ?_
      unfold typeIIExcessLTerm; split_ifs
      · have h4 := tog_valid_le_four T x.1 x.2 true; omega
      · omega
    have hScard : S.card = (aboveT2 T).card * (m - 2).factorial := by
      have hfib : S.card =
          ∑ p ∈ P_L, (S.filter fun x => (x.1.val x.2, x.1.val (nextGap x.2)) = p).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp [S]
        · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      trans ∑ _p ∈ P_L, (m - 2).factorial
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p.1 ≠ p.2 := fun h =>
          Finset.disjoint_left.mp hdisj12 (Finset.mem_product.mp hp).2
            (h ▸ (Finset.mem_product.mp hp).1)
        have heq : (S.filter fun x => (x.1.val x.2, x.1.val (nextGap x.2)) = p) =
            U2.filter fun x => x.1.val x.2 = p.1 ∧ x.1.val (nextGap x.2) = p.2 := by
          ext x; simp only [S, Finset.mem_filter]
          exact ⟨fun ⟨⟨hx, _⟩, h⟩ => ⟨hx, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩,
            fun ⟨hx, h1, h2⟩ =>
              ⟨⟨hx, (show (x.1.val x.2, x.1.val (nextGap x.2)) = p from
                Prod.ext h1 h2) ▸ hp⟩, Prod.ext h1 h2⟩⟩
        rw [heq]
        exact card_pairOf_eq (by omega) p.1 p.2 hne
      · simp [P_L, ha1]
    rw [hScard] at hle2; linarith
  -- Bound `R_false`: `typeIIExcessLTerm T.reflectX σ g false > 0` implies
  -- `σ g ∈ belowT1 ∧ σ (nextGap g) ∈ aboveT2`!
  let P_R : Finset (Fin m × Fin m) := belowT1 T ×ˢ aboveT2 T
  have hR_false : ∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g false ≤
      2 * (aboveT2 T).card * (m - 2).factorial := by
    have h1 : ∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g false =
        ∑ x ∈ U2, typeIIExcessLTerm T.reflectX x.1 x.2 false := by
      rw [Finset.sum_product]
    rw [h1]
    let S := U2.filter fun x => (x.1.val x.2, x.1.val (nextGap x.2)) ∈ P_R
    have hzero : ∀ x ∈ U2, x ∉ S → typeIIExcessLTerm T.reflectX x.1 x.2 false = 0 := by
      intro ⟨σ, g⟩ _ hnot
      by_contra hnz
      apply hnot
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      have hc : 3 ≤ (validSlots T.reflectX σ (togPl g false)).card ∧
          (∀ k ∈ validSlots T.reflectX σ (togPl g false), IsTogLeft T.reflectX σ g false k) := by
        unfold typeIIExcessLTerm at hnz
        split_ifs at hnz with hcond
        · exact ⟨hcond.1, hcond.2.1⟩
        · exact absurd rfl hnz
      have hcard : 3 ≤ (validSlots T σ (togPl g false)).card := by
        rw [← reflectX_validSlots]; exact hc.1
      have hR : ∀ k ∈ validSlots T σ (togPl g false), IsTogRight T σ g false k := fun k hk => by
        have hk' : k ∈ validSlots T.reflectX σ (togPl g false) := by
          rwa [reflectX_validSlots]
        exact (isTogRight_iff_isTogLeft_reflectX T σ g false k).mpr (hc.2 k hk')
      have hsl := tog_slope_of_card_ge_three_right T σ g false hcard hR
      obtain ⟨hf1, hf2, hf3, hf4⟩ := togPl_flank_steps T σ g false
      simp only [Bool.false_eq_true, ↓reduceIte] at hf2 hf3
      rw [hf1, hf2, hf3, hf4] at hsl
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsl.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsl.2⟩⟩
    have hsumS : ∑ x ∈ U2, typeIIExcessLTerm T.reflectX x.1 x.2 false =
        ∑ x ∈ S, typeIIExcessLTerm T.reflectX x.1 x.2 false :=
      (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
    rw [hsumS]
    have hle2 : ∑ x ∈ S, typeIIExcessLTerm T.reflectX x.1 x.2 false ≤ 2 * S.card := by
      rw [show 2 * S.card = ∑ _x ∈ S, 2 by simp [mul_comm]]
      refine Finset.sum_le_sum fun x _ => ?_
      unfold typeIIExcessLTerm; split_ifs
      · have h4 := tog_valid_le_four T.reflectX x.1 x.2 false; omega
      · omega
    have hScard : S.card = (aboveT2 T).card * (m - 2).factorial := by
      have hfib : S.card =
          ∑ p ∈ P_R, (S.filter fun x => (x.1.val x.2, x.1.val (nextGap x.2)) = p).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp [S]
        · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      trans ∑ _p ∈ P_R, (m - 2).factorial
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p.1 ≠ p.2 := fun h =>
          Finset.disjoint_left.mp hdisj12 (Finset.mem_product.mp hp).1
            (h ▸ (Finset.mem_product.mp hp).2)
        have heq : (S.filter fun x => (x.1.val x.2, x.1.val (nextGap x.2)) = p) =
            U2.filter fun x => x.1.val x.2 = p.1 ∧ x.1.val (nextGap x.2) = p.2 := by
          ext x; simp only [S, Finset.mem_filter]
          exact ⟨fun ⟨⟨hx, _⟩, h⟩ => ⟨hx, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩,
            fun ⟨hx, h1, h2⟩ =>
              ⟨⟨hx, (show (x.1.val x.2, x.1.val (nextGap x.2)) = p from
                Prod.ext h1 h2) ▸ hp⟩, Prod.ext h1 h2⟩⟩
        rw [heq]
        exact card_pairOf_eq (by omega) p.1 p.2 hne
      · simp [P_R, ha1]
    rw [hScard] at hle2; linarith
  have hsum_eq : ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) =
      (∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T σ g false) +
      (∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T σ g true) +
      (∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g false) +
      (∑ σ : ResOrder m, ∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g true) := by
    simp only [hL_split, hR_split, Finset.sum_add_distrib]; ring
  linarith

/-- **Regime 1 (Bulk: `2 ≤ a₁` and `2 ≤ b₂`)**:
`∑ σ, (typeIIExcessL T σ + typeIIExcessR T σ) ≤ ∑ σ, nonNbrDeficit T σ`. -/
lemma regime_bulk {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (h12 : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx))
    (ha1 : 2 ≤ (belowT1 T).card) (hb2 : 2 ≤ (aboveT2 T).card) :
    ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      ∑ σ : ResOrder m, nonNbrDeficit T σ := by
  classical
  have hm := T.hm
  have hsum1 := card_belowT1_add_aboveT1 T
  have hsum2 := card_belowT2_add_aboveT2 T
  have hB1_le_B2 : (belowT1 T).card ≤ (belowT2 T).card :=
    Finset.card_le_card fun i hi => by
      simp only [belowT1, belowT2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
  have hTypeII : ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      8 * (m - 1).factorial := by
    calc ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ)
        ≤ ∑ _σ : ResOrder m, 8 := Finset.sum_le_sum fun σ _ => by
          have hL := typeIIExcessL_le_four T σ
          have hR := typeIIExcessR_le_four T σ
          omega
      _ = 8 * (m - 1).factorial := by simp [card_resOrder, mul_comm]
  have hDC : 2 * (dcQuads T).card * (m - 3).factorial ≤ ∑ σ : ResOrder m, nonNbrDeficit T σ := by
    have h := sum_nonNbrDeficit_ge_two_tier T (dcQuads T) ∅ (Finset.disjoint_empty_right _)
      (fun q hq => (Finset.mem_filter.mp hq).2.1) (fun _ h => absurd h (Finset.notMem_empty _))
      (fun σ p hp hq => by
        have hf := (Finset.mem_filter.mp hq).2
        exact nonNbr_zero_of_double_cross T σ p hp hf.2.1 hf.2.2)
      (fun _ _ _ h => absurd h (Finset.notMem_empty _))
    simpa using h
  have hq := dcQuads_card_ge T h12
  have hfac : (m - 1).factorial = (m - 1) * (m - 2) * (m - 3).factorial := by
    have h1 : m - 1 = (m - 2) + 1 := by omega
    have h2 : m - 2 = (m - 3) + 1 := by omega
    rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2, mul_assoc]
  have hineq : (m - 1) * (m - 2) ≤
      (belowT1 T).card * (aboveT2 T).card *
        (((belowT1 T).card - 1) * ((aboveT1 T).card - 1) +
         ((belowT2 T).card - (belowT1 T).card) * ((aboveT1 T).card - 2)) := by
    set a₁ := (belowT1 T).card
    set b₁ := (aboveT1 T).card
    set a₂ := (belowT2 T).card
    set b₂ := (aboveT2 T).card
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ a₁ by omega,
      show 1 ≤ b₁ by omega, show 2 ≤ b₁ by omega, hB1_le_B2]
    by_cases heq : a₂ = a₁
    · have hb : b₁ = b₂ := by omega
      have h1 : (a₁ : ℤ) * b₂ ≥ 2 * (m - 2) := by nlinarith
      have h2 : ((a₁ : ℤ) - 1) * (b₁ - 1) ≥ m - 3 := by nlinarith
      have h3 : ((a₁ : ℤ) * b₂) * (((a₁ : ℤ) - 1) * (b₁ - 1)) ≥ (2 * (m - 2)) * (m - 3) :=
        mul_le_mul h1 h2 (by omega) (by nlinarith)
      rw [heq]; nlinarith
    · have hlt : a₁ + 1 ≤ a₂ := by omega
      have h1 : ((a₁ : ℤ) - 1) * (b₁ - 1) + (a₂ - a₁) * (b₁ - 2) ≥ (a₂ - 1) * (b₁ - 2) + 1 := by
        nlinarith
      by_cases hb1_3 : b₁ = 3
      · have ha1' : (a₁ : ℤ) = m - 3 := by omega
        have ha2' : (a₂ : ℤ) = m - 2 := by omega
        have hb2' : (b₂ : ℤ) = 2 := by omega
        have hb1' : (b₁ : ℤ) = 3 := by omega
        rw [ha1', ha2', hb2', hb1']; nlinarith
      · have hb1_ge : (b₁ : ℤ) ≥ 4 := by omega
        have h2 : (a₁ : ℤ) * (b₁ - 2) ≥ 2 * (m - 4) := by nlinarith
        have h3 : (b₂ : ℤ) * (a₂ - 1) ≥ 2 * (m - 3) := by nlinarith
        have h4 : ((a₁ : ℤ) * (b₁ - 2)) * ((b₂ : ℤ) * (a₂ - 1)) ≥
            (2 * (m - 4)) * (2 * (m - 3)) := mul_le_mul h2 h3 (by omega) (by nlinarith)
        have h5 : (a₁ : ℤ) * b₂ * (((a₁ : ℤ) - 1) * (b₁ - 1) + (a₂ - a₁) * (b₁ - 2)) ≥
            (a₁ : ℤ) * b₂ * ((a₂ - 1) * (b₁ - 2) + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith
  calc ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ)
      ≤ 8 * (m - 1).factorial := hTypeII
    _ = 8 * ((m - 1) * (m - 2)) * (m - 3).factorial := by rw [hfac]; ring
    _ ≤ 2 * (4 * (belowT1 T).card * (aboveT2 T).card *
          (((belowT1 T).card - 1) * ((aboveT1 T).card - 1) +
           ((belowT2 T).card - (belowT1 T).card) * ((aboveT1 T).card - 2))) *
          (m - 3).factorial := by
        apply Nat.mul_le_mul_right
        linarith
    _ ≤ 2 * (dcQuads T).card * (m - 3).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq)
    _ ≤ ∑ σ : ResOrder m, nonNbrDeficit T σ := hDC

/-- **Regimes 2 & 3a (`a₁ = 1`, `3 ≤ a₂ ≤ m - 1`)**: covers both opposite-tail `(1, 1)`
(`a₂ = m - 1, b₂ = 1`) and `3 ≤ a₂ ≤ m - 2`. -/
lemma regime_a1_one_a2_ge_three {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (h12 : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx))
    (ha1 : (belowT1 T).card = 1) (ha2 : 3 ≤ (belowT2 T).card) (hb2 : 1 ≤ (aboveT2 T).card) :
    ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      ∑ σ : ResOrder m, nonNbrDeficit T σ := by
  classical
  have hm := T.hm
  have hsum1 := card_belowT1_add_aboveT1 T
  have hsum2 := card_belowT2_add_aboveT2 T
  have hTypeII := sum_typeII_le_of_a1_eq_one T h12 ha1
  have hDC : 2 * (dcQuads T).card * (m - 3).factorial ≤ ∑ σ : ResOrder m, nonNbrDeficit T σ := by
    have h := sum_nonNbrDeficit_ge_two_tier T (dcQuads T) ∅ (Finset.disjoint_empty_right _)
      (fun q hq => (Finset.mem_filter.mp hq).2.1) (fun _ h => absurd h (Finset.notMem_empty _))
      (fun σ p hp hq => by
        have hf := (Finset.mem_filter.mp hq).2
        exact nonNbr_zero_of_double_cross T σ p hp hf.2.1 hf.2.2)
      (fun _ _ _ h => absurd h (Finset.notMem_empty _))
    simpa using h
  have hq := dcQuads_card_ge T h12
  rw [ha1] at hq
  have hfac1 : (m - 1).factorial = (m - 1) * (m - 2) * (m - 3).factorial := by
    have h1 : m - 1 = (m - 2) + 1 := by omega
    have h2 : m - 2 = (m - 3) + 1 := by omega
    rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2, mul_assoc]
  have hfac2 : (m - 2).factorial = (m - 2) * (m - 3).factorial := by
    have h2 : m - 2 = (m - 3) + 1 := by omega
    rw [h2, Nat.factorial_succ, ← h2]
  have hineq : 4 * (m - 1) * (m - 2) + 4 * (aboveT2 T).card * (m - 2) ≤
      8 * (aboveT2 T).card * (((belowT2 T).card - 1) * ((aboveT1 T).card - 2)) := by
    set a₂ := (belowT2 T).card
    set b₂ := (aboveT2 T).card
    have hb1 : (aboveT1 T).card = m - 1 := by omega
    rw [hb1]
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega,
      show 1 ≤ a₂ by omega, show 2 ≤ m - 1 by omega]
    by_cases hb : b₂ = 1
    · have ha : a₂ = m - 1 := by omega
      rw [hb, ha]; push_cast [show 1 ≤ m by omega]; nlinarith
    · have hb2' : 2 ≤ b₂ := by omega
      have hprod : (b₂ : ℤ) * (a₂ - 1) ≥ 2 * (m - 3) := by nlinarith
      nlinarith
  have hq' : 4 * (aboveT2 T).card * (((belowT2 T).card - 1) * ((aboveT1 T).card - 2)) ≤
      (dcQuads T).card := by
    simpa using hq
  calc ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ)
      ≤ 4 * (m - 1).factorial + 4 * (aboveT2 T).card * (m - 2).factorial := hTypeII
    _ = (4 * (m - 1) * (m - 2) + 4 * (aboveT2 T).card * (m - 2)) * (m - 3).factorial := by
        rw [hfac1, hfac2]; ring
    _ ≤ (8 * (aboveT2 T).card * (((belowT2 T).card - 1) * ((aboveT1 T).card - 2))) *
          (m - 3).factorial := Nat.mul_le_mul_right _ hineq
    _ ≤ 2 * (dcQuads T).card * (m - 3).factorial := by
        apply Nat.mul_le_mul_right; linarith
    _ ≤ ∑ σ : ResOrder m, nonNbrDeficit T σ := hDC

/-- Helper: cardinality of ordered distinct pairs from a finset `S` is `S.card * (S.card - 1)`. -/
lemma card_distinct_pairs {α : Type*} [DecidableEq α] (S : Finset α) :
    ((S ×ˢ S).filter fun p : α × α => p.1 ≠ p.2).card = S.card * (S.card - 1) := by
  have hbi : (S ×ˢ S).filter (fun p : α × α => p.1 ≠ p.2) =
      S.biUnion fun a => (S.erase a).image fun b => (a, b) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hne⟩; exact ⟨a, ha, b, ⟨Ne.symm hne, hb⟩, rfl, rfl⟩
    · rintro ⟨_, ha, _, ⟨hne, hb⟩, rfl, rfl⟩; exact ⟨⟨ha, hb⟩, Ne.symm hne⟩
  rw [hbi, Finset.card_biUnion]
  · trans ∑ _a ∈ S, (S.card - 1)
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem ha]
    · simp
  · intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- **Regime 3b, Case A (`a₁ = 1, a₂ = 2, 3 ≤ (negRises T).card`)**. -/
lemma regime_a1_one_a2_two_caseA {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (h12 : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx))
    (ha1 : (belowT1 T).card = 1) (ha2 : (belowT2 T).card = 2)
    (hkneg : 3 ≤ (negRises T).card) :
    ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      ∑ σ : ResOrder m, nonNbrDeficit T σ := by
  classical
  have hm := T.hm
  have hsum1 := card_belowT1_add_aboveT1 T
  have hsum2 := card_belowT2_add_aboveT2 T
  have hB1_sub_B2 : belowT1 T ⊆ belowT2 T := fun i hi => by
    simp only [belowT1, belowT2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
  have hA2_sub_A1 : aboveT2 T ⊆ aboveT1 T := fun i hi => by
    simp only [aboveT1, aboveT2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
  obtain ⟨r₁, hr1_eq⟩ := Finset.card_eq_one.mp ha1
  have hr1_B1 : r₁ ∈ belowT1 T := by rw [hr1_eq]; simp
  have hr1_B2 : r₁ ∈ belowT2 T := hB1_sub_B2 hr1_B1
  have hM_card : (belowT2 T \ belowT1 T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hB1_sub_B2, ha2, ha1]
  obtain ⟨r₂, hr2_eq⟩ := Finset.card_eq_one.mp hM_card
  have hr2_mem : r₂ ∈ belowT2 T \ belowT1 T := by rw [hr2_eq]; simp
  have hr2_B2 : r₂ ∈ belowT2 T := (Finset.mem_sdiff.mp hr2_mem).1
  have hr2_notB1 : r₂ ∉ belowT1 T := (Finset.mem_sdiff.mp hr2_mem).2
  have hr12_ne : r₁ ≠ r₂ := fun h => hr2_notB1 (h ▸ hr1_B1)
  have hr2_A1 : r₂ ∈ aboveT1 T := by
    simp only [belowT1, aboveT1, Finset.mem_filter, Finset.mem_univ, true_and] at hr2_notB1 ⊢
    exact lt_of_le_of_ne (le_of_not_gt hr2_notB1) (Ne.symm (slope_rise_ne_t1 T r₂))
  -- Pick `r₃ ∈ aboveT2 T ∩ negRises T` (since `(negRises T).card ≥ 3`, `(belowT2 T).card = 2`).
  have hnonempty : (aboveT2 T ∩ negRises T).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : negRises T ⊆ belowT2 T := fun i hi => by
      by_contra hnot
      have hiA2 : i ∈ aboveT2 T := by
        simp only [belowT2, aboveT2, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢
        exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (slope_rise_ne_t2 T i))
      have : i ∈ aboveT2 T ∩ negRises T := Finset.mem_inter.mpr ⟨hiA2, hi⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have := Finset.card_le_card hsub; omega
  obtain ⟨r₃, hr3_mem⟩ := hnonempty
  have hr3_A2 : r₃ ∈ aboveT2 T := (Finset.mem_inter.mp hr3_mem).1
  have hr3_neg : r₃ ∈ negRises T := (Finset.mem_inter.mp hr3_mem).2
  have hr3_A1 : r₃ ∈ aboveT1 T := hA2_sub_A1 hr3_A2
  have hr2_neg : r₂ ∈ negRises T := by
    simp only [negRises, Finset.mem_filter, Finset.mem_univ, true_and] at hr3_neg ⊢
    rw [← rise_slope_neg_iff] at hr3_neg ⊢
    have h2 := (Finset.mem_filter.mp hr2_B2).2
    have h3 := (Finset.mem_filter.mp hr3_A2).2
    linarith
  have hr13_ne : r₁ ≠ r₃ := fun h => by
    have h1 := (Finset.mem_filter.mp hr1_B2).2
    have h3 := (Finset.mem_filter.mp hr3_A2).2
    rw [h] at h1; linarith
  have hr23_ne : r₂ ≠ r₃ := fun h => by
    have h2 := (Finset.mem_filter.mp hr2_B2).2
    have h3 := (Finset.mem_filter.mp hr3_A2).2
    rw [h] at h2; linarith
  -- Build 3 pairwise-disjoint single-crossing families `F1a, F1b, F2` disjoint from `dcQuads T`:
  let A2' := (aboveT2 T).erase r₃
  have hA2'_card : A2'.card = m - 3 := by
    rw [Finset.card_erase_of_mem hr3_A2]; omega
  have hA2_card : (aboveT2 T).card = m - 2 := by omega
  let P_A2' := (A2' ×ˢ A2').filter fun p : Fin m × Fin m => p.1 ≠ p.2
  let P_A2 := (aboveT2 T ×ˢ aboveT2 T).filter fun p : Fin m × Fin m => p.1 ≠ p.2
  let F1a : Finset (Fin m × Fin m × Fin m × Fin m) :=
    P_A2'.image (fun p => (r₁, r₃, p.1, p.2)) ∪ P_A2'.image (fun p => (r₃, r₁, p.1, p.2))
  let F1b : Finset (Fin m × Fin m × Fin m × Fin m) :=
    P_A2.image (fun p => (r₁, r₂, p.1, p.2)) ∪ P_A2.image (fun p => (r₂, r₁, p.1, p.2))
  let F2 : Finset (Fin m × Fin m × Fin m × Fin m) :=
    P_A2'.image (fun p => (p.1, p.2, r₂, r₃)) ∪ P_A2'.image (fun p => (p.1, p.2, r₃, r₂))
  let Q₁ := F1a ∪ F1b ∪ F2
  have hdisj_A2_B2 : ∀ x ∈ aboveT2 T, x ∉ belowT2 T := fun x hx hb => by
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hb).2; linarith
  have hF1a_card : F1a.card = 2 * ((m - 3) * (m - 4)) := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => by
          rcases Prod.mk.inj h with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩; exact h),
        Finset.card_image_of_injective _ (fun _ _ h => by
          rcases Prod.mk.inj h with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩; exact h),
        card_distinct_pairs, hA2'_card, show m - 3 - 1 = m - 4 by omega]; ring
    · rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hr13_ne (Prod.mk.inj h).1.symm
  have hF1b_card : F1b.card = 2 * ((m - 2) * (m - 3)) := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => by
          rcases Prod.mk.inj h with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩; exact h),
        Finset.card_image_of_injective _ (fun _ _ h => by
          rcases Prod.mk.inj h with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩; exact h),
        card_distinct_pairs, hA2_card, show m - 2 - 1 = m - 3 by omega]; ring
    · rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hr12_ne (Prod.mk.inj h).1.symm
  have hF2_card : F2.card = 2 * ((m - 3) * (m - 4)) := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => by
          rcases Prod.mk.inj h with ⟨h1, h⟩; rcases Prod.mk.inj h with ⟨h2, _⟩
          exact Prod.ext h1 h2),
        Finset.card_image_of_injective _ (fun _ _ h => by
          rcases Prod.mk.inj h with ⟨h1, h⟩; rcases Prod.mk.inj h with ⟨h2, _⟩
          exact Prod.ext h1 h2),
        card_distinct_pairs, hA2'_card, show m - 3 - 1 = m - 4 by omega]; ring
    · rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      simp only [Prod.mk.injEq] at h; exact hr23_ne h.2.2.1.symm
  have hdisj_1a_1b : Disjoint F1a F1b := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [F1a, F1b, Finset.mem_union, Finset.mem_image] at h1 h2
    rcases h1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rcases h2 with (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · simp only [Prod.mk.injEq] at h; exact hr23_ne h.2.1
    · exact hr12_ne (Prod.mk.inj h).1.symm
    · exact hr13_ne (Prod.mk.inj h).1
    · exact hr23_ne (Prod.mk.inj h).1
  have hdisj_1ab_2 : Disjoint (F1a ∪ F1b) F2 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [F1a, F1b, F2, Finset.mem_union, Finset.mem_image] at h1 h2
    have hq1_A2 : q.1 ∈ aboveT2 T ∧ q.2.1 ∈ aboveT2 T := by
      rcases h2 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have hp' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
        exact ⟨(Finset.mem_erase.mp hp'.1).2, (Finset.mem_erase.mp hp'.2).2⟩
      · have hp' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
        exact ⟨(Finset.mem_erase.mp hp'.1).2, (Finset.mem_erase.mp hp'.2).2⟩
    rcases h1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
    · exact hdisj_A2_B2 _ hq1_A2.1 hr1_B2
    · exact hdisj_A2_B2 _ hq1_A2.2 hr1_B2
    · exact hdisj_A2_B2 _ hq1_A2.1 hr1_B2
    · exact hdisj_A2_B2 _ hq1_A2.2 hr1_B2
  have hQ1_card : Q₁.card = 4 * ((m - 3) * (m - 4)) + 2 * ((m - 2) * (m - 3)) := by
    rw [Finset.card_union_of_disjoint hdisj_1ab_2, Finset.card_union_of_disjoint hdisj_1a_1b,
      hF1a_card, hF1b_card, hF2_card]; ring
  have hdisj_dc_Q1 : Disjoint (dcQuads T) Q₁ := by
    rw [Finset.disjoint_left]; intro q hdc hq1
    have hf := (Finset.mem_filter.mp hdc).2
    simp only [Q₁, F1a, F1b, F2, Finset.mem_union, Finset.mem_image] at hq1
    rcases hq1 with ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)) |
        (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.1).2 h
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.2).2 h
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.1).2 h
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.2).2 h
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ hp'.1 h
      · exact hdisj_A2_B2 _ hp'.2 h
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ hp'.1 h
      · exact hdisj_A2_B2 _ hp'.2 h
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.1).2 (hB1_sub_B2 h)
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.2).2 (hB1_sub_B2 h)
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.1).2 (hB1_sub_B2 h)
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.2).2 (hB1_sub_B2 h)
  have hdist_Q1 : ∀ q ∈ Q₁, IsDistinctQuad q := by
    intro q hq
    simp only [Q₁, F1a, F1b, F2, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)) |
        (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hne := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have h1 := Finset.mem_erase.mp hp'.1; have h2 := Finset.mem_erase.mp hp'.2
      exact ⟨hr13_ne, fun h => hdisj_A2_B2 _ h1.2 (h ▸ hr1_B2),
        fun h => hdisj_A2_B2 _ h2.2 (h ▸ hr1_B2), Ne.symm h1.1, Ne.symm h2.1, hne⟩
    · have hne := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have h1 := Finset.mem_erase.mp hp'.1; have h2 := Finset.mem_erase.mp hp'.2
      exact ⟨Ne.symm hr13_ne, Ne.symm h1.1, Ne.symm h2.1,
        fun h => hdisj_A2_B2 _ h1.2 (h ▸ hr1_B2), fun h => hdisj_A2_B2 _ h2.2 (h ▸ hr1_B2), hne⟩
    · have hne := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact ⟨hr12_ne, fun h => hdisj_A2_B2 _ hp'.1 (h ▸ hr1_B2),
        fun h => hdisj_A2_B2 _ hp'.2 (h ▸ hr1_B2),
        fun h => hdisj_A2_B2 _ hp'.1 (h ▸ hr2_B2), fun h => hdisj_A2_B2 _ hp'.2 (h ▸ hr2_B2), hne⟩
    · have hne := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact ⟨Ne.symm hr12_ne, fun h => hdisj_A2_B2 _ hp'.1 (h ▸ hr2_B2),
        fun h => hdisj_A2_B2 _ hp'.2 (h ▸ hr2_B2),
        fun h => hdisj_A2_B2 _ hp'.1 (h ▸ hr1_B2), fun h => hdisj_A2_B2 _ hp'.2 (h ▸ hr1_B2), hne⟩
    · have hne := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have h1 := Finset.mem_erase.mp hp'.1; have h2 := Finset.mem_erase.mp hp'.2
      exact ⟨hne, fun h => hdisj_A2_B2 _ h1.2 (h ▸ hr2_B2), h1.1,
        fun h => by dsimp only at h; exact hdisj_A2_B2 _ h2.2 (h ▸ hr2_B2), h2.1, hr23_ne⟩
    · have hne := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have h1 := Finset.mem_erase.mp hp'.1; have h2 := Finset.mem_erase.mp hp'.2
      exact ⟨hne, h1.1, fun h => hdisj_A2_B2 _ h1.2 (h ▸ hr2_B2),
        h2.1, fun h => by dsimp only at h; exact hdisj_A2_B2 _ h2.2 (h ▸ hr2_B2), Ne.symm hr23_ne⟩
  have hdef := sum_nonNbrDeficit_ge_two_tier T (dcQuads T) Q₁ hdisj_dc_Q1
    (fun q hq => (Finset.mem_filter.mp hq).2.1) hdist_Q1
    (fun σ p hp hq => by
      have hf := (Finset.mem_filter.mp hq).2
      exact nonNbr_zero_of_double_cross T σ p hp hf.2.1 hf.2.2)
    (fun σ p hp hq => by
      simp only [Q₁, F1a, F1b, F2, Finset.mem_union, Finset.mem_image] at hq
      rcases hq with ((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | (⟨_, _, heq⟩ | ⟨_, _, heq⟩)) |
          (⟨_, _, heq⟩ | ⟨_, _, heq⟩)
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2, _⟩
        exact nonNbr_le_one_of_t1_cross_neg T σ p hp
          (Or.inl ⟨h1 ▸ hr1_B1, h2 ▸ hr3_A1, h2 ▸ hr3_neg⟩)
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2, _⟩
        exact nonNbr_le_one_of_t1_cross_neg T σ p hp
          (Or.inr ⟨h1 ▸ hr3_A1, h2 ▸ hr1_B1, h1 ▸ hr3_neg⟩)
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2, _⟩
        exact nonNbr_le_one_of_t1_cross_neg T σ p hp
          (Or.inl ⟨h1 ▸ hr1_B1, h2 ▸ hr2_A1, h2 ▸ hr2_neg⟩)
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2, _⟩
        exact nonNbr_le_one_of_t1_cross_neg T σ p hp
          (Or.inr ⟨h1 ▸ hr2_A1, h2 ▸ hr1_B1, h1 ▸ hr2_neg⟩)
      · rcases Prod.mk.inj heq with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩
        rcases Prod.mk.inj h with ⟨h3, h4⟩
        exact nonNbr_le_one_of_t2_cross_neg T σ p hp
          (Or.inl ⟨h3 ▸ hr2_B2, h4 ▸ hr3_A2, h4 ▸ hr3_neg⟩)
      · rcases Prod.mk.inj heq with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩
        rcases Prod.mk.inj h with ⟨h3, h4⟩
        exact nonNbr_le_one_of_t2_cross_neg T σ p hp
          (Or.inr ⟨h3 ▸ hr3_A2, h4 ▸ hr2_B2, h3 ▸ hr3_neg⟩))
  have hTypeII := sum_typeII_le_of_a1_eq_one T h12 ha1
  have hq := dcQuads_card_ge T h12
  rw [ha1, ha2, hA2_card, show (aboveT1 T).card = m - 1 by omega] at hq
  have hq' : 4 * (m - 2) * (m - 3) ≤ (dcQuads T).card := by
    have h1 : m - 1 - 2 = m - 3 := by omega
    simpa [h1] using hq
  have hfac1 : (m - 1).factorial = (m - 1) * (m - 2) * (m - 3).factorial := by
    have h1 : m - 1 = (m - 2) + 1 := by omega
    have h2 : m - 2 = (m - 3) + 1 := by omega
    rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2, mul_assoc]
  have hfac2 : (m - 2).factorial = (m - 2) * (m - 3).factorial := by
    have h2 : m - 2 = (m - 3) + 1 := by omega
    rw [h2, Nat.factorial_succ, ← h2]
  have hineq : 4 * (m - 1) * (m - 2) + 4 * (m - 2) * (m - 2) ≤
      2 * (4 * (m - 2) * (m - 3)) + (4 * ((m - 3) * (m - 4)) + 2 * ((m - 2) * (m - 3))) := by
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega, show 4 ≤ m by omega]
    nlinarith
  calc ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ)
      ≤ 4 * (m - 1).factorial + 4 * (aboveT2 T).card * (m - 2).factorial := hTypeII
    _ = (4 * (m - 1) * (m - 2) + 4 * (m - 2) * (m - 2)) * (m - 3).factorial := by
        rw [hA2_card, hfac1, hfac2]; ring
    _ ≤ (2 * (dcQuads T).card + Q₁.card) * (m - 3).factorial := by
        apply Nat.mul_le_mul_right; rw [hQ1_card]; linarith
    _ ≤ ∑ σ : ResOrder m, nonNbrDeficit T σ := hdef

/-- **Regime 3b, Case B (`a₁ = 1, a₂ = 2, (negRises T).card ≤ 1`)**. -/
lemma regime_a1_one_a2_two_caseB {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (h12 : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx))
    (ha1 : (belowT1 T).card = 1) (ha2 : (belowT2 T).card = 2)
    (hkneg : (negRises T).card ≤ 1) :
    ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      ∑ σ : ResOrder m, nonNbrDeficit T σ := by
  classical
  have hm := T.hm
  have hsum1 := card_belowT1_add_aboveT1 T
  have hsum2 := card_belowT2_add_aboveT2 T
  have hB1_sub_B2 : belowT1 T ⊆ belowT2 T := fun i hi => by
    simp only [belowT1, belowT2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
  obtain ⟨r₁, hr1_eq⟩ := Finset.card_eq_one.mp ha1
  have hr1_B1 : r₁ ∈ belowT1 T := by rw [hr1_eq]; simp
  have hr1_B2 : r₁ ∈ belowT2 T := hB1_sub_B2 hr1_B1
  have hM_card : (belowT2 T \ belowT1 T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hB1_sub_B2, ha2, ha1]
  obtain ⟨r₂, hr2_eq⟩ := Finset.card_eq_one.mp hM_card
  have hr2_mem : r₂ ∈ belowT2 T \ belowT1 T := by rw [hr2_eq]; simp
  have hr2_B2 : r₂ ∈ belowT2 T := (Finset.mem_sdiff.mp hr2_mem).1
  have hr2_notB1 : r₂ ∉ belowT1 T := (Finset.mem_sdiff.mp hr2_mem).2
  have hr12_ne : r₁ ≠ r₂ := fun h => hr2_notB1 (h ▸ hr1_B1)
  have hr2_pos : 0 < (T.s.steps (T.riseIdx r₂)).1 := by
    by_contra hnot
    have hlt : (T.s.steps (T.riseIdx r₂)).1 < 0 :=
      lt_of_le_of_ne (le_of_not_gt hnot) (rise_x_ne_zero T r₂)
    have hr2_neg : r₂ ∈ negRises T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hr1_neg : r₁ ∈ negRises T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rise_slope_neg_iff T r₁).mp ?_⟩
      have h1 := (Finset.mem_filter.mp hr1_B1).2
      have h2 := lt_of_le_of_ne (le_of_not_gt (by
        simp only [belowT1, Finset.mem_filter, Finset.mem_univ, true_and] at hr2_notB1
        exact hr2_notB1)) (Ne.symm (slope_rise_ne_t1 T r₂))
      have h3 := (rise_slope_neg_iff T r₂).mpr hlt
      linarith
    have hsub : ({r₁, r₂} : Finset (Fin m)) ⊆ negRises T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hr1_neg
      · exact hr2_neg
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hr12_ne]), Finset.card_singleton] at hc
    omega
  have hA2_card : (aboveT2 T).card = m - 2 := by omega
  have hdisj_A2_B2 : ∀ x ∈ aboveT2 T, x ∉ belowT2 T := fun x hx hb => by
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hb).2; linarith
  -- Build `Q₁`: `(i₁, i₂, r₂, b)` and `(i₁, i₂, b, r₂)` (`b ∈ aboveT2`, `i₁ ≠ i₂ ∈ aboveT2 \ {b}`).
  let Q₁a : Finset (Fin m × Fin m × Fin m × Fin m) :=
    (aboveT2 T).biUnion fun b =>
      ((((aboveT2 T).erase b) ×ˢ ((aboveT2 T).erase b)).filter fun p => p.1 ≠ p.2).image
        fun p => (p.1, p.2, r₂, b)
  let Q₁b : Finset (Fin m × Fin m × Fin m × Fin m) :=
    (aboveT2 T).biUnion fun b =>
      ((((aboveT2 T).erase b) ×ˢ ((aboveT2 T).erase b)).filter fun p => p.1 ≠ p.2).image
        fun p => (p.1, p.2, b, r₂)
  let Q₁ := Q₁a ∪ Q₁b
  have hQ1a_card : Q₁a.card = (m - 2) * ((m - 3) * (m - 4)) := by
    rw [Finset.card_biUnion]
    · trans ∑ _b ∈ aboveT2 T, ((m - 3) * (m - 4))
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => by
            rcases Prod.mk.inj h with ⟨h1, h⟩; rcases Prod.mk.inj h with ⟨h2, _⟩
            exact Prod.ext h1 h2),
          card_distinct_pairs, Finset.card_erase_of_mem hb, hA2_card]; rfl
      · simp [hA2_card]
    · intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      simp only [Prod.mk.injEq] at h; exact hne h.2.2.2.symm
  have hQ1b_card : Q₁b.card = (m - 2) * ((m - 3) * (m - 4)) := by
    rw [Finset.card_biUnion]
    · trans ∑ _b ∈ aboveT2 T, ((m - 3) * (m - 4))
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => by
            rcases Prod.mk.inj h with ⟨h1, h⟩; rcases Prod.mk.inj h with ⟨h2, _⟩
            exact Prod.ext h1 h2),
          card_distinct_pairs, Finset.card_erase_of_mem hb, hA2_card]; rfl
      · simp [hA2_card]
    · intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      simp only [Prod.mk.injEq] at h; exact hne h.2.2.1.symm
  have hdisj_ab : Disjoint Q₁a Q₁b := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Q₁a, Q₁b, Finset.mem_biUnion, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨b, hb, _, _, h⟩
    simp only [Prod.mk.injEq] at h; exact hdisj_A2_B2 b hb (h.2.2.1 ▸ hr2_B2)
  have hQ1_card : Q₁.card = 2 * ((m - 2) * ((m - 3) * (m - 4))) := by
    rw [Finset.card_union_of_disjoint hdisj_ab, hQ1a_card, hQ1b_card]; ring
  have hdisj_dc_Q1 : Disjoint (dcQuads T) Q₁ := by
    rw [Finset.disjoint_left]; intro q hdc hq1
    have hf := (Finset.mem_filter.mp hdc).2
    simp only [Q₁, Q₁a, Q₁b, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hq1
    rcases hq1 with ⟨_, _, p, hp, rfl⟩ | ⟨_, _, p, hp, rfl⟩
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.1).2 (hB1_sub_B2 h)
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.2).2 (hB1_sub_B2 h)
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.1).2 (hB1_sub_B2 h)
      · exact hdisj_A2_B2 _ (Finset.mem_erase.mp hp'.2).2 (hB1_sub_B2 h)
  have hdist_Q1 : ∀ q ∈ Q₁, IsDistinctQuad q := by
    intro q hq
    simp only [Q₁, Q₁a, Q₁b, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hq
    rcases hq with ⟨b, hb, p, hp, rfl⟩ | ⟨b, hb, p, hp, rfl⟩
    · have hne := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have h1 := Finset.mem_erase.mp hp'.1; have h2 := Finset.mem_erase.mp hp'.2
      exact ⟨hne, fun h => hdisj_A2_B2 _ h1.2 (h ▸ hr2_B2), h1.1,
        fun h => by dsimp only at h; exact hdisj_A2_B2 _ h2.2 (h ▸ hr2_B2), h2.1,
        fun h => by dsimp only at h; exact hdisj_A2_B2 _ hb (h ▸ hr2_B2)⟩
    · have hne := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have h1 := Finset.mem_erase.mp hp'.1; have h2 := Finset.mem_erase.mp hp'.2
      exact ⟨hne, h1.1, fun h => hdisj_A2_B2 _ h1.2 (h ▸ hr2_B2),
        h2.1, fun h => by dsimp only at h; exact hdisj_A2_B2 _ h2.2 (h ▸ hr2_B2),
        fun h => by dsimp only at h; exact hdisj_A2_B2 _ hb (h ▸ hr2_B2)⟩
  have hdef := sum_nonNbrDeficit_ge_two_tier T (dcQuads T) Q₁ hdisj_dc_Q1
    (fun q hq => (Finset.mem_filter.mp hq).2.1) hdist_Q1
    (fun σ p hp hq => by
      have hf := (Finset.mem_filter.mp hq).2
      exact nonNbr_zero_of_double_cross T σ p hp hf.2.1 hf.2.2)
    (fun σ p hp hq => by
      simp only [Q₁, Q₁a, Q₁b, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hq
      rcases hq with ⟨b, hb, _, _, heq⟩ | ⟨b, hb, _, _, heq⟩
      · rcases Prod.mk.inj heq with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩
        rcases Prod.mk.inj h with ⟨h3, h4⟩
        exact nonNbr_le_one_of_t2_cross_pos T σ p hp
          (Or.inl ⟨h3 ▸ hr2_B2, h4 ▸ hb, h3 ▸ hr2_pos⟩)
      · rcases Prod.mk.inj heq with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩
        rcases Prod.mk.inj h with ⟨h3, h4⟩
        exact nonNbr_le_one_of_t2_cross_pos T σ p hp
          (Or.inr ⟨h3 ▸ hb, h4 ▸ hr2_B2, h4 ▸ hr2_pos⟩))
  have hTypeII := sum_typeII_le_of_a1_eq_one T h12 ha1
  have hq := dcQuads_card_ge T h12
  rw [ha1, ha2, hA2_card, show (aboveT1 T).card = m - 1 by omega] at hq
  have hq' : 4 * (m - 2) * (m - 3) ≤ (dcQuads T).card := by
    have h1 : m - 1 - 2 = m - 3 := by omega
    simpa [h1] using hq
  have hfac1 : (m - 1).factorial = (m - 1) * (m - 2) * (m - 3).factorial := by
    have h1 : m - 1 = (m - 2) + 1 := by omega
    have h2 : m - 2 = (m - 3) + 1 := by omega
    rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2, mul_assoc]
  have hfac2 : (m - 2).factorial = (m - 2) * (m - 3).factorial := by
    have h2 : m - 2 = (m - 3) + 1 := by omega
    rw [h2, Nat.factorial_succ, ← h2]
  have hineq : 4 * (m - 1) * (m - 2) + 4 * (m - 2) * (m - 2) ≤
      2 * (4 * (m - 2) * (m - 3)) + 2 * ((m - 2) * ((m - 3) * (m - 4))) := by
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega, show 4 ≤ m by omega]
    have h6 : ((m : ℤ) - 3) * (m - 4) ≥ 6 := by nlinarith
    have hmul : ((m : ℤ) - 2) * (((m : ℤ) - 3) * (m - 4)) ≥ ((m : ℤ) - 2) * 6 :=
      mul_le_mul_of_nonneg_left h6 (by omega)
    nlinarith
  calc ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ)
      ≤ 4 * (m - 1).factorial + 4 * (aboveT2 T).card * (m - 2).factorial := hTypeII
    _ = (4 * (m - 1) * (m - 2) + 4 * (m - 2) * (m - 2)) * (m - 3).factorial := by
        rw [hA2_card, hfac1, hfac2]; ring
    _ ≤ (2 * (dcQuads T).card + Q₁.card) * (m - 3).factorial := by
        apply Nat.mul_le_mul_right; rw [hQ1_card]; linarith
    _ ≤ ∑ σ : ResOrder m, nonNbrDeficit T σ := hdef

/-! ### Regime 3b, Case C (`a₁ = 1, a₂ = 2, (negRises T).card = 2`) & Final WLOG Assembly -/

/-- Cyclic arc `[a, b)` of rise positions in `Fin m`. -/
def cycArc {m : ℕ} (a b : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j =>
    if a.val ≤ b.val then a.val ≤ j.val ∧ j.val < b.val
    else a.val ≤ j.val ∨ j.val < b.val

/-- Sum of rise `x`-coordinates over `cycArc a b`. -/
noncomputable def cycRiseX {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (a b : Fin m) : ℝ :=
  ∑ j ∈ cycArc a b, (T.s.steps (T.riseIdx (σ.val j))).1

lemma cycArc_disjoint {m : ℕ} (a b : Fin m) : Disjoint (cycArc a b) (cycArc b a) := by
  rw [Finset.disjoint_left]; intro j h1 h2
  simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  split_ifs at h1 h2 <;> omega

lemma cycArc_union {m : ℕ} (a b : Fin m) (hne : a ≠ b) :
    cycArc a b ∪ cycArc b a = Finset.univ := by
  have hval : a.val ≠ b.val := Fin.val_ne_of_ne hne
  ext j
  simp only [cycArc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  split_ifs <;> omega

/-- Total rise `x`-sum across all `m` rises equals `-(t₁.1 + t₂.1)`. -/
lemma sum_rise_x_eq_neg_drops {m : ℕ} [NeZero m] (T : NormIndDrop m) (σ : ResOrder m) :
    ∑ j : Fin m, (T.s.steps (T.riseIdx (σ.val j))).1 =
      -(T.s.steps T.t1Idx).1 - (T.s.steps T.t2Idx).1 := by
  have h0 := congrArg Prod.fst T.s.sum_eq_zero
  simp only [Prod.fst_sum, Prod.fst_zero] at h0
  have hperm : ∑ j : Fin m, (T.s.steps (T.riseIdx (σ.val j))).1 =
      ∑ i : Fin m, (T.s.steps (T.riseIdx i)).1 :=
    Fintype.sum_bijective σ.val σ.val.bijective _ _ fun _ => rfl
  rw [hperm]
  have hsplit : ∑ k : Fin (m + 3), (T.s.steps k).1 =
      (T.s.steps T.uIdx).1 + (T.s.steps T.t1Idx).1 + (T.s.steps T.t2Idx).1 +
      ∑ i : Fin m, (T.s.steps (T.riseIdx i)).1 := by
    have hfin : (Finset.univ : Finset (Fin (m + 3))) =
        {T.uIdx, T.t1Idx, T.t2Idx} ∪ (Finset.univ : Finset (Fin m)).image T.riseIdx := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, true_and, true_iff]
      by_cases h0' : k.val = 0
      · exact Or.inl (Or.inl (Fin.ext (by simp [NormIndDrop.uIdx, h0'])))
      · by_cases h1' : k.val = 1
        · exact Or.inl (Or.inr (Or.inl (Fin.ext (by simp [NormIndDrop.t1Idx, h1']))))
        · by_cases h2' : k.val = 2
          · exact Or.inl (Or.inr (Or.inr (Fin.ext (by simp [NormIndDrop.t2Idx, h2']))))
          · refine Or.inr ⟨⟨k.val - 3, by omega⟩, Fin.ext ?_⟩
            simp only [NormIndDrop.riseIdx]; omega
    have hdisj : Disjoint ({T.uIdx, T.t1Idx, T.t2Idx} : Finset (Fin (m + 3)))
        ((Finset.univ : Finset (Fin m)).image T.riseIdx) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at h1 h2
      rcases h2 with ⟨i, rfl⟩
      rcases h1 with h | h | h
      · have hv := congrArg Fin.val h; simp [NormIndDrop.riseIdx, NormIndDrop.uIdx] at hv
      · have hv := congrArg Fin.val h; simp [NormIndDrop.riseIdx, NormIndDrop.t1Idx] at hv; omega
      · have hv := congrArg Fin.val h; simp [NormIndDrop.riseIdx, NormIndDrop.t2Idx] at hv; omega
    rw [hfin, Finset.sum_union hdisj,
      Finset.sum_insert (by simp [NormIndDrop.uIdx, NormIndDrop.t1Idx, NormIndDrop.t2Idx,
        Fin.ext_iff]),
      Finset.sum_insert (by simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff]),
      Finset.sum_singleton,
      Finset.sum_image (fun i j _ _ h => Fin.ext (by
        have hv := congrArg Fin.val h; simp [NormIndDrop.riseIdx] at hv; omega))]
    ring
  have hux : (T.s.steps T.uIdx).1 = 0 := T.hu_x
  linarith

lemma cycRiseX_add_symm {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (a b : Fin m) (hne : a ≠ b) :
    cycRiseX T σ a b + cycRiseX T σ b a =
      -(T.s.steps T.t1Idx).1 - (T.s.steps T.t2Idx).1 := by
  unfold cycRiseX
  rw [← Finset.sum_union (cycArc_disjoint a b), cycArc_union a b hne]
  exact sum_rise_x_eq_neg_drops T σ

/-- Index in `resCycle σ pl` where rise `σ.val i` starts. -/
def riseStart {m : ℕ} (pl : Placement m) (i : Fin m) : ℕ :=
  (((List.finRange m).take i.val).flatMap fun j => (0 : ℕ) :: (gapRun pl j).map fun _ => 0).length

/-- Exact `x`-coordinate of `liftVert T σ pl (riseStart pl i)` as a prefix sum over `j < i`. -/
lemma liftVert_riseStart_x {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (i : Fin m) :
    (liftVert T σ pl (riseStart pl i : ℤ)).1 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val),
        ((T.s.steps (T.riseIdx (σ.val j))).1 +
          ((gapRun pl j).map fun idx => (T.s.steps idx).1).sum) := by
  have hgen : ∀ k : ℕ, k ≤ m →
      let pref := ((List.finRange m).take k).flatMap fun j => T.riseIdx (σ.val j) :: gapRun pl j
      (liftVert T σ pl (pref.length : ℤ)).1 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k),
          ((T.s.steps (T.riseIdx (σ.val j))).1 +
            ((gapRun pl j).map fun idx => (T.s.steps idx).1).sum) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.cast_zero]
      have h0 : liftVert T σ pl 0 = (0, 0) := by
        unfold liftVert cycVert
        have hm0 : modFin m 0 = ⟨0, by omega⟩ := by
          apply Fin.ext; change (0 % ((m + 2 : ℕ) : ℤ)).toNat = 0; simp
        rw [hm0]; simp
      rw [h0]
      symm; apply Finset.sum_eq_zero; intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
    | succ k ih =>
      have hklt : k < m := by omega
      have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hklt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hklt])]; simp
      dsimp only
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append]
      set pref := ((List.finRange m).take k).flatMap fun j => T.riseIdx (σ.val j) :: gapRun pl j
      set seg := T.riseIdx (σ.val ⟨k, hklt⟩) :: gapRun pl ⟨k, hklt⟩
      have hres_eq : resCycle σ pl =
          pref ++ seg ++ ((List.finRange m).drop (k + 1)).flatMap
            (fun j => T.riseIdx (σ.val j) :: gapRun pl j) := by
        have hfull : List.finRange m =
            (List.finRange m).take (k + 1) ++ (List.finRange m).drop (k + 1) :=
          (List.take_append_drop (k + 1) (List.finRange m)).symm
        change (List.finRange m).flatMap (fun j => T.riseIdx (σ.val j) :: gapRun pl j) = _
        conv_lhs => rw [hfull]
        rw [List.flatMap_append, htake, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
      have hlen_le : pref.length + seg.length ≤ (resCycle σ pl).length := by
        rw [hres_eq, List.length_append, List.length_append]; omega
      have hpref_sub : ∀ (r : ℕ) (hr : r < seg.length),
          (resCycle σ pl)[pref.length + r]'(by omega) = seg[r] := by
        intro r hr
        simp only [hres_eq]
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        simp
      have hwalk : ∀ r : ℕ, r ≤ seg.length →
          (liftVert T σ pl ((pref.length + r : ℕ) : ℤ)).1 =
            (liftVert T σ pl (pref.length : ℤ)).1 +
            ((seg.take r).map fun idx => (T.s.steps idx).1).sum := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ihr =>
          have hstep := liftVert_succ T σ pl ((pref.length + r : ℕ) : ℤ)
          have hx := congrArg Prod.fst hstep; simp only [Prod.fst_add] at hx
          have hlen : (resCycle σ pl).length = m + 2 := resCycle_length σ pl
          have hmod : modFin m ((pref.length + r : ℕ) : ℤ) =
              ⟨pref.length + r, by omega⟩ := by
            apply Fin.ext
            change (((pref.length + r : ℕ) : ℤ) % ((m + 2 : ℕ) : ℤ)).toNat = pref.length + r
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
          have hres_r : resStep T σ pl (modFin m ((pref.length + r : ℕ) : ℤ)) =
              T.s.steps (seg[r]'(by omega)) := by
            unfold resStep; rw [hmod]; congr 1
            exact hpref_sub r (by omega)
          rw [hres_r] at hx
          rw [show ((pref.length + (r + 1) : ℕ) : ℤ) = ((pref.length + r : ℕ) : ℤ) + 1 by
            push_cast; ring, hx, ihr (by omega), List.take_add_one,
            List.getElem?_eq_getElem (by omega), Option.toList_some, List.map_append,
            List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          ring
      have hfull_seg := hwalk seg.length le_rfl
      rw [List.take_length] at hfull_seg
      rw [hfull_seg, ih (by omega)]
      have hfilt : Finset.univ.filter (fun j : Fin m => j.val < k + 1) =
          insert ⟨k, hklt⟩ (Finset.univ.filter (fun j : Fin m => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]
      simp only [seg, List.map_cons, List.sum_cons]; ring
  have hlen_eq : riseStart pl i =
      (((List.finRange m).take i.val).flatMap fun j =>
        T.riseIdx (σ.val j) :: gapRun pl j).length := by
    unfold riseStart
    induction ((List.finRange m).take i.val) with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.length_append]
  rw [hlen_eq]
  exact hgen i.val i.isLt.le

/-- Exact `x`-displacement from `riseStart pl a` to `riseStart pl b` for ANY `pl : Placement m`! -/
lemma liftVert_x_diff_riseStart {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (a b : Fin m) :
    (liftVert T σ pl (riseStart pl b : ℤ)).1 - (liftVert T σ pl (riseStart pl a : ℤ)).1 =
      cycRiseX T σ a b +
        ∑ j ∈ cycArc a b, ((gapRun pl j).map fun idx => (T.s.steps idx).1).sum := by
  rw [liftVert_riseStart_x, liftVert_riseStart_x]
  let f : Fin m → ℝ := fun j =>
    (T.s.steps (T.riseIdx (σ.val j))).1 + ((gapRun pl j).map fun idx => (T.s.steps idx).1).sum
  change ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < b.val), f j -
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < a.val), f j =
      cycRiseX T σ a b + ∑ j ∈ cycArc a b, ((gapRun pl j).map fun idx => (T.s.steps idx).1).sum
  have hrhs : cycRiseX T σ a b +
      ∑ j ∈ cycArc a b, ((gapRun pl j).map fun idx => (T.s.steps idx).1).sum =
      ∑ j ∈ cycArc a b, f j := by
    unfold cycRiseX; rw [← Finset.sum_add_distrib]
  rw [hrhs]
  by_cases hab : a.val ≤ b.val
  · have hfilt : Finset.univ.filter (fun j : Fin m => j.val < b.val) =
        Finset.univ.filter (fun j : Fin m => j.val < a.val) ∪ cycArc a b := by
      ext j; simp only [cycArc, hab, ↓reduceIte, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.val < a.val)) (cycArc a b) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [cycArc, hab, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hfilt, Finset.sum_union hdisj]; ring
  · have htot : ∑ j : Fin m, f j = 0 := by
      simp only [f, Finset.sum_add_distrib, sum_rise_x_eq_neg_drops]
      have hgap : ∑ j : Fin m, ((gapRun pl j).map fun idx => (T.s.steps idx).1).sum =
          (T.s.steps T.t1Idx).1 + (T.s.steps T.t2Idx).1 := by
        cases pl with
        | dist g₁ g₂ hne =>
          have hpt : ∀ j : Fin m,
              ((gapRun (.dist g₁ g₂ hne) j).map fun idx => (T.s.steps idx).1).sum =
              (if j = g₁ then (T.s.steps T.t1Idx).1 else 0) +
              (if j = g₂ then (T.s.steps T.t2Idx).1 else 0) := fun j => by
            unfold gapRun; by_cases h1 : j = g₁ <;> by_cases h2 : j = g₂
            · exact absurd (h1.symm.trans h2) hne
            · simp [h1, hne, NormIndDrop.t1Idx]
            · simp [h2, Ne.symm hne, NormIndDrop.t2Idx]
            · simp [h1, h2]
          simp [hpt, Finset.sum_add_distrib]
        | tog12 g =>
          have hpt : ∀ j : Fin m,
              ((gapRun (.tog12 g) j).map fun idx => (T.s.steps idx).1).sum =
              if j = g then (T.s.steps T.t1Idx).1 + (T.s.steps T.t2Idx).1 else 0 := fun j => by
            unfold gapRun; by_cases h : j = g <;> simp [h, NormIndDrop.t1Idx, NormIndDrop.t2Idx]
          simp [hpt]
        | tog21 g =>
          have hpt : ∀ j : Fin m,
              ((gapRun (.tog21 g) j).map fun idx => (T.s.steps idx).1).sum =
              if j = g then (T.s.steps T.t1Idx).1 + (T.s.steps T.t2Idx).1 else 0 := fun j => by
            unfold gapRun; by_cases h : j = g <;>
              simp [h, NormIndDrop.t1Idx, NormIndDrop.t2Idx, add_comm]
          simp [hpt]
      linarith
    have hcomp : Finset.univ =
        cycArc a b ∪ Finset.univ.filter (fun j : Fin m => b.val ≤ j.val ∧ j.val < a.val) := by
      ext j; simp only [cycArc, hab, ↓reduceIte, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, true_iff]; omega
    have hd1 : Disjoint (cycArc a b)
        (Finset.univ.filter (fun j : Fin m => b.val ≤ j.val ∧ j.val < a.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [cycArc, hab, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hsplit_a : Finset.univ.filter (fun j : Fin m => j.val < a.val) =
        Finset.univ.filter (fun j : Fin m => j.val < b.val) ∪
        Finset.univ.filter (fun j : Fin m => b.val ≤ j.val ∧ j.val < a.val) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hd2 : Disjoint (Finset.univ.filter (fun j : Fin m => j.val < b.val))
        (Finset.univ.filter (fun j : Fin m => b.val ≤ j.val ∧ j.val < a.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hsum_univ : ∑ j ∈ cycArc a b, f j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => b.val ≤ j.val ∧ j.val < a.val), f j = 0 := by
      rw [← Finset.sum_union hd1, ← hcomp]; exact htot
    rw [hsplit_a, Finset.sum_union hd2]; linarith

/-- Explicit formula for `riseStart (togPl g ord) i`. -/
lemma riseStart_togPl {m : ℕ} (g i : Fin m) (ord : Bool) :
    riseStart (togPl g ord) i = if i.val ≤ g.val then i.val else i.val + 2 := by
  have hgen : ∀ k : ℕ, k ≤ m →
      (((List.finRange m).take k).flatMap fun j =>
        (0 : ℕ) :: (gapRun (togPl g ord) j).map fun _ => 0).length =
      if k ≤ g.val then k else k + 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < m := by omega
      have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hklt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hklt])]; simp
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_cons, List.length_map, ih (by omega)]
      have hgl : (gapRun (togPl g ord) ⟨k, hklt⟩).length = if k = g.val then 2 else 0 := by
        unfold togPl gapRun
        by_cases h : (⟨k, hklt⟩ : Fin m) = g
        · have hv : k = g.val := congrArg Fin.val h
          cases ord <;> simp [hv]
        · have hv : k ≠ g.val := fun he => h (Fin.ext he)
          cases ord <;> simp [h, hv]
      rw [hgl]; split_ifs <;> omega
  exact hgen i.val i.isLt.le

/-- Explicit formula for `riseStart (.dist g₁ g₂ hne) i`. -/
lemma riseStart_dist {m : ℕ} (g₁ g₂ i : Fin m) (hne : g₁ ≠ g₂) :
    riseStart (.dist g₁ g₂ hne) i =
      i.val + (if g₁.val < i.val then 1 else 0) + (if g₂.val < i.val then 1 else 0) := by
  have hgen : ∀ k : ℕ, k ≤ m →
      (((List.finRange m).take k).flatMap fun j =>
        (0 : ℕ) :: (gapRun (.dist g₁ g₂ hne) j).map fun _ => 0).length =
      k + (if g₁.val < k then 1 else 0) + (if g₂.val < k then 1 else 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < m := by omega
      have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hklt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hklt])]; simp
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_cons, List.length_map, ih (by omega)]
      have hgl : (gapRun (.dist g₁ g₂ hne) ⟨k, hklt⟩).length =
          (if k = g₁.val then 1 else 0) + (if k = g₂.val then 1 else 0) := by
        unfold gapRun
        by_cases h1 : (⟨k, hklt⟩ : Fin m) = g₁ <;> by_cases h2 : (⟨k, hklt⟩ : Fin m) = g₂
        · exact absurd (h1.symm.trans h2) hne
        · have hv1 : k = g₁.val := congrArg Fin.val h1
          simp [hv1, hne, Fin.val_ne_of_ne hne]
        · have hv2 : k = g₂.val := congrArg Fin.val h2
          simp [hv2, Ne.symm hne, Fin.val_ne_of_ne (Ne.symm hne)]
        · have hv1 : k ≠ g₁.val := fun he => h1 (Fin.ext he)
          have hv2 : k ≠ g₂.val := fun he => h2 (Fin.ext he)
          simp [h1, h2, hv1, hv2]
      rw [hgl]; split_ifs <;> omega
  exact hgen i.val i.isLt.le

/-- Helper: `(prevGap g).val` formula. -/
lemma prevGap_val {m : ℕ} [NeZero m] (g : Fin m) :
    (prevGap g).val = if g.val = 0 then m - 1 else g.val - 1 := by
  unfold prevGap
  by_cases h0 : g.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [show g.val + m - 1 = (g.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- Helper: `(nextGap g).val` formula. -/
lemma nextGap_val {m : ℕ} [NeZero m] (g : Fin m) :
    (nextGap g).val = if g.val + 1 = m then 0 else g.val + 1 := by
  unfold nextGap
  by_cases h : g.val + 1 = m
  · simp [h]
  · simp [h, Nat.mod_eq_of_lt (by omega : g.val + 1 < m)]

/-- Helper 1 for Case C plunge: from `IsTogTypeIILeft T σ (prevGap g_r1) true`, deduce
`0 < cycRiseX T σ g_r2 g_r1` directly via `hII_L.1` on `remoteU`! -/
lemma plunge_cycRiseX_y_pos {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g_r1 g_r2 : Fin m)
    (hne12 : g_r1 ≠ g_r2) (hne_prev : g_r2 ≠ prevGap g_r1) (hne_next : g_r2 ≠ nextGap g_r1)
    (hII_L : IsTogTypeIILeft T σ (prevGap g_r1) true) :
    0 < cycRiseX T σ g_r2 g_r1 := by
  have hm := T.hm
  set gL : Fin m := prevGap g_r1
  have hgL_val := prevGap_val g_r1
  have hng1_val := nextGap_val g_r1
  have hrs_r2 := riseStart_togPl gL g_r2 true
  let d : ℕ :=
    if gL.val + 1 ≤ riseStart (togPl gL true) g_r2 then
      riseStart (togPl gL true) g_r2 - (gL.val + 1)
    else
      riseStart (togPl gL true) g_r2 + (m + 2) - (gL.val + 1)
  have hd_bounds : 4 ≤ d ∧ d ≤ m := by
    dsimp only [d]; rw [hrs_r2]
    have h1 : g_r2.val ≠ g_r1.val := Fin.val_ne_of_ne (Ne.symm hne12)
    have h2 : g_r2.val ≠ gL.val := Fin.val_ne_of_ne hne_prev
    have h3 : g_r2.val ≠ (nextGap g_r1).val := Fin.val_ne_of_ne hne_next
    rw [hng1_val] at h3
    split_ifs at hgL_val h3 ⊢ <;> omega
  let u : Fin (m + 2) := modFin m (togP gL + (d : ℤ))
  have hu_mem : u ∈ remoteU gL :=
    Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr hd_bounds, rfl⟩
  have hlt := (hII_L.1 u hu_mem).1
  have hu_val : u.val = riseStart (togPl gL true) g_r2 := by
    have hs_lt : riseStart (togPl gL true) g_r2 < m + 2 := by rw [hrs_r2]; split_ifs <;> omega
    change ((togP gL + (d : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = _
    unfold togP; dsimp only [d]
    split_ifs with h
    · rw [show (gL.val : ℤ) + 1 + ((riseStart (togPl gL true) g_r2 - (gL.val + 1) : ℕ) : ℤ) =
          (riseStart (togPl gL true) g_r2 : ℤ) by omega,
        Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
    · rw [show (gL.val : ℤ) + 1 +
            ((riseStart (togPl gL true) g_r2 + (m + 2) - (gL.val + 1) : ℕ) : ℤ) =
          (riseStart (togPl gL true) g_r2 : ℤ) + ((m + 2 : ℕ) : ℤ) by omega,
        Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
  have hx_v0 : (liftVert T σ (togPl gL true) (riseStart (togPl gL true) g_r1 : ℤ)).1 -
      (liftVert T σ (togPl gL true) (togP gL)).1 =
      (T.s.steps T.t1Idx).1 + (T.s.steps T.t2Idx).1 := by
    obtain ⟨_, hf2, hf3, _⟩ := togPl_flank_steps T σ gL true
    simp only [↓reduceIte] at hf2 hf3
    have h2steps := liftVert_add_nat T σ (togPl gL true) (togP gL) 2
    have hx2 := congrArg Prod.fst h2steps
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Prod.fst_sub, Prod.fst_add, Nat.cast_zero, add_zero, Nat.cast_one] at hx2
    rw [hf2, hf3] at hx2
    rw [riseStart_togPl]
    by_cases h0 : g_r1.val = 0
    · simp only [h0, ↓reduceIte] at hgL_val
      simp only [h0, Nat.zero_le, ↓reduceIte, Nat.cast_zero]
      have hper : togP gL + (2 : ℕ) = (0 : ℤ) + ((m + 2 : ℕ) : ℤ) := by
        unfold togP; rw [hgL_val]; omega
      rw [hper, liftVert_add_period] at hx2; simp only [Prod.fst_add] at hx2
      linarith
    · simp only [h0, ↓reduceIte] at hgL_val
      have hgt : ¬ g_r1.val ≤ gL.val := by omega
      simp only [hgt, ↓reduceIte]
      have heq : ((g_r1.val + 2 : ℕ) : ℤ) = togP gL + (2 : ℕ) := by
        unfold togP; rw [hgL_val]; omega
      rw [heq]; linarith
  have hdiff := liftVert_x_diff_riseStart T σ (togPl gL true) g_r1 g_r2
  have hgL_not_arc : gL ∉ cycArc g_r1 g_r2 := by
    intro hmem
    simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have h1 : g_r1.val ≠ g_r2.val := Fin.val_ne_of_ne hne12
    have h2 : g_r2.val ≠ gL.val := Fin.val_ne_of_ne hne_prev
    split_ifs at hgL_val hmem <;> omega
  have hgap0 : ∑ j ∈ cycArc g_r1 g_r2,
      ((gapRun (togPl gL true) j).map fun idx => (T.s.steps idx).1).sum = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hne : j ≠ gL := fun h => hgL_not_arc (h ▸ hj)
    simp [togPl, gapRun, hne]
  rw [hgap0, add_zero] at hdiff
  have htot := cycRiseX_add_symm T σ g_r1 g_r2 hne12
  rw [hu_val] at hlt
  linarith

/-- Helper 2 for Case C plunge: from `IsTogTypeIILeft T.reflectX σ g_r1 false`, deduce
`0 < cycRiseX T σ (nextGap g_r1) (nextGap g_r2)` directly via `hII_R.1` on `remoteU`! -/
lemma plunge_cycRiseX_x_pos {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g_r1 g_r2 : Fin m)
    (hne12 : g_r1 ≠ g_r2) (hne_prev : g_r2 ≠ prevGap g_r1) (hne_next : g_r2 ≠ nextGap g_r1)
    (hII_R : IsTogTypeIILeft T.reflectX σ g_r1 false) :
    0 < cycRiseX T σ (nextGap g_r1) (nextGap g_r2) := by
  have hm := T.hm
  have hng1_val := nextGap_val g_r1
  have hng2_val := nextGap_val g_r2
  have hpg1_val := prevGap_val g_r1
  have hrs1 := riseStart_togPl g_r1 (nextGap g_r1) false
  have hrs2 := riseStart_togPl g_r1 (nextGap g_r2) false
  let d : ℕ :=
    if g_r1.val + 1 ≤ riseStart (togPl g_r1 false) (nextGap g_r2) then
      riseStart (togPl g_r1 false) (nextGap g_r2) - (g_r1.val + 1)
    else
      riseStart (togPl g_r1 false) (nextGap g_r2) + (m + 2) - (g_r1.val + 1)
  have hd_bounds : 4 ≤ d ∧ d ≤ m := by
    dsimp only [d]; rw [hrs2]
    have h1 : g_r2.val ≠ g_r1.val := Fin.val_ne_of_ne (Ne.symm hne12)
    have h2 : g_r2.val ≠ (prevGap g_r1).val := Fin.val_ne_of_ne hne_prev
    have h3 : g_r2.val ≠ (nextGap g_r1).val := Fin.val_ne_of_ne hne_next
    rw [hpg1_val] at h2; rw [hng1_val] at h3
    split_ifs at h2 h3 hng2_val ⊢ <;> omega
  let u : Fin (m + 2) := modFin m (togP g_r1 + (d : ℤ))
  have hu_mem : u ∈ remoteU g_r1 :=
    Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr hd_bounds, rfl⟩
  have hlt := (hII_R.1 u hu_mem).2
  rw [reflectX_liftVert, reflectX_liftVert] at hlt
  have hgt : (liftVert T σ (togPl g_r1 false) (togP g_r1 + 2)).1 <
      (liftVert T σ (togPl g_r1 false) (u.val : ℤ)).1 := by linarith
  have hu_val : u.val = riseStart (togPl g_r1 false) (nextGap g_r2) := by
    have hs_lt : riseStart (togPl g_r1 false) (nextGap g_r2) < m + 2 := by
      rw [hrs2]; split_ifs <;> omega
    change ((togP g_r1 + (d : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = _
    unfold togP; dsimp only [d]
    split_ifs with h
    · rw [show (g_r1.val : ℤ) + 1 +
            ((riseStart (togPl g_r1 false) (nextGap g_r2) - (g_r1.val + 1) : ℕ) : ℤ) =
          (riseStart (togPl g_r1 false) (nextGap g_r2) : ℤ) by omega,
        Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
    · rw [show (g_r1.val : ℤ) + 1 +
            ((riseStart (togPl g_r1 false) (nextGap g_r2) + (m + 2) - (g_r1.val + 1) : ℕ) : ℤ) =
          (riseStart (togPl g_r1 false) (nextGap g_r2) : ℤ) + ((m + 2 : ℕ) : ℤ) by omega,
        Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
  have hv3_x : (liftVert T σ (togPl g_r1 false) (togP g_r1 + 2)).1 =
      (liftVert T σ (togPl g_r1 false) (riseStart (togPl g_r1 false) (nextGap g_r1) : ℤ)).1 := by
    rw [hrs1]
    by_cases hgm : g_r1.val + 1 = m
    · simp only [hgm, ↓reduceIte] at hng1_val
      rw [hng1_val]; simp only [Nat.zero_le, ↓reduceIte, Nat.cast_zero]
      have hper : togP g_r1 + 2 = (0 : ℤ) + ((m + 2 : ℕ) : ℤ) := by unfold togP; omega
      rw [hper, liftVert_add_period]; simp
    · simp only [hgm, ↓reduceIte] at hng1_val
      rw [hng1_val]; simp only [show ¬ g_r1.val + 1 ≤ g_r1.val by omega, ↓reduceIte]
      congr 2
  have hdiff := liftVert_x_diff_riseStart T σ (togPl g_r1 false) (nextGap g_r1) (nextGap g_r2)
  have hgR_not_arc : g_r1 ∉ cycArc (nextGap g_r1) (nextGap g_r2) := by
    intro hmem
    simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have h1 : g_r2.val ≠ g_r1.val := Fin.val_ne_of_ne (Ne.symm hne12)
    rw [hng1_val, hng2_val] at hmem
    split_ifs at hmem <;> omega
  have hgap0 : ∑ j ∈ cycArc (nextGap g_r1) (nextGap g_r2),
      ((gapRun (togPl g_r1 false) j).map fun idx => (T.s.steps idx).1).sum = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hne : j ≠ g_r1 := fun h => hgR_not_arc (h ▸ hj)
    simp [togPl, gapRun, hne]
  rw [hgap0, add_zero] at hdiff
  rw [hu_val, hv3_x] at hgt
  linarith

/-- Helper: exact `k₂.val` when `resStep T σ (.dist g₁ g₂ hne) k₂ = T.s.steps T.t2Idx`. -/
lemma dist_k2_val_eq {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂) (k₂ : Fin (m + 2))
    (ht2 : resStep T σ (.dist g₁ g₂ hne) (modFin m (k₂.val : ℤ)) = T.s.steps T.t2Idx) :
    k₂.val = if g₁.val < g₂.val then g₂.val + 2 else g₂.val + 1 := by
  have hidx : resIdx σ (.dist g₁ g₂ hne) (k₂.val : ℤ) = T.t2Idx := by
    by_contra hne'; exact T.hdist _ _ hne' (congrArg slope ht2)
  have hget : (resCycle σ (.dist g₁ g₂ hne))[k₂.val]'(by rw [resCycle_length]; exact k₂.isLt) =
      T.t2Idx := by simpa [resIdx, modFin_val_self] using hidx
  rw [resCycle_dist_getElem T σ g₁ g₂ hne k₂] at hget
  split_ifs at hget with hlt c1 c2 c3 c4 c1' c2' c3' c4'
  all_goals first
    | (simp only [hlt, ↓reduceIte]; omega)
    | (exfalso; have hv := congrArg Fin.val hget
       simp only [NormIndDrop.riseIdx, NormIndDrop.t1Idx, NormIndDrop.t2Idx] at hv; omega)


/-- In a non-neighboring separated placement, two drops cannot be at distance `2` mod `m + 2`. -/
lemma nonNbr_not_drop_add_two {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g₁ g₂ : Fin m) (hp : (g₁, g₂) ∈ nonNbrPairs m) (z : ℤ) :
    ¬ (isDrop σ (.dist g₁ g₂ (Finset.mem_filter.mp hp).2.1) z ∧
       isDrop σ (.dist g₁ g₂ (Finset.mem_filter.mp hp).2.1) (z + 2)) := by
  have hm := T.hm
  have hp' := (Finset.mem_filter.mp hp).2
  set pl := Placement.dist g₁ g₂ hp'.1
  rintro ⟨hd1, hd2⟩
  have hget_drop : ∀ w : ℤ, isDrop σ pl w →
      (modFin m w).val = (if g₁.val < g₂.val then g₁.val + 1 else g₁.val + 2) ∨
      (modFin m w).val = (if g₁.val < g₂.val then g₂.val + 2 else g₂.val + 1) := by
    intro w hw
    have hcyc := resCycle_dist_getElem T σ g₁ g₂ hp'.1 (modFin m w)
    have hlt3 : (resIdx σ pl w).val < 3 := by unfold isDrop at hw; omega
    have hval_eq : (resIdx σ pl w).val =
        ((resCycle σ pl)[(modFin m w).val]'
          (by rw [resCycle_length]; exact (modFin m w).isLt)).val := rfl
    rw [hcyc] at hval_eq
    split_ifs at hval_eq with hlt c1 c2 c3 c4 c1' c2' c3' c4'
    all_goals first
      | (left; simp only [hlt, ↓reduceIte]; omega)
      | (right; simp only [hlt, ↓reduceIte]; omega)
      | (exfalso; simp only [NormIndDrop.riseIdx] at hval_eq; omega)
  have hmod2 : (modFin m (z + 2)).val =
      if (modFin m z).val + 2 < m + 2 then (modFin m z).val + 2
      else (modFin m z).val + 2 - (m + 2) := by
    set a := (modFin m z).val
    have ha : a < m + 2 := (modFin m z).isLt
    have hmod_z : (a : ℤ) % ((m + 2 : ℕ) : ℤ) = z % ((m + 2 : ℕ) : ℤ) := by
      change (((z % ((m + 2 : ℕ) : ℤ)).toNat : ℤ) % ((m + 2 : ℕ) : ℤ)) = _
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]
    change ((z + 2) % ((m + 2 : ℕ) : ℤ)).toNat = _
    rw [Int.add_emod, ← hmod_z, ← Int.add_emod]
    split_ifs with h
    · rw [show (a : ℤ) + 2 = ((a + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
    · rw [show (a : ℤ) + 2 = ((a + 2 - (m + 2) : ℕ) : ℤ) + ((m + 2 : ℕ) : ℤ) by omega,
        Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
  have h1 := hget_drop z hd1
  have h2 := hget_drop (z + 2) hd2
  have hng1 := nextGap_val g₁
  have hng2 := nextGap_val g₂
  have hne1 : g₁.val ≠ g₂.val := Fin.val_ne_of_ne hp'.1
  have hne2 : g₂.val ≠ (nextGap g₁).val := Fin.val_ne_of_ne hp'.2.1
  have hne3 : g₁.val ≠ (nextGap g₂).val := Fin.val_ne_of_ne hp'.2.2
  rw [hng1] at hne2; rw [hng2] at hne3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (rw [h1] at hmod2; rw [h2] at hmod2; split_ifs at hne2 hne3 hmod2 <;> omega)

/-- Helper 3 for Case C plunge: `validSlots.card ≤ 1` for `pL = (g₁L, prevGap g_r2)`. -/
lemma plunge_pL_card_le_one {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g_r1 g_r2 g₁L : Fin m)
    (hne12 : g_r1 ≠ g_r2) (hne_prev : g_r2 ≠ prevGap g_r1) (hne_next : g_r2 ≠ nextGap g_r1)
    (hpL_nn : (g₁L, prevGap g_r2) ∈ nonNbrPairs m)
    (hg1L_ne_r2 : g₁L ≠ g_r2)
    (hr2_B2 : σ.val g_r2 ∈ belowT2 T)
    (hflank_a : σ.val (prevGap g_r2) ∈ aboveT2 T)
    (ht1_x_pos : 0 < (T.s.steps T.t1Idx).1)
    (hY_pos : 0 < cycRiseX T σ g_r2 g_r1) :
    (validSlots T σ (.dist g₁L (prevGap g_r2) (Finset.mem_filter.mp hpL_nn).2.1)).card ≤ 1 := by
  have hm := T.hm
  have hp' := (Finset.mem_filter.mp hpL_nn).2
  obtain ⟨_, k₂, _, _, hd2, _, _, _, ha2, ht2, hb2⟩ :=
    dist_drop_positions T σ g₁L (prevGap g_r2) hp'.1 hp'.2.1 hp'.2.2
  have hflank_b : σ.val (nextGap (prevGap g_r2)) = σ.val g_r2 := by rw [nextGap_prevGap]
  obtain ⟨hsub, _, hnotR1⟩ := sep_cross_of_slope_gt_gt T σ g₁L (prevGap g_r2) hp'.1 k₂ hd2
    (by rw [hb2, ht2, hflank_b]; exact (Finset.mem_filter.mp hr2_B2).2)
    (by rw [ht2, ha2]; exact (Finset.mem_filter.mp hflank_a).2)
  set k₂' : Fin (m + 2) := modFin m ((k₂.val : ℤ) + 1)
  have hk2_val := dist_k2_val_eq T σ g₁L (prevGap g_r2) hp'.1 k₂ ht2
  have hpg2_val := prevGap_val g_r2
  have hng1_val := nextGap_val g_r1
  have hng2_val := nextGap_val g_r2
  have hpg1_val := prevGap_val g_r1
  have hk2'_eq : k₂'.val = riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r2 := by
    rw [riseStart_dist]
    change (((k₂.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat = _
    rw [hk2_val]
    have hne1 : g₁L.val ≠ g_r2.val := Fin.val_ne_of_ne hg1L_ne_r2
    have hne2 : g₁L.val ≠ (prevGap g_r2).val := Fin.val_ne_of_ne hp'.1
    rw [hpg2_val] at hne2 ⊢
    by_cases h0 : g_r2.val = 0
    · simp only [h0, ↓reduceIte] at hne2 ⊢
      have hlt : g₁L.val < m - 1 := by omega
      simp only [hlt, ↓reduceIte, show ¬ g₁L.val < 0 by omega, show ¬ m - 1 < 0 by omega, add_zero]
      rw [show ((m - 1 + 2 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by omega, Int.emod_self]; rfl
    · simp only [h0, ↓reduceIte] at hne2 ⊢
      split_ifs <;>
        (rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
  have hkill : k₂' ∉ validSlots T σ (.dist g₁L (prevGap g_r2) hp'.1) := by
    intro hk2'
    have hL : IsSepLeft T σ (.dist g₁L (prevGap g_r2) hp'.1) k₂' :=
      (sep_valid_left_or_right T σ g₁L (prevGap g_r2) hp'.1 k₂' hk2').resolve_right hnotR1
    let rNat : ℕ :=
      if k₂'.val ≤ riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r1 then
        riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r1 - k₂'.val
      else
        riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r1 + (m + 2) - k₂'.val
    have hr_bounds : 2 ≤ rNat ∧ rNat ≤ m - 1 := by
      dsimp only [rNat]; rw [hk2'_eq, riseStart_dist, riseStart_dist]
      have h1 : g_r1.val ≠ g_r2.val := Fin.val_ne_of_ne hne12
      have h2 : g_r2.val ≠ (prevGap g_r1).val := Fin.val_ne_of_ne hne_prev
      have h3 : g_r2.val ≠ (nextGap g_r1).val := Fin.val_ne_of_ne hne_next
      rw [hpg1_val] at h2; rw [hng1_val] at h3; rw [hpg2_val]
      split_ifs at h2 h3 ⊢ <;> omega
    have hslab : inSlab T σ (.dist g₁L (prevGap g_r2) hp'.1) k₂' rNat :=
      ⟨(sep_y_gt_bottom T σ g₁L (prevGap g_r2) hp'.1 (k₂'.val : ℤ) (r := rNat)
        (by omega) (by omega) (fun ⟨h, _⟩ => by omega)
        (fun ⟨_, h1, h2⟩ => nonNbr_not_drop_add_two T σ g₁L (prevGap g_r2) hpL_nn _ ⟨h1, h2⟩)).le,
       (sep_y_lt_top T σ g₁L (prevGap g_r2) hp'.1 (k₂'.val : ℤ) (r := rNat)
        (by omega) (by omega) (fun ⟨h, _⟩ => by omega)
        (fun ⟨_, h1, h2⟩ => nonNbr_not_drop_add_two T σ g₁L (prevGap g_r2) hpL_nn
          ((k₂'.val : ℤ) - 3)
          ⟨h2, by rwa [show (k₂'.val : ℤ) - 3 + 2 = (k₂'.val : ℤ) - 1 by ring]⟩)).le⟩
    have hlt := hL.2 rNat (by omega) (by omega) hslab
    have hx_target : (liftVert T σ (.dist g₁L (prevGap g_r2) hp'.1)
        ((k₂'.val : ℤ) + (rNat : ℤ))).1 =
        (liftVert T σ (.dist g₁L (prevGap g_r2) hp'.1)
          (riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r1 : ℤ)).1 := by
      dsimp only [rNat]; split_ifs with h
      · rw [show (k₂'.val : ℤ) +
          ((riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r1 - k₂'.val : ℕ) : ℤ) =
          (riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r1 : ℤ) by omega]
      · rw [show (k₂'.val : ℤ) +
          ((riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r1 + (m + 2) - k₂'.val : ℕ) : ℤ) =
          (riseStart (.dist g₁L (prevGap g_r2) hp'.1) g_r1 : ℤ) + ((m + 2 : ℕ) : ℤ) by omega,
          liftVert_add_period]; simp
    have hdiff := liftVert_x_diff_riseStart T σ (.dist g₁L (prevGap g_r2) hp'.1) g_r2 g_r1
    have hpg2_not_arc : prevGap g_r2 ∉ cycArc g_r2 g_r1 := by
      intro hmem
      simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h1 : g_r1.val ≠ g_r2.val := Fin.val_ne_of_ne hne12
      split_ifs at hpg2_val hmem <;> omega
    have hgap_nonneg : 0 ≤ ∑ j ∈ cycArc g_r2 g_r1,
        ((gapRun (.dist g₁L (prevGap g_r2) hp'.1) j).map fun idx => (T.s.steps idx).1).sum := by
      refine Finset.sum_nonneg fun j hj => ?_
      have hne2 : j ≠ prevGap g_r2 := fun h => hpg2_not_arc (h ▸ hj)
      unfold gapRun; by_cases h1 : j = g₁L
      · simpa [h1, hp'.1, NormIndDrop.t1Idx] using ht1_x_pos.le
      · simp [h1, hne2]
    rw [hx_target, hk2'_eq] at hlt
    linarith
  have hsub1 : validSlots T σ (.dist g₁L (prevGap g_r2) hp'.1) ⊆ {k₂} := fun k' hk' => by
    simp only [Finset.mem_singleton]
    exact (hsub k' hk').resolve_right fun h => hkill (by rwa [h] at hk')
  exact (Finset.card_le_card hsub1).trans (by simp)

/-- Helper 4 for Case C plunge: `validSlots.card ≤ 1` for `pR = (g₁R, g_r2)`. -/
lemma plunge_pR_card_le_one {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g_r1 g_r2 g₁R : Fin m)
    (hne12 : g_r1 ≠ g_r2) (hne_prev : g_r2 ≠ prevGap g_r1) (hne_next : g_r2 ≠ nextGap g_r1)
    (hpR_nn : (g₁R, g_r2) ∈ nonNbrPairs m)
    (hr2_B2 : σ.val g_r2 ∈ belowT2 T)
    (hflank_b : σ.val (nextGap g_r2) ∈ aboveT2 T)
    (ht1_x_pos : 0 < (T.s.steps T.t1Idx).1)
    (hX_pos : 0 < cycRiseX T σ (nextGap g_r1) (nextGap g_r2)) :
    (validSlots T σ (.dist g₁R g_r2 (Finset.mem_filter.mp hpR_nn).2.1)).card ≤ 1 := by
  have hm := T.hm
  have hp' := (Finset.mem_filter.mp hpR_nn).2
  obtain ⟨_, k₂, _, _, hd2, _, _, _, ha2, ht2, hb2⟩ :=
    dist_drop_positions T σ g₁R g_r2 hp'.1 hp'.2.1 hp'.2.2
  obtain ⟨hsub, hnotL0, _⟩ := sep_cross_of_slope_lt_lt T σ g₁R g_r2 hp'.1 k₂ hd2
    (by rw [ha2, ht2]; exact (Finset.mem_filter.mp hr2_B2).2)
    (by rw [ht2, hb2]; exact (Finset.mem_filter.mp hflank_b).2)
  have hk2_val := dist_k2_val_eq T σ g₁R g_r2 hp'.1 k₂ ht2
  have hng1_val := nextGap_val g_r1
  have hng2_val := nextGap_val g_r2
  have hpg1_val := prevGap_val g_r1
  have hkill : k₂ ∉ validSlots T σ (.dist g₁R g_r2 hp'.1) := by
    intro hk2
    have hR : IsSepRight T σ (.dist g₁R g_r2 hp'.1) k₂ :=
      (sep_valid_left_or_right T σ g₁R g_r2 hp'.1 k₂ hk2).resolve_left hnotL0
    have hk2_next : (liftVert T σ (.dist g₁R g_r2 hp'.1)
        (riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r2) : ℤ)).1 =
        (liftVert T σ (.dist g₁R g_r2 hp'.1) (k₂.val : ℤ)).1 + (T.s.steps T.t2Idx).1 := by
      have hstep := liftVert_succ T σ (.dist g₁R g_r2 hp'.1) (k₂.val : ℤ)
      have hx := congrArg Prod.fst hstep; simp only [Prod.fst_add] at hx
      rw [ht2] at hx
      have hidx : riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r2) =
          if k₂.val + 1 = m + 2 then 0 else k₂.val + 1 := by
        rw [riseStart_dist, hk2_val]
        have hne1 : g₁R.val ≠ g_r2.val := Fin.val_ne_of_ne hp'.1
        have hne2 : g₁R.val ≠ (nextGap g_r2).val := Fin.val_ne_of_ne hp'.2.2
        rw [hng2_val] at hne2 ⊢
        split_ifs at hne2 ⊢ <;> omega
      rw [hidx]; split_ifs with h
      · have hper : (k₂.val : ℤ) + 1 = (0 : ℤ) + ((m + 2 : ℕ) : ℤ) := by omega
        rw [hper, liftVert_add_period] at hx; simp only [Prod.fst_add] at hx
        simpa using hx
      · rw [← hx]; congr 2
    let rNat : ℕ :=
      if k₂.val ≤ riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r1) then
        riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r1) - k₂.val
      else
        riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r1) + (m + 2) - k₂.val
    have hr_bounds : 3 ≤ rNat ∧ rNat ≤ m := by
      dsimp only [rNat]; rw [hk2_val, riseStart_dist]
      have h1 : g_r2.val ≠ g_r1.val := Fin.val_ne_of_ne (Ne.symm hne12)
      have h2 : g_r2.val ≠ (nextGap g_r1).val := Fin.val_ne_of_ne hne_next
      have h3 : g_r2.val ≠ (prevGap g_r1).val := Fin.val_ne_of_ne hne_prev
      rw [hng1_val] at h2 ⊢; rw [hpg1_val] at h3
      split_ifs at h2 h3 ⊢ <;> omega
    have hslab : inSlab T σ (.dist g₁R g_r2 hp'.1) k₂ rNat :=
      ⟨(sep_y_gt_bottom T σ g₁R g_r2 hp'.1 (k₂.val : ℤ) (r := rNat)
        (by omega) (by omega) (fun ⟨h, _⟩ => by omega)
        (fun ⟨_, h1, h2⟩ => nonNbr_not_drop_add_two T σ g₁R g_r2 hpR_nn _ ⟨h1, h2⟩)).le,
       (sep_y_lt_top T σ g₁R g_r2 hp'.1 (k₂.val : ℤ) (r := rNat)
        (by omega) (by omega) (fun ⟨h, _⟩ => by omega)
        (fun ⟨_, h1, h2⟩ => nonNbr_not_drop_add_two T σ g₁R g_r2 hpR_nn
          ((k₂.val : ℤ) - 3)
          ⟨h2, by rwa [show (k₂.val : ℤ) - 3 + 2 = (k₂.val : ℤ) - 1 by ring]⟩)).le⟩
    have hgt := hR.2 rNat (by omega) (by omega) hslab
    have hx_target : (liftVert T σ (.dist g₁R g_r2 hp'.1) ((k₂.val : ℤ) + (rNat : ℤ))).1 =
        (liftVert T σ (.dist g₁R g_r2 hp'.1)
          (riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r1) : ℤ)).1 := by
      dsimp only [rNat]; split_ifs with h
      · rw [show (k₂.val : ℤ) +
          ((riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r1) - k₂.val : ℕ) : ℤ) =
          (riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r1) : ℤ) by omega]
      · rw [show (k₂.val : ℤ) +
          ((riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r1) + (m + 2) - k₂.val : ℕ) : ℤ) =
          (riseStart (.dist g₁R g_r2 hp'.1) (nextGap g_r1) : ℤ) + ((m + 2 : ℕ) : ℤ) by omega,
          liftVert_add_period]; simp
    have hdiff := liftVert_x_diff_riseStart T σ (.dist g₁R g_r2 hp'.1)
      (nextGap g_r1) (nextGap g_r2)
    have hgr2_in_arc : g_r2 ∈ cycArc (nextGap g_r1) (nextGap g_r2) := by
      simp only [cycArc, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 : g_r2.val ≠ (nextGap g_r1).val := Fin.val_ne_of_ne hne_next
      rw [hng1_val] at h2 ⊢; rw [hng2_val]
      split_ifs at h2 ⊢ <;> omega
    have hgap_ge : (T.s.steps T.t2Idx).1 ≤ ∑ j ∈ cycArc (nextGap g_r1) (nextGap g_r2),
        ((gapRun (.dist g₁R g_r2 hp'.1) j).map fun idx => (T.s.steps idx).1).sum := by
      rw [← Finset.add_sum_erase _ _ hgr2_in_arc]
      have h1 : ((gapRun (.dist g₁R g_r2 hp'.1) g_r2).map fun idx => (T.s.steps idx).1).sum =
          (T.s.steps T.t2Idx).1 := by
        unfold gapRun; simp [Ne.symm hp'.1, NormIndDrop.t2Idx]
      have h2 : 0 ≤ ∑ j ∈ (cycArc (nextGap g_r1) (nextGap g_r2)).erase g_r2,
          ((gapRun (.dist g₁R g_r2 hp'.1) j).map fun idx => (T.s.steps idx).1).sum := by
        refine Finset.sum_nonneg fun j hj => ?_
        have hne2 : j ≠ g_r2 := (Finset.mem_erase.mp hj).1
        unfold gapRun; by_cases h1' : j = g₁R
        · simpa [h1', hp'.1, NormIndDrop.t1Idx] using ht1_x_pos.le
        · simp [h1', hne2]
      linarith
    rw [hx_target] at hgt
    linarith
  have hsub1 : validSlots T σ (.dist g₁R g_r2 hp'.1) ⊆ {modFin m ((k₂.val : ℤ) + 1)} :=
    fun k' hk' => by
      simp only [Finset.mem_singleton]
      exact (hsub k' hk').resolve_left fun h => hkill (by rwa [h] at hk')
  exact (Finset.card_le_card hsub1).trans (by simp)

/-- **Regime 3b, Case C (`a₁ = 1, a₂ = 2, k₋ = 2`)** via the pointwise `R₁`-plunge. -/
lemma regime_a1_one_a2_two_caseC {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (h12 : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx))
    (ha1 : (belowT1 T).card = 1) (ha2 : (belowT2 T).card = 2)
    (hkneg : (negRises T).card = 2) :
    ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      ∑ σ : ResOrder m, nonNbrDeficit T σ := by
  classical
  have hm := T.hm
  have hsum1 := card_belowT1_add_aboveT1 T
  have hsum2 := card_belowT2_add_aboveT2 T
  have hB1_sub_B2 : belowT1 T ⊆ belowT2 T := fun i hi => by
    simp only [belowT1, belowT2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
  obtain ⟨r₁, hr1_eq⟩ := Finset.card_eq_one.mp ha1
  have hr1_B1 : r₁ ∈ belowT1 T := by rw [hr1_eq]; simp
  have hr1_B2 : r₁ ∈ belowT2 T := hB1_sub_B2 hr1_B1
  have hM_card : (belowT2 T \ belowT1 T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hB1_sub_B2, ha2, ha1]
  obtain ⟨r₂, hr2_eq⟩ := Finset.card_eq_one.mp hM_card
  have hr2_mem : r₂ ∈ belowT2 T \ belowT1 T := by rw [hr2_eq]; simp
  have hr2_B2 : r₂ ∈ belowT2 T := (Finset.mem_sdiff.mp hr2_mem).1
  have hr2_notB1 : r₂ ∉ belowT1 T := (Finset.mem_sdiff.mp hr2_mem).2
  have hr12_ne : r₁ ≠ r₂ := fun h => hr2_notB1 (h ▸ hr1_B1)
  have hr2_A1 : r₂ ∈ aboveT1 T := by
    simp only [belowT1, aboveT1, Finset.mem_filter, Finset.mem_univ, true_and] at hr2_notB1 ⊢
    exact lt_of_le_of_ne (le_of_not_gt hr2_notB1) (Ne.symm (slope_rise_ne_t1 T r₂))
  have hB2_eq : belowT2 T = {r₁, r₂} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h1 : x ∈ belowT1 T
      · rw [hr1_eq, Finset.mem_singleton] at h1; exact Or.inl h1
      · have : x ∈ belowT2 T \ belowT1 T := Finset.mem_sdiff.mpr ⟨hx, h1⟩
        rw [hr2_eq, Finset.mem_singleton] at this; exact Or.inr this
    · rintro (rfl | rfl)
      · exact hr1_B2
      · exact hr2_B2
  have hneg_eq : negRises T = belowT2 T := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by omega)
    by_contra hnot
    have hi_A2 : i ∈ aboveT2 T := by
      simp only [belowT2, aboveT2, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢
      exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (slope_rise_ne_t2 T i))
    have hi_sl : slope (T.s.steps (T.riseIdx i)) < 0 :=
      (rise_slope_neg_iff T i).mpr (Finset.mem_filter.mp hi).2
    have hsub : insert i (belowT2 T) ⊆ negRises T := by
      intro x hx; rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hi
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rise_slope_neg_iff T x).mp ?_⟩
        have hx2 := (Finset.mem_filter.mp hx).2
        have hi2 := (Finset.mem_filter.mp hi_A2).2
        linarith
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, ha2] at hc; omega
  have hr2_neg : r₂ ∈ negRises T := by rw [hneg_eq]; exact hr2_B2
  have ht1_x_pos : 0 < (T.s.steps T.t1Idx).1 := by
    have hr2_sl : slope (T.s.steps (T.riseIdx r₂)) < 0 :=
      (rise_slope_neg_iff T r₂).mpr (Finset.mem_filter.mp hr2_neg).2
    have ht1_sl : slope (T.s.steps T.t1Idx) < 0 :=
      lt_trans (Finset.mem_filter.mp hr2_A1).2 hr2_sl
    have ht1_y : (T.s.steps T.t1Idx).2 < 0 := T.ht1_y
    unfold slope at ht1_sl
    rw [div_neg_iff] at ht1_sl
    rcases ht1_sl with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  let isMainPair : ResOrder m → Fin m × Fin m → Prop := fun σ p =>
    σ.val p.1 = r₁ ∨ σ.val (nextGap p.1) = r₁
  let mainDeficit : ResOrder m → ℕ := fun σ =>
    ∑ p ∈ (nonNbrPairs m).filter (fun p => isMainPair σ p),
      if h : p.1 ≠ p.2 then 2 - (validSlots T σ (.dist p.1 p.2 h)).card else 0
  let extraDeficit : ResOrder m → ℕ := fun σ =>
    ∑ p ∈ (nonNbrPairs m).filter (fun p => ¬ isMainPair σ p),
      if h : p.1 ≠ p.2 then 2 - (validSlots T σ (.dist p.1 p.2 h)).card else 0
  have hdef_split : ∀ σ : ResOrder m,
      nonNbrDeficit T σ = mainDeficit σ + extraDeficit σ := fun σ => by
    unfold nonNbrDeficit mainDeficit extraDeficit
    exact (Finset.sum_filter_add_sum_filter_not (nonNbrPairs m) (isMainPair σ) _).symm
  have hA2_card : (aboveT2 T).card = m - 2 := by omega
  have hdisj_A2_B2 : ∀ x ∈ aboveT2 T, x ∉ belowT2 T := fun x hx hb => by
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hb).2; linarith
  let P_A2 := (aboveT2 T ×ˢ aboveT2 T).filter fun p : Fin m × Fin m => p.1 ≠ p.2
  let Q₁ : Finset (Fin m × Fin m × Fin m × Fin m) :=
    P_A2.image (fun p => (r₁, r₂, p.1, p.2)) ∪ P_A2.image (fun p => (r₂, r₁, p.1, p.2))
  have hQ1_card : Q₁.card = 2 * ((m - 2) * (m - 3)) := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => by
          rcases Prod.mk.inj h with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩; exact h),
        Finset.card_image_of_injective _ (fun _ _ h => by
          rcases Prod.mk.inj h with ⟨_, h⟩; rcases Prod.mk.inj h with ⟨_, h⟩; exact h),
        card_distinct_pairs, hA2_card, show m - 2 - 1 = m - 3 by omega]; ring
    · rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hr12_ne (Prod.mk.inj h).1.symm
  have hdisj_dc_Q1 : Disjoint (dcQuads T) Q₁ := by
    rw [Finset.disjoint_left]; intro q hdc hq1
    have hf := (Finset.mem_filter.mp hdc).2
    simp only [Q₁, Finset.mem_union, Finset.mem_image] at hq1
    rcases hq1 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ hp'.1 h
      · exact hdisj_A2_B2 _ hp'.2 h
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rcases hf.2.2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hdisj_A2_B2 _ hp'.1 h
      · exact hdisj_A2_B2 _ hp'.2 h
  -- Step 1: `∑ σ, mainDeficit σ ≥ 10 * (m - 2) * (m - 3) * (m - 3)!`.
  have hmain_ge : 10 * (m - 2) * (m - 3) * (m - 3).factorial ≤ ∑ σ : ResOrder m, mainDeficit σ := by
    let U : Finset (ResOrder m × (Fin m × Fin m)) :=
      (Finset.univ : Finset (ResOrder m)) ×ˢ nonNbrPairs m
    let S₂ := U.filter fun x => quadOf x.1 x.2 ∈ dcQuads T
    let S₁ := U.filter fun x => quadOf x.1 x.2 ∈ Q₁
    have hSdisj : Disjoint S₂ S₁ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact Finset.disjoint_left.mp hdisj_dc_Q1
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hcardS₂ : S₂.card = (dcQuads T).card * (m - 3).factorial := by
      have hfib : S₂.card = ∑ q ∈ dcQuads T, (S₂.filter fun x => quadOf x.1 x.2 = q).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp [S₂]
        · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      trans ∑ _q ∈ dcQuads T, (m - 3).factorial
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hd := (Finset.mem_filter.mp hq).2.1
        have heq : (S₂.filter fun x => quadOf x.1 x.2 = q) =
            U.filter fun x => quadOf x.1 x.2 = q := by
          ext x; simp only [S₂, Finset.mem_filter]
          exact ⟨fun ⟨⟨hx, _⟩, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨⟨hx, he ▸ hq⟩, he⟩⟩
        rw [heq]
        exact card_quadOf_eq hm q.1 q.2.1 q.2.2.1 q.2.2.2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
          hd.2.2.2.2.1 hd.2.2.2.2.2
      · simp
    have hcardS₁ : S₁.card = Q₁.card * (m - 3).factorial := by
      have hfib : S₁.card = ∑ q ∈ Q₁, (S₁.filter fun x => quadOf x.1 x.2 = q).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp [S₁]
        · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      trans ∑ _q ∈ Q₁, (m - 3).factorial
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hd : IsDistinctQuad q := by
          simp only [Q₁, Finset.mem_union, Finset.mem_image] at hq
          rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · have hne := (Finset.mem_filter.mp hp).2
            have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact ⟨hr12_ne, fun h => hdisj_A2_B2 _ hp'.1 (h ▸ hr1_B2),
              fun h => hdisj_A2_B2 _ hp'.2 (h ▸ hr1_B2),
              fun h => hdisj_A2_B2 _ hp'.1 (h ▸ hr2_B2),
              fun h => hdisj_A2_B2 _ hp'.2 (h ▸ hr2_B2), hne⟩
          · have hne := (Finset.mem_filter.mp hp).2
            have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact ⟨Ne.symm hr12_ne, fun h => hdisj_A2_B2 _ hp'.1 (h ▸ hr2_B2),
              fun h => hdisj_A2_B2 _ hp'.2 (h ▸ hr2_B2),
              fun h => hdisj_A2_B2 _ hp'.1 (h ▸ hr1_B2),
              fun h => hdisj_A2_B2 _ hp'.2 (h ▸ hr1_B2), hne⟩
        have heq : (S₁.filter fun x => quadOf x.1 x.2 = q) =
            U.filter fun x => quadOf x.1 x.2 = q := by
          ext x; simp only [S₁, Finset.mem_filter]
          exact ⟨fun ⟨⟨hx, _⟩, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨⟨hx, he ▸ hq⟩, he⟩⟩
        rw [heq]
        exact card_quadOf_eq hm q.1 q.2.1 q.2.2.1 q.2.2.2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
          hd.2.2.2.2.1 hd.2.2.2.2.2
      · simp
    let Umain := U.filter fun x => isMainPair x.1 x.2
    have hsub_main : S₂ ∪ S₁ ⊆ Umain := by
      intro x hx; rw [Finset.mem_union] at hx
      rcases hx with h2 | h1
      · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, ?_⟩
        have hf := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.2.1
        rcases hf with ⟨h, _⟩ | ⟨_, h⟩
        · rw [hr1_eq, Finset.mem_singleton] at h; exact Or.inl h
        · rw [hr1_eq, Finset.mem_singleton] at h; exact Or.inr h
      · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, ?_⟩
        have hq := (Finset.mem_filter.mp h1).2
        simp only [Q₁, Finset.mem_union, Finset.mem_image] at hq
        rcases hq with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · exact Or.inl (Prod.mk.inj heq).1.symm
        · exact Or.inr (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    let defTerm : ResOrder m × (Fin m × Fin m) → ℕ := fun x =>
      if h : x.2.1 ≠ x.2.2 then 2 - (validSlots T x.1 (.dist x.2.1 x.2.2 h)).card else 0
    have hsum_main : ∑ σ : ResOrder m, mainDeficit σ = ∑ x ∈ Umain, defTerm x := by
      have h1 : Umain = (Finset.univ : Finset (ResOrder m)).biUnion fun σ =>
          ((nonNbrPairs m).filter (fun p => isMainPair σ p)).image fun p => (σ, p) := by
        ext ⟨σ, p⟩; simp [Umain, U]
      rw [h1, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        exact hab (Prod.mk.inj h).1.symm
    have hle_sum : ∑ x ∈ S₂ ∪ S₁, defTerm x ≤ ∑ x ∈ Umain, defTerm x :=
      Finset.sum_le_sum_of_subset hsub_main
    rw [Finset.sum_union hSdisj] at hle_sum
    have hge2 : 2 * S₂.card ≤ ∑ x ∈ S₂, defTerm x := by
      rw [show 2 * S₂.card = ∑ _x ∈ S₂, 2 by simp [mul_comm]]
      refine Finset.sum_le_sum fun x hx => ?_
      have hp : x.2 ∈ nonNbrPairs m := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hne := (Finset.mem_filter.mp hp).2.1
      have hf := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
      have h0 := nonNbr_zero_of_double_cross T x.1 x.2 hp hf.2.1 hf.2.2
      simp [defTerm, hne, h0]
    have hge1 : S₁.card ≤ ∑ x ∈ S₁, defTerm x := by
      rw [show S₁.card = ∑ _x ∈ S₁, 1 by simp]
      refine Finset.sum_le_sum fun x hx => ?_
      have hp : x.2 ∈ nonNbrPairs m := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hne := (Finset.mem_filter.mp hp).2.1
      have hq := (Finset.mem_filter.mp hx).2
      simp only [Q₁, Finset.mem_union, Finset.mem_image] at hq
      have h1 : (validSlots T x.1 (.dist x.2.1 x.2.2 hne)).card ≤ 1 := by
        rcases hq with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · rcases Prod.mk.inj heq with ⟨h1', h2'⟩; rcases Prod.mk.inj h2' with ⟨h2', _⟩
          exact nonNbr_le_one_of_t1_cross_neg T x.1 x.2 hp
            (Or.inl ⟨h1' ▸ hr1_B1, h2' ▸ hr2_A1, h2' ▸ hr2_neg⟩)
        · rcases Prod.mk.inj heq with ⟨h1', h2'⟩; rcases Prod.mk.inj h2' with ⟨h2', _⟩
          exact nonNbr_le_one_of_t1_cross_neg T x.1 x.2 hp
            (Or.inr ⟨h1' ▸ hr2_A1, h2' ▸ hr1_B1, h1' ▸ hr2_neg⟩)
      dsimp only [defTerm]; rw [dite_eq_left hne]; omega
    have hq := dcQuads_card_ge T h12
    rw [ha1, ha2, hA2_card, show (aboveT1 T).card = m - 1 by omega] at hq
    have hq' : 4 * (m - 2) * (m - 3) ≤ (dcQuads T).card := by
      have h1 : m - 1 - 2 = m - 3 := by omega
      simpa [h1] using hq
    rw [hsum_main]
    calc 10 * (m - 2) * (m - 3) * (m - 3).factorial
        = (2 * (4 * (m - 2) * (m - 3)) + 2 * ((m - 2) * (m - 3))) * (m - 3).factorial := by ring
      _ ≤ (2 * (dcQuads T).card + Q₁.card) * (m - 3).factorial := by
          apply Nat.mul_le_mul_right; rw [hQ1_card]; linarith
      _ = 2 * S₂.card + S₁.card := by rw [hcardS₂, hcardS₁]; ring
      _ ≤ ∑ x ∈ S₂, defTerm x + ∑ x ∈ S₁, defTerm x := Nat.add_le_add hge2 hge1
      _ ≤ ∑ x ∈ Umain, defTerm x := hle_sum
  -- Step 2: Pointwise `R₁`-plunge using the 4 modular helpers!
  have hplunge : ∀ σ : ResOrder m,
      typeIIExcessL T σ + typeIIExcessR T σ ≤ 6 + extraDeficit σ := by
    intro σ
    by_cases hle : typeIIExcessL T σ ≤ 2 ∨ typeIIExcessR T σ ≤ 2
    · have hL4 := typeIIExcessL_le_four T σ
      have hR4 := typeIIExcessR_le_four T σ
      rcases hle with h | h <;> omega
    · push Not at hle
      have hexL : ∃ gL : Fin m, typeIIExcessLTerm T σ gL true ≠ 0 := by
        by_contra hall; push Not at hall
        have hsumL : typeIIExcessL T σ = ∑ g : Fin m, typeIIExcessLTerm T σ g false := by
          unfold typeIIExcessL; refine Finset.sum_congr rfl fun g _ => by simp [hall g]
        have := sum_typeIIExcessLTerm_le_two T σ false; omega
      have hexR : ∃ gR : Fin m, typeIIExcessLTerm T.reflectX σ gR false ≠ 0 := by
        by_contra hall; push Not at hall
        have hsumR : typeIIExcessR T σ =
            ∑ g : Fin m, typeIIExcessLTerm T.reflectX σ g true := by
          unfold typeIIExcessR typeIIExcessL
          refine Finset.sum_congr rfl fun g _ => by simp [hall g]
        have := sum_typeIIExcessLTerm_le_two T.reflectX σ true; omega
      rcases hexL with ⟨gL, hgL⟩
      rcases hexR with ⟨gR, hgR⟩
      have hcL : 3 ≤ (validSlots T σ (togPl gL true)).card ∧
          (∀ k ∈ validSlots T σ (togPl gL true), IsTogLeft T σ gL true k) ∧
          ¬ IsTogTypeIRLeft T σ gL true ∧ ¬ IsTogTypeILLeft T σ gL true := by
        unfold typeIIExcessLTerm at hgL; split_ifs at hgL with h
        · exact h
        · exact absurd rfl hgL
      have hcR : 3 ≤ (validSlots T.reflectX σ (togPl gR false)).card ∧
          (∀ k ∈ validSlots T.reflectX σ (togPl gR false), IsTogLeft T.reflectX σ gR false k) ∧
          ¬ IsTogTypeIRLeft T.reflectX σ gR false ∧ ¬ IsTogTypeILLeft T.reflectX σ gR false := by
        unfold typeIIExcessLTerm at hgR; split_ifs at hgR with h
        · exact h
        · exact absurd rfl hgR
      have hII_L : IsTogTypeIILeft T σ gL true :=
        ((tog_classify_ge_three_left T σ gL true hcL.1 hcL.2.1).resolve_left hcL.2.2.1).resolve_left
          hcL.2.2.2
      have hII_R : IsTogTypeIILeft T.reflectX σ gR false :=
        ((tog_classify_ge_three_left T.reflectX σ gR false hcR.1 hcR.2.1).resolve_left
          hcR.2.2.1).resolve_left hcR.2.2.2
      set g_r1 : Fin m := σ.val.symm r₁
      set g_r2 : Fin m := σ.val.symm r₂
      have hgr1_eq : σ.val g_r1 = r₁ := σ.val.apply_symm_apply r₁
      have hgr2_eq : σ.val g_r2 = r₂ := σ.val.apply_symm_apply r₂
      have hgr12_ne : g_r1 ≠ g_r2 := fun h => hr12_ne (by rw [← hgr1_eq, h, hgr2_eq])
      have hslL := tog_slope_of_card_ge_three_left T σ gL true hcL.1 hcL.2.1
      obtain ⟨hfL1, hfL2, hfL3, hfL4⟩ := togPl_flank_steps T σ gL true
      simp only [↓reduceIte] at hfL2 hfL3; rw [hfL1, hfL2, hfL3, hfL4] at hslL
      have hgL_A2 : σ.val gL ∈ aboveT2 T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslL.1⟩
      have hgL_next_r1 : σ.val (nextGap gL) = r₁ := by
        have hmem : σ.val (nextGap gL) ∈ belowT1 T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslL.2⟩
        rwa [hr1_eq, Finset.mem_singleton] at hmem
      have hgL_eq : gL = prevGap g_r1 := by
        have h1 : nextGap gL = g_r1 := σ.val.injective (hgL_next_r1.trans hgr1_eq.symm)
        rw [← h1, prevGap_nextGap]
      have hR_card : 3 ≤ (validSlots T σ (togPl gR false)).card := by
        rw [← reflectX_validSlots]; exact hcR.1
      have hR_all : ∀ k ∈ validSlots T σ (togPl gR false), IsTogRight T σ gR false k := fun k hk =>
        (isTogRight_iff_isTogLeft_reflectX T σ gR false k).mpr
          (hcR.2.1 k (by rwa [reflectX_validSlots]))
      have hslR := tog_slope_of_card_ge_three_right T σ gR false hR_card hR_all
      obtain ⟨hfR1, hfR2, hfR3, hfR4⟩ := togPl_flank_steps T σ gR false
      simp only [Bool.false_eq_true, ↓reduceIte] at hfR2 hfR3; rw [hfR1, hfR2, hfR3, hfR4] at hslR
      have hgR_r1 : σ.val gR = r₁ := by
        have hmem : σ.val gR ∈ belowT1 T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslR.1⟩
        rwa [hr1_eq, Finset.mem_singleton] at hmem
      have hgR_eq : gR = g_r1 := σ.val.injective (hgR_r1.trans hgr1_eq.symm)
      have hgR_next_A2 : σ.val (nextGap gR) ∈ aboveT2 T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslR.2⟩
      have hgr2_ne_prev : g_r2 ≠ prevGap g_r1 := fun h =>
        hdisj_A2_B2 _ (by rwa [hgL_eq, ← h, hgr2_eq] at hgL_A2) hr2_B2
      have hgr2_ne_next : g_r2 ≠ nextGap g_r1 := fun h =>
        hdisj_A2_B2 _ (by rwa [hgR_eq, ← h, hgr2_eq] at hgR_next_A2) hr2_B2
      have hY_pos : 0 < cycRiseX T σ g_r2 g_r1 :=
        plunge_cycRiseX_y_pos T σ g_r1 g_r2 hgr12_ne hgr2_ne_prev hgr2_ne_next (hgL_eq ▸ hII_L)
      have hX_pos : 0 < cycRiseX T σ (nextGap g_r1) (nextGap g_r2) :=
        plunge_cycRiseX_x_pos T σ g_r1 g_r2 hgr12_ne hgr2_ne_prev hgr2_ne_next (hgR_eq ▸ hII_R)
      let forbL : Finset (Fin m) :=
        {prevGap g_r2, g_r2, prevGap (prevGap g_r2), g_r1, prevGap g_r1}
      have hforbL_card : forbL.card ≤ 5 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)) 1)
      have hneL : (Finset.univ \ forbL).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]; intro hempty
        have hc := congrArg Finset.card hempty
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_empty] at hc; omega
      obtain ⟨g₁L, hg1L_mem⟩ := hneL
      have hg1L_not : g₁L ∉ forbL := (Finset.mem_sdiff.mp hg1L_mem).2
      simp only [forbL, Finset.mem_insert, Finset.mem_singleton, not_or] at hg1L_not
      let forbR : Finset (Fin m) := {prevGap g_r2, g_r2, nextGap g_r2, g_r1, prevGap g_r1}
      have hforbR_card : forbR.card ≤ 5 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)) 1)
      have hneR : (Finset.univ \ forbR).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]; intro hempty
        have hc := congrArg Finset.card hempty
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_empty] at hc; omega
      obtain ⟨g₁R, hg1R_mem⟩ := hneR
      have hg1R_not : g₁R ∉ forbR := (Finset.mem_sdiff.mp hg1R_mem).2
      simp only [forbR, Finset.mem_insert, Finset.mem_singleton, not_or] at hg1R_not
      let pL : Fin m × Fin m := (g₁L, prevGap g_r2)
      let pR : Fin m × Fin m := (g₁R, g_r2)
      have hpL_nn : pL ∈ nonNbrPairs m := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1L_not.1, ?_, ?_⟩
        · intro h; dsimp only [pL] at h
          exact hg1L_not.2.2.1 (by rw [← prevGap_nextGap g₁L, ← h])
        · intro h; dsimp only [pL] at h; rw [nextGap_prevGap] at h; exact hg1L_not.2.1 h
      have hpR_nn : pR ∈ nonNbrPairs m := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1R_not.2.1, ?_, ?_⟩
        · intro h; dsimp only [pR] at h
          exact hg1R_not.1 (by rw [← prevGap_nextGap g₁R, ← h])
        · exact hg1R_not.2.2.1
      have hpL_notMain : ¬ isMainPair σ pL := by
        rintro (h | h)
        · exact hg1L_not.2.2.2.1 (σ.val.injective (h.trans hgr1_eq.symm))
        · have h1 : nextGap g₁L = g_r1 := σ.val.injective (h.trans hgr1_eq.symm)
          exact hg1L_not.2.2.2.2 (by rw [← h1, prevGap_nextGap])
      have hpR_notMain : ¬ isMainPair σ pR := by
        rintro (h | h)
        · exact hg1R_not.2.2.2.1 (σ.val.injective (h.trans hgr1_eq.symm))
        · have h1 : nextGap g₁R = g_r1 := σ.val.injective (h.trans hgr1_eq.symm)
          exact hg1R_not.2.2.2.2 (by rw [← h1, prevGap_nextGap])
      have hpLR_ne : pL ≠ pR := fun h =>
        prevGap_ne_self (by omega) g_r2 (Prod.mk.inj h).2.symm
      have hflank_a : σ.val (prevGap g_r2) ∈ aboveT2 T := by
        by_contra hnot
        have hB2 : σ.val (prevGap g_r2) ∈ belowT2 T := by
          simp only [belowT2, aboveT2, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢
          exact lt_of_le_of_ne (le_of_not_gt hnot) (slope_rise_ne_t2 T _)
        rw [hB2_eq, Finset.mem_insert, Finset.mem_singleton] at hB2
        rcases hB2 with h1 | h2
        · exact hgr2_ne_next (by
            have : prevGap g_r2 = g_r1 := σ.val.injective (h1.trans hgr1_eq.symm)
            rw [← this, nextGap_prevGap])
        · exact prevGap_ne_self (by omega) g_r2 (σ.val.injective (h2.trans hgr2_eq.symm)).symm
      have hflank_b : σ.val (nextGap g_r2) ∈ aboveT2 T := by
        by_contra hnot
        have hB2 : σ.val (nextGap g_r2) ∈ belowT2 T := by
          simp only [belowT2, aboveT2, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢
          exact lt_of_le_of_ne (le_of_not_gt hnot) (slope_rise_ne_t2 T _)
        rw [hB2_eq, Finset.mem_insert, Finset.mem_singleton] at hB2
        rcases hB2 with h1 | h2
        · exact hgr2_ne_prev (by
            have : nextGap g_r2 = g_r1 := σ.val.injective (h1.trans hgr1_eq.symm)
            rw [← this, prevGap_nextGap])
        · exact nextGap_ne_self (by omega) g_r2 (σ.val.injective (h2.trans hgr2_eq.symm)).symm
      have hcard_pL := plunge_pL_card_le_one T σ g_r1 g_r2 g₁L hgr12_ne hgr2_ne_prev hgr2_ne_next
        hpL_nn hg1L_not.2.1 (by rwa [hgr2_eq]) hflank_a ht1_x_pos hY_pos
      have hcard_pR := plunge_pR_card_le_one T σ g_r1 g_r2 g₁R hgr12_ne hgr2_ne_prev hgr2_ne_next
        hpR_nn (by rwa [hgr2_eq]) hflank_b ht1_x_pos hX_pos
      have hextra_ge2 : 2 ≤ extraDeficit σ := by
        let S := (nonNbrPairs m).filter (fun p => ¬ isMainPair σ p)
        have hsub : ({pL, pR} : Finset (Fin m × Fin m)) ⊆ S := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hpL_nn, hpL_notMain⟩
          · exact Finset.mem_filter.mpr ⟨hpR_nn, hpR_notMain⟩
        have hle := Finset.sum_le_sum_of_subset (f := fun p : Fin m × Fin m =>
          if h : p.1 ≠ p.2 then 2 - (validSlots T σ (.dist p.1 p.2 h)).card else 0) hsub
        rw [Finset.sum_pair hpLR_ne] at hle
        dsimp only [pL, pR] at hle
        rw [dite_eq_left hg1L_not.1, dite_eq_left hg1R_not.2.1] at hle
        change _ ≤ extraDeficit σ at hle
        omega
      have hL4 := typeIIExcessL_le_four T σ
      have hR4 := typeIIExcessR_le_four T σ
      omega
  -- Step 3: Combine `hplunge` and `hmain_ge`!
  have hsum_plunge : ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      6 * (m - 1).factorial + ∑ σ : ResOrder m, extraDeficit σ := by
    calc ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ)
        ≤ ∑ σ : ResOrder m, (6 + extraDeficit σ) := Finset.sum_le_sum fun σ _ => hplunge σ
      _ = 6 * (m - 1).factorial + ∑ σ : ResOrder m, extraDeficit σ := by
          rw [Finset.sum_add_distrib]; simp [card_resOrder, mul_comm]
  have hfac1 : (m - 1).factorial = (m - 1) * (m - 2) * (m - 3).factorial := by
    have h1 : m - 1 = (m - 2) + 1 := by omega
    have h2 : m - 2 = (m - 3) + 1 := by omega
    rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2, mul_assoc]
  have hineq : 6 * ((m - 1) * (m - 2)) ≤ 10 * (m - 2) * (m - 3) := by
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega]; nlinarith
  have hsum_def : ∑ σ : ResOrder m, nonNbrDeficit T σ =
      ∑ σ : ResOrder m, mainDeficit σ + ∑ σ : ResOrder m, extraDeficit σ := by
    simp only [hdef_split, Finset.sum_add_distrib]
  rw [hsum_def]
  calc ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ)
      ≤ 6 * (m - 1).factorial + ∑ σ : ResOrder m, extraDeficit σ := hsum_plunge
    _ = 6 * ((m - 1) * (m - 2)) * (m - 3).factorial + ∑ σ : ResOrder m, extraDeficit σ := by
        rw [hfac1]; ring
    _ ≤ 10 * (m - 2) * (m - 3) * (m - 3).factorial + ∑ σ : ResOrder m, extraDeficit σ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hineq) _
    _ ≤ ∑ σ : ResOrder m, mainDeficit σ + ∑ σ : ResOrder m, extraDeficit σ :=
        Nat.add_le_add_right hmain_ge _

lemma reflectX_treatProb {m : ℕ} (T : NormIndDrop m) :
    T.reflectX.s.treatProb = T.s.treatProb :=
  StepList.treatProb_mapLinear T.s reflectXEquiv

/-- Core ordered case: `slope t1 < slope t2` and `(belowT1 T).card ≤ (aboveT2 T).card`. -/
lemma treatProb_le_of_normIndDrop_ordered {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (h12 : slope (T.s.steps T.t1Idx) < slope (T.s.steps T.t2Idx))
    (hle : (belowT1 T).card ≤ (aboveT2 T).card) :
    T.s.treatProb ≤ 2 / ((m + 3 : ℝ) - 1) := by
  have hm := T.hm
  obtain ⟨ha1_pos, _, _, hb2_pos⟩ := slope_ranks_pos T
  have hnot11 := not_same_tail_one_one T h12
  have hsum_main : ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) ≤
      ∑ σ : ResOrder m, nonNbrDeficit T σ := by
    by_cases ha1_2 : 2 ≤ (belowT1 T).card
    · exact regime_bulk T h12 ha1_2 (le_trans ha1_2 hle)
    · have ha1 : (belowT1 T).card = 1 := by omega
      have hB1_le_B2 : (belowT1 T).card ≤ (belowT2 T).card :=
        Finset.card_le_card fun i hi => by
          simp only [belowT1, belowT2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          linarith
      by_cases ha2_3 : 3 ≤ (belowT2 T).card
      · exact regime_a1_one_a2_ge_three T h12 ha1 ha2_3 hb2_pos
      · have ha2 : (belowT2 T).card = 2 := by omega
        by_cases hk3 : 3 ≤ (negRises T).card
        · exact regime_a1_one_a2_two_caseA T h12 ha1 ha2 hk3
        · by_cases hk1 : (negRises T).card ≤ 1
          · exact regime_a1_one_a2_two_caseB T h12 ha1 ha2 hk1
          · exact regime_a1_one_a2_two_caseC T h12 ha1 ha2 (by omega)
  have htot : ∑ σ : ResOrder m, ∑ pl : Placement m, (validSlots T σ pl).card ≤
      (m - 1).factorial * (2 * m * (m + 1)) := by
    have hpt := fun σ : ResOrder m => sum_validSlots_le_typeII_sub_nonnbr T σ
    have hsum1 : ∑ σ : ResOrder m,
        ((∑ pl : Placement m, (validSlots T σ pl).card) + nonNbrDeficit T σ) ≤
        ∑ σ : ResOrder m, (2 * m * (m + 1) + typeIIExcessL T σ + typeIIExcessR T σ) :=
      Finset.sum_le_sum fun σ _ => hpt σ
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_resOrder,
      smul_eq_mul] at hsum1
    have hsum2 : ∑ σ : ResOrder m, (typeIIExcessL T σ + typeIIExcessR T σ) =
        ∑ σ : ResOrder m, typeIIExcessL T σ + ∑ σ : ResOrder m, typeIIExcessR T σ :=
      Finset.sum_add_distrib
    omega
  have hfac : (m - 1).factorial * (2 * m * (m + 1)) = 2 * (m + 1).factorial := by
    have hm1 : m = (m - 1) + 1 := by omega
    rw [Nat.factorial_succ, hm1, Nat.factorial_succ, ← hm1]; ring
  rw [hfac] at htot
  simpa [Nat.cast_add] using treatProb_le_of_sum_validSlots_le T htot

/-- **Main Normalized Individual-Drop Theorem (All `m ≥ 6`)**:
Every normalized individual-drop step list `T : NormIndDrop m` satisfies
`T.s.treatProb ≤ 2 / ((m + 3 : ℝ) - 1)`. -/
theorem treatProb_le_of_normIndDrop {m : ℕ} [NeZero m] (T : NormIndDrop m) :
    T.s.treatProb ≤ 2 / ((m + 3 : ℝ) - 1) := by
  have hswap_t1 : ∀ T₀ : NormIndDrop m,
      (swapT1T2 T₀).s.steps (swapT1T2 T₀).t1Idx = T₀.s.steps T₀.t2Idx := fun T₀ => by
    change T₀.s.steps (Equiv.swap T₀.t1Idx T₀.t2Idx T₀.t1Idx) = T₀.s.steps T₀.t2Idx
    rw [Equiv.swap_apply_left]
  have hswap_t2 : ∀ T₀ : NormIndDrop m,
      (swapT1T2 T₀).s.steps (swapT1T2 T₀).t2Idx = T₀.s.steps T₀.t1Idx := fun T₀ => by
    change T₀.s.steps (Equiv.swap T₀.t1Idx T₀.t2Idx T₀.t2Idx) = T₀.s.steps T₀.t1Idx
    rw [Equiv.swap_apply_right]
  have hswap_rise : ∀ (T₀ : NormIndDrop m) (i : Fin m),
      (swapT1T2 T₀).s.steps ((swapT1T2 T₀).riseIdx i) = T₀.s.steps (T₀.riseIdx i) := fun T₀ i => by
    change T₀.s.steps (Equiv.swap T₀.t1Idx T₀.t2Idx (T₀.riseIdx i)) = T₀.s.steps (T₀.riseIdx i)
    rw [Equiv.swap_apply_of_ne_of_ne
      (by simp [NormIndDrop.riseIdx, NormIndDrop.t1Idx, Fin.ext_iff]; omega)
      (by simp [NormIndDrop.riseIdx, NormIndDrop.t2Idx, Fin.ext_iff]; omega)]
  have hordered : ∀ T' : NormIndDrop m,
      slope (T'.s.steps T'.t1Idx) < slope (T'.s.steps T'.t2Idx) →
      T'.s.treatProb ≤ 2 / ((m + 3 : ℝ) - 1) := by
    intro T' h12'
    by_cases hle : (belowT1 T').card ≤ (aboveT2 T').card
    · exact treatProb_le_of_normIndDrop_ordered T' h12' hle
    · let T'' := swapT1T2 T'.reflectX
      have h12'' : slope (T''.s.steps T''.t1Idx) < slope (T''.s.steps T''.t2Idx) := by
        rw [hswap_t1, hswap_t2, reflectX_slope, reflectX_slope]
        change -slope (T'.s.steps T'.t2Idx) < -slope (T'.s.steps T'.t1Idx); linarith
      have hcard_a1 : belowT1 T'' = aboveT2 T' := by
        ext i
        simp only [belowT1, aboveT2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hswap_rise, hswap_t1, reflectX_slope, reflectX_slope]
        change -slope (T'.s.steps (T'.riseIdx i)) < -slope (T'.s.steps T'.t2Idx) ↔ _
        constructor <;> intro h <;> linarith
      have hcard_b2 : aboveT2 T'' = belowT1 T' := by
        ext i
        simp only [belowT1, aboveT2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hswap_rise, hswap_t2, reflectX_slope, reflectX_slope]
        change -slope (T'.s.steps T'.t1Idx) < -slope (T'.s.steps (T'.riseIdx i)) ↔ _
        constructor <;> intro h <;> linarith
      have hle'' : (belowT1 T'').card ≤ (aboveT2 T'').card := by
        rw [hcard_a1, hcard_b2]; omega
      have hprob := treatProb_le_of_normIndDrop_ordered T'' h12'' hle''
      rwa [show T''.s.treatProb = T'.s.treatProb by
        rw [swapT1T2_treatProb, reflectX_treatProb]] at hprob
  have hne : slope (T.s.steps T.t1Idx) ≠ slope (T.s.steps T.t2Idx) :=
    T.hdist T.t1Idx T.t2Idx (by simp [NormIndDrop.t1Idx, NormIndDrop.t2Idx, Fin.ext_iff])
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact hordered T h12
  · let T' := swapT1T2 T
    have h12' : slope (T'.s.steps T'.t1Idx) < slope (T'.s.steps T'.t2Idx) := by
      rw [hswap_t1, hswap_t2]; exact h21
    have hprob := hordered T' h12'
    rwa [swapT1T2_treatProb] at hprob

end Rwd.IndividualDropCount
