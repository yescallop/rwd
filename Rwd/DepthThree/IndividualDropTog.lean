/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.IndividualDropSep

/-!
# Together Placements: Classification (`T ≤ 4`), Type I Cancellation, and Type II Bound

This module proves **Lemmas 2, 3, and 4** plus the **`v₁` Slope Condition** for together
placements `pl ∈ {.tog12 g, .tog21 g}` of a normalized individual-drop depth-3 step list:
1. **Lemma 2 (`tog_valid_le_four`, `tog_classify_ge_three`)**: Every together placement has
   `T ≤ 4`; whenever `T ≥ 3`, all valid slots lie on one side (`IsTogLeft` or `IsTogRight`)
   inside `W₅ = {v_{-1}, v_0, v_1, v_2, v_3}` and fall into Type I-R, Type I-L, or Type II.
2. **`v₁` Slope Condition (`tog_v1_slope_left`, `tog_v1_slope_right`)**:
   `IsTogLeft v_1 → slope t_a < slope R_i ∧ slope R_{i+1} < slope t_b` (and mirror).
3. **Lemma 3 (`typeIR_sep_le_one`, `typeIL_sep_le_one`, `typeIR_typeIL_collision_zero`)**:
   Exact 1-to-1 Type I cancellation onto the adjacent separated placement, with collisions
   forcing `S = 0`.
4. **Lemma 4 (`typeII_gap_unique_left`, `typeII_gap_unique_right`)**: For every `σ : ResOrder m`
   and all `w ∈ ℝ`, at most one gap `g` can be Left-Type II and at most one gap can be
   Right-Type II, bounding total Type II excess by `8`.
-/

@[expose] public section

namespace Rwd

namespace IndividualDropTog

open Finset TallRisesComb TallRisesGeom TallRisesWalk IndividualDropModel IndividualDropSep

private lemma mem_segment_trans {p q a c z : Plane}
    (ha : a ∈ segment ℝ p q) (hc : c ∈ segment ℝ p q) (hz : z ∈ segment ℝ a c) :
    z ∈ segment ℝ p q := by
  rcases ha with ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩
  rcases hc with ⟨u₂, v₂, hu₂, hv₂, huv₂, rfl⟩
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨s * u₁ + t * u₂, s * v₁ + t * v₂, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma modFin_eq_iff {m : ℕ} (a b : ℤ) :
    modFin m a = modFin m b ↔ a % ((m + 2 : ℕ) : ℤ) = b % ((m + 2 : ℕ) : ℤ) := by
  have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
  have h1 := Int.emod_nonneg a hpos.ne'
  have h2 := Int.emod_nonneg b hpos.ne'
  constructor
  · intro h
    have hv : (a % ((m + 2 : ℕ) : ℤ)).toNat = (b % ((m + 2 : ℕ) : ℤ)).toNat := congrArg Fin.val h
    omega
  · intro h; apply Fin.ext
    change (a % ((m + 2 : ℕ) : ℤ)).toNat = (b % ((m + 2 : ℕ) : ℤ)).toNat; rw [h]

lemma modFin_add_congr {m : ℕ} {a b : ℤ} (h : modFin m a = modFin m b) (c : ℤ) :
    modFin m (a + c) = modFin m (b + c) := by
  rw [modFin_eq_iff, Int.add_emod, (modFin_eq_iff a b).mp h, ← Int.add_emod]

lemma modFin_sub_congr {m : ℕ} {a b : ℤ} (h : modFin m a = modFin m b) (c : ℤ) :
    modFin m (a - c) = modFin m (b - c) := by
  rw [modFin_eq_iff, Int.sub_emod, (modFin_eq_iff a b).mp h, ← Int.sub_emod]

/-! ### Section 1: Together-Placement Indexing & Slab Structure -/

/-- Together placement at gap `g : Fin m` with drop order `ord : Bool`
(`false` = `tog12`, `true` = `tog21`). -/
def togPl {m : ℕ} (g : Fin m) (ord : Bool) : Placement m :=
  if ord then .tog21 g else .tog12 g

/-- Cyclic start index `p = g + 1` of the first drop `t_a` in `resCycle σ (togPl g ord)`. -/
def togP {m : ℕ} (g : Fin m) : ℤ := (g.val : ℤ) + 1

/-- The `5` local slots `v_{-1}, v_0, v_1, v_2, v_3` around `togP g`. -/
def vSlot {m : ℕ} (g : Fin m) (d : ℤ) : Fin (m + 2) := modFin m (togP g + d)

/-- The `m - 3` remote slots `U = {v_4, ..., v_{-2}}` (i.e. `d ∈ {4, ..., m}`). -/
def remoteU {m : ℕ} (g : Fin m) : Finset (Fin (m + 2)) :=
  (Finset.Icc 4 m).image fun d : ℕ => modFin m (togP g + (d : ℤ))

/-- Exact element description of `resCycle σ (togPl g ord)`. -/
lemma resCycle_togPl_getElem {m : ℕ} [NeZero m] (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    ∀ j : Fin (m + 2),
      (resCycle σ (togPl g ord))[j.val]'(by rw [resCycle_length]; exact j.isLt) =
        if h1 : j.val ≤ g.val then ⟨3 + (σ.val ⟨j.val, by omega⟩).val, by omega⟩
        else if _h2 : j.val = g.val + 1 then (if ord then ⟨2, by omega⟩ else ⟨1, by omega⟩)
        else if _h3 : j.val = g.val + 2 then (if ord then ⟨1, by omega⟩ else ⟨2, by omega⟩)
        else ⟨3 + (σ.val ⟨j.val - 2, by have := j.isLt; omega⟩).val, by omega⟩ := by
  have hlen_prefix : ∀ k : ℕ, k ≤ m →
      ((List.finRange m).take k).flatMap (fun i =>
        (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3)) :: gapRun (togPl g ord) i) =
      if k ≤ g.val then
        ((List.finRange m).take k).map fun i => (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3))
      else
        (((List.finRange m).take (g.val + 1)).map fun i =>
          (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3))) ++
        (if ord then [⟨2, by omega⟩, ⟨1, by omega⟩] else [⟨1, by omega⟩, ⟨2, by omega⟩]) ++
        (((List.finRange m).drop (g.val + 1)).take (k - (g.val + 1))).map fun i =>
          (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have htake : (List.finRange m).take (k + 1) =
          (List.finRange m).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]
        simp
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ih (by omega)]
      have hgap_ne : ∀ (i : Fin m), i ≠ g → gapRun (togPl g ord) i = [] := by
        intro i hi; cases ord <;> simp [togPl, gapRun, hi]
      have hgap_eq : gapRun (togPl g ord) g =
          if ord then [⟨2, by omega⟩, ⟨1, by omega⟩] else [⟨1, by omega⟩, ⟨2, by omega⟩] := by
        cases ord <;> simp [togPl, gapRun]
      by_cases hkg : k < g.val
      · have h1 : k ≤ g.val := by omega
        have h2 : k + 1 ≤ g.val := by omega
        have hne : (⟨k, by omega⟩ : Fin m) ≠ g := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h1, h2, ↓reduceIte, hgap_ne _ hne]
        rw [List.map_append, List.map_cons, List.map_nil]
      · by_cases hkeq : k = g.val
        · subst hkeq
          have h1 : g.val ≤ g.val := le_rfl
          have h2 : ¬ (g.val + 1 ≤ g.val) := by omega
          simp only [h1, h2, ↓reduceIte, Nat.sub_self, List.take_zero, List.map_nil,
            List.append_nil]
          have hfin : (⟨g.val, by omega⟩ : Fin m) = g := Fin.ext rfl
          rw [hfin, hgap_eq, htake, List.map_append, List.map_cons, List.map_nil, hfin]
          simp [List.append_assoc]
        · have h1 : ¬ (k ≤ g.val) := by omega
          have h2 : ¬ (k + 1 ≤ g.val) := by omega
          have hne : (⟨k, by omega⟩ : Fin m) ≠ g := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [h1, h2, ↓reduceIte, hgap_ne _ hne]
          have hdrop_take :
              ((List.finRange m).drop (g.val + 1)).take (k + 1 - (g.val + 1)) =
              ((List.finRange m).drop (g.val + 1)).take (k - (g.val + 1)) ++ [⟨k, by omega⟩] := by
            have hsub : k + 1 - (g.val + 1) = (k - (g.val + 1)) + 1 := by omega
            rw [hsub, List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
              Option.toList_some]
            simp only [List.getElem_drop, List.getElem_finRange]
            congr 2; apply Fin.ext; dsimp; omega
          rw [hdrop_take, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  have hfull := hlen_prefix m le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  have hnotle : ¬ (m ≤ g.val) := by have := g.isLt; omega
  simp only [hnotle, ↓reduceIte] at hfull
  have hdrop_full : ((List.finRange m).drop (g.val + 1)).take (m - (g.val + 1)) =
      (List.finRange m).drop (g.val + 1) := List.take_of_length_le (by simp)
  rw [hdrop_full] at hfull
  intro j
  have hrc : resCycle σ (togPl g ord) =
      (((List.finRange m).take (g.val + 1)).map fun i =>
        (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3))) ++
      (if ord then [⟨2, by omega⟩, ⟨1, by omega⟩] else [⟨1, by omega⟩, ⟨2, by omega⟩]) ++
      (((List.finRange m).drop (g.val + 1)).map fun i =>
        (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3))) := hfull
  set L1 := ((List.finRange m).take (g.val + 1)).map fun i =>
      (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3))
  set L2 : List (Fin (m + 3)) :=
      if ord then [⟨2, by omega⟩, ⟨1, by omega⟩] else [⟨1, by omega⟩, ⟨2, by omega⟩]
  have hl1 : L1.length = g.val + 1 := by
    simp only [L1, List.length_map, List.length_take, List.length_finRange]
    exact Nat.min_eq_left (by have := g.isLt; omega)
  have hl2 : L2.length = 2 := by simp only [L2]; cases ord <;> rfl
  have hl12 : (L1 ++ L2).length = g.val + 3 := by rw [List.length_append, hl1, hl2]
  have hrc' : resCycle σ (togPl g ord) = L1 ++ L2 ++
      (((List.finRange m).drop (g.val + 1)).map fun i =>
        (⟨3 + (σ.val i).val, by omega⟩ : Fin (m + 3))) := hrc
  simp only [hrc']
  by_cases h1 : j.val ≤ g.val
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by omega : j.val < (L1 ++ L2).length),
        List.getElem_append_left (by omega : j.val < L1.length)]
    simp only [L1, List.getElem_map, List.getElem_take, List.getElem_finRange]; rfl
  · by_cases h2 : j.val = g.val + 1
    · rw [dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_left_of_eq_true (eq_true h2)]
      rw [List.getElem_append_left (by omega : j.val < (L1 ++ L2).length),
          List.getElem_append_right (by omega : L1.length ≤ j.val)]
      have hz : j.val - L1.length = 0 := by omega
      simp only [hz, L2]; cases ord <;> rfl
    · by_cases h3 : j.val = g.val + 2
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
          dite_eq_left_of_eq_true (eq_true h3)]
        rw [List.getElem_append_left (by omega : j.val < (L1 ++ L2).length),
            List.getElem_append_right (by omega : L1.length ≤ j.val)]
        have hz : j.val - L1.length = 1 := by omega
        simp only [hz, L2]; cases ord <;> rfl
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
          dite_eq_right_of_eq_false (eq_false h3)]
        rw [List.getElem_append_right (by omega : (L1 ++ L2).length ≤ j.val),
            List.getElem_map, List.getElem_drop, List.getElem_finRange]
        apply Fin.ext; dsimp only
        congr 1; congr 1; congr 1
        apply Fin.ext; simp [hl12]; omega

/-- In `togPl g ord`, step `z` is a drop iff `modFin m z ∈ {vSlot g 0, vSlot g 1}`. -/
lemma tog_isDrop_iff {m : ℕ} [NeZero m] (σ : ResOrder m) (g : Fin m) (ord : Bool) (z : ℤ) :
    isDrop σ (togPl g ord) z ↔ (modFin m z).val = g.val + 1 ∨ (modFin m z).val = g.val + 2 := by
  unfold isDrop resIdx
  rw [resCycle_togPl_getElem σ g ord (modFin m z)]
  by_cases h1 : (modFin m z).val ≤ g.val
  · simp only [h1, ↓reduceDIte]; omega
  · by_cases h2 : (modFin m z).val = g.val + 1
    · rw [dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_left_of_eq_true (eq_true h2)]
      simp only [h2, true_or, iff_true]; cases ord <;> simp
    · by_cases h3 : (modFin m z).val = g.val + 2
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
          dite_eq_left_of_eq_true (eq_true h3)]
        simp only [h3, or_true, iff_true]; cases ord <;> simp
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
          dite_eq_right_of_eq_false (eq_false h3)]
        constructor
        · intro hlt; exfalso; dsimp only at hlt; omega
        · rintro (heq | heq)
          · exact absurd heq h2
          · exact absurd heq h3

lemma tog_isRise_iff {m : ℕ} [NeZero m] (σ : ResOrder m) (g : Fin m) (ord : Bool) (z : ℤ) :
    isRise σ (togPl g ord) z ↔ (modFin m z).val ≠ g.val + 1 ∧ (modFin m z).val ≠ g.val + 2 := by
  have h := tog_isDrop_iff σ g ord z
  constructor
  · intro hr; exact ⟨fun h1 => not_isDrop_and_isRise σ (togPl g ord) z ⟨h.mpr (Or.inl h1), hr⟩,
      fun h2 => not_isDrop_and_isRise σ (togPl g ord) z ⟨h.mpr (Or.inr h2), hr⟩⟩
  · intro hne
    exact (isDrop_or_isRise σ (togPl g ord) z).resolve_left fun hd => by
      rcases h.mp hd with h1 | h2 <;> [exact hne.1 h1; exact hne.2 h2]

lemma modFin_togP_add {m : ℕ} (g : Fin m) (d : ℕ) (_hd : d ≤ m + 1) :
    (modFin m (togP g + (d : ℤ))).val = (g.val + 1 + d) % (m + 2) := by
  change (((g.val : ℤ) + 1 + (d : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = (g.val + 1 + d) % (m + 2)
  have h1 : (g.val : ℤ) + 1 + (d : ℤ) = ((g.val + 1 + d : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, ← Int.natCast_emod, Int.toNat_natCast]

/-- Every step at `togP g + d` for `2 ≤ d ≤ m + 1` is a rise! -/
lemma tog_isRise_of_range {m : ℕ} [NeZero m] (σ : ResOrder m) (g : Fin m) (ord : Bool)
    {d : ℕ} (hd1 : 2 ≤ d) (hd2 : d ≤ m + 1) :
    isRise σ (togPl g ord) (togP g + (d : ℤ)) := by
  rw [tog_isRise_iff, modFin_togP_add g d hd2]
  have hg := g.isLt
  constructor <;> intro heq
  · by_cases hlt : g.val + 1 + d < m + 2
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have hsub : g.val + 1 + d = (m + 2) + (g.val + 1 + d - (m + 2)) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq; omega
  · by_cases hlt : g.val + 1 + d < m + 2
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have hsub : g.val + 1 + d = (m + 2) + (g.val + 1 + d - (m + 2)) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq; omega

/-- Helper: `modFin m (a + b) = modFin m a` iff `m + 2 ∣ b`, and `togP g + d` for `d = 0, 1` are
drops. -/
lemma tog_isDrop_zero {m : ℕ} [NeZero m] (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    isDrop σ (togPl g ord) (togP g) := by
  rw [tog_isDrop_iff]; left
  have := modFin_togP_add g 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at this
  rw [this, Nat.mod_eq_of_lt (by have := g.isLt; omega)]

lemma tog_isDrop_one {m : ℕ} [NeZero m] (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    isDrop σ (togPl g ord) (togP g + 1) := by
  rw [tog_isDrop_iff]; right
  have := modFin_togP_add g 1 (by omega)
  simp only [Nat.cast_one] at this
  rw [this, Nat.mod_eq_of_lt (by have := g.isLt; omega)]

/-- In `togPl g ord`, if `[a, a + len)` (`1 ≤ len ≤ m + 2`) contains no drop, `y` increases. -/
lemma tog_y_gt_of_all_rises {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (a : ℤ) {len : ℕ} (hlen : 1 ≤ len)
    (hall : ∀ i < len, isRise σ (togPl g ord) (a + (i : ℤ))) :
    (liftVert T σ (togPl g ord) a).2 < (liftVert T σ (togPl g ord) (a + len)).2 := by
  have hdiff := congrArg Prod.snd (liftVert_add_nat T σ (togPl g ord) a len)
  simp only [Prod.snd_sub, Prod.snd_sum] at hdiff
  have hpos : 0 < ∑ i ∈ Finset.range len,
      (resStep T σ (togPl g ord) (modFin m (a + (i : ℤ)))).2 := by
    refine Finset.sum_pos (fun i hi => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hr := resStep_y_of_isRise T σ (togPl g ord) _ (hall i (Finset.mem_range.mp hi))
    linarith [le_max_left T.δ₁ T.δ₂, T.δ₁_pos]
  linarith

/-- Every `u ∈ remoteU g` lies strictly inside the vertical slab of EVERY slot `k : Fin (m + 2)`
(for `u ≠ k`). -/
lemma tog_remoteU_inSlab {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (k : Fin (m + 2)) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ m + 1)
    (hu : modFin m ((k.val : ℤ) + (r : ℤ)) ∈ remoteU g) :
    inSlab T σ (togPl g ord) k r := by
  set pl := togPl g ord
  have hm := T.hm
  -- Since `k + r` is in `remoteU g` (`4 ≤ d ≤ m`), both `[k, k + r)` and `[k + r, k + m + 2)`
  -- contain at least 2 rises or consist entirely of rises.
  rcases Finset.mem_image.mp hu with ⟨d, hd, hdeq⟩
  have hd_lo : 4 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_hi : d ≤ m := (Finset.mem_Icc.mp hd).2
  -- Helper: any interval `[a, a + len)` (`1 ≤ len ≤ m + 1`) ending at `togP g + d` (`4 ≤ d ≤ m`)
  -- has `liftVert (a + len).2 > liftVert a.2`.
  have hpos_end : ∀ (a : ℤ) (len : ℕ), 1 ≤ len → len ≤ m + 1 →
      modFin m (a + (len : ℤ)) = modFin m (togP g + (d : ℤ)) →
      (liftVert T σ pl a).2 < (liftVert T σ pl (a + (len : ℤ))).2 := by
    intro a len h1 h2 hmod
    have hperR : ∀ z : ℤ, isRise σ pl z ↔ isRise σ pl (z + ((m + 2 : ℕ) : ℤ)) := fun z => by
      unfold isRise; rw [resIdx_add_period]
    -- Last two steps before `a + len` are at `d - 1` and `d - 2` (both rises).
    -- BOTH are rises!
    have hlast1 : isRise σ pl (a + ((len - 1 : ℕ) : ℤ)) := by
      have hm1 : modFin m (a + ((len - 1 : ℕ) : ℤ)) = modFin m (togP g + ((d - 1 : ℕ) : ℤ)) := by
        have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
        have hv : ((a + (len : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
            ((togP g + (d : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat := congrArg Fin.val hmod
        have hnn1 := Int.emod_nonneg (a + (len : ℤ)) hpos.ne'
        have hnn2 := Int.emod_nonneg (togP g + (d : ℤ)) hpos.ne'
        have heq : (a + (len : ℤ)) % ((m + 2 : ℕ) : ℤ) =
            (togP g + (d : ℤ)) % ((m + 2 : ℕ) : ℤ) := by omega
        apply Fin.ext
        change ((a + ((len - 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
          ((togP g + ((d - 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
        have hsub1 : a + ((len - 1 : ℕ) : ℤ) = (a + (len : ℤ)) - 1 := by omega
        have hsub2 : togP g + ((d - 1 : ℕ) : ℤ) = (togP g + (d : ℤ)) - 1 := by omega
        rw [hsub1, hsub2, Int.sub_emod, heq, ← Int.sub_emod]
      unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
      exact tog_isRise_of_range σ g ord (by omega) (by omega)
    by_cases hlen1 : len = 1
    · subst hlen1
      exact tog_y_gt_of_all_rises T σ g ord a le_rfl fun i hi => by
        have : i = 0 := by omega
        subst this; simpa using hlast1
    · have hlast2 : isRise σ pl (a + ((len - 2 : ℕ) : ℤ)) := by
        have hm2 : modFin m (a + ((len - 2 : ℕ) : ℤ)) = modFin m (togP g + ((d - 2 : ℕ) : ℤ)) := by
          have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
          have hv : ((a + (len : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
              ((togP g + (d : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat := congrArg Fin.val hmod
          have hnn1 := Int.emod_nonneg (a + (len : ℤ)) hpos.ne'
          have hnn2 := Int.emod_nonneg (togP g + (d : ℤ)) hpos.ne'
          have heq : (a + (len : ℤ)) % ((m + 2 : ℕ) : ℤ) =
              (togP g + (d : ℤ)) % ((m + 2 : ℕ) : ℤ) := by omega
          apply Fin.ext
          change ((a + ((len - 2 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
            ((togP g + ((d - 2 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
          have hsub1 : a + ((len - 2 : ℕ) : ℤ) = (a + (len : ℤ)) - 2 := by omega
          have hsub2 : togP g + ((d - 2 : ℕ) : ℤ) = (togP g + (d : ℤ)) - 2 := by omega
          rw [hsub1, hsub2, Int.sub_emod, heq, ← Int.sub_emod]
        unfold isRise; rw [resIdx_congr_modFin σ pl hm2]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      have := sum_y_pos_of_two_rises T σ pl a (len := len) (by omega)
        (i₁ := len - 2) (i₂ := len - 1) (by omega) (by omega) (by omega) hlast2 hlast1
      linarith
  -- Similarly, any interval `[a, a + len)` starting at `togP g + d` (`4 ≤ d ≤ m`) has
  -- `liftVert (a + len).2 > liftVert a.2` (first two steps at `d, d + 1` are rises).
  have hpos_start : ∀ (a : ℤ) (len : ℕ), 1 ≤ len → len ≤ m + 1 →
      modFin m a = modFin m (togP g + (d : ℤ)) →
      (liftVert T σ pl a).2 < (liftVert T σ pl (a + (len : ℤ))).2 := by
    intro a len h1 h2 hmod
    have hfirst0 : isRise σ pl (a + ((0 : ℕ) : ℤ)) := by
      simp only [Nat.cast_zero, add_zero]
      unfold isRise; rw [resIdx_congr_modFin σ pl hmod]
      exact tog_isRise_of_range σ g ord (by omega) (by omega)
    by_cases hlen1 : len = 1
    · subst hlen1
      exact tog_y_gt_of_all_rises T σ g ord a le_rfl fun i hi => by
        have : i = 0 := by omega
        subst this; exact hfirst0
    · have hfirst1 : isRise σ pl (a + ((1 : ℕ) : ℤ)) := by
        have hm1 : modFin m (a + ((1 : ℕ) : ℤ)) = modFin m (togP g + ((d + 1 : ℕ) : ℤ)) := by
          have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
          have hv : (a % ((m + 2 : ℕ) : ℤ)).toNat =
              ((togP g + (d : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat := congrArg Fin.val hmod
          have hnn1 := Int.emod_nonneg a hpos.ne'
          have hnn2 := Int.emod_nonneg (togP g + (d : ℤ)) hpos.ne'
          have heq : a % ((m + 2 : ℕ) : ℤ) = (togP g + (d : ℤ)) % ((m + 2 : ℕ) : ℤ) := by omega
          apply Fin.ext
          change ((a + ((1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
            ((togP g + ((d + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
          have hadd : togP g + ((d + 1 : ℕ) : ℤ) = (togP g + (d : ℤ)) + 1 := by push_cast; ring
          rw [Nat.cast_one, hadd, Int.add_emod, heq, ← Int.add_emod]
        unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      have := sum_y_pos_of_two_rises T σ pl a (len := len) (by omega)
        (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) hfirst0 hfirst1
      linarith
  constructor
  · exact (hpos_end (k.val : ℤ) r hr1 hr2 hdeq.symm).le
  · have htop := hpos_start ((k.val : ℤ) + (r : ℤ)) (m + 2 - r) (by omega) (by omega) hdeq.symm
    have hsum : (k.val : ℤ) + (r : ℤ) + ((m + 2 - r : ℕ) : ℤ) =
        (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) := by omega
    rw [hsum] at htop
    exact htop.le

/-- Left-valid slot in a together placement: every remote vertex `u ∈ U \ {k}` lies strictly left
of `k`. -/
def IsTogLeft {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (k : Fin (m + 2)) : Prop :=
  k ∈ validSlots T σ (togPl g ord) ∧
  ∀ u ∈ remoteU g, u ≠ k →
    (liftVert T σ (togPl g ord) (u.val : ℤ)).1 < (liftVert T σ (togPl g ord) (k.val : ℤ)).1

/-- Right-valid slot in a together placement: every remote vertex `u ∈ U \ {k}` lies strictly right
of `k`. -/
def IsTogRight {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (k : Fin (m + 2)) : Prop :=
  k ∈ validSlots T σ (togPl g ord) ∧
  ∀ u ∈ remoteU g, u ≠ k →
    (liftVert T σ (togPl g ord) (k.val : ℤ)).1 < (liftVert T σ (togPl g ord) (u.val : ℤ)).1

/-- `x`-coordinate of `liftVert` depends only on `modFin m z`. -/
lemma liftVert_x_congr_modFin {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) {z₁ z₂ : ℤ} (h : modFin m z₁ = modFin m z₂) :
    (liftVert T σ pl z₁).1 = (liftVert T σ pl z₂).1 := by
  unfold liftVert; simp [h]

lemma liftVert_x_modFin {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (z : ℤ) :
    (liftVert T σ pl ((modFin m z).val : ℤ)).1 = (liftVert T σ pl z).1 :=
  liftVert_x_congr_modFin T σ pl (modFin_val_self (modFin m z))

/-- Every valid slot in `togPl g ord` is either `IsTogLeft` or `IsTogRight` (mutually exclusive). -/
lemma tog_valid_left_or_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (k : Fin (m + 2))
    (hk : k ∈ validSlots T σ (togPl g ord)) :
    IsTogLeft T σ g ord k ∨ IsTogRight T σ g ord k := by
  set pl := togPl g ord
  have hm := T.hm
  -- Map `d ∈ [4, m]` to its distance `r(d) ∈ [0, m + 1]` from `k`.
  -- Every `u ∈ remoteU g` with `u ≠ k` has `1 ≤ r(u) ≤ m + 1`, and consecutive remote vertices
  -- `d, d + 1` (`4 ≤ d < m`) are both in the slab of `k` unless one equals `k`!
  -- If `k ∉ remoteU g`, `d = 4..m` form one contiguous slab chain in the `k`-walk.
  -- If `k ∈ remoteU g` (say `k = vSlot g d₀`), then ALL vertices `r ∈ [1, m + 1]` are in the slab
  -- of `k`! (Because `k` is in `remoteU g`, so `r = 1, ..., m + 1` are all strictly in the slab!)
  have hsame : ∀ u₁ ∈ remoteU g, u₁ ≠ k → ∀ u₂ ∈ remoteU g, u₂ ≠ k →
      ((liftVert T σ pl (u₁.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1 ↔
       (liftVert T σ pl (u₂.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1) := by
    intro u₁ hu₁ hne1 u₂ hu₂ hne2
    -- Helper: if `u = modFin m (togP g + d)` and `u' = modFin m (togP g + (d + 1))` are both ≠ k,
    -- they are consecutive slab vertices in the `k`-walk, hence same side of `k`!
    have hstep : ∀ d : ℕ, 4 ≤ d → d < m →
        modFin m (togP g + (d : ℤ)) ≠ k → modFin m (togP g + ((d + 1 : ℕ) : ℤ)) ≠ k →
        ((liftVert T σ pl ((modFin m (togP g + (d : ℤ))).val : ℤ)).1 <
          (liftVert T σ pl (k.val : ℤ)).1 ↔
         (liftVert T σ pl ((modFin m (togP g + ((d + 1 : ℕ) : ℤ))).val : ℤ)).1 <
          (liftVert T σ pl (k.val : ℤ)).1) := by
      intro d hd1 hd2 hnk1 hnk2
      let u := modFin m (togP g + (d : ℤ))
      let r : ℕ := (m + 2 + u.val - k.val) % (m + 2)
      have hr_lt : r < m + 2 := Nat.mod_lt _ (by omega)
      have hr_pos : 1 ≤ r := by
        by_contra h0; have hz : r = 0 := by omega
        have hu_lt := u.isLt; have hk_lt := k.isLt
        have : u.val = k.val := by
          dsimp only [r] at hz
          by_cases hle : k.val ≤ u.val
          · rw [show m + 2 + u.val - k.val = (m + 2) + (u.val - k.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
        exact hnk1 (Fin.ext this)
      have hmod_r : modFin m ((k.val : ℤ) + (r : ℤ)) = u := by
        apply Fin.ext
        change (((k.val : ℤ) + (r : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = u.val
        have hu_lt := u.isLt; have hk_lt := k.isLt
        have hnat : (k.val : ℤ) + (r : ℤ) = ((k.val + r : ℕ) : ℤ) := by push_cast; rfl
        rw [hnat, ← Int.natCast_emod, Int.toNat_natCast]
        have h1 : (k.val + r) % (m + 2) = (k.val + (m + 2 + u.val - k.val)) % (m + 2) := by
          dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show k.val + (m + 2 + u.val - k.val) = (m + 2) + u.val by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt]
      have hmod_r1 : modFin m ((k.val : ℤ) + ((r + 1 : ℕ) : ℤ)) =
          modFin m (togP g + ((d + 1 : ℕ) : ℤ)) := by
        have hpos : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) := by positivity
        have hv : (((k.val : ℤ) + (r : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
            ((togP g + (d : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat := congrArg Fin.val hmod_r
        have hnn1 := Int.emod_nonneg ((k.val : ℤ) + (r : ℤ)) hpos.ne'
        have hnn2 := Int.emod_nonneg (togP g + (d : ℤ)) hpos.ne'
        have heq : ((k.val : ℤ) + (r : ℤ)) % ((m + 2 : ℕ) : ℤ) =
            (togP g + (d : ℤ)) % ((m + 2 : ℕ) : ℤ) := by omega
        apply Fin.ext
        change (((k.val : ℤ) + ((r + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
          ((togP g + ((d + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
        rw [show (k.val : ℤ) + ((r + 1 : ℕ) : ℤ) = ((k.val : ℤ) + (r : ℤ)) + 1 by push_cast; ring,
            show togP g + ((d + 1 : ℕ) : ℤ) = (togP g + (d : ℤ)) + 1 by push_cast; ring,
            Int.add_emod, heq, ← Int.add_emod]
      have hr_le : r ≤ m := by
        by_contra hgt
        have hr_eq : r = m + 1 := by omega
        apply hnk2
        rw [← hmod_r1, hr_eq]
        apply Fin.ext
        change (((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = k.val
        rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by have := k.isLt; omega),
          Int.toNat_natCast]
      have hs1 : inSlab T σ pl k r := tog_remoteU_inSlab T σ g ord k hr_pos (by omega)
        (by rw [hmod_r]; exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, by omega⟩, rfl⟩)
      have hs2 : inSlab T σ pl k (r + 1) := tog_remoteU_inSlab T σ g ord k (by omega) (by omega)
        (by rw [hmod_r1]; exact Finset.mem_image.mpr ⟨d + 1,
          Finset.mem_Icc.mpr ⟨by omega, hd2⟩, rfl⟩)
      have hss := slab_step_same_side T σ pl k hk hr_pos hr_le hs1 hs2
      rw [← liftVert_x_congr_modFin T σ pl (hmod_r.trans (modFin_val_self u).symm),
          ← liftVert_x_congr_modFin T σ pl (hmod_r1.trans (modFin_val_self _).symm)]
      exact hss
    -- If `k ∈ remoteU g`, EVERY `r ∈ [1, m + 1]` is in the slab of `k`, so ALL `u ≠ k` are on the
    -- same side via `slab_chain_same_side`!
    by_cases hkU : k ∈ remoteU g
    · have hall_slab : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → inSlab T σ pl k r := by
        intro r hr1 hr2
        rcases Finset.mem_image.mp hkU with ⟨dk, hdk, hdk_eq⟩
        have hdk1 := (Finset.mem_Icc.mp hdk).1
        have hdk2 := (Finset.mem_Icc.mp hdk).2
        -- Starting at `k = togP g + dk` (`4 ≤ dk ≤ m`), first 2 steps are rises (`dk, dk+1`),
        -- and last 2 steps before `k + m + 2` are rises (`dk-2, dk-1`)!
        have hmod_k : modFin m (k.val : ℤ) = modFin m (togP g + (dk : ℤ)) :=
          (modFin_val_self k).trans hdk_eq.symm
        constructor
        · -- bottom: first step `dk` and second step `dk + 1` are rises
          have hr0 : isRise σ pl ((k.val : ℤ) + ((0 : ℕ) : ℤ)) := by
            simp only [Nat.cast_zero, add_zero]
            unfold isRise; rw [resIdx_congr_modFin σ pl hmod_k]
            exact tog_isRise_of_range σ g ord (by omega) (by omega)
          by_cases hr_1 : r = 1
          · subst hr_1
            exact (tog_y_gt_of_all_rises T σ g ord (k.val : ℤ) le_rfl fun i hi => by
              rw [show i = 0 by omega]; exact hr0).le
          · have hr1' : isRise σ pl ((k.val : ℤ) + ((1 : ℕ) : ℤ)) := by
              have hm1 : modFin m ((k.val : ℤ) + ((1 : ℕ) : ℤ)) =
                  modFin m (togP g + ((dk + 1 : ℕ) : ℤ)) := by
                rw [show togP g + ((dk + 1 : ℕ) : ℤ) = (togP g + (dk : ℤ)) + ((1 : ℕ) : ℤ) by
                  push_cast; ring]
                exact modFin_add_congr hmod_k ((1 : ℕ) : ℤ)
              unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
              exact tog_isRise_of_range σ g ord (by omega) (by omega)
            linarith [sum_y_pos_of_two_rises T σ pl (k.val : ℤ) (len := r) (by omega)
              (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) hr0 hr1']
        · -- top: last step `dk - 1` and second-to-last `dk - 2` are rises
          set s := m + 2 - r
          have hsum_eq : (k.val : ℤ) + (r : ℤ) + (s : ℤ) = (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) := by
            omega
          rw [← hsum_eq]
          have hmod_end : modFin m ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) =
              modFin m (togP g + (dk : ℤ)) := by
            rw [hsum_eq]; apply Fin.ext
            change (((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = _
            rw [Int.add_emod_right]; exact congrArg Fin.val hmod_k
          have hlast1 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ)) := by
            have hm1 : modFin m ((k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ)) =
                modFin m (togP g + ((dk - 1 : ℕ) : ℤ)) := by
              rw [show (k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ) =
                  ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) - 1 by omega,
                  show togP g + ((dk - 1 : ℕ) : ℤ) = (togP g + (dk : ℤ)) - 1 by omega]
              exact modFin_sub_congr hmod_end 1
            unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
            exact tog_isRise_of_range σ g ord (by omega) (by omega)
          by_cases hs1 : s = 1
          · rw [hs1]
            exact (tog_y_gt_of_all_rises T σ g ord ((k.val : ℤ) + (r : ℤ)) le_rfl fun i hi => by
              rw [show i = 0 by omega]; simpa [hs1] using hlast1).le
          · have hlast2 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ)) := by
              have hm2 : modFin m ((k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ)) =
                  modFin m (togP g + ((dk - 2 : ℕ) : ℤ)) := by
                rw [show (k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ) =
                    ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) - 2 by omega,
                    show togP g + ((dk - 2 : ℕ) : ℤ) = (togP g + (dk : ℤ)) - 2 by omega]
                exact modFin_sub_congr hmod_end 2
              unfold isRise; rw [resIdx_congr_modFin σ pl hm2]
              exact tog_isRise_of_range σ g ord (by omega) (by omega)
            linarith [sum_y_pos_of_two_rises T σ pl ((k.val : ℤ) + (r : ℤ)) (len := s) (by omega)
              (i₁ := s - 2) (i₂ := s - 1) (by omega) (by omega) (by omega) hlast2 hlast1]
      have hdist : ∀ u : Fin (m + 2), u ≠ k →
          ((liftVert T σ pl (u.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1 ↔
           (liftVert T σ pl ((k.val : ℤ) + 1)).1 < (liftVert T σ pl (k.val : ℤ)).1) := by
        intro u hne
        let r : ℕ := (m + 2 + u.val - k.val) % (m + 2)
        have hr_lt : r < m + 2 := Nat.mod_lt _ (by omega)
        have hr1 : 1 ≤ r := by
          by_contra h0; have hz : r = 0 := by omega
          have hu_lt := u.isLt; have hk_lt := k.isLt
          have : u.val = k.val := by
            dsimp only [r] at hz
            by_cases hle : k.val ≤ u.val
            · rw [show m + 2 + u.val - k.val = (m + 2) + (u.val - k.val) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
          exact hne (Fin.ext this)
        have hmod : modFin m ((k.val : ℤ) + (r : ℤ)) = u := by
          apply Fin.ext
          change (((k.val : ℤ) + (r : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = u.val
          have hu_lt := u.isLt; have hk_lt := k.isLt
          have hnat : (k.val : ℤ) + (r : ℤ) = ((k.val + r : ℕ) : ℤ) := by push_cast; rfl
          rw [hnat, ← Int.natCast_emod, Int.toNat_natCast]
          have h1 : (k.val + r) % (m + 2) = (k.val + (m + 2 + u.val - k.val)) % (m + 2) := by
            dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, show k.val + (m + 2 + u.val - k.val) = (m + 2) + u.val by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt]
        have hx := liftVert_x_congr_modFin T σ pl (hmod.trans (modFin_val_self u).symm)
        rw [← hx]
        exact (slab_chain_same_side T σ pl k hk (a := 1) (b := r) le_rfl hr1 (by omega)
          (fun j hj1 hj2 => hall_slab j hj1 (by omega))).symm
      exact (hdist u₁ hne1).trans (hdist u₂ hne2).symm
    · -- `k ∉ remoteU g`: chain directly from `d = 4` to any `d ∈ [4, m]`!
      have hchain_d : ∀ d : ℕ, 4 ≤ d → d ≤ m →
          ((liftVert T σ pl ((modFin m (togP g + (4 : ℕ))).val : ℤ)).1 <
            (liftVert T σ pl (k.val : ℤ)).1 ↔
           (liftVert T σ pl ((modFin m (togP g + (d : ℤ))).val : ℤ)).1 <
            (liftVert T σ pl (k.val : ℤ)).1) := by
        intro d hd1 hd2
        induction d, hd1 using Nat.le_induction with
        | base => exact Iff.rfl
        | succ d' hd1' ih =>
          have hnk1 : modFin m (togP g + (d' : ℤ)) ≠ k := fun h =>
            hkU (h ▸ Finset.mem_image.mpr ⟨d', Finset.mem_Icc.mpr ⟨hd1', by omega⟩, rfl⟩)
          have hnk2 : modFin m (togP g + ((d' + 1 : ℕ) : ℤ)) ≠ k := fun h =>
            hkU (h ▸ Finset.mem_image.mpr ⟨d' + 1, Finset.mem_Icc.mpr ⟨by omega, hd2⟩, rfl⟩)
          exact (ih (by omega)).trans (hstep d' hd1' (by omega) hnk1 hnk2)
      rcases Finset.mem_image.mp hu₁ with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨d₂, hd₂, rfl⟩
      exact (hchain_d d₁ (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₁).2).symm.trans
        (hchain_d d₂ (Finset.mem_Icc.mp hd₂).1 (Finset.mem_Icc.mp hd₂).2)
  -- Pick a witness `u₀ ∈ remoteU g` with `u₀ ≠ k` (since `|remoteU g| = m - 3 ≥ 3`).
  have hcard : 2 ≤ (remoteU g).card := by
    have hinj : ∀ a ∈ Finset.Icc 4 m, ∀ b ∈ Finset.Icc 4 m,
        modFin m (togP g + (a : ℤ)) = modFin m (togP g + (b : ℤ)) → a = b := by
      intro a ha b hb heq
      have ha1 := (Finset.mem_Icc.mp ha).1; have ha2 := (Finset.mem_Icc.mp ha).2
      have hb1 := (Finset.mem_Icc.mp hb).1; have hb2 := (Finset.mem_Icc.mp hb).2
      have hv := congrArg Fin.val heq
      rw [modFin_togP_add g a (by omega), modFin_togP_add g b (by omega)] at hv
      have hdiv : ((m + 2 : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
        have h1 : ((g.val + 1 + a : ℕ) : ℤ) % ((m + 2 : ℕ) : ℤ) =
            ((g.val + 1 + b : ℕ) : ℤ) % ((m + 2 : ℕ) : ℤ) := by
          rw [← Int.natCast_emod, ← Int.natCast_emod, hv]
        have : ((a : ℤ) - (b : ℤ)) = ((g.val + 1 + a : ℕ) : ℤ) - ((g.val + 1 + b : ℕ) : ℤ) := by
          push_cast; ring
        rw [this]
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
      rcases hdiv with ⟨q, hq⟩
      push_cast at hq
      have hq0 : q = 0 := by
        have hm' : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        have ha' : (a : ℤ) ≤ (m : ℤ) := by exact_mod_cast ha2
        have hb' : (b : ℤ) ≤ (m : ℤ) := by exact_mod_cast hb2
        rcases lt_trichotomy q 0 with hlt | rfl | hgt
        · have hqle : q ≤ -1 := by omega
          nlinarith
        · rfl
        · have hqge : 1 ≤ q := by omega
          nlinarith
      rw [hq0, mul_zero] at hq; omega
    rw [remoteU, Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), Nat.card_Icc]
    omega
  obtain ⟨u₀, hu₀, hne0⟩ : ∃ u₀ ∈ remoteU g, u₀ ≠ k := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (remoteU g).card)
    by_cases hak : a = k
    · exact ⟨b, hb, fun h => hab (hak.trans h.symm)⟩
    · exact ⟨a, ha, hak⟩
  have hne_x : ∀ u : Fin (m + 2), u ≠ k →
      (liftVert T σ pl (u.val : ℤ)).1 ≠ (liftVert T σ pl (k.val : ℤ)).1 := by
    intro u hne
    let r : ℕ := (m + 2 + u.val - k.val) % (m + 2)
    have hr_lt : r < m + 2 := Nat.mod_lt _ (by omega)
    have hr1 : 1 ≤ r := by
      by_contra h0; have hz : r = 0 := by omega
      have hu_lt := u.isLt; have hk_lt := k.isLt
      have : u.val = k.val := by
        dsimp only [r] at hz
        by_cases hle : k.val ≤ u.val
        · rw [show m + 2 + u.val - k.val = (m + 2) + (u.val - k.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
      exact hne (Fin.ext this)
    have hmod : modFin m ((k.val : ℤ) + (r : ℤ)) = u := by
      apply Fin.ext
      change (((k.val : ℤ) + (r : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = u.val
      have hu_lt := u.isLt; have hk_lt := k.isLt
      have hnat : (k.val : ℤ) + (r : ℤ) = ((k.val + r : ℕ) : ℤ) := by push_cast; rfl
      rw [hnat, ← Int.natCast_emod, Int.toNat_natCast]
      have h1 : (k.val + r) % (m + 2) = (k.val + (m + 2 + u.val - k.val)) % (m + 2) := by
        dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show k.val + (m + 2 + u.val - k.val) = (m + 2) + u.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt]
    rw [← liftVert_x_congr_modFin T σ pl (hmod.trans (modFin_val_self u).symm)]
    exact liftVert_x_ne T σ pl k hr1 (by omega)
  rcases lt_or_gt_of_ne (hne_x u₀ hne0) with hlt | hgt
  · left; exact ⟨hk, fun u hu hne => (hsame u hu hne u₀ hu₀ hne0).mpr hlt⟩
  · right
    refine ⟨hk, fun u hu hne => ?_⟩
    exact lt_of_le_of_ne (not_lt.mp fun h => not_lt.mpr hgt.le ((hsame u hu hne u₀ hu₀ hne0).mp h))
      (hne_x u hne).symm

/-- `remoteU g` has cardinality `m - 3 ≥ 3`. -/
lemma card_remoteU {m : ℕ} (T : NormIndDrop m) (g : Fin m) : (remoteU g).card = m - 3 := by
  have hm := T.hm
  have hinj : ∀ a ∈ Finset.Icc 4 m, ∀ b ∈ Finset.Icc 4 m,
      modFin m (togP g + (a : ℤ)) = modFin m (togP g + (b : ℤ)) → a = b := by
    intro a ha b hb heq
    have ha1 := (Finset.mem_Icc.mp ha).1; have ha2 := (Finset.mem_Icc.mp ha).2
    have hb1 := (Finset.mem_Icc.mp hb).1; have hb2 := (Finset.mem_Icc.mp hb).2
    have hv := congrArg Fin.val heq
    rw [modFin_togP_add g a (by omega), modFin_togP_add g b (by omega)] at hv
    have hdiv : ((m + 2 : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
      have h1 : ((g.val + 1 + a : ℕ) : ℤ) % ((m + 2 : ℕ) : ℤ) =
          ((g.val + 1 + b : ℕ) : ℤ) % ((m + 2 : ℕ) : ℤ) := by
        rw [← Int.natCast_emod, ← Int.natCast_emod, hv]
      have : ((a : ℤ) - (b : ℤ)) = ((g.val + 1 + a : ℕ) : ℤ) - ((g.val + 1 + b : ℕ) : ℤ) := by
        push_cast; ring
      rw [this]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
    rcases hdiv with ⟨q, hq⟩
    push_cast at hq
    have hq0 : q = 0 := by
      have hm' : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have ha' : (a : ℤ) ≤ (m : ℤ) := by exact_mod_cast ha2
      have hb' : (b : ℤ) ≤ (m : ℤ) := by exact_mod_cast hb2
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · have hqle : q ≤ -1 := by omega
        nlinarith
      · rfl
      · have hqge : 1 ≤ q := by omega
        nlinarith
    rw [hq0, mul_zero] at hq; omega
  rw [remoteU, Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), Nat.card_Icc]
  omega

lemma not_togLeft_and_togRight {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (k : Fin (m + 2)) :
    ¬ (IsTogLeft T σ g ord k ∧ IsTogRight T σ g ord k) := by
  rintro ⟨hl, hr⟩
  have hm := T.hm
  have hcard : 2 ≤ (remoteU g).card := by rw [card_remoteU T g]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (remoteU g).card)
  by_cases hak : a = k
  · have hbk : b ≠ k := fun h => hab (hak.trans h.symm)
    linarith [hl.2 b hb hbk, hr.2 b hb hbk]
  · linarith [hl.2 a ha hak, hr.2 a ha hak]

/-- If `k ∈ remoteU g` is `IsTogLeft`, then NO other slot `k' ≠ k` can be `IsTogLeft`
(and symmetrically for `IsTogRight`). -/
lemma tog_remoteU_unique_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {k k' : Fin (m + 2)}
    (hkU : k ∈ remoteU g) (hL : IsTogLeft T σ g ord k) (hL' : IsTogLeft T σ g ord k') :
    k' = k := by
  by_contra hne
  set pl := togPl g ord
  have hm := T.hm
  -- Since `k ∈ remoteU g`, EVERY `r ∈ [1, m + 1]` is in the slab of `k`, so `(V k').1 < (V k).1`!
  -- Meanwhile `hL'` says `(V k).1 < (V k').1` (since `k ∈ remoteU g` and `k ≠ k'`)!
  have h1 : (liftVert T σ pl (k.val : ℤ)).1 < (liftVert T σ pl (k'.val : ℤ)).1 :=
    hL'.2 k hkU (Ne.symm hne)
  -- Show `(V k').1 < (V k).1` by chaining from `u₀ ∈ remoteU g \ {k}` to `k'` in `k`'s slab!
  rcases Finset.mem_image.mp hkU with ⟨dk, hdk, hdk_eq⟩
  have hdk1 := (Finset.mem_Icc.mp hdk).1; have hdk2 := (Finset.mem_Icc.mp hdk).2
  have hmod_k : modFin m (k.val : ℤ) = modFin m (togP g + (dk : ℤ)) :=
    (modFin_val_self k).trans hdk_eq.symm
  have hall_slab : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → inSlab T σ pl k r := by
    intro r hr1 hr2
    constructor
    · have hr0 : isRise σ pl ((k.val : ℤ) + ((0 : ℕ) : ℤ)) := by
        simp only [Nat.cast_zero, add_zero]
        unfold isRise; rw [resIdx_congr_modFin σ pl hmod_k]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      by_cases hr_1 : r = 1
      · subst hr_1
        exact (tog_y_gt_of_all_rises T σ g ord (k.val : ℤ) le_rfl fun i hi => by
          rw [show i = 0 by omega]; exact hr0).le
      · have hr1' : isRise σ pl ((k.val : ℤ) + ((1 : ℕ) : ℤ)) := by
          have hm1 : modFin m ((k.val : ℤ) + ((1 : ℕ) : ℤ)) =
              modFin m (togP g + ((dk + 1 : ℕ) : ℤ)) := by
            rw [show togP g + ((dk + 1 : ℕ) : ℤ) = (togP g + (dk : ℤ)) + ((1 : ℕ) : ℤ) by
              push_cast; ring]
            exact modFin_add_congr hmod_k ((1 : ℕ) : ℤ)
          unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
          exact tog_isRise_of_range σ g ord (by omega) (by omega)
        linarith [sum_y_pos_of_two_rises T σ pl (k.val : ℤ) (len := r) (by omega)
          (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) hr0 hr1']
    · set s := m + 2 - r
      have hsum_eq : (k.val : ℤ) + (r : ℤ) + (s : ℤ) = (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) := by omega
      rw [← hsum_eq]
      have hmod_end : modFin m ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) =
          modFin m (togP g + (dk : ℤ)) := by
        rw [hsum_eq]; apply Fin.ext
        change (((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = _
        rw [Int.add_emod_right]; exact congrArg Fin.val hmod_k
      have hlast1 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ)) := by
        have hm1 : modFin m ((k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ)) =
            modFin m (togP g + ((dk - 1 : ℕ) : ℤ)) := by
          rw [show (k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ) =
              ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) - 1 by omega,
              show togP g + ((dk - 1 : ℕ) : ℤ) = (togP g + (dk : ℤ)) - 1 by omega]
          exact modFin_sub_congr hmod_end 1
        unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      by_cases hs1 : s = 1
      · rw [hs1]
        exact (tog_y_gt_of_all_rises T σ g ord ((k.val : ℤ) + (r : ℤ)) le_rfl fun i hi => by
          rw [show i = 0 by omega]; simpa [hs1] using hlast1).le
      · have hlast2 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ)) := by
          have hm2 : modFin m ((k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ)) =
              modFin m (togP g + ((dk - 2 : ℕ) : ℤ)) := by
            rw [show (k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ) =
                ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) - 2 by omega,
                show togP g + ((dk - 2 : ℕ) : ℤ) = (togP g + (dk : ℤ)) - 2 by omega]
            exact modFin_sub_congr hmod_end 2
          unfold isRise; rw [resIdx_congr_modFin σ pl hm2]
          exact tog_isRise_of_range σ g ord (by omega) (by omega)
        linarith [sum_y_pos_of_two_rises T σ pl ((k.val : ℤ) + (r : ℤ)) (len := s) (by omega)
          (i₁ := s - 2) (i₂ := s - 1) (by omega) (by omega) (by omega) hlast2 hlast1]
  -- Pick `u₀ ∈ remoteU g` with `u₀ ≠ k`.
  have hcard : 2 ≤ (remoteU g).card := by rw [card_remoteU T g]; omega
  obtain ⟨u₀, hu₀, hne0⟩ : ∃ u₀ ∈ remoteU g, u₀ ≠ k := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (remoteU g).card)
    by_cases hak : a = k
    · exact ⟨b, hb, fun h => hab (hak.trans h.symm)⟩
    · exact ⟨a, ha, hak⟩
  have hlt_all : ∀ u : Fin (m + 2), u ≠ k →
      ((liftVert T σ pl (u.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1 ↔
       (liftVert T σ pl ((k.val : ℤ) + 1)).1 < (liftVert T σ pl (k.val : ℤ)).1) := by
    intro u hne_u
    let r : ℕ := (m + 2 + u.val - k.val) % (m + 2)
    have hr_lt : r < m + 2 := Nat.mod_lt _ (by omega)
    have hr1 : 1 ≤ r := by
      by_contra h0; have hz : r = 0 := by omega
      have hu_lt := u.isLt; have hk_lt := k.isLt
      have : u.val = k.val := by
        dsimp only [r] at hz
        by_cases hle : k.val ≤ u.val
        · rw [show m + 2 + u.val - k.val = (m + 2) + (u.val - k.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
      exact hne_u (Fin.ext this)
    have hmod : modFin m ((k.val : ℤ) + (r : ℤ)) = u := by
      apply Fin.ext
      change (((k.val : ℤ) + (r : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = u.val
      have hu_lt := u.isLt; have hk_lt := k.isLt
      have hnat : (k.val : ℤ) + (r : ℤ) = ((k.val + r : ℕ) : ℤ) := by push_cast; rfl
      rw [hnat, ← Int.natCast_emod, Int.toNat_natCast]
      have h1 : (k.val + r) % (m + 2) = (k.val + (m + 2 + u.val - k.val)) % (m + 2) := by
        dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show k.val + (m + 2 + u.val - k.val) = (m + 2) + u.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt]
    rw [← liftVert_x_congr_modFin T σ pl (hmod.trans (modFin_val_self u).symm)]
    exact (slab_chain_same_side T σ pl k hL.1 (a := 1) (b := r) le_rfl hr1 (by omega)
      (fun j hj1 hj2 => hall_slab j hj1 (by omega))).symm
  have h2 : (liftVert T σ pl (k'.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1 :=
    ((hlt_all k' hne).trans (hlt_all u₀ hne0).symm).mpr (hL.2 u₀ hu₀ hne0)
  linarith

/-- Symmetric version of `tog_remoteU_unique_left` for `IsTogRight`. -/
lemma tog_remoteU_unique_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {k k' : Fin (m + 2)}
    (hkU : k ∈ remoteU g) (hR : IsTogRight T σ g ord k) (hR' : IsTogRight T σ g ord k') :
    k' = k := by
  by_contra hne
  set pl := togPl g ord
  have hm := T.hm
  have h1 : (liftVert T σ pl (k'.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1 :=
    hR'.2 k hkU (Ne.symm hne)
  rcases Finset.mem_image.mp hkU with ⟨dk, hdk, hdk_eq⟩
  have hdk1 := (Finset.mem_Icc.mp hdk).1; have hdk2 := (Finset.mem_Icc.mp hdk).2
  have hmod_k : modFin m (k.val : ℤ) = modFin m (togP g + (dk : ℤ)) :=
    (modFin_val_self k).trans hdk_eq.symm
  have hall_slab : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 → inSlab T σ pl k r := by
    intro r hr1 hr2
    constructor
    · have hr0 : isRise σ pl ((k.val : ℤ) + ((0 : ℕ) : ℤ)) := by
        simp only [Nat.cast_zero, add_zero]
        unfold isRise; rw [resIdx_congr_modFin σ pl hmod_k]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      by_cases hr_1 : r = 1
      · subst hr_1
        exact (tog_y_gt_of_all_rises T σ g ord (k.val : ℤ) le_rfl fun i hi => by
          rw [show i = 0 by omega]; exact hr0).le
      · have hr1' : isRise σ pl ((k.val : ℤ) + ((1 : ℕ) : ℤ)) := by
          have hm1 : modFin m ((k.val : ℤ) + ((1 : ℕ) : ℤ)) =
              modFin m (togP g + ((dk + 1 : ℕ) : ℤ)) := by
            rw [show togP g + ((dk + 1 : ℕ) : ℤ) = (togP g + (dk : ℤ)) + ((1 : ℕ) : ℤ) by
              push_cast; ring]
            exact modFin_add_congr hmod_k ((1 : ℕ) : ℤ)
          unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
          exact tog_isRise_of_range σ g ord (by omega) (by omega)
        linarith [sum_y_pos_of_two_rises T σ pl (k.val : ℤ) (len := r) (by omega)
          (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) hr0 hr1']
    · set s := m + 2 - r
      have hsum_eq : (k.val : ℤ) + (r : ℤ) + (s : ℤ) = (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) := by omega
      rw [← hsum_eq]
      have hmod_end : modFin m ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) =
          modFin m (togP g + (dk : ℤ)) := by
        rw [hsum_eq]; apply Fin.ext
        change (((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = _
        rw [Int.add_emod_right]; exact congrArg Fin.val hmod_k
      have hlast1 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ)) := by
        have hm1 : modFin m ((k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ)) =
            modFin m (togP g + ((dk - 1 : ℕ) : ℤ)) := by
          rw [show (k.val : ℤ) + (r : ℤ) + ((s - 1 : ℕ) : ℤ) =
              ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) - 1 by omega,
              show togP g + ((dk - 1 : ℕ) : ℤ) = (togP g + (dk : ℤ)) - 1 by omega]
          exact modFin_sub_congr hmod_end 1
        unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      by_cases hs1 : s = 1
      · rw [hs1]
        exact (tog_y_gt_of_all_rises T σ g ord ((k.val : ℤ) + (r : ℤ)) le_rfl fun i hi => by
          rw [show i = 0 by omega]; simpa [hs1] using hlast1).le
      · have hlast2 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ)) := by
          have hm2 : modFin m ((k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ)) =
              modFin m (togP g + ((dk - 2 : ℕ) : ℤ)) := by
            rw [show (k.val : ℤ) + (r : ℤ) + ((s - 2 : ℕ) : ℤ) =
                ((k.val : ℤ) + (r : ℤ) + (s : ℤ)) - 2 by omega,
                show togP g + ((dk - 2 : ℕ) : ℤ) = (togP g + (dk : ℤ)) - 2 by omega]
            exact modFin_sub_congr hmod_end 2
          unfold isRise; rw [resIdx_congr_modFin σ pl hm2]
          exact tog_isRise_of_range σ g ord (by omega) (by omega)
        linarith [sum_y_pos_of_two_rises T σ pl ((k.val : ℤ) + (r : ℤ)) (len := s) (by omega)
          (i₁ := s - 2) (i₂ := s - 1) (by omega) (by omega) (by omega) hlast2 hlast1]
  have hcard : 2 ≤ (remoteU g).card := by rw [card_remoteU T g]; omega
  obtain ⟨u₀, hu₀, hne0⟩ : ∃ u₀ ∈ remoteU g, u₀ ≠ k := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (remoteU g).card)
    by_cases hak : a = k
    · exact ⟨b, hb, fun h => hab (hak.trans h.symm)⟩
    · exact ⟨a, ha, hak⟩
  have hlt_all : ∀ u : Fin (m + 2), u ≠ k →
      ((liftVert T σ pl (u.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1 ↔
       (liftVert T σ pl ((k.val : ℤ) + 1)).1 < (liftVert T σ pl (k.val : ℤ)).1) := by
    intro u hne_u
    let r : ℕ := (m + 2 + u.val - k.val) % (m + 2)
    have hr_lt : r < m + 2 := Nat.mod_lt _ (by omega)
    have hr1 : 1 ≤ r := by
      by_contra h0; have hz : r = 0 := by omega
      have hu_lt := u.isLt; have hk_lt := k.isLt
      have : u.val = k.val := by
        dsimp only [r] at hz
        by_cases hle : k.val ≤ u.val
        · rw [show m + 2 + u.val - k.val = (m + 2) + (u.val - k.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
      exact hne_u (Fin.ext this)
    have hmod : modFin m ((k.val : ℤ) + (r : ℤ)) = u := by
      apply Fin.ext
      change (((k.val : ℤ) + (r : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = u.val
      have hu_lt := u.isLt; have hk_lt := k.isLt
      have hnat : (k.val : ℤ) + (r : ℤ) = ((k.val + r : ℕ) : ℤ) := by push_cast; rfl
      rw [hnat, ← Int.natCast_emod, Int.toNat_natCast]
      have h1 : (k.val + r) % (m + 2) = (k.val + (m + 2 + u.val - k.val)) % (m + 2) := by
        dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show k.val + (m + 2 + u.val - k.val) = (m + 2) + u.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt]
    rw [← liftVert_x_congr_modFin T σ pl (hmod.trans (modFin_val_self u).symm)]
    exact (slab_chain_same_side T σ pl k hR.1 (a := 1) (b := r) le_rfl hr1 (by omega)
      (fun j hj1 hj2 => hall_slab j hj1 (by omega))).symm
  have hnot_u0 : ¬ (liftVert T σ pl (u₀.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1 :=
    not_lt.mpr (hR.2 u₀ hu₀ hne0).le
  have hnot_k' : ¬ (liftVert T σ pl (k'.val : ℤ)).1 < (liftVert T σ pl (k.val : ℤ)).1 :=
    fun h => hnot_u0 (((hlt_all k' hne).trans (hlt_all u₀ hne0).symm).mp h)
  exact hnot_k' h1

/-- Every slot `k : Fin (m + 2)` lies either in `remoteU g` or in the 5-slot window
`W₅ = {v_{-1}, v_0, v_1, v_2, v_3}`. -/
lemma mem_remoteU_or_W5 {m : ℕ} (T : NormIndDrop m) (g : Fin m) (k : Fin (m + 2)) :
    k ∈ remoteU g ∨
    k = vSlot g (-1) ∨ k = vSlot g 0 ∨ k = vSlot g 1 ∨ k = vSlot g 2 ∨ k = vSlot g 3 := by
  have hm := T.hm; have hg := g.isLt; have hk := k.isLt
  let d : ℕ := (m + 2 + k.val - (g.val + 1)) % (m + 2)
  have hd_lt : d < m + 2 := Nat.mod_lt _ (by omega)
  have hk_eq : k = modFin m (togP g + (d : ℤ)) := by
    apply Fin.ext
    rw [modFin_togP_add g d (by omega)]
    have h1 : (g.val + 1 + d) % (m + 2) =
        (g.val + 1 + (m + 2 + k.val - (g.val + 1))) % (m + 2) := by
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show g.val + 1 + (m + 2 + k.val - (g.val + 1)) = (m + 2) + k.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  by_cases h4 : 4 ≤ d ∧ d ≤ m
  · left; rw [hk_eq]; exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr h4, rfl⟩
  · right
    have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = m + 1 := by omega
    rcases hcases with hd0 | hd1 | hd2 | hd3 | hdm1
    · right; left; simpa [vSlot, hd0] using hk_eq
    · right; right; left; simpa [vSlot, hd1] using hk_eq
    · right; right; right; left; simpa [vSlot, hd2] using hk_eq
    · right; right; right; right; simpa [vSlot, hd3] using hk_eq
    · left
      rw [hk_eq, hdm1]; unfold vSlot; apply Fin.ext
      change ((togP g + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
        ((togP g + -1) % ((m + 2 : ℕ) : ℤ)).toNat
      rw [show togP g + ((m + 1 : ℕ) : ℤ) = (togP g + -1) + ((m + 2 : ℕ) : ℤ) by
        push_cast; ring, Int.add_emod_right]

/-! ### Section 2: `U`-Component Bounds & `v₁` Slope Condition -/

/-- For each local slot `vSlot g d` (`d ∈ {-1, 0, 1, 2, 3}`), `v_{-1}` and `v_3` lie in its
`U`-connected slab component whenever specified below:
- `v_{-1}` has `v_3` in its `U`-component;
- `v_0` has `v_{-1}` in its `U`-component;
- `v_1` has BOTH `v_{-1}` and `v_3` in its `U`-component;
- `v_2` has `v_3` in its `U`-component;
- `v_3` has `v_{-1}` in its `U`-component. -/
lemma tog_U_comp_v3_of_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = -1 ∨ d = 1 ∨ d = 2)
    (hL : IsTogLeft T σ g ord (vSlot g d)) :
    (liftVert T σ (togPl g ord) (togP g + 3)).1 <
      (liftVert T σ (togPl g ord) (togP g + d)).1 := by
  set pl := togPl g ord
  have hm := T.hm
  set k := vSlot g d
  -- Distance from `vSlot g d` to `v_3` is `r := (3 - d).toNat`, and `r + 1` is `v_4 ∈ U`.
  let r : ℕ := (3 - d).toNat
  have hr_eq : (r : ℤ) = 3 - d := by rcases hd with rfl | rfl | rfl <;> rfl
  have hr1 : 1 ≤ r := by rcases hd with rfl | rfl | rfl <;> omega
  have hr2 : r ≤ m := by rcases hd with rfl | rfl | rfl <;> omega
  have hmod_r : modFin m ((k.val : ℤ) + (r : ℤ)) = modFin m (togP g + 3) := by
    have h := modFin_add_congr (modFin_val_self k) (r : ℤ)
    rwa [show togP g + d + (r : ℤ) = togP g + 3 by linarith] at h
  have hmod_r1 : modFin m ((k.val : ℤ) + ((r + 1 : ℕ) : ℤ)) = modFin m (togP g + (4 : ℕ)) := by
    rw [show (k.val : ℤ) + ((r + 1 : ℕ) : ℤ) = ((k.val : ℤ) + (r : ℤ)) + 1 by push_cast; ring,
        show togP g + ((4 : ℕ) : ℤ) = (togP g + 3) + 1 by push_cast; ring]
    exact modFin_add_congr hmod_r 1
  have hs_r1 : inSlab T σ pl k (r + 1) := tog_remoteU_inSlab T σ g ord k (by omega) (by omega)
    (by rw [hmod_r1]; exact Finset.mem_image.mpr ⟨4, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩)
  have hs_r : inSlab T σ pl k r := by
    constructor
    · -- bottom: `k` to `k + r` is `[d, 3)`
      have hstep_mod : ∀ i : ℕ, modFin m ((k.val : ℤ) + (i : ℤ)) =
          modFin m (togP g + d + (i : ℤ)) := fun i => modFin_add_congr (modFin_val_self k) (i : ℤ)
      rcases hd with rfl | rfl | rfl
      · -- `d = -1`, `r = 4`: steps `i = 0` (`-1`, rise) and `i = 3` (`2`, rise)
        have hr0 : isRise σ pl ((k.val : ℤ) + ((0 : ℕ) : ℤ)) := by
          unfold isRise; rw [resIdx_congr_modFin σ pl (hstep_mod 0)]
          have hmod : modFin m (togP g + -1 + ((0 : ℕ) : ℤ)) =
              modFin m (togP g + ((m + 1 : ℕ) : ℤ)) := by
            apply Fin.ext
            change ((togP g + -1 + ((0 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
              ((togP g + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
            rw [show togP g + ((m + 1 : ℕ) : ℤ) =
                (togP g + -1 + ((0 : ℕ) : ℤ)) + ((m + 2 : ℕ) : ℤ) by
              push_cast; ring, Int.add_emod_right]
          rw [resIdx_congr_modFin σ pl hmod]
          exact tog_isRise_of_range σ g ord (by omega) le_rfl
        have hr3 : isRise σ pl ((k.val : ℤ) + ((3 : ℕ) : ℤ)) := by
          unfold isRise; rw [resIdx_congr_modFin σ pl (hstep_mod 3)]
          rw [show togP g + -1 + ((3 : ℕ) : ℤ) = togP g + ((2 : ℕ) : ℤ) by push_cast; ring]
          exact tog_isRise_of_range σ g ord le_rfl (by omega)
        have hr_eq4 : r = 4 := by omega
        rw [hr_eq4]
        linarith [sum_y_pos_of_two_rises T σ pl (k.val : ℤ) (len := 4) (by omega)
          (i₁ := 0) (i₂ := 3) (by omega) (by omega) (by omega) hr0 hr3]
      · -- `d = 1`, `r = 2`: `t_b` (`-δ_b`) + `R_{i+1}` (`> max(δ₁, δ₂)`) `> 0`
        have hdiff := congrArg Prod.snd (liftVert_add_nat T σ pl (k.val : ℤ) 2)
        simp only [Prod.snd_sub, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Prod.snd_add] at hdiff
        have hd0 : isDrop σ pl ((k.val : ℤ) + ((0 : ℕ) : ℤ)) := by
          unfold isDrop; rw [resIdx_congr_modFin σ pl (hstep_mod 0), Nat.cast_zero, add_zero]
          exact tog_isDrop_one σ g ord
        have hr1' : isRise σ pl ((k.val : ℤ) + ((1 : ℕ) : ℤ)) := by
          unfold isRise; rw [resIdx_congr_modFin σ pl (hstep_mod 1)]
          rw [show togP g + 1 + ((1 : ℕ) : ℤ) = togP g + ((2 : ℕ) : ℤ) by push_cast; ring]
          exact tog_isRise_of_range σ g ord le_rfl (by omega)
        have hy1 := resStep_y_of_isRise T σ pl _ hr1'
        have hr_eq2 : r = 2 := by omega
        rw [hr_eq2]
        rcases resStep_y_of_isDrop T σ pl _ hd0 with h0 | h0 <;>
          linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
      · -- `d = 2`, `r = 1`: single rise `R_{i+1}`
        have hr0 : isRise σ pl ((k.val : ℤ) + ((0 : ℕ) : ℤ)) := by
          unfold isRise; rw [resIdx_congr_modFin σ pl (hstep_mod 0)]
          rw [show togP g + 2 + ((0 : ℕ) : ℤ) = togP g + ((2 : ℕ) : ℤ) by push_cast; ring]
          exact tog_isRise_of_range σ g ord le_rfl (by omega)
        have hr_eq1 : r = 1 := by omega
        rw [hr_eq1]
        exact (tog_y_gt_of_all_rises T σ g ord (k.val : ℤ) le_rfl fun i hi => by
          rw [show i = 0 by omega]; exact hr0).le
    · -- top: `k + r` (`v_3`) to `k + m + 2` starts with `v_3 → v_4 → v_5` (both rises, `d = 3, 4`)!
      set s := m + 2 - r
      have hsum_eq : (k.val : ℤ) + (r : ℤ) + (s : ℤ) = (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) := by omega
      rw [← hsum_eq]
      have hr0 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((0 : ℕ) : ℤ)) := by
        simp only [Nat.cast_zero, add_zero]
        unfold isRise; rw [resIdx_congr_modFin σ pl hmod_r]
        exact tog_isRise_of_range σ g ord (d := 3) (by omega) (by omega)
      have hr1' : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((1 : ℕ) : ℤ)) := by
        have hm1 : modFin m ((k.val : ℤ) + (r : ℤ) + ((1 : ℕ) : ℤ)) =
            modFin m (togP g + ((4 : ℕ) : ℤ)) := by
          have hcast : (k.val : ℤ) + (r : ℤ) + ((1 : ℕ) : ℤ) = (k.val : ℤ) + ((r + 1 : ℕ) : ℤ) := by
            push_cast; ring
          rw [hcast]; exact hmod_r1
        unfold isRise; rw [resIdx_congr_modFin σ pl hm1]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      linarith [sum_y_pos_of_two_rises T σ pl ((k.val : ℤ) + (r : ℤ)) (len := s) (by omega)
        (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) hr0 hr1']
  have hss := slab_step_same_side T σ pl k hL.1 hr1 hr2 hs_r hs_r1
  have hu4 : modFin m (togP g + (4 : ℕ)) ∈ remoteU g :=
    Finset.mem_image.mpr ⟨4, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hne4 : modFin m (togP g + (4 : ℕ)) ≠ k := by
    intro heq
    have heq' : (togP g + (4 : ℕ)) % ((m + 2 : ℕ) : ℤ) =
        (togP g + d) % ((m + 2 : ℕ) : ℤ) := (modFin_eq_iff _ _).mp heq
    have hdiv : ((m + 2 : ℕ) : ℤ) ∣ (4 - d) := by
      have : (4 : ℤ) - d = (togP g + (4 : ℕ)) - (togP g + d) := by push_cast; ring
      rw [this]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, heq', sub_self, Int.zero_emod])
    rcases hdiv with ⟨q, hq⟩
    push_cast at hq
    have hm' : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · have hqle : q ≤ -1 := by omega
        rcases hd with rfl | rfl | rfl <;> nlinarith
      · rfl
      · have hqge : 1 ≤ q := by omega
        rcases hd with rfl | rfl | rfl <;> nlinarith
    rw [hq0, mul_zero] at hq
    rcases hd with rfl | rfl | rfl <;> omega
  have hlt4 := hL.2 _ hu4 hne4
  rw [liftVert_x_modFin] at hlt4
  rw [← liftVert_x_congr_modFin T σ pl hmod_r1] at hlt4
  have hlt_r := hss.mpr hlt4
  rw [liftVert_x_congr_modFin T σ pl hmod_r,
      liftVert_x_congr_modFin T σ pl (modFin_val_self k)] at hlt_r
  exact hlt_r

/-- Mirror of `tog_U_comp_v3_of_left` for `v_{-1}` (`d ∈ {0, 1, 3}`). -/
lemma tog_U_comp_vm1_of_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {d : ℤ} (hd : d = 0 ∨ d = 1 ∨ d = 3)
    (hL : IsTogLeft T σ g ord (vSlot g d)) :
    (liftVert T σ (togPl g ord) (togP g - 1)).1 <
      (liftVert T σ (togPl g ord) (togP g + d)).1 := by
  set pl := togPl g ord
  have hm := T.hm
  set k := vSlot g d
  -- `r := m + 1 - d.toNat` gives `k + r ≡ togP g - 1` (`v_{-1}`), and `k + (r - 1) ≡ v_{-2} ∈ U`!
  let r : ℕ := m + 1 - d.toNat
  have hr_eq : (r : ℤ) = (m + 2 : ℕ) - 1 - d := by rcases hd with rfl | rfl | rfl <;> omega
  have hr1 : 2 ≤ r := by rcases hd with rfl | rfl | rfl <;> omega
  have hr2 : r ≤ m + 1 := by rcases hd with rfl | rfl | rfl <;> omega
  have hmod_r : modFin m ((k.val : ℤ) + (r : ℤ)) = modFin m (togP g - 1) := by
    have h := modFin_add_congr (modFin_val_self k) (r : ℤ)
    rw [h, modFin_eq_iff, hr_eq,
      show togP g + d + (((m + 2 : ℕ) : ℤ) - 1 - d) = (togP g - 1) + ((m + 2 : ℕ) : ℤ) by ring,
      Int.add_emod_right]
  have hmod_rm1 : modFin m ((k.val : ℤ) + ((r - 1 : ℕ) : ℤ)) = modFin m (togP g + (m : ℕ)) := by
    rw [show (k.val : ℤ) + ((r - 1 : ℕ) : ℤ) = ((k.val : ℤ) + (r : ℤ)) - 1 by omega]
    rw [modFin_sub_congr hmod_r 1, modFin_eq_iff,
      show togP g + (m : ℕ) = (togP g - 1 - 1) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      Int.add_emod_right]
  have hs_rm1 : inSlab T σ pl k (r - 1) := tog_remoteU_inSlab T σ g ord k (by omega) (by omega)
    (by rw [hmod_rm1]; exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩)
  have hs_r : inSlab T σ pl k r := by
    constructor
    · -- bottom: ends at `v_{-1}`, preceded by `m` and `m - 1` (both rises).
      have hlast1 : isRise σ pl ((k.val : ℤ) + ((r - 1 : ℕ) : ℤ)) := by
        unfold isRise; rw [resIdx_congr_modFin σ pl hmod_rm1]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      have hlast2 : isRise σ pl ((k.val : ℤ) + ((r - 2 : ℕ) : ℤ)) := by
        have hm2 : modFin m ((k.val : ℤ) + ((r - 2 : ℕ) : ℤ)) =
            modFin m (togP g + ((m - 1 : ℕ) : ℤ)) := by
          rw [show (k.val : ℤ) + ((r - 2 : ℕ) : ℤ) = ((k.val : ℤ) + ((r - 1 : ℕ) : ℤ)) - 1 by omega,
              show togP g + ((m - 1 : ℕ) : ℤ) = (togP g + (m : ℕ)) - 1 by omega]
          exact modFin_sub_congr hmod_rm1 1
        unfold isRise; rw [resIdx_congr_modFin σ pl hm2]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      linarith [sum_y_pos_of_two_rises T σ pl (k.val : ℤ) (len := r) (by omega)
        (i₁ := r - 2) (i₂ := r - 1) (by omega) (by omega) (by omega) hlast2 hlast1]
    · -- top: `[v_{-1}, k + m + 2)` has length `s = d.toNat + 1 ∈ {1, 2, 4}`!
      set s := m + 2 - r
      have hsum_eq : (k.val : ℤ) + (r : ℤ) + (s : ℤ) = (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) := by omega
      rw [← hsum_eq]
      have hstep_mod : ∀ i : ℕ, modFin m ((k.val : ℤ) + (r : ℤ) + (i : ℤ)) =
          modFin m (togP g - 1 + (i : ℤ)) := fun i => modFin_add_congr hmod_r (i : ℤ)
      have hr0 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((0 : ℕ) : ℤ)) := by
        unfold isRise; rw [resIdx_congr_modFin σ pl (hstep_mod 0)]
        have : modFin m (togP g - 1 + ((0 : ℕ) : ℤ)) = modFin m (togP g + ((m + 1 : ℕ) : ℤ)) := by
          apply Fin.ext
          change ((togP g - 1 + ((0 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
            ((togP g + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
          rw [show togP g + ((m + 1 : ℕ) : ℤ) = (togP g - 1 + ((0 : ℕ) : ℤ)) + ((m + 2 : ℕ) : ℤ) by
            push_cast; ring, Int.add_emod_right]
        rw [resIdx_congr_modFin σ pl this]
        exact tog_isRise_of_range σ g ord (by omega) le_rfl
      rcases hd with rfl | rfl | rfl
      · have hs1 : s = 1 := by omega
        rw [hs1]
        exact (tog_y_gt_of_all_rises T σ g ord ((k.val : ℤ) + (r : ℤ)) le_rfl fun i hi => by
          rw [show i = 0 by omega]; exact hr0).le
      · have hs2 : s = 2 := by omega
        rw [hs2]
        have hdiff := congrArg Prod.snd (liftVert_add_nat T σ pl ((k.val : ℤ) + (r : ℤ)) 2)
        simp only [Prod.snd_sub, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Prod.snd_add] at hdiff
        have hd1 : isDrop σ pl ((k.val : ℤ) + (r : ℤ) + ((1 : ℕ) : ℤ)) := by
          unfold isDrop; rw [resIdx_congr_modFin σ pl (hstep_mod 1), Nat.cast_one, sub_add_cancel]
          exact tog_isDrop_zero σ g ord
        have hy0 := resStep_y_of_isRise T σ pl _ hr0
        rcases resStep_y_of_isDrop T σ pl _ hd1 with h1 | h1 <;>
          linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
      · have hs4 : s = 4 := by omega
        rw [hs4]
        have hr3 : isRise σ pl ((k.val : ℤ) + (r : ℤ) + ((3 : ℕ) : ℤ)) := by
          unfold isRise; rw [resIdx_congr_modFin σ pl (hstep_mod 3)]
          rw [show togP g - 1 + ((3 : ℕ) : ℤ) = togP g + ((2 : ℕ) : ℤ) by push_cast; ring]
          exact tog_isRise_of_range σ g ord le_rfl (by omega)
        linarith [sum_y_pos_of_two_rises T σ pl ((k.val : ℤ) + (r : ℤ)) (len := 4) (by omega)
          (i₁ := 0) (i₂ := 3) (by omega) (by omega) (by omega) hr0 hr3]
  have hss := slab_step_same_side T σ pl k hL.1 (r := r - 1) (by omega) (by omega) hs_rm1
    (by simpa [show r - 1 + 1 = r by omega] using hs_r)
  have hum : modFin m (togP g + (m : ℕ)) ∈ remoteU g :=
    Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hnem : modFin m (togP g + (m : ℕ)) ≠ k := by
    intro heq
    have heq' : (togP g + (m : ℕ)) % ((m + 2 : ℕ) : ℤ) =
        (togP g + d) % ((m + 2 : ℕ) : ℤ) := (modFin_eq_iff _ _).mp heq
    have hdiv : ((m + 2 : ℕ) : ℤ) ∣ ((m : ℤ) - d) := by
      have : (m : ℤ) - d = (togP g + (m : ℕ)) - (togP g + d) := by ring
      rw [this]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, heq', sub_self, Int.zero_emod])
    rcases hdiv with ⟨q, hq⟩
    push_cast at hq
    have hm' : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · have hqle : q ≤ -1 := by omega
        rcases hd with rfl | rfl | rfl <;> nlinarith
      · rfl
      · have hqge : 1 ≤ q := by omega
        rcases hd with rfl | rfl | rfl <;> nlinarith
    rw [hq0, mul_zero] at hq
    rcases hd with rfl | rfl | rfl <;> omega
  have hltm := hL.2 _ hum hnem
  rw [liftVert_x_modFin, ← liftVert_x_congr_modFin T σ pl hmod_rm1] at hltm
  have hlt_r := hss.mp hltm
  rw [show r - 1 + 1 = r by omega] at hlt_r
  rw [liftVert_x_congr_modFin T σ pl hmod_r,
      liftVert_x_congr_modFin T σ pl (modFin_val_self k)] at hlt_r
  exact hlt_r

/-- **`v₁` Slope Condition (Left-valid)**: if `vSlot g 1` is `IsTogLeft`, then
`slope t_a < slope R_i` and `slope R_{i+1} < slope t_b`. -/
lemma tog_v1_slope_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hL : IsTogLeft T σ g ord (vSlot g 1)) :
    slope (resStep T σ (togPl g ord) (modFin m (togP g))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g - 1))) ∧
    slope (resStep T σ (togPl g ord) (modFin m (togP g + 2))) <
      slope (resStep T σ (togPl g ord) (modFin m (togP g + 1))) := by
  set pl := togPl g ord
  have hm := T.hm
  set k := vSlot g 1
  set Ri := resStep T σ pl (modFin m (togP g - 1))
  set ta := resStep T σ pl (modFin m (togP g))
  set tb := resStep T σ pl (modFin m (togP g + 1))
  set Ri1 := resStep T σ pl (modFin m (togP g + 2))
  have hr_i : isRise σ pl (togP g - 1) := by
    have : modFin m (togP g - 1) = modFin m (togP g + ((m + 1 : ℕ) : ℤ)) := by
      apply Fin.ext
      change ((togP g - 1) % ((m + 2 : ℕ) : ℤ)).toNat =
        ((togP g + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat
      rw [show togP g + ((m + 1 : ℕ) : ℤ) = (togP g - 1) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.add_emod_right]
    unfold isRise; rw [resIdx_congr_modFin σ pl this]
    exact tog_isRise_of_range σ g ord (by omega) le_rfl
  have hr_i1 : isRise σ pl (togP g + 2) := tog_isRise_of_range σ g ord (d := 2) le_rfl (by omega)
  have hd_a : isDrop σ pl (togP g) := tog_isDrop_zero σ g ord
  have hd_b : isDrop σ pl (togP g + 1) := tog_isDrop_one σ g ord
  have hRi_y : max T.δ₁ T.δ₂ < Ri.2 := resStep_y_of_isRise T σ pl _ hr_i
  have hRi1_y : max T.δ₁ T.δ₂ < Ri1.2 := resStep_y_of_isRise T σ pl _ hr_i1
  have hta_y : ta.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ hd_a
  have htb_y : tb.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ hd_b
  have hRi_pos : 0 < Ri.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hRi_y
  have hRi1_pos : 0 < Ri1.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hRi1_y
  have hδa_lt : -ta.2 < Ri.2 := by
    rcases resStep_y_of_isDrop T σ pl _ hd_a with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hδb_lt : -tb.2 < Ri1.2 := by
    rcases resStep_y_of_isDrop T σ pl _ hd_b with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hstep_mod : ∀ z : ℤ, modFin m ((k.val : ℤ) + z) = modFin m (togP g + 1 + z) :=
    fun z => modFin_add_congr (modFin_val_self k) z
  have htop : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl (k.val : ℤ)).1,
       (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  constructor
  · -- `slope ta < slope Ri` from `R_i` (`r = m`) avoiding `u` of `v_1` at `yTop`!
    have hvm1 : (liftVert T σ pl ((k.val : ℤ) + m)).1 < (liftVert T σ pl (k.val : ℤ)).1 := by
      have hm1 : modFin m ((k.val : ℤ) + m) = modFin m (togP g - 1) := by
        rw [hstep_mod]; apply Fin.ext
        change ((togP g + 1 + (m : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
          ((togP g - 1) % ((m + 2 : ℕ) : ℤ)).toNat
        rw [show togP g + 1 + (m : ℤ) = (togP g - 1) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
          Int.add_emod_right]
      rw [liftVert_x_congr_modFin T σ pl hm1, liftVert_x_congr_modFin T σ pl (modFin_val_self k)]
      exact tog_U_comp_vm1_of_left T σ g ord (Or.inr (Or.inl rfl)) hL
    have he1 : liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)) =
        liftVert T σ pl ((k.val : ℤ) + m) + Ri := by
      rw [show (k.val : ℤ) + ((m + 1 : ℕ) : ℤ) = ((k.val : ℤ) + m) + 1 by push_cast; ring,
        liftVert_succ]
      congr 1; unfold Ri; congr 1
      rw [hstep_mod]; apply Fin.ext
      change ((togP g + 1 + (m : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
        ((togP g - 1) % ((m + 2 : ℕ) : ℤ)).toNat
      rw [show togP g + 1 + (m : ℤ) = (togP g - 1) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.add_emod_right]
    have he2 : liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
        liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)) + ta := by
      rw [show (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) = ((k.val : ℤ) + (m + 1 : ℕ)) + 1 by push_cast; ring,
        liftVert_succ]
      congr 1; unfold ta; congr 1
      rw [hstep_mod]; apply Fin.ext
      change ((togP g + 1 + ((m + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat =
        (togP g % ((m + 2 : ℕ) : ℤ)).toNat
      rw [show togP g + 1 + ((m + 1 : ℕ) : ℤ) = togP g + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.add_emod_right]
    have hy_m : (liftVert T σ pl ((k.val : ℤ) + m)).2 <
        (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 := by
      rw [he2, he1]; simp only [Prod.snd_add]; linarith
    have hy_m1 : (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 <
        (liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ))).2 := by
      rw [he2]; simp only [Prod.snd_add]; linarith
    have hy_m_bot : (liftVert T σ pl (k.val : ℤ)).2 <
        (liftVert T σ pl ((k.val : ℤ) + m)).2 := by
      have h1 : isRise σ pl ((k.val : ℤ) + ((1 : ℕ) : ℤ)) := by
        unfold isRise; rw [resIdx_congr_modFin σ pl (hstep_mod ((1 : ℕ) : ℤ))]
        rw [show togP g + 1 + ((1 : ℕ) : ℤ) = togP g + ((2 : ℕ) : ℤ) by push_cast; ring]
        exact tog_isRise_of_range σ g ord le_rfl (by omega)
      have h2 : isRise σ pl ((k.val : ℤ) + ((2 : ℕ) : ℤ)) := by
        unfold isRise; rw [resIdx_congr_modFin σ pl (hstep_mod ((2 : ℕ) : ℤ))]
        rw [show togP g + 1 + ((2 : ℕ) : ℤ) = togP g + ((3 : ℕ) : ℤ) by push_cast; ring]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      linarith [sum_y_pos_of_two_rises T σ pl (k.val : ℤ) (len := m) (by omega)
        (i₁ := 1) (i₂ := 2) (by omega) (by omega) (by omega) h1 h2]
    have hs := segXAt_same_side_of_no_cross_u_top
      (p₁ := liftVert T σ pl ((k.val : ℤ) + m))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)))
      (x := (liftVert T σ pl (k.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (by linarith) ⟨hy_m.le, hy_m1.le⟩ ⟨by linarith, le_rfl⟩ ⟨hy_m_bot.le, hy_m.le⟩
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL.1 (r := m) (by omega) le_rfl
        ⟨z, by
          have hc : (k.val : ℤ) + (m : ℕ) + 1 = (k.val : ℤ) + (m + 1 : ℕ) := by push_cast; ring
          simpa only [hc] using hz1, by rwa [htop]⟩)
    have hlt := hs.1 hvm1
    have hcalc : segXAt (liftVert T σ pl ((k.val : ℤ) + m))
        (liftVert T σ pl ((k.val : ℤ) + (m + 1 : ℕ)))
        (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 =
        (liftVert T σ pl (k.val : ℤ)).1 + (-ta.2) * (slope ta - slope Ri) := by
      have hxtop : (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).1 =
          (liftVert T σ pl (k.val : ℤ)).1 := by rw [liftVert_add_period]; simp
      unfold segXAt slope
      rw [← hxtop, he2, he1]; simp only [Prod.fst_add, Prod.snd_add]
      have h1 : Ri.2 ≠ 0 := hRi_pos.ne'; have h2 : ta.2 ≠ 0 := hta_y.ne
      field_simp [h1, h2]; ring
    rw [hcalc] at hlt; nlinarith
  · -- `slope Ri1 < slope tb` from `R_{i+1}` (`r = 1`) avoiding `u` of `v_1` at `y = (V k).2`!
    have hv3 : (liftVert T σ pl ((k.val : ℤ) + 2)).1 < (liftVert T σ pl (k.val : ℤ)).1 := by
      have hm2 : modFin m ((k.val : ℤ) + 2) = modFin m (togP g + 3) := by
        rw [hstep_mod, add_assoc]; norm_num
      rw [liftVert_x_congr_modFin T σ pl hm2, liftVert_x_congr_modFin T σ pl (modFin_val_self k)]
      exact tog_U_comp_v3_of_left T σ g ord (Or.inr (Or.inl rfl)) hL
    have he1 : liftVert T σ pl ((k.val : ℤ) + 1) = liftVert T σ pl (k.val : ℤ) + tb := by
      rw [liftVert_succ]; congr 1; unfold tb; congr 1
      simpa using hstep_mod 0
    have he2 : liftVert T σ pl ((k.val : ℤ) + 2) = liftVert T σ pl ((k.val : ℤ) + 1) + Ri1 := by
      rw [show (k.val : ℤ) + 2 = ((k.val : ℤ) + 1) + 1 by ring, liftVert_succ]
      congr 1; unfold Ri1; congr 1
      simpa [add_assoc] using hstep_mod 1
    have hy1 : (liftVert T σ pl ((k.val : ℤ) + 1)).2 < (liftVert T σ pl (k.val : ℤ)).2 := by
      rw [he1]; simp only [Prod.snd_add]; linarith
    have hy2 : (liftVert T σ pl (k.val : ℤ)).2 < (liftVert T σ pl ((k.val : ℤ) + 2)).2 := by
      rw [he2, he1]; simp only [Prod.snd_add]; linarith
    have hy2_top : (liftVert T σ pl ((k.val : ℤ) + 2)).2 <
        (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2 := by
      have hsum : (k.val : ℤ) + 2 + ((m : ℕ) : ℤ) = (k.val : ℤ) + ((m + 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [← hsum]
      have h1 : isRise σ pl ((k.val : ℤ) + 2 + ((0 : ℕ) : ℤ)) := by
        unfold isRise; rw [show (k.val : ℤ) + 2 + ((0 : ℕ) : ℤ) = (k.val : ℤ) + 2 by simp,
          resIdx_congr_modFin σ pl (hstep_mod 2)]
        rw [show togP g + 1 + 2 = togP g + ((3 : ℕ) : ℤ) by push_cast; ring]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      have h2 : isRise σ pl ((k.val : ℤ) + 2 + ((1 : ℕ) : ℤ)) := by
        unfold isRise
        rw [show (k.val : ℤ) + 2 + ((1 : ℕ) : ℤ) = (k.val : ℤ) + 3 by push_cast; ring,
          resIdx_congr_modFin σ pl (hstep_mod 3)]
        rw [show togP g + 1 + 3 = togP g + ((4 : ℕ) : ℤ) by push_cast; ring]
        exact tog_isRise_of_range σ g ord (by omega) (by omega)
      linarith [sum_y_pos_of_two_rises T σ pl ((k.val : ℤ) + 2) (len := m) (by omega)
        (i₁ := 0) (i₂ := 1) (by omega) (by omega) (by omega) h1 h2]
    have hs := segXAt_same_side_of_no_cross_u
      (p₁ := liftVert T σ pl ((k.val : ℤ) + 1))
      (p₂ := liftVert T σ pl ((k.val : ℤ) + 2))
      (x := (liftVert T σ pl (k.val : ℤ)).1)
      (yLo := (liftVert T σ pl (k.val : ℤ)).2)
      (yHi := (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl (k.val : ℤ)).2)
      (by linarith) ⟨hy1.le, hy2.le⟩ ⟨le_rfl, by linarith⟩ ⟨hy2.le, hy2_top.le⟩
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl k hL.1 (r := 1) le_rfl (by omega)
        ⟨z, by
          have hc : (k.val : ℤ) + ((1 : ℕ) : ℤ) + 1 = (k.val : ℤ) + 2 := by push_cast; ring
          rw [hc]; exact hz1, by rwa [htop]⟩)
    have hlt := hs.1 hv3
    have hcalc : segXAt (liftVert T σ pl ((k.val : ℤ) + 1))
        (liftVert T σ pl ((k.val : ℤ) + 2)) (liftVert T σ pl (k.val : ℤ)).2 =
        (liftVert T σ pl (k.val : ℤ)).1 + (-tb.2) * (slope Ri1 - slope tb) := by
      unfold segXAt slope
      rw [he2, he1]; simp only [Prod.fst_add, Prod.snd_add]
      have h1 : Ri1.2 ≠ 0 := hRi1_pos.ne'; have h2 : tb.2 ≠ 0 := htb_y.ne
      field_simp [h1, h2]; ring
    rw [hcalc] at hlt; nlinarith

end IndividualDropTog

end Rwd
