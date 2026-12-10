/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.IndividualDropTogBounds

/-!
# Individual-Drop Type I Cancellation & Type II Uniqueness (Lemmas 3 & 4)

This module proves:

1. **Lemma 4 (`typeII_gap_unique_left`, `typeII_gap_unique_right`)**: for every residual order
   `σ : ResOrder m`, at most one gap `g : Fin m` admits a Left-Type II together placement, and at
   most one gap admits a Right-Type II together placement.
2. **Lemma 3 (`typeIR_sep_le_one`, `typeIL_sep_le_one`, `typeIR_typeIL_collision_zero`)**: exact
   1-to-1 cancellation of Type I-R and Type I-L excess against adjacent separated placements, plus
   the collision-zero bound when a Type I-R at `g` and Type I-L at `g + 1` share the same separated
   placement.
-/

@[expose] public section

namespace Rwd

namespace IndividualDropTypeBounds

open Finset TallRisesComb TallRisesGeom TallRisesWalk
open IndividualDropModel IndividualDropSep IndividualDropTog IndividualDropTogBounds

/-! ### Section 1: Lemma 4 — Type II Gap Uniqueness -/

/-- Sum of `x`-coordinates of rises `σ.val j` for `a ≤ j < b` (`0 ≤ a ≤ b ≤ m`). -/
noncomputable def riseXSum {m : ℕ} [NeZero m] (T : NormIndDrop m) (σ : ResOrder m) (a b : ℕ) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => a ≤ j.val ∧ j.val < b),
    (T.s.steps (T.riseIdx (σ.val j))).1

/-- In `togPl g ord`, the `x`-difference from `v_2` (`togP g + 2`) to `togP g + 2 + len`
(`g.val + 1 + len ≤ m`) equals `riseXSum T σ (g.val + 1) (g.val + 1 + len)`. -/
lemma tog_x_diff_after_v2 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {len : ℕ} (hlen : g.val + 1 + len ≤ m) :
    (liftVert T σ (togPl g ord) (togP g + 2 + (len : ℤ))).1 -
      (liftVert T σ (togPl g ord) (togP g + 2)).1 =
      riseXSum T σ (g.val + 1) (g.val + 1 + len) := by
  induction len with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_self, riseXSum]
    symm; apply Finset.sum_eq_zero; intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
  | succ k ih =>
    have hk : g.val + 1 + k ≤ m := by omega
    have hstep := liftVert_succ T σ (togPl g ord) (togP g + 2 + (k : ℤ))
    have hx := congrArg Prod.fst hstep
    simp only [Prod.fst_add] at hx
    have hidx : modFin m (togP g + 2 + (k : ℤ)) = ⟨g.val + 3 + k, by omega⟩ := by
      apply Fin.ext
      change ((togP g + 2 + (k : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = g.val + 3 + k
      unfold togP
      have heq : (g.val : ℤ) + 1 + 2 + (k : ℤ) = ((g.val + 3 + k : ℕ) : ℤ) := by push_cast; ring
      rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_natCast (g.val + 3 + k)
    have hres : resStep T σ (togPl g ord) (modFin m (togP g + 2 + (k : ℤ))) =
        T.s.steps (T.riseIdx (σ.val ⟨g.val + 1 + k, by omega⟩)) := by
      rw [hidx]; unfold resStep
      have hget := resCycle_togPl_getElem σ g ord ⟨g.val + 3 + k, by omega⟩
      have h1 : ¬ g.val + 3 + k ≤ g.val := by omega
      have h2 : g.val + 3 + k ≠ g.val + 1 := by omega
      have h3 : g.val + 3 + k ≠ g.val + 2 := by omega
      simp only [h1, h2, h3, ↓reduceDIte] at hget
      rw [hget]
      congr 1; apply Fin.ext
      simp only [NormIndDrop.riseIdx]
      have hsub : g.val + 3 + k - 2 = g.val + 1 + k := by omega
      simp [hsub]
    rw [hres] at hx
    have hsum_succ : riseXSum T σ (g.val + 1) (g.val + 1 + (k + 1)) =
        riseXSum T σ (g.val + 1) (g.val + 1 + k) +
          (T.s.steps (T.riseIdx (σ.val ⟨g.val + 1 + k, by omega⟩))).1 := by
      unfold riseXSum
      have hfilt : (Finset.univ.filter
            (fun j : Fin m => g.val + 1 ≤ j.val ∧ j.val < g.val + 1 + (k + 1))) =
          insert ⟨g.val + 1 + k, by omega⟩
            (Finset.univ.filter (fun j : Fin m => g.val + 1 ≤ j.val ∧ j.val < g.val + 1 + k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert]
      · ring
      · simp
    rw [show togP g + 2 + ((k + 1 : ℕ) : ℤ) = (togP g + 2 + (k : ℤ)) + 1 by push_cast; ring,
      hx, hsum_succ]
    linarith [ih hk]

/-- In `togPl g ord`, the `x`-difference from `togP g - len` (`len ≤ g.val + 1`) to `v_0` (`togP g`)
equals `riseXSum T σ (g.val + 1 - len) (g.val + 1)`. -/
lemma tog_x_diff_before_v0 {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) {len : ℕ} (hlen : len ≤ g.val + 1) :
    (liftVert T σ (togPl g ord) (togP g)).1 -
      (liftVert T σ (togPl g ord) (togP g - (len : ℤ))).1 =
      riseXSum T σ (g.val + 1 - len) (g.val + 1) := by
  induction len with
  | zero =>
    simp only [Nat.cast_zero, sub_self, riseXSum, sub_zero]
    symm; apply Finset.sum_eq_zero; intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
  | succ k ih =>
    have hk : k ≤ g.val + 1 := by omega
    have hstep := liftVert_succ T σ (togPl g ord) (togP g - ((k + 1 : ℕ) : ℤ))
    have hx := congrArg Prod.fst hstep
    simp only [Prod.fst_add] at hx
    rw [show togP g - ((k + 1 : ℕ) : ℤ) + 1 = togP g - (k : ℤ) by push_cast; ring] at hx
    have hidx : modFin m (togP g - ((k + 1 : ℕ) : ℤ)) = ⟨g.val + 1 - (k + 1), by omega⟩ := by
      apply Fin.ext
      change ((togP g - ((k + 1 : ℕ) : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = g.val + 1 - (k + 1)
      unfold togP
      have heq : (g.val : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) = ((g.val + 1 - (k + 1) : ℕ) : ℤ) := by omega
      rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_natCast (g.val + 1 - (k + 1))
    have hres : resStep T σ (togPl g ord) (modFin m (togP g - ((k + 1 : ℕ) : ℤ))) =
        T.s.steps (T.riseIdx (σ.val ⟨g.val + 1 - (k + 1), by omega⟩)) := by
      rw [hidx]; unfold resStep
      have hget := resCycle_togPl_getElem σ g ord ⟨g.val + 1 - (k + 1), by omega⟩
      have hle : g.val + 1 - (k + 1) ≤ g.val := by omega
      simp only [hle, ↓reduceDIte] at hget
      rw [hget]; rfl
    rw [hres] at hx
    have hsum_succ : riseXSum T σ (g.val + 1 - (k + 1)) (g.val + 1) =
        riseXSum T σ (g.val + 1 - k) (g.val + 1) +
          (T.s.steps (T.riseIdx (σ.val ⟨g.val + 1 - (k + 1), by omega⟩))).1 := by
      unfold riseXSum
      have hfilt : (Finset.univ.filter
            (fun j : Fin m => g.val + 1 - (k + 1) ≤ j.val ∧ j.val < g.val + 1)) =
          insert ⟨g.val + 1 - (k + 1), by omega⟩
            (Finset.univ.filter (fun j : Fin m => g.val + 1 - k ≤ j.val ∧ j.val < g.val + 1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert]
      · ring
      · simp; omega
    rw [hsum_succ]
    linarith [ih hk]

/-- **Lemma 4 (Left)**: for any `σ : ResOrder m`, at most one gap `g : Fin m` admits a
Left-Type II together placement. -/
theorem typeII_gap_unique_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) {g₁ g₂ : Fin m} {ord₁ ord₂ : Bool}
    (h1 : IsTogTypeIILeft T σ g₁ ord₁) (h2 : IsTogTypeIILeft T σ g₂ ord₂) :
    g₁ = g₂ := by
  by_contra hne
  have hm := T.hm
  wlog hlt : g₁.val < g₂.val generalizing g₁ g₂ ord₁ ord₂
  · exact this h2 h1 (Ne.symm hne) (by omega)
  let diff : ℕ := g₂.val - g₁.val
  have hdiff_pos : 1 ≤ diff := by omega
  have hdiff_le : diff ≤ m - 1 := by omega
  by_cases hwrap : diff = m - 1
  · -- `g₁.val = 0`, `g₂.val = m - 1`: `v_{-1} < v_0` at `g₁` gives `a(0) > 0`,
    -- while `v_3 < v_2` at `g₂` gives `a(0) < 0`!
    have hg1 : g₁.val = 0 := by omega
    have hg2 : g₂.val = m - 1 := by omega
    have hstep1 := liftVert_succ T σ (togPl g₁ ord₁) (togP g₁ - 1)
    rw [sub_add_cancel] at hstep1
    have hx1 := congrArg Prod.fst hstep1
    simp only [Prod.fst_add] at hx1
    have hidx1 : modFin m (togP g₁ - 1) = ⟨0, by omega⟩ := by
      apply Fin.ext
      change ((togP g₁ - 1) % ((m + 2 : ℕ) : ℤ)).toNat = 0
      unfold togP; rw [hg1]; simp
    have hres1 : resStep T σ (togPl g₁ ord₁) (modFin m (togP g₁ - 1)) =
        T.s.steps (T.riseIdx (σ.val ⟨0, by omega⟩)) := by
      rw [hidx1]; unfold resStep
      have hget := resCycle_togPl_getElem σ g₁ ord₁ ⟨0, by omega⟩
      simp only [hg1, le_refl, ↓reduceDIte] at hget
      rw [hget]; rfl
    have hpos : 0 < (T.s.steps (T.riseIdx (σ.val ⟨0, by omega⟩))).1 := by
      rw [hres1] at hx1; linarith [h1.2.1]
    have hstep2 := liftVert_succ T σ (togPl g₂ ord₂) (togP g₂ + 2)
    rw [show togP g₂ + 2 + 1 = togP g₂ + 3 by ring] at hstep2
    have hx2 := congrArg Prod.fst hstep2
    simp only [Prod.fst_add] at hx2
    have hidx2 : modFin m (togP g₂ + 2) = ⟨0, by omega⟩ := by
      apply Fin.ext
      change ((togP g₂ + 2) % ((m + 2 : ℕ) : ℤ)).toNat = 0
      unfold togP; rw [hg2]
      have heq : ((m - 1 : ℕ) : ℤ) + 1 + 2 = ((m + 2 : ℕ) : ℤ) := by omega
      rw [heq, Int.emod_self]; rfl
    have hres2 : resStep T σ (togPl g₂ ord₂) (modFin m (togP g₂ + 2)) =
        T.s.steps (T.riseIdx (σ.val ⟨0, by omega⟩)) := by
      rw [hidx2]; unfold resStep
      have hget := resCycle_togPl_getElem σ g₂ ord₂ ⟨0, by omega⟩
      simp only [hg2, Nat.zero_le, ↓reduceDIte] at hget
      rw [hget]; rfl
    have hneg : (T.s.steps (T.riseIdx (σ.val ⟨0, by omega⟩))).1 < 0 := by
      rw [hres2] at hx2; linarith [h2.2.2]
    linarith
  · -- `1 ≤ diff ≤ m - 2`: `g₁` gives `riseXSum (g₁ + 1) (g₂ + 1) < 0`,
    -- `g₂` gives `riseXSum (g₁ + 1) (g₂ + 1) > 0`!
    have hdiff_le2 : diff ≤ m - 2 := by omega
    have hneg : riseXSum T σ (g₁.val + 1) (g₂.val + 1) < 0 := by
      have hsum := tog_x_diff_after_v2 T σ g₁ ord₁ (len := diff) (by omega)
      rw [show g₁.val + 1 + diff = g₂.val + 1 by omega] at hsum
      rw [← hsum]
      by_cases hd1 : diff = 1
      · rw [hd1, show togP g₁ + 2 + ((1 : ℕ) : ℤ) = togP g₁ + 3 by push_cast; ring]
        linarith [h1.2.2]
      · have hu : vSlot g₁ ((diff + 2 : ℕ) : ℤ) ∈ remoteU g₁ := by
          unfold remoteU vSlot; rw [Finset.mem_image]
          exact ⟨diff + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        have hlt1 := (h1.1 _ hu).2
        unfold vSlot at hlt1; rw [liftVert_x_modFin] at hlt1
        rw [show togP g₁ + ((diff + 2 : ℕ) : ℤ) = togP g₁ + 2 + (diff : ℤ) by push_cast; ring]
          at hlt1
        linarith
    have hpos : 0 < riseXSum T σ (g₁.val + 1) (g₂.val + 1) := by
      have hsum := tog_x_diff_before_v0 T σ g₂ ord₂ (len := diff) (by omega)
      rw [show g₂.val + 1 - diff = g₁.val + 1 by omega] at hsum
      rw [← hsum]
      by_cases hd1 : diff = 1
      · rw [hd1, show togP g₂ - ((1 : ℕ) : ℤ) = togP g₂ - 1 by push_cast; ring]
        linarith [h2.2.1]
      · let d' : ℕ := m + 2 - diff
        have hu : vSlot g₂ (d' : ℤ) ∈ remoteU g₂ := by
          unfold remoteU vSlot; rw [Finset.mem_image]
          exact ⟨d', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        have hlt2 := (h2.1 _ hu).1
        unfold vSlot at hlt2; rw [liftVert_x_modFin] at hlt2
        have hper : togP g₂ + (d' : ℤ) = (togP g₂ - (diff : ℤ)) + ((m + 2 : ℕ) : ℤ) := by
          dsimp only [d']; omega
        rw [hper, liftVert_add_period] at hlt2
        simp only [Prod.fst_add, add_zero] at hlt2
        linarith
    linarith

/-- **Lemma 4 (Right)**: mirror of `typeII_gap_unique_left` via `T.reflectX`. -/
theorem typeII_gap_unique_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) {g₁ g₂ : Fin m} {ord₁ ord₂ : Bool}
    (h1 : IsTogTypeIIRight T σ g₁ ord₁) (h2 : IsTogTypeIIRight T σ g₂ ord₂) :
    g₁ = g₂ :=
  typeII_gap_unique_left T.reflectX σ h1 h2

end IndividualDropTypeBounds

end Rwd

namespace Rwd.IndividualDropTypeBounds

open Finset TallRisesComb TallRisesGeom TallRisesWalk
open IndividualDropModel IndividualDropSep IndividualDropTog IndividualDropTogBounds

/-! ### Section 2: Lemma 3 — Type I Cancellation & Collision Zero -/

/-- Next cyclic gap `(g + 1) mod m`. -/
def nextGap {m : ℕ} [NeZero m] (g : Fin m) : Fin m :=
  ⟨(g.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Previous cyclic gap `(g + m - 1) mod m`. -/
def prevGap {m : ℕ} [NeZero m] (g : Fin m) : Fin m :=
  ⟨(g.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

lemma ne_nextGap {m : ℕ} [NeZero m] (hm : 6 ≤ m) (g : Fin m) : g ≠ nextGap g := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextGap] at hv
  by_cases h1 : g.val + 1 < m
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have hg : g.val + 1 = m := by omega
    rw [hg, Nat.mod_self] at hv; omega

lemma nextGap_prevGap {m : ℕ} [NeZero m] (g : Fin m) : nextGap (prevGap g) = g := by
  apply Fin.ext
  simp only [nextGap, prevGap]
  have hm : 0 < m := NeZero.pos m
  by_cases h0 : g.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
      show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show g.val + m - 1 = (g.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : g.val - 1 < m), show g.val - 1 + 1 = g.val by omega,
      Nat.mod_eq_of_lt g.isLt]

lemma prevGap_nextGap {m : ℕ} [NeZero m] (g : Fin m) : prevGap (nextGap g) = g := by
  apply Fin.ext
  simp only [nextGap, prevGap]
  have hm : 0 < m := NeZero.pos m
  by_cases h1 : g.val + 1 < m
  · rw [Nat.mod_eq_of_lt h1, show g.val + 1 + m - 1 = g.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt g.isLt]
  · have hg : g.val + 1 = m := by omega
    rw [hg, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- The adjacent separated placement paired with a Type I-R together placement `(g, ord)`:
`t_a` stays in gap `g`, while `t_b` moves one rise forward to `nextGap g`. -/
def typeIRPair {m : ℕ} [NeZero m] (hm : 6 ≤ m) (g : Fin m) (ord : Bool) : Placement m :=
  if ord then .dist (nextGap g) g (ne_nextGap hm g).symm
  else .dist g (nextGap g) (ne_nextGap hm g)

/-- The adjacent separated placement paired with a Type I-L together placement `(g, ord)`:
`t_b` stays in gap `g`, while `t_a` moves one rise backward to `prevGap g`. -/
def typeILPair {m : ℕ} [NeZero m] (hm : 6 ≤ m) (g : Fin m) (ord : Bool) : Placement m :=
  typeIRPair hm (prevGap g) ord

lemma typeILPair_nextGap {m : ℕ} [NeZero m] (hm : 6 ≤ m) (g : Fin m) (ord : Bool) :
    typeILPair hm (nextGap g) ord = typeIRPair hm g ord := by
  unfold typeILPair; rw [prevGap_nextGap]

/-- Cyclic index shift (`1` when `g.val + 1 = m`, else `0`) aligning `typeIRPair` with `togPl`. -/
def irShift {m : ℕ} (g : Fin m) : ℤ :=
  if g.val + 1 = m then 1 else 0

/-- Helper: if `gapRun pl i = []` for all `i ∈ L`, then
`L.flatMap (fun i => f i :: gapRun pl i) = L.map f`. -/
lemma flatMap_cons_gapRun_eq_map {m : ℕ} (pl : Placement m) (L : List (Fin m))
    (f : Fin m → Fin (m + 3)) (h : ∀ i ∈ L, gapRun pl i = []) :
    L.flatMap (fun i => f i :: gapRun pl i) = L.map f := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, h a (by simp), List.cons_append, List.nil_append]
    rw [ih (fun i hi => h i (by simp [hi]))]

/-- Exact element formula for `resCycle σ (typeIRPair hm g ord)`. -/
lemma resCycle_typeIRPair_getElem {m : ℕ} [NeZero m] (hm : 6 ≤ m) (σ : ResOrder m)
    (g : Fin m) (ord : Bool) :
    ∀ j : Fin (m + 2),
      (resCycle σ (typeIRPair hm g ord))[j.val]'(by rw [resCycle_length]; exact j.isLt) =
        if _hwrap : g.val + 1 = m then
          if _hj0 : j.val = 0 then ⟨3 + (σ.val ⟨0, by omega⟩).val, by omega⟩
          else if _hj1 : j.val = 1 then (if ord then ⟨1, by omega⟩ else ⟨2, by omega⟩)
          else if _hjm : j.val ≤ m then ⟨3 + (σ.val ⟨j.val - 1, by omega⟩).val, by omega⟩
          else (if ord then ⟨2, by omega⟩ else ⟨1, by omega⟩)
        else
          if _hj1 : j.val ≤ g.val then ⟨3 + (σ.val ⟨j.val, by omega⟩).val, by omega⟩
          else if _hj2 : j.val = g.val + 1 then (if ord then ⟨2, by omega⟩ else ⟨1, by omega⟩)
          else if _hj3 : j.val = g.val + 2 then ⟨3 + (σ.val ⟨g.val + 1, by omega⟩).val, by omega⟩
          else if _hj4 : j.val = g.val + 3 then (if ord then ⟨1, by omega⟩ else ⟨2, by omega⟩)
          else ⟨3 + (σ.val ⟨j.val - 2, by have := j.isLt; omega⟩).val, by omega⟩ := by
  have hng_ne : nextGap g ≠ g := (ne_nextGap hm g).symm
  have hgap : ∀ i : Fin m, gapRun (typeIRPair hm g ord) i =
      if i = g then [if ord then ⟨2, by omega⟩ else ⟨1, by omega⟩]
      else if i = nextGap g then [if ord then ⟨1, by omega⟩ else ⟨2, by omega⟩]
      else [] := by
    intro i; unfold typeIRPair gapRun
    cases ord <;> by_cases h1 : i = g
    · subst h1; simp [ne_nextGap hm i]
    · by_cases h2 : i = nextGap g <;> simp [h1, h2, hng_ne]
    · subst h1; simp [ne_nextGap hm i]
    · by_cases h2 : i = nextGap g <;> simp [h1, h2, hng_ne]
  let f : Fin m → Fin (m + 3) := fun i => ⟨3 + (σ.val i).val, by omega⟩
  have hf_eq : ∀ a b : Fin m, a.val = b.val → f a = f b := fun a b h => by rw [Fin.ext h]
  intro j
  by_cases hwrap : g.val + 1 = m
  · simp only [hwrap, ↓reduceDIte]
    have hng0 : nextGap g = ⟨0, by omega⟩ := Fin.ext (by simp [nextGap, hwrap])
    have hsplit : List.finRange m =
        [⟨0, by omega⟩] ++ (((List.finRange m).drop 1).take (m - 2)) ++ [g] := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        have hkm' : k < m := by simpa using hk1
        simp only [List.getElem_finRange]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hkm : k < m - 1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [List.getElem_finRange]; omega
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
              List.length_drop, List.length_finRange, List.getElem_singleton]
            apply Fin.ext; simp; omega
    have hmid_gap : ∀ i ∈ ((List.finRange m).drop 1).take (m - 2),
        gapRun (typeIRPair hm g ord) i = [] := by
      intro i hi
      obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hi
      simp only [List.length_take, List.length_drop, List.length_finRange] at hk
      simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange] at hki
      have h1 : i ≠ g := by intro h; rw [← hki, Fin.ext_iff] at h; simp at h; omega
      have h2 : i ≠ nextGap g := by
        rw [hng0]; intro h; rw [← hki, Fin.ext_iff] at h; simp at h
      simp [hgap i, h1, h2]
    have hrc : resCycle σ (typeIRPair hm g ord) =
        [f ⟨0, by omega⟩, if ord then ⟨1, by omega⟩ else ⟨2, by omega⟩] ++
        (((List.finRange m).drop 1).take (m - 2)).map f ++
        [f g, if ord then ⟨2, by omega⟩ else ⟨1, by omega⟩] := by
      unfold resCycle
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton,
        flatMap_cons_gapRun_eq_map _ _ f hmid_gap, hgap ⟨0, by omega⟩, hgap g]
      have hne0g : (⟨0, by omega⟩ : Fin m) ≠ g := Fin.ne_of_val_ne (by omega)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne0g),
          ite_eq_left_iff.mpr (fun h => absurd hng0.symm h),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hj_eq : (resCycle σ (typeIRPair hm g ord))[j.val]'(by rw [resCycle_length]; exact j.isLt) =
        ([f ⟨0, by omega⟩, if ord then ⟨1, by omega⟩ else ⟨2, by omega⟩] ++
         (((List.finRange m).drop 1).take (m - 2)).map f ++
         [f g, if ord then ⟨2, by omega⟩ else ⟨1, by omega⟩])[j.val]'(by
           rw [← hrc, resCycle_length]; exact j.isLt) := by congr 1
    rw [hj_eq]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte]; rfl
    · by_cases hj1 : j.val = 1
      · simp only [hj1, ↓reduceDIte]; rfl
      · by_cases hjm : j.val ≤ m
        · simp only [hj0, hj1, hjm, ↓reduceDIte]
          by_cases hj_m : j.val = m
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
              List.length_take, List.length_drop, List.length_finRange]
            have h0 : j.val - (0 + 1 + 1 + min (m - 2) (m - 1)) = 0 := by omega
            simp only [h0, List.getElem_cons_zero]
            exact hf_eq g ⟨j.val - 1, by omega⟩ (by simp; omega)
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.length_cons, List.length_nil, List.getElem_map, List.getElem_take,
              List.getElem_drop, List.getElem_finRange]
            exact hf_eq _ ⟨j.val - 1, by omega⟩ (by simp; omega)
        · have hj_last : j.val = m + 1 := by have := j.isLt; omega
          simp only [hj0, hj1, hjm, ↓reduceDIte]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
            List.length_take, List.length_drop, List.length_finRange]
          have h1 : j.val - (0 + 1 + 1 + min (m - 2) (m - 1)) = 1 := by omega
          simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
  · simp only [hwrap, ↓reduceDIte]
    have hng : (nextGap g).val = g.val + 1 := by
      simp [nextGap, Nat.mod_eq_of_lt (by omega : g.val + 1 < m)]
    have hsplit : List.finRange m =
        (List.finRange m).take g.val ++ [g, nextGap g] ++ (List.finRange m).drop (g.val + 2) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        have hkm' : k < m := by simpa using hk1
        simp only [List.getElem_finRange]
        by_cases hk1' : k < g.val
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp [List.getElem_finRange]
        · by_cases hk2' : k = g.val
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [hk2']
          · by_cases hk3' : k = g.val + 1
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              apply Fin.ext; simp [hk3', hng]
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_take, List.length_finRange,
                List.length_cons, List.length_nil, List.getElem_drop, List.getElem_finRange]
              apply Fin.ext; simp; omega
    have hpref_gap : ∀ i ∈ (List.finRange m).take g.val, gapRun (typeIRPair hm g ord) i = [] := by
      intro i hi
      obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hi
      simp only [List.length_take, List.length_finRange] at hk
      simp only [List.getElem_take, List.getElem_finRange] at hki
      have h1 : i ≠ g := by intro h; rw [← hki, Fin.ext_iff] at h; simp at h; omega
      have h2 : i ≠ nextGap g := by intro h; rw [← hki, Fin.ext_iff] at h; simp [hng] at h; omega
      simp [hgap i, h1, h2]
    have hsuf_gap : ∀ i ∈ (List.finRange m).drop (g.val + 2),
        gapRun (typeIRPair hm g ord) i = [] := by
      intro i hi
      obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hi
      simp only [List.getElem_drop, List.getElem_finRange] at hki
      have h1 : i ≠ g := by intro h; rw [← hki, Fin.ext_iff] at h; simp at h; omega
      have h2 : i ≠ nextGap g := by intro h; rw [← hki, Fin.ext_iff] at h; simp [hng] at h; omega
      simp [hgap i, h1, h2]
    have hrc : resCycle σ (typeIRPair hm g ord) =
        ((List.finRange m).take g.val).map f ++
        [f g, if ord then ⟨2, by omega⟩ else ⟨1, by omega⟩,
         f (nextGap g), if ord then ⟨1, by omega⟩ else ⟨2, by omega⟩] ++
        ((List.finRange m).drop (g.val + 2)).map f := by
      unfold resCycle
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_append, flatMap_cons_gapRun_eq_map _ _ f hpref_gap,
        flatMap_cons_gapRun_eq_map _ _ f hsuf_gap]
      simp [List.flatMap_cons, hgap g, hgap (nextGap g), hng_ne, f]
    have hj_eq : (resCycle σ (typeIRPair hm g ord))[j.val]'(by rw [resCycle_length]; exact j.isLt) =
        (((List.finRange m).take g.val).map f ++
         [f g, if ord then ⟨2, by omega⟩ else ⟨1, by omega⟩,
          f (nextGap g), if ord then ⟨1, by omega⟩ else ⟨2, by omega⟩] ++
         ((List.finRange m).drop (g.val + 2)).map f)[j.val]'(by
           rw [← hrc, resCycle_length]; exact j.isLt) := by congr 1
    rw [hj_eq]
    by_cases hj1 : j.val ≤ g.val
    · simp only [hj1, ↓reduceDIte]
      by_cases hjlt : j.val < g.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp [List.getElem_finRange, f]
      · have hjeq : j.val = g.val := by omega
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_take, List.length_finRange]
        have h0 : j.val - min g.val m = 0 := by omega
        simp only [h0, List.getElem_cons_zero]
        exact hf_eq g ⟨j.val, by omega⟩ (by simp [hjeq])
    · by_cases hj2 : j.val = g.val + 1
      · simp only [hj2, show ¬ g.val + 1 ≤ g.val by omega, ↓reduceDIte]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        have h1 : g.val + 1 - (((List.finRange m).take g.val).map f).length = 1 := by simp
        simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
      · by_cases hj3 : j.val = g.val + 2
        · simp only [hj3, show ¬ g.val + 2 ≤ g.val by omega,
            show g.val + 2 ≠ g.val + 1 by omega, ↓reduceDIte]
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          have h2 : g.val + 2 - (((List.finRange m).take g.val).map f).length = 2 := by simp
          simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hf_eq (nextGap g) ⟨g.val + 1, by omega⟩ hng
        · by_cases hj4 : j.val = g.val + 3
          · simp only [hj4, show ¬ g.val + 3 ≤ g.val by omega,
              show g.val + 3 ≠ g.val + 1 by omega, show g.val + 3 ≠ g.val + 2 by omega, ↓reduceDIte]
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
            have h3 : g.val + 3 - (((List.finRange m).take g.val).map f).length = 3 := by simp
            simp only [h3, List.getElem_cons_succ, List.getElem_cons_zero]
          · simp only [hj1, hj2, hj3, hj4, ↓reduceDIte]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_map, List.length_take, List.length_finRange,
              List.length_cons, List.length_nil, List.getElem_map, List.getElem_drop,
              List.getElem_finRange]
            exact hf_eq _ ⟨j.val - 2, by have := j.isLt; omega⟩ (by simp; omega)

/-- Step-by-step alignment between `typeIRPair` (shifted by `irShift g`) and `togPl`:
the steps are identical everywhere except at `togP g + 1` and `togP g + 2`, which are swapped! -/
lemma typeIRPair_resStep {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) (z : ℤ) :
    resStep T σ (typeIRPair T.hm g ord) (modFin m (z + irShift g)) =
      if modFin m z = modFin m (togP g + 1) then
        resStep T σ (togPl g ord) (modFin m (togP g + 2))
      else if modFin m z = modFin m (togP g + 2) then
        resStep T σ (togPl g ord) (modFin m (togP g + 1))
      else
        resStep T σ (togPl g ord) (modFin m z) := by
  have hm := T.hm
  set j := modFin m z
  set j' := modFin m (z + irShift g)
  have hj' : j' = modFin m ((j.val : ℤ) + irShift g) :=
    modFin_add_congr (modFin_val_self j).symm (irShift g)
  unfold resStep
  rw [resCycle_typeIRPair_getElem T.hm σ g ord j', resCycle_togPl_getElem σ g ord j]
  by_cases hwrap : g.val + 1 = m
  · have hshift : irShift g = 1 := by simp [irShift, hwrap]
    have hp1 : modFin m (togP g + 1) = ⟨m + 1, by omega⟩ := by
      apply Fin.ext; change ((togP g + 1) % ((m + 2 : ℕ) : ℤ)).toNat = m + 1
      unfold togP; rw [show (g.val : ℤ) + 1 + 1 = ((m + 1 : ℕ) : ℤ) by omega,
        Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast (m + 1)
    have hp2 : modFin m (togP g + 2) = ⟨0, by omega⟩ := by
      apply Fin.ext; change ((togP g + 2) % ((m + 2 : ℕ) : ℤ)).toNat = 0
      unfold togP; rw [show (g.val : ℤ) + 1 + 2 = ((m + 2 : ℕ) : ℤ) by omega,
        Int.emod_self]; rfl
    rw [hp1, hp2, resCycle_togPl_getElem σ g ord ⟨0, by omega⟩,
      resCycle_togPl_getElem σ g ord ⟨m + 1, by omega⟩]
    simp only [hwrap, ↓reduceDIte]
    by_cases hj_last : j.val = m + 1
    · have hj_eq : j = ⟨m + 1, by omega⟩ := Fin.ext hj_last
      have hj'0 : j'.val = 0 := by
        rw [hj', hshift, hj_last]
        change ((((m + 1 : ℕ) : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat = 0
        rw [show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring, Int.emod_self]; rfl
      simp only [hj_eq, ↓reduceIte, hj'0, ↓reduceDIte, Nat.zero_le]
    · have hj'_val : j'.val = j.val + 1 := by
        rw [hj', hshift]
        change (((j.val : ℤ) + 1) % ((m + 2 : ℕ) : ℤ)).toNat = j.val + 1
        rw [show (j.val : ℤ) + 1 = ((j.val + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (by omega) (by have := j.isLt; omega)]
        exact Int.toNat_natCast (j.val + 1)
      have hj_ne1 : j ≠ ⟨m + 1, by omega⟩ := Fin.ne_of_val_ne hj_last
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hj'1 : j'.val = 1 := by omega
        have h0ne : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := Fin.ne_of_val_ne (by omega)
        rw [hj_eq]
        simp only [h0ne, ↓reduceIte, hj'1, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
      · have hj_ne2 : j ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne hj0
        have hj'ne0 : j'.val ≠ 0 := by omega
        have hj'ne1 : j'.val ≠ 1 := by omega
        by_cases hjm : j.val ≤ g.val
        · have hj'le : j'.val ≤ m := by omega
          simp only [hj_ne1, hj_ne2, ↓reduceIte, hj'ne0, hj'ne1, hj'le, hjm, ↓reduceDIte]
          congr 1; apply Fin.ext; simp only
          have : (⟨j'.val - 1, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [this]
        · have hj_eq_m : j.val = m := by have := j.isLt; omega
          have hj'gt : ¬ j'.val ≤ m := by omega
          simp only [hj_ne1, hj_ne2, ↓reduceIte, hj'ne0, hj'ne1, hj'gt, ↓reduceDIte]
          split_ifs <;> rfl
  · have hshift : irShift g = 0 := by simp [irShift, hwrap]
    have hj'eq : j' = j := by rw [hj', hshift, add_zero]; exact modFin_val_self j
    have hp1 : modFin m (togP g + 1) = ⟨g.val + 2, by omega⟩ := by
      apply Fin.ext; change ((togP g + 1) % ((m + 2 : ℕ) : ℤ)).toNat = g.val + 2
      unfold togP; rw [show (g.val : ℤ) + 1 + 1 = ((g.val + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast (g.val + 2)
    have hp2 : modFin m (togP g + 2) = ⟨g.val + 3, by omega⟩ := by
      apply Fin.ext; change ((togP g + 2) % ((m + 2 : ℕ) : ℤ)).toNat = g.val + 3
      unfold togP; rw [show (g.val : ℤ) + 1 + 2 = ((g.val + 3 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast (g.val + 3)
    rw [hp1, hp2, hj'eq, resCycle_togPl_getElem σ g ord ⟨g.val + 3, by omega⟩,
      resCycle_togPl_getElem σ g ord ⟨g.val + 2, by omega⟩]
    simp only [hwrap, ↓reduceDIte]
    by_cases h1 : j.val ≤ g.val
    · have hne1 : j ≠ ⟨g.val + 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne2 : j ≠ ⟨g.val + 3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [h1, hne1, hne2, ↓reduceDIte, ↓reduceIte]
    · by_cases h2 : j.val = g.val + 1
      · have hne1 : j ≠ ⟨g.val + 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : j ≠ ⟨g.val + 3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h2, hne1, hne2, show ¬ g.val + 1 ≤ g.val by omega, ↓reduceDIte, ↓reduceIte]
      · by_cases h3 : j.val = g.val + 2
        · have heq1 : j = ⟨g.val + 2, by omega⟩ := Fin.ext h3
          rw [heq1]
          simp only [↓reduceIte, show ¬ g.val + 2 ≤ g.val by omega,
            show g.val + 2 ≠ g.val + 1 by omega, show ¬ g.val + 3 ≤ g.val by omega,
            show g.val + 3 ≠ g.val + 1 by omega, show g.val + 3 ≠ g.val + 2 by omega, ↓reduceDIte]
          congr 1
        · by_cases h4 : j.val = g.val + 3
          · have heq2 : j = ⟨g.val + 3, by omega⟩ := Fin.ext h4
            have hne1 : (⟨g.val + 3, by omega⟩ : Fin (m + 2)) ≠ ⟨g.val + 2, by omega⟩ :=
              Fin.ne_of_val_ne (by dsimp; omega)
            rw [heq2]
            simp only [hne1, ↓reduceIte, show ¬ g.val + 3 ≤ g.val by omega,
              show g.val + 3 ≠ g.val + 1 by omega, show g.val + 3 ≠ g.val + 2 by omega,
              show ¬ g.val + 2 ≤ g.val by omega, show g.val + 2 ≠ g.val + 1 by omega, ↓reduceDIte]
          · have hne1 : j ≠ ⟨g.val + 2, by omega⟩ := Fin.ne_of_val_ne h3
            have hne2 : j ≠ ⟨g.val + 3, by omega⟩ := Fin.ne_of_val_ne h4
            simp only [h1, h2, h3, h4, hne1, hne2, ↓reduceDIte, ↓reduceIte]

/-- Vertex-level alignment between `typeIRPair` (shifted by `irShift g`) and `togPl`. -/
lemma typeIRPair_liftVert {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    ∃ C : Plane, ∀ z : ℤ,
      liftVert T σ (typeIRPair T.hm g ord) (z + irShift g) =
        (if modFin m z = modFin m (togP g + 2) then
          liftVert T σ (togPl g ord) (z - 1) + resStep T σ (togPl g ord) (modFin m (togP g + 2))
        else
          liftVert T σ (togPl g ord) z) + C := by
  set pl := togPl g ord
  set pl' := typeIRPair T.hm g ord
  let C : Plane := liftVert T σ pl' (togP g + 1 + irShift g) - liftVert T σ pl (togP g + 1)
  have hne12 : modFin m (togP g + 1) ≠ modFin m (togP g + 2) :=
    vSlot_ne_of_sub_lt T g (by omega) (by have := T.hm; norm_num; omega)
  have hbase : liftVert T σ pl' ((togP g + 1) + irShift g) =
      (if modFin m (togP g + 1) = modFin m (togP g + 2) then
        liftVert T σ pl (togP g + 1 - 1) + resStep T σ pl (modFin m (togP g + 2))
      else liftVert T σ pl (togP g + 1)) + C := by
    simp only [hne12, ↓reduceIte]; dsimp only [C]; ext <;> simp
  have hstep : ∀ w : ℤ,
      (liftVert T σ pl' (w + irShift g) =
        (if modFin m w = modFin m (togP g + 2) then
          liftVert T σ pl (w - 1) + resStep T σ pl (modFin m (togP g + 2))
        else liftVert T σ pl w) + C) ↔
      (liftVert T σ pl' ((w + 1) + irShift g) =
        (if modFin m (w + 1) = modFin m (togP g + 2) then
          liftVert T σ pl (w + 1 - 1) + resStep T σ pl (modFin m (togP g + 2))
        else liftVert T σ pl (w + 1)) + C) := by
    intro w
    have hl' : liftVert T σ pl' ((w + 1) + irShift g) =
        liftVert T σ pl' (w + irShift g) + resStep T σ pl' (modFin m (w + irShift g)) := by
      rw [show (w + 1) + irShift g = (w + irShift g) + 1 by ring, liftVert_succ]
    have hl : liftVert T σ pl (w + 1) =
        liftVert T σ pl w + resStep T σ pl (modFin m w) := liftVert_succ T σ pl w
    have hs := typeIRPair_resStep T σ g ord w
    have hne_w : modFin m (w + 1) = modFin m (togP g + 2) ↔ modFin m w = modFin m (togP g + 1) := by
      constructor
      · intro h
        have h1 := modFin_sub_congr h 1
        rw [add_sub_cancel_right, show togP g + 2 - 1 = togP g + 1 by ring] at h1; exact h1
      · intro h
        have h1 := modFin_add_congr h 1
        rw [show togP g + 1 + 1 = togP g + 2 by ring] at h1; exact h1
    rw [hl', hs]
    by_cases hw1 : modFin m w = modFin m (togP g + 1)
    · have hw1' : modFin m (w + 1) = modFin m (togP g + 2) := hne_w.mpr hw1
      simp only [hw1, hne12, hw1', ↓reduceIte, add_sub_cancel_right]
      constructor <;> intro h
      · rw [h]; ext <;> simp [pl] <;> ring
      · ext <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;>
          simp [pl] at h1 h2 ⊢ <;> linarith
    · by_cases hw2 : modFin m w = modFin m (togP g + 2)
      · have hw1' : modFin m (w + 1) ≠ modFin m (togP g + 2) := fun h => hw1 (hne_w.mp h)
        simp only [hw2, hne12.symm, hw1', ↓reduceIte]
        have hstep_prev : liftVert T σ pl w =
            liftVert T σ pl (w - 1) + resStep T σ pl (modFin m (togP g + 1)) := by
          have := liftVert_succ T σ pl (w - 1)
          rw [sub_add_cancel] at this
          have hm1 : modFin m (w - 1) = modFin m (togP g + 1) := by
            have h1 := modFin_sub_congr hw2 1
            rwa [show togP g + 2 - 1 = togP g + 1 by ring] at h1
          rwa [hm1] at this
        have hstep_cur : liftVert T σ pl (w + 1) =
            liftVert T σ pl (w - 1) + resStep T σ pl (modFin m (togP g + 1)) +
              resStep T σ pl (modFin m (togP g + 2)) := by
          rw [hl, hstep_prev, hw2]
        rw [hstep_cur]
        constructor <;> intro h
        · rw [h]; ext <;> simp [pl] <;> ring
        · ext <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;>
            simp [pl] at h1 h2 ⊢ <;> linarith
      · have hw1' : modFin m (w + 1) ≠ modFin m (togP g + 2) := fun h => hw1 (hne_w.mp h)
        simp only [hw1, hw2, hw1', ↓reduceIte, hl]
        constructor <;> intro h
        · rw [h]; ext <;> simp [pl] <;> ring
        · ext <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;>
            simp [pl] at h1 h2 ⊢ <;> linarith
  refine ⟨C, fun z => ?_⟩
  let P : ℤ → Prop := fun d =>
    liftVert T σ pl' ((togP g + 1 + d) + irShift g) =
      (if modFin m (togP g + 1 + d) = modFin m (togP g + 2) then
        liftVert T σ pl ((togP g + 1 + d) - 1) + resStep T σ pl (modFin m (togP g + 2))
      else liftVert T σ pl (togP g + 1 + d)) + C
  have hP : ∀ d : ℤ, P d := by
    intro d
    refine Int.induction_on d (by simpa [P] using hbase) ?_ ?_
    · intro k ih
      have := (hstep (togP g + 1 + (k : ℤ))).mp ih
      simpa only [P, add_assoc] using this
    · intro k ih
      have := (hstep (togP g + 1 - ((k + 1 : ℕ) : ℤ))).mpr (by
        have heq : togP g + 1 - ((k + 1 : ℕ) : ℤ) + 1 = togP g + 1 + -(k : ℤ) := by push_cast; ring
        simpa only [P, heq] using ih)
      have heq' : togP g + 1 + (-(k : ℤ) - 1) = togP g + 1 - ((k + 1 : ℕ) : ℤ) := by
        push_cast; ring
      simpa only [P, heq'] using this
  have hz := hP (z - (togP g + 1))
  simpa only [P, add_sub_cancel] using hz

end Rwd.IndividualDropTypeBounds

namespace Rwd.IndividualDropTypeBounds

open Finset TallRisesComb TallRisesGeom TallRisesWalk
open IndividualDropModel IndividualDropSep IndividualDropTog IndividualDropTogBounds

/-- General local edge-crossing killer for any placement `pl'` and base index `p₀ : ℤ`:
if edges `a, b ∈ [-2, 3]` with `a + 2 ≤ b` intersect in `liftVert T σ pl'` (centered at `p₀`),
then any slot `k ∉ {modFin m (p₀ + d) | a < d ≤ b}` is invalid. -/
lemma any_not_valid_of_local_edge_cross {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl' : Placement m) (p₀ : ℤ)
    {a b : ℤ} (_ha : -2 ≤ a) (_hb : b ≤ 3) (hab : a + 2 ≤ b)
    (hcross : ∃ z : Plane,
      z ∈ segment ℝ (liftVert T σ pl' (p₀ + a)) (liftVert T σ pl' (p₀ + a + 1)) ∧
      z ∈ segment ℝ (liftVert T σ pl' (p₀ + b)) (liftVert T σ pl' (p₀ + b + 1)))
    (k : Fin (m + 2))
    (hk : ∀ d : ℤ, a < d → d ≤ b → k ≠ modFin m (p₀ + d)) :
    k ∉ validSlots T σ pl' := by
  intro hval
  have hm := T.hm
  let N : ℤ := ((m + 2 : ℕ) : ℤ)
  have hNpos : 0 < N := by positivity
  let raZ : ℤ := (p₀ + a - (k.val : ℤ)) % N
  have hra_nonneg : 0 ≤ raZ := Int.emod_nonneg _ hNpos.ne'
  have hra_lt : raZ < N := Int.emod_lt_of_pos _ hNpos
  have hrb_lt : raZ + (b - a) < N := by
    by_contra hge; push Not at hge
    let d : ℤ := a + (N - raZ)
    apply hk d (by omega) (by omega)
    apply Fin.ext
    change k.val = ((p₀ + d) % N).toNat
    have hmod : (p₀ + d) % N = (k.val : ℤ) := by
      have h1 : p₀ + d = (k.val : ℤ) + ((p₀ + a - (k.val : ℤ)) - raZ) + N := by
        dsimp only [d]; ring
      have hdiv : N ∣ ((p₀ + a - (k.val : ℤ)) - raZ) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      rcases hdiv with ⟨q, hq⟩
      rw [h1, hq, show (k.val : ℤ) + N * q + N = (k.val : ℤ) + N * (q + 1) by ring,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; exact (Int.toNat_natCast k.val).symm
  let r₁ : ℕ := raZ.toNat
  let r₂ : ℕ := (raZ + (b - a)).toNat
  have hr₁_eq : (r₁ : ℤ) = raZ := Int.toNat_of_nonneg hra_nonneg
  have hr₂_eq : (r₂ : ℤ) = raZ + (b - a) := Int.toNat_of_nonneg (by omega)
  have hdiv : N ∣ ((k.val : ℤ) + raZ - (p₀ + a)) := by
    have : (k.val : ℤ) + raZ - (p₀ + a) = raZ - (p₀ + a - (k.val : ℤ)) := by ring
    rw [this]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
  rcases hdiv with ⟨q, hq⟩
  have hshift_a : (k.val : ℤ) + (r₁ : ℕ) = (p₀ + a) + ((m + 2 : ℕ) : ℤ) * q := by
    rw [hr₁_eq]; dsimp only [N] at hq; linarith
  have hshift_b : (k.val : ℤ) + (r₂ : ℕ) = (p₀ + b) + ((m + 2 : ℕ) : ℤ) * q := by
    rw [hr₂_eq]; dsimp only [N] at hq; linarith
  rcases hcross with ⟨z, hza, hzb⟩
  apply valid_no_cross_edges T σ pl' k hval (r₁ := r₁) (r₂ := r₂) (by omega) (by omega)
  refine ⟨(z.1, z.2 + (q : ℝ) * T.H), ?_, ?_⟩
  · have h1 : liftVert T σ pl' ((k.val : ℤ) + (r₁ : ℕ)) =
        liftVert T σ pl' (p₀ + a) + (0, (q : ℝ) * T.H) := by
      rw [hshift_a, liftVert_add_mul_period]
    have h2 : liftVert T σ pl' ((k.val : ℤ) + (r₁ : ℕ) + 1) =
        liftVert T σ pl' (p₀ + a + 1) + (0, (q : ℝ) * T.H) := by
      rw [show (k.val : ℤ) + (r₁ : ℕ) + 1 = (p₀ + a + 1) + ((m + 2 : ℕ) : ℤ) * q by linarith,
        liftVert_add_mul_period]
    rw [h1, h2]
    rcases hza with ⟨s, t, hs, ht, hst, hzt⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have h1x := congrArg Prod.fst hzt; have h1y := congrArg Prod.snd hzt
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1x h1y
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hc : (s + t) * ((q : ℝ) * T.H) = (q : ℝ) * T.H := by rw [hst, one_mul]
      linarith [show s * ((liftVert T σ pl' (p₀ + a)).2 + (q : ℝ) * T.H) +
          t * ((liftVert T σ pl' (p₀ + a + 1)).2 + (q : ℝ) * T.H) =
          (s * (liftVert T σ pl' (p₀ + a)).2 + t * (liftVert T σ pl' (p₀ + a + 1)).2) +
          (s + t) * ((q : ℝ) * T.H) by ring]
  · have h1 : liftVert T σ pl' ((k.val : ℤ) + (r₂ : ℕ)) =
        liftVert T σ pl' (p₀ + b) + (0, (q : ℝ) * T.H) := by
      rw [hshift_b, liftVert_add_mul_period]
    have h2 : liftVert T σ pl' ((k.val : ℤ) + (r₂ : ℕ) + 1) =
        liftVert T σ pl' (p₀ + b + 1) + (0, (q : ℝ) * T.H) := by
      rw [show (k.val : ℤ) + (r₂ : ℕ) + 1 = (p₀ + b + 1) + ((m + 2 : ℕ) : ℤ) * q by linarith,
        liftVert_add_mul_period]
    rw [h1, h2]
    rcases hzb with ⟨s, t, hs, ht, hst, hzt⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have h1x := congrArg Prod.fst hzt; have h1y := congrArg Prod.snd hzt
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1x h1y
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hc : (s + t) * ((q : ℝ) * T.H) = (q : ℝ) * T.H := by rw [hst, one_mul]
      linarith [show s * ((liftVert T σ pl' (p₀ + b)).2 + (q : ℝ) * T.H) +
          t * ((liftVert T σ pl' (p₀ + b + 1)).2 + (q : ℝ) * T.H) =
          (s * (liftVert T σ pl' (p₀ + b)).2 + t * (liftVert T σ pl' (p₀ + b + 1)).2) +
          (s + t) * ((q : ℝ) * T.H) by ring]

/-- Translation invariance of segment membership. -/
lemma mem_segment_add_const {z p₁ p₂ C : Plane} (h : z ∈ segment ℝ p₁ p₂) :
    z + C ∈ segment ℝ (p₁ + C) (p₂ + C) := by
  rcases h with ⟨s, t, hs, ht, hst, hzt⟩
  refine ⟨s, t, hs, ht, hst, ?_⟩
  rw [← hzt]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · have hc : (s + t) * C.1 = C.1 := by rw [hst, one_mul]
    linarith [show s * (p₁.1 + C.1) + t * (p₂.1 + C.1) =
        (s * p₁.1 + t * p₂.1) + (s + t) * C.1 by ring]
  · have hc : (s + t) * C.2 = C.2 := by rw [hst, one_mul]
    linarith [show s * (p₁.2 + C.2) + t * (p₂.2 + C.2) =
        (s * p₁.2 + t * p₂.2) + (s + t) * C.2 by ring]

/-- Helper: if two segments are vertically separated (`max p₁.2 p₂.2 < min q₁.2 q₂.2`),
they are disjoint. -/
lemma segment_disjoint_of_y_lt {p₁ p₂ q₁ q₂ : Plane}
    (h1 : p₁.2 < q₁.2) (h2 : p₁.2 < q₂.2) (h3 : p₂.2 < q₁.2) (h4 : p₂.2 < q₂.2) :
    ¬ ∃ z : Plane, z ∈ segment ℝ p₁ p₂ ∧ z ∈ segment ℝ q₁ q₂ := by
  rintro ⟨z, ⟨s₁, t₁, hs₁, ht₁, hst₁, hz1⟩, ⟨s₂, t₂, hs₂, ht₂, hst₂, hz2⟩⟩
  have hy1 := congrArg Prod.snd hz1; have hy2 := congrArg Prod.snd hz2
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy1 hy2
  have hmax_lt : max p₁.2 p₂.2 < min q₁.2 q₂.2 := lt_min (max_lt h1 h3) (max_lt h2 h4)
  have hle : z.2 ≤ max p₁.2 p₂.2 := by
    rw [← hy1]
    have a := mul_le_mul_of_nonneg_left (le_max_left p₁.2 p₂.2) hs₁
    have b := mul_le_mul_of_nonneg_left (le_max_right p₁.2 p₂.2) ht₁
    have c : s₁ * max p₁.2 p₂.2 + t₁ * max p₁.2 p₂.2 = max p₁.2 p₂.2 := by
      calc s₁ * max p₁.2 p₂.2 + t₁ * max p₁.2 p₂.2 = (s₁ + t₁) * max p₁.2 p₂.2 := by ring
      _ = max p₁.2 p₂.2 := by rw [hst₁, one_mul]
    linarith
  have hge : min q₁.2 q₂.2 ≤ z.2 := by
    rw [← hy2]
    have a := mul_le_mul_of_nonneg_left (min_le_left q₁.2 q₂.2) hs₂
    have b := mul_le_mul_of_nonneg_left (min_le_right q₁.2 q₂.2) ht₂
    have c : s₂ * min q₁.2 q₂.2 + t₂ * min q₁.2 q₂.2 = min q₁.2 q₂.2 := by
      calc s₂ * min q₁.2 q₂.2 + t₂ * min q₁.2 q₂.2 = (s₂ + t₂) * min q₁.2 q₂.2 := by ring
      _ = min q₁.2 q₂.2 := by rw [hst₂, one_mul]
    linarith
  linarith

/-- Helper: two steps `i ≠ j` in `T : NormIndDrop m` are linearly independent (not collinear),
because their slopes are distinct and every step has nonzero `y`-coordinate. -/
lemma normIndDrop_steps_not_collinear {m : ℕ} (T : NormIndDrop m)
    {i j : Fin (m + 3)} (hij : i ≠ j) {a b : ℝ}
    (h : a • T.s.steps i + b • T.s.steps j = 0) : a = 0 ∧ b = 0 := by
  have hy : ∀ k : Fin (m + 3), (T.s.steps k).2 ≠ 0 := by
    intro k
    by_cases h0 : k.val = 0
    · have : k = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact T.hu_y.ne
    · by_cases h1 : k.val = 1
      · have : k = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact T.ht1_y.ne
      · by_cases h2 : k.val = 2
        · have : k = ⟨2, by omega⟩ := Fin.ext h2; rw [this]; exact T.ht2_y.ne
        · have hpos : 0 < (T.s.steps k).2 :=
            lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) (T.hrise k (by omega))
          exact hpos.ne'
  have hx := congrArg Prod.fst h; have hy' := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at hx hy'
  have hne := T.hdist i j hij
  unfold slope at hne
  have hyi := hy i; have hyj := hy j
  have hdet : (T.s.steps i).1 * (T.s.steps j).2 - (T.s.steps i).2 * (T.s.steps j).1 ≠ 0 := by
    intro h0; apply hne
    field_simp [hyi, hyj]; linarith
  have ha :
      a * ((T.s.steps i).1 * (T.s.steps j).2 - (T.s.steps i).2 * (T.s.steps j).1) = 0 := by
    linear_combination (T.s.steps j).2 * hx - (T.s.steps j).1 * hy'
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right hdet
  have hb0 : b = 0 := by
    rw [ha0, zero_mul, zero_add] at hy'
    exact (mul_eq_zero.mp hy').resolve_right hyj
  exact ⟨ha0, hb0⟩

/-- **Reverse simplicity criterion**: in `NormIndDrop m`, a slot `k` is valid (`k ∈ validSlots`)
whenever (a) no lift edge `r ∈ [1, m]` intersects `u` (`segment (V k) (V (k + m + 2))`) and
(b) no two non-adjacent lift edges `r₁ + 2 ≤ r₂ < m + 2` intersect. -/
lemma mem_validSlots_of_no_cross {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (pl : Placement m) (k : Fin (m + 2))
    (hu : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      ¬ ∃ z : Plane,
        z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + r))
                      (liftVert T σ pl ((k.val : ℤ) + r + 1)) ∧
        z ∈ segment ℝ (liftVert T σ pl (k.val : ℤ))
                      (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))))
    (he : ∀ r₁ r₂ : ℕ, r₁ + 2 ≤ r₂ → r₂ < m + 2 →
      ¬ ∃ z : Plane,
        z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + r₁))
                      (liftVert T σ pl ((k.val : ℤ) + r₁ + 1)) ∧
        z ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + r₂))
                      (liftVert T σ pl ((k.val : ℤ) + r₂ + 1))) :
    k ∈ validSlots T σ pl := by
  have hm := T.hm
  rw [mem_validSlots_iff, T.s.isSimpleWalk_iff_closedStepSeg_inter (by omega)]
  set π := (rawInsertPerm σ pl k).val
  let c : Plane := liftVert T σ pl (k.val : ℤ) + (0, T.H)
  have hseg_to_lift : ∀ (r : ℕ) (hr : r < m + 2) (z' : Plane),
      z' ∈ T.s.closedStepSeg π ⟨r + 1, by omega⟩ →
      z' + c ∈ segment ℝ (liftVert T σ pl ((k.val : ℤ) + r))
                         (liftVert T σ pl ((k.val : ℤ) + r + 1)) := by
    intro r hr z' hz'
    unfold StepList.closedStepSeg at hz'; rw [closedSeg_eq_segment] at hz'
    have hw1 := waypoint_eq_liftVert T σ pl k r (by omega)
    have hw2 := waypoint_eq_liftVert T σ pl k (r + 1) (by omega)
    have hcast : ((k.val : ℤ) + ((r + 1 : ℕ) : ℤ)) = (k.val : ℤ) + r + 1 := by push_cast; ring
    rw [hcast] at hw2
    rw [hw1, hw2] at hz'
    have hadd := mem_segment_add_const (C := c) hz'
    have hsub : ∀ p : Plane, p - liftVert T σ pl (k.val : ℤ) - (0, T.H) + c = p := fun p => by
      dsimp only [c]; ext <;> simp
    rwa [hsub, hsub] at hadd
  have hseg0_to_lift : ∀ z' : Plane,
      z' ∈ T.s.closedStepSeg π ⟨0, by omega⟩ →
      z' + c ∈ segment ℝ (liftVert T σ pl (k.val : ℤ))
                         (liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ))) := by
    intro z' hz'
    unfold StepList.closedStepSeg at hz'; rw [closedSeg_eq_segment] at hz'
    have hw0 : T.s.waypoint π 0 = 0 := T.s.waypoint_zero π
    have hw1 : T.s.waypoint π 1 = (0, -T.H) := by
      have := waypoint_eq_liftVert T σ pl k 0 (by omega); simpa using this
    rw [show (0 : ℕ) + 1 = 1 from rfl, hw0, hw1] at hz'
    have hadd := mem_segment_add_const (C := c) hz'
    have hper := liftVert_add_period T σ pl (k.val : ℤ)
    rw [segment_symm]
    have h0 : (0 : Plane) + c = liftVert T σ pl ((k.val : ℤ) + ((m + 2 : ℕ) : ℤ)) := by
      rw [zero_add, hper]
    have h1 : (0, -T.H) + c = liftVert T σ pl (k.val : ℤ) := by
      dsimp only [c]; ext <;> simp
    rwa [h0, h1] at hadd
  -- Adjacent edges meet only at their shared endpoint (by `normIndDrop_steps_not_collinear`).
  have hadj : ∀ (fi fj : Fin (m + 3)), fi ≠ fj →
      ∀ (p : Plane),
        (∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
          p = T.s.waypoint π (fi.val + 1) - a • T.s.steps (π fi) ∧
          p = T.s.waypoint π (fi.val + 1) + b • T.s.steps (π fj)) →
        p = T.s.waypoint π (fi.val + 1) := by
    intro fi fj hij p ⟨a, _, b, _, h1, h2⟩
    have hlin : a • T.s.steps (π fi) + b • T.s.steps (π fj) = 0 := by
      have hsub : T.s.waypoint π (fi.val + 1) - a • T.s.steps (π fi) =
          T.s.waypoint π (fi.val + 1) + b • T.s.steps (π fj) := h1.symm.trans h2
      ext <;> have hx := congrArg Prod.fst hsub <;> have hy := congrArg Prod.snd hsub <;>
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hx hy ⊢ <;> linarith
    have ha0 := (normIndDrop_steps_not_collinear T (π.injective.ne hij) hlin).1
    rw [h1, ha0, zero_smul, sub_zero]
  intro fi fj hlt
  by_cases h1 : fj.val = fi.val + 1
  · simp only [h1, ↓reduceIte]
    ext z'; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t₁, ht₁, hz1⟩, ⟨t₂, ht₂, hz2⟩⟩
      apply hadj fi fj (Fin.ne_of_val_ne (by omega)) z'
      refine ⟨1 - t₁, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩, t₂, ht₂, ?_, ?_⟩
      · have hwp : T.s.waypoint π (fi.val + 1) = T.s.waypoint π fi.val + T.s.steps (π fi) :=
          T.s.waypoint_succ π fi
        rw [← hz1, T.s.waypoint_succ_sub π fi, hwp]
        ext <;> simp <;> ring
      · rw [← hz2, T.s.waypoint_succ_sub π fj, h1]
    · rintro rfl
      refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
      · simp only [StepList.waypoint_succ_sub, one_smul]; exact (T.s.waypoint_succ π fi).symm
      · simp [h1]
  · by_cases h2 : fi.val = 0 ∧ fj.val + 1 = m + 3
    · have hite : (if fj.val = fi.val + 1 then ({T.s.waypoint π fj.val} : Set Plane)
          else if fi.val = 0 ∧ fj.val + 1 = m + 3 then {0} else ∅) = {0} := by
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1),
          ite_eq_left_iff.mpr (fun hc => absurd h2 hc)]
      rw [hite]
      have hwend_m3 : T.s.waypoint π (m + 3) = 0 := by
        have h := waypoint_eq_liftVert T σ pl k (m + 2) le_rfl
        rw [liftVert_add_period] at h
        change T.s.waypoint π (m + 3) = _ at h
        rw [h]; ext <;> simp
      ext z'; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨t₁, ht₁, hz1⟩, ⟨t₂, ht₂, hz2⟩⟩
        dsimp only at hz1 hz2
        have hw0 : T.s.waypoint π fi.val = 0 := by rw [h2.1]; exact T.s.waypoint_zero π
        have hwend : T.s.waypoint π (fj.val + 1) = 0 := by rw [h2.2]; exact hwend_m3
        have hsub1 : z' = t₁ • T.s.steps (π fi) := by
          rw [← hz1, T.s.waypoint_succ_sub π fi, hw0, zero_add]
        have hlin : t₁ • T.s.steps (π fi) + (1 - t₂) • T.s.steps (π fj) = 0 := by
          have hsub2 : z' = -((1 - t₂) • T.s.steps (π fj)) := by
            have hwp : T.s.waypoint π fj.val = -T.s.steps (π fj) := by
              have := T.s.waypoint_succ π fj; rw [hwend] at this
              ext <;> have hx := congrArg Prod.fst this <;> have hy := congrArg Prod.snd this <;>
                simp at hx hy ⊢ <;> linarith
            rw [← hz2, T.s.waypoint_succ_sub π fj, hwp]
            ext <;> simp <;> ring
          rw [← hsub1]; ext <;> have hx := congrArg Prod.fst hsub2 <;>
            have hy := congrArg Prod.snd hsub2 <;> simp at hx hy ⊢ <;> linarith
        have ht10 := (normIndDrop_steps_not_collinear T
          (π.injective.ne (Fin.ne_of_val_ne (by omega))) hlin).1
        rw [hsub1, ht10, zero_smul]
      · rintro rfl
        refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
        · simp [h2.1, T.s.waypoint_zero]
        · simp [h2.2]
    · simp only [h1, h2, ↓reduceIte]
      ext z'; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz1 hz2
      by_cases hfi0 : fi.val = 0
      · have hfi_eq : fi = ⟨0, by omega⟩ := Fin.ext hfi0
        rw [hfi_eq] at hz1
        have hfj_eq : fj = ⟨(fj.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hfj_eq] at hz2
        exact hu (fj.val - 1) (by omega) (by omega)
          ⟨z' + c, hseg_to_lift (fj.val - 1) (by omega) z' hz2, hseg0_to_lift z' hz1⟩
      · have hfi_eq : fi = ⟨(fi.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        have hfj_eq : fj = ⟨(fj.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hfi_eq] at hz1; rw [hfj_eq] at hz2
        exact he (fi.val - 1) (fj.val - 1) (by omega) (by omega)
          ⟨z' + c, hseg_to_lift (fi.val - 1) (by omega) z' hz1,
                   hseg_to_lift (fj.val - 1) (by omega) z' hz2⟩

/-- **Lemma 3 (Steps 1 & 2 for Type I-R Left)**: if `(g, ord)` is Type I-R Left, then
`validSlots T σ (typeIRPair T.hm g ord) ⊆ {modFin m (togP g + 1 + irShift g),
modFin m (togP g + 2 + irShift g)}`. -/
lemma typeIR_sep_subset_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hIR : IsTogTypeIRLeft T σ g ord) :
    validSlots T σ (typeIRPair T.hm g ord) ⊆
      {modFin m (togP g + 1 + irShift g), modFin m (togP g + 2 + irShift g)} := by
  set pl := togPl g ord
  set pl' := typeIRPair T.hm g ord
  set p := togP g
  set sh := irShift g
  have hm := T.hm
  have hyo := tog_y_order T σ g ord
  obtain ⟨hS, hL1, hL2, hL3⟩ := hIR
  obtain ⟨C, hC⟩ := typeIRPair_liftVert T σ g ord
  have hV_eq : ∀ d : ℤ, -2 ≤ d → d ≤ 4 → d ≠ 2 →
      liftVert T σ pl' (p + d + sh) = liftVert T σ pl (p + d) + C := by
    intro d hd1 hd2 hdne
    have h := hC (p + d)
    have hne : modFin m (p + d) ≠ modFin m (togP g + 2) :=
      vSlot_ne_of_sub_lt T g hdne (by
        rcases lt_or_gt_of_ne hdne with hlt | hgt
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega)
    simp only [hne, ↓reduceIte] at h; exact h
  have hV2 : liftVert T σ pl' (p + 2 + sh) =
      liftVert T σ pl (p + 1) + resStep T σ pl (modFin m (p + 2)) + C := by
    have h := hC (p + 2)
    dsimp only [p] at h; simp only [↓reduceIte] at h
    rwa [show togP g + 2 - 1 = togP g + 1 by ring] at h
  have hx1_gt3 : (liftVert T σ pl (p + 3)).1 < (liftVert T σ pl (p + 1)).1 :=
    tog_U_comp_v3_of_left T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL1
  have hy30 : (liftVert T σ pl (p + 3)).2 < (liftVert T σ pl p).2 :=
    tog_y3_lt_y0_of_left_v3_gt T σ g ord (d := 1) (Or.inr (Or.inl rfl)) hL3 hx1_gt3
  have hy_v2s_gt0 : (liftVert T σ pl p).2 <
      (liftVert T σ pl (p + 1) + resStep T σ pl (modFin m (p + 2))).2 := by
    have hr2 : isRise σ pl (p + 2) := tog_isRise_of_range σ g ord (d := 2) le_rfl (by omega)
    have hR2 := resStep_y_of_isRise T σ pl _ hr2
    have hd0 : isDrop σ pl p := tog_isDrop_zero σ g ord
    have hta_b : -(resStep T σ pl (modFin m p)).2 ≤ max T.δ₁ T.δ₂ := by
      rcases resStep_y_of_isDrop T σ pl _ hd0 with h | h <;>
        linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
    have hs0 := congrArg Prod.snd (liftVert_succ T σ pl p)
    simp only [Prod.snd_add] at hs0 ⊢; linarith
  -- Step 1: `t_b^*` (`b = 2` in `pl'`) crosses `R_i` (`a = -1`) or `t_a` (`a = 0`)!
  have hstep1 : ∀ k ∈ validSlots T σ pl',
      k = modFin m (p + 0 + sh) ∨ k = modFin m (p + 1 + sh) ∨ k = modFin m (p + 2 + sh) := by
    intro k hk
    have hRi3 : segXAt (liftVert T σ pl (p - 1)) (liftVert T σ pl p)
        (liftVert T σ pl (p + 3)).2 < (liftVert T σ pl (p + 3)).1 := by
      have h := leftRiseX_lt_v3_of_togLeft T σ g ord hy30.le hL3
      rwa [leftRiseX_of_ge T σ g ord (by linarith [hyo.2.1, hyo.2.2.2.2.2.1])] at h
    have hta3 := tog_ta_x_gt_v3 T σ g ord hL3 hy30 hx1_gt3
    let v2s : Plane := liftVert T σ pl (p + 1) + resStep T σ pl (modFin m (p + 2))
    have htb_lo : segXAt (liftVert T σ pl (p + 3)) v2s (liftVert T σ pl (p + 3)).2 =
        (liftVert T σ pl (p + 3)).1 := by simp [segXAt]
    have hRi_hi : segXAt (liftVert T σ pl (p - 1)) (liftVert T σ pl p)
        (liftVert T σ pl p).2 = (liftVert T σ pl p).1 := by
      rw [← leftRiseX_of_ge T σ g ord (by linarith [hyo.2.1, hyo.2.2.1]), leftRiseX_at_v0]
    have hta_hi : segXAt (liftVert T σ pl (p + 1)) (liftVert T σ pl p)
        (liftVert T σ pl p).2 = (liftVert T σ pl p).1 := by
      unfold segXAt
      have hne : (liftVert T σ pl p).2 - (liftVert T σ pl (p + 1)).2 ≠ 0 := by linarith [hyo.2.2.1]
      field_simp [hne]; ring
    by_cases hcmp : segXAt (liftVert T σ pl (p + 3)) v2s (liftVert T σ pl p).2 ≤
        (liftVert T σ pl p).1
    · obtain ⟨z, hzRi, hztb⟩ := seg_cross_on_interval
        (p₁ := liftVert T σ pl (p - 1)) (p₂ := liftVert T σ pl p)
        (q₁ := liftVert T σ pl (p + 3)) (q₂ := v2s)
        hy30 (by linarith [hyo.2.1, hyo.2.2.2.2.2.1]) le_rfl le_rfl hy_v2s_gt0.le
        (Or.inl ⟨by rw [htb_lo]; exact hRi3.le, by rw [hRi_hi]; exact hcmp⟩)
      have hcross' : ∃ z' : Plane,
          z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (-1 : ℤ)))
                         (liftVert T σ pl' ((p + sh) + (-1 : ℤ) + 1)) ∧
          z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (2 : ℤ)))
                         (liftVert T σ pl' ((p + sh) + (2 : ℤ) + 1)) := by
        refine ⟨z + C, ?_, ?_⟩
        · rw [show p + sh + (-1 : ℤ) = p + (-1 : ℤ) + sh by ring,
            show p + (-1 : ℤ) + sh + 1 = p + 0 + sh by ring,
            hV_eq (-1) (by omega) (by omega) (by omega),
            hV_eq 0 (by omega) (by omega) (by omega),
            show p + (-1 : ℤ) = p - 1 by ring, add_zero]
          exact mem_segment_add_const hzRi
        · rw [show p + sh + (2 : ℤ) = p + 2 + sh by ring,
            show p + 2 + sh + 1 = p + 3 + sh by ring,
            hV2, hV_eq 3 (by omega) (by omega) (by omega), segment_symm]
          exact mem_segment_add_const hztb
      by_contra hnot; push Not at hnot
      exact any_not_valid_of_local_edge_cross T σ pl' (p + sh) (a := -1) (b := 2)
        (by omega) (by omega) (by omega) hcross' k (fun d hd1 hd2 => by
          have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
          rw [show p + sh + d = p + d + sh by ring]
          rcases hd_cases with rfl | rfl | rfl
          · exact hnot.1
          · exact hnot.2.1
          · exact hnot.2.2) hk
    · push Not at hcmp
      obtain ⟨z, hzta, hztb⟩ := seg_cross_on_interval
        (p₁ := liftVert T σ pl (p + 1)) (p₂ := liftVert T σ pl p)
        (q₁ := liftVert T σ pl (p + 3)) (q₂ := v2s)
        hy30 hyo.2.2.2.2.2.1.le le_rfl le_rfl hy_v2s_gt0.le
        (Or.inr ⟨by rw [htb_lo]; exact hta3.le, by rw [hta_hi]; exact hcmp.le⟩)
      have hcross' : ∃ z' : Plane,
          z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (0 : ℤ)))
                         (liftVert T σ pl' ((p + sh) + (0 : ℤ) + 1)) ∧
          z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (2 : ℤ)))
                         (liftVert T σ pl' ((p + sh) + (2 : ℤ) + 1)) := by
        refine ⟨z + C, ?_, ?_⟩
        · rw [show p + sh + (0 : ℤ) = p + 0 + sh by ring,
            show p + 0 + sh + 1 = p + 1 + sh by ring,
            hV_eq 0 (by omega) (by omega) (by omega),
            hV_eq 1 (by omega) (by omega) (by omega), add_zero, segment_symm]
          exact mem_segment_add_const hzta
        · rw [show p + sh + (2 : ℤ) = p + 2 + sh by ring,
            show p + 2 + sh + 1 = p + 3 + sh by ring,
            hV2, hV_eq 3 (by omega) (by omega) (by omega), segment_symm]
          exact mem_segment_add_const hztb
      by_contra hnot; push Not at hnot
      exact any_not_valid_of_local_edge_cross T σ pl' (p + sh) (a := 0) (b := 2)
        (by omega) (by omega) (by omega) hcross' k (fun d hd1 hd2 => by
          have hd_cases : d = 1 ∨ d = 2 := by omega
          rw [show p + sh + d = p + d + sh by ring]
          rcases hd_cases with rfl | rfl
          · exact hnot.2.1
          · exact hnot.2.2) hk
  -- Step 2: `wSlot 0 = modFin m (p + 0 + sh) ∉ validSlots T σ pl'`!
  have hnot0 : modFin m (p + 0 + sh) ∉ validSlots T σ pl' := by
    intro h0'
    have h0_in : vSlot g 0 ∈ validSlots T σ pl := by
      set k0 := vSlot g 0
      set k0' := modFin m (p + 0 + sh)
      obtain ⟨q, hq⟩ := tog_vSlot_shift T σ g ord 0
      have hq' : ∃ q' : ℤ, ∀ r : ℤ,
          liftVert T σ pl' ((k0'.val : ℤ) + r) =
            liftVert T σ pl' (p + r + sh) + (0, (q' : ℝ) * T.H) := by
        let N : ℤ := ((m + 2 : ℕ) : ℤ)
        have hmod : (k0'.val : ℤ) % N = (p + 0 + sh) % N :=
          (modFin_eq_iff _ _).mp (modFin_val_self k0')
        have hdiv : N ∣ ((k0'.val : ℤ) - (p + 0 + sh)) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
        rcases hdiv with ⟨q', hq'⟩
        refine ⟨q', fun r => ?_⟩
        rw [show (k0'.val : ℤ) + r = (p + r + sh) + ((m + 2 : ℕ) : ℤ) * q' by
          dsimp only [N] at hq'; linarith, liftVert_add_mul_period]
      rcases hq' with ⟨q', hq'⟩
      let C' : Plane := C + (0, ((q' - q : ℤ) : ℝ) * T.H)
      have halign : ∀ r : ℕ, r ≤ m + 2 → r ≠ 2 →
          liftVert T σ pl' ((k0'.val : ℤ) + (r : ℕ)) =
            liftVert T σ pl ((k0.val : ℤ) + (r : ℕ)) + C' := by
        intro r hr hne2
        rw [hq' (r : ℤ), hq (r : ℤ), add_zero]
        have hmod_ne : modFin m (p + (r : ℤ)) ≠ modFin m (togP g + 2) := by
          intro heq
          have hdiv : ((m + 2 : ℕ) : ℤ) ∣ ((r : ℤ) - 2) := by
            have heq' := (modFin_eq_iff _ _).mp heq
            have : (r : ℤ) - 2 = (p + (r : ℤ)) - (togP g + 2) := by dsimp only [p]; ring
            rw [this]
            exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, heq', sub_self, Int.zero_emod])
          rcases hdiv with ⟨t, ht⟩
          push_cast at ht
          have ht0 : t = 0 := by
            have hm' : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
            have hr' : (r : ℤ) ≤ (m : ℤ) + 2 := by exact_mod_cast hr
            rcases lt_trichotomy t 0 with hlt | rfl | hgt
            · have : t ≤ -1 := by omega
              nlinarith
            · rfl
            · have : 1 ≤ t := by omega
              nlinarith
          rw [ht0, mul_zero] at ht; omega
        have hcr := hC (p + (r : ℤ))
        simp only [hmod_ne, ↓reduceIte] at hcr
        rw [hcr]; dsimp only [C']; ext <;> simp <;> ring
      have hy0_lt_m1H : (liftVert T σ pl p).2 < (liftVert T σ pl (p - 1)).2 + T.H := by
        linarith [hyo.1, hyo.2.2.2.2.2.2, tog_y4_lt_ym2_add_H T σ g ord]
      apply mem_validSlots_of_no_cross T σ pl k0
      · intro r hr1 hr2 ⟨z, hz1, hz2⟩
        have h_u_top : liftVert T σ pl ((k0.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
            liftVert T σ pl (k0.val : ℤ) + (0, T.H) := liftVert_add_period T σ pl _
        by_cases hr1' : r = 1
        · subst hr1'
          have ha : liftVert T σ pl ((k0.val : ℤ) + (1 : ℕ)) =
              liftVert T σ pl (p + 1) + (0, (q : ℝ) * T.H) := by simpa using hq 1
          have hb : liftVert T σ pl ((k0.val : ℤ) + (1 : ℕ) + 1) =
              liftVert T σ pl (p + 2) + (0, (q : ℝ) * T.H) := by
            have := hq 2
            rw [show (k0.val : ℤ) + (1 : ℕ) + 1 = (k0.val : ℤ) + 2 by push_cast; ring]
            simpa using this
          have hk0_eq : liftVert T σ pl (k0.val : ℤ) =
              liftVert T σ pl p + (0, (q : ℝ) * T.H) := by simpa using hq 0
          rw [ha, hb] at hz1; rw [h_u_top, hk0_eq] at hz2
          exact segment_disjoint_of_y_lt
            (by simp only [Prod.snd_add, add_lt_add_iff_right]; exact hyo.2.2.1)
            (by simp; linarith [hyo.2.2.1, T.H_pos])
            (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1])
            (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1, T.H_pos]) ⟨z, hz1, hz2⟩
        · by_cases hr2' : r = 2
          · subst hr2'
            have ha : liftVert T σ pl ((k0.val : ℤ) + (2 : ℕ)) =
                liftVert T σ pl (p + 2) + (0, (q : ℝ) * T.H) := by simpa using hq 2
            have hb : liftVert T σ pl ((k0.val : ℤ) + (2 : ℕ) + 1) =
                liftVert T σ pl (p + 3) + (0, (q : ℝ) * T.H) := by
              have := hq 3
              rw [show (k0.val : ℤ) + (2 : ℕ) + 1 = (k0.val : ℤ) + 3 by push_cast; ring]
              simpa using this
            have hk0_eq : liftVert T σ pl (k0.val : ℤ) =
                liftVert T σ pl p + (0, (q : ℝ) * T.H) := by simpa using hq 0
            rw [ha, hb] at hz1; rw [h_u_top, hk0_eq] at hz2
            exact segment_disjoint_of_y_lt
              (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1])
              (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1, T.H_pos])
              (by simp only [Prod.snd_add, add_lt_add_iff_right]; exact hy30)
              (by simp; linarith [hy30, T.H_pos]) ⟨z, hz1, hz2⟩
          · apply valid_no_cross_u T σ pl' k0' h0' hr1 hr2
            refine ⟨z + C', ?_, ?_⟩
            · have ha := halign r (by omega) (by omega)
              have hb := halign (r + 1) (by omega) (by omega)
              rw [show (k0'.val : ℤ) + (r : ℕ) + 1 = (k0'.val : ℤ) + ((r + 1 : ℕ) : ℤ) by
                push_cast; ring, ha, hb]
              rw [show (k0.val : ℤ) + (r : ℕ) + 1 = (k0.val : ℤ) + ((r + 1 : ℕ) : ℤ) by
                push_cast; ring] at hz1
              exact mem_segment_add_const hz1
            · have ha := halign 0 (by omega) (by omega)
              have hb := halign (m + 2) le_rfl (by omega)
              simp only [Nat.cast_zero, add_zero] at ha
              rw [ha, hb]; exact mem_segment_add_const hz2
      · intro r₁ r₂ hr12 hr2lt ⟨z, hz1, hz2⟩
        by_cases htrans : r₁ ≠ 1 ∧ r₁ ≠ 2 ∧ r₂ ≠ 1 ∧ r₂ ≠ 2
        · apply valid_no_cross_edges T σ pl' k0' h0' hr12 hr2lt
          refine ⟨z + C', ?_, ?_⟩
          · have ha := halign r₁ (by omega) htrans.2.1
            have hb := halign (r₁ + 1) (by omega) (by omega)
            rw [show (k0'.val : ℤ) + (r₁ : ℕ) + 1 = (k0'.val : ℤ) + ((r₁ + 1 : ℕ) : ℤ) by
              push_cast; ring, ha, hb]
            rw [show (k0.val : ℤ) + (r₁ : ℕ) + 1 = (k0.val : ℤ) + ((r₁ + 1 : ℕ) : ℤ) by
              push_cast; ring] at hz1
            exact mem_segment_add_const hz1
          · have ha := halign r₂ (by omega) htrans.2.2.2
            have hb := halign (r₂ + 1) (by omega) (by omega)
            rw [show (k0'.val : ℤ) + (r₂ : ℕ) + 1 = (k0'.val : ℤ) + ((r₂ + 1 : ℕ) : ℤ) by
              push_cast; ring, ha, hb]
            rw [show (k0.val : ℤ) + (r₂ : ℕ) + 1 = (k0.val : ℤ) + ((r₂ + 1 : ℕ) : ℤ) by
              push_cast; ring] at hz2
            exact mem_segment_add_const hz2
        · have hcases : (r₁ = 0 ∧ r₂ = 2) ∨ (r₁ = 1 ∧ r₂ = 3) ∨
              ((r₁ = 1 ∨ r₁ = 2) ∧ 4 ≤ r₂ ∧ r₂ ≤ m) ∨
              ((r₁ = 1 ∨ r₁ = 2) ∧ r₂ = m + 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hr1_12, hr2_lo, hr2_hi⟩ | ⟨hr1_12, rfl⟩
          · have ha0 : liftVert T σ pl ((k0.val : ℤ) + (0 : ℕ)) =
                liftVert T σ pl (p + (0 : ℤ)) + (0, (q : ℝ) * T.H) := by simpa using hq 0
            have ha1 : liftVert T σ pl ((k0.val : ℤ) + (0 : ℕ) + 1) =
                liftVert T σ pl (p + (0 : ℤ) + 1) + (0, (q : ℝ) * T.H) := by simpa using hq 1
            have hb0 : liftVert T σ pl ((k0.val : ℤ) + (2 : ℕ)) =
                liftVert T σ pl (p + (2 : ℤ)) + (0, (q : ℝ) * T.H) := by simpa using hq 2
            have hb1 : liftVert T σ pl ((k0.val : ℤ) + (2 : ℕ) + 1) =
                liftVert T σ pl (p + (2 : ℤ) + 1) + (0, (q : ℝ) * T.H) := by
              have := hq 3
              rw [show (k0.val : ℤ) + (2 : ℕ) + 1 = (k0.val : ℤ) + 3 by push_cast; ring,
                  show p + (2 : ℤ) + 1 = p + 3 by ring]
              simpa using this
            rw [ha0, ha1] at hz1; rw [hb0, hb1] at hz2
            have hcross : ∃ z' : Plane,
                z' ∈ segment ℝ (liftVert T σ pl (p + (0 : ℤ)))
                               (liftVert T σ pl (p + (0 : ℤ) + 1)) ∧
                z' ∈ segment ℝ (liftVert T σ pl (p + (2 : ℤ)))
                               (liftVert T σ pl (p + (2 : ℤ) + 1)) := by
              have hcan : ∀ x : Plane, x + (0, (q : ℝ) * T.H) + (0, -(q : ℝ) * T.H) = x :=
                fun x => by ext <;> simp
              refine ⟨z + (0, -(q : ℝ) * T.H), ?_, ?_⟩
              · have := mem_segment_add_const (C := (0, -(q : ℝ) * T.H)) hz1
                rwa [hcan, hcan] at this
              · have := mem_segment_add_const (C := (0, -(q : ℝ) * T.H)) hz2
                rwa [hcan, hcan] at this
            exact tog_not_valid_of_local_edge_cross T σ g ord (a := 0) (b := 2)
              (by omega) (by omega) le_rfl hcross (vSlot g 3)
              (fun d hd1 hd2 => vSlot_ne_of_sub_lt T g (by omega) (by
                rw [abs_of_pos (by omega)]; omega)) hL3.1
          · have ha0 : liftVert T σ pl ((k0.val : ℤ) + (1 : ℕ)) =
                liftVert T σ pl (p + 1) + (0, (q : ℝ) * T.H) := by simpa using hq 1
            have ha1 : liftVert T σ pl ((k0.val : ℤ) + (1 : ℕ) + 1) =
                liftVert T σ pl (p + 2) + (0, (q : ℝ) * T.H) := by
              have := hq 2
              rw [show (k0.val : ℤ) + (1 : ℕ) + 1 = (k0.val : ℤ) + 2 by push_cast; ring]
              simpa using this
            have hb0 : liftVert T σ pl ((k0.val : ℤ) + (3 : ℕ)) =
                liftVert T σ pl (p + 3) + (0, (q : ℝ) * T.H) := by simpa using hq 3
            have hb1 : liftVert T σ pl ((k0.val : ℤ) + (3 : ℕ) + 1) =
                liftVert T σ pl (p + 4) + (0, (q : ℝ) * T.H) := by
              have := hq 4
              rw [show (k0.val : ℤ) + (3 : ℕ) + 1 = (k0.val : ℤ) + 4 by push_cast; ring]
              simpa using this
            rw [ha0, ha1] at hz1; rw [hb0, hb1] at hz2
            exact segment_disjoint_of_y_lt
              (by simp only [Prod.snd_add, add_lt_add_iff_right]; exact hyo.2.2.2.2.2.1)
              (by simp; linarith [hyo.2.2.1, hyo.2.2.2.2.2.2])
              (by simp; linarith [hyo.2.2.2.1, hyo.2.2.2.2.2.1])
              (by simp; linarith [hyo.2.2.1, hyo.2.2.2.1, hyo.2.2.2.2.2.2]) ⟨z, hz1, hz2⟩
          · obtain ⟨q1, hq1⟩ := tog_vSlot_shift T σ g ord 1
            let D : Plane := (0, ((q1 - q : ℤ) : ℝ) * T.H)
            have hshift1 : ∀ r : ℕ, 1 ≤ r →
                liftVert T σ pl (((vSlot g 1).val : ℤ) + ((r - 1 : ℕ) : ℤ)) =
                  liftVert T σ pl ((k0.val : ℤ) + (r : ℕ)) + D := by
              intro r hr
              rw [hq1 ((r - 1 : ℕ) : ℤ), hq (r : ℤ), add_zero,
                show p + 1 + ((r - 1 : ℕ) : ℤ) = p + (r : ℤ) by omega]
              dsimp only [D]; ext <;> simp <;> ring
            apply valid_no_cross_edges T σ pl (vSlot g 1) hL1.1 (r₁ := r₁ - 1) (r₂ := r₂ - 1)
              (by omega) (by omega)
            refine ⟨z + D, ?_, ?_⟩
            · have ha := hshift1 r₁ (by omega)
              have hb := hshift1 (r₁ + 1) (by omega)
              rw [show ((vSlot g 1).val : ℤ) + ((r₁ - 1 : ℕ) : ℤ) + 1 =
                  ((vSlot g 1).val : ℤ) + (((r₁ + 1) - 1 : ℕ) : ℤ) by omega, ha, hb]
              rw [show (k0.val : ℤ) + (r₁ : ℕ) + 1 = (k0.val : ℤ) + ((r₁ + 1 : ℕ) : ℤ) by
                push_cast; ring] at hz1
              exact mem_segment_add_const hz1
            · have ha := hshift1 r₂ (by omega)
              have hb := hshift1 (r₂ + 1) (by omega)
              rw [show ((vSlot g 1).val : ℤ) + ((r₂ - 1 : ℕ) : ℤ) + 1 =
                  ((vSlot g 1).val : ℤ) + (((r₂ + 1) - 1 : ℕ) : ℤ) by omega, ha, hb]
              rw [show (k0.val : ℤ) + (r₂ : ℕ) + 1 = (k0.val : ℤ) + ((r₂ + 1 : ℕ) : ℤ) by
                push_cast; ring] at hz2
              exact mem_segment_add_const hz2
          · have hb0 : liftVert T σ pl ((k0.val : ℤ) + (m + 1 : ℕ)) =
                liftVert T σ pl (p - 1) + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
              rw [hq ((m + 1 : ℕ) : ℤ),
                show p + 0 + ((m + 1 : ℕ) : ℤ) = (p - 1) + ((m + 2 : ℕ) : ℤ) by push_cast; ring,
                liftVert_add_period]
              ext <;> simp [pl]; ring
            have hb1 : liftVert T σ pl ((k0.val : ℤ) + (m + 1 : ℕ) + 1) =
                liftVert T σ pl p + (0, ((q + 1 : ℤ) : ℝ) * T.H) := by
              rw [show (k0.val : ℤ) + (m + 1 : ℕ) + 1 = (k0.val : ℤ) + ((m + 2 : ℕ) : ℤ) by
                  push_cast; ring,
                hq ((m + 2 : ℕ) : ℤ), add_zero, liftVert_add_period]
              ext
              · simp [pl, p]
              · simp [pl, p]; ring
            rw [hb0, hb1] at hz2
            rcases hr1_12 with rfl | rfl
            · have ha0 : liftVert T σ pl ((k0.val : ℤ) + (1 : ℕ)) =
                  liftVert T σ pl (p + 1) + (0, (q : ℝ) * T.H) := by simpa using hq 1
              have ha1 : liftVert T σ pl ((k0.val : ℤ) + (1 : ℕ) + 1) =
                  liftVert T σ pl (p + 2) + (0, (q : ℝ) * T.H) := by
                have := hq 2
                rw [show (k0.val : ℤ) + (1 : ℕ) + 1 = (k0.val : ℤ) + 2 by push_cast; ring]
                simpa using this
              rw [ha0, ha1] at hz1
              exact segment_disjoint_of_y_lt
                (by simp only [Prod.snd_add, Int.cast_add, Int.cast_one]; linarith [hyo.2.2.1])
                (by simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
                    linarith [hyo.2.2.1, T.H_pos])
                (by simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
                    linarith [hyo.2.2.1, hyo.2.2.2.1])
                (by simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
                    linarith [hyo.2.2.1, hyo.2.2.2.1, T.H_pos]) ⟨z, hz1, hz2⟩
            · have ha0 : liftVert T σ pl ((k0.val : ℤ) + (2 : ℕ)) =
                  liftVert T σ pl (p + 2) + (0, (q : ℝ) * T.H) := by simpa using hq 2
              have ha1 : liftVert T σ pl ((k0.val : ℤ) + (2 : ℕ) + 1) =
                  liftVert T σ pl (p + 3) + (0, (q : ℝ) * T.H) := by
                have := hq 3
                rw [show (k0.val : ℤ) + (2 : ℕ) + 1 = (k0.val : ℤ) + 3 by push_cast; ring]
                simpa using this
              rw [ha0, ha1] at hz1
              exact segment_disjoint_of_y_lt
                (by simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
                    linarith [hyo.2.2.1, hyo.2.2.2.1])
                (by simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
                    linarith [hyo.2.2.1, hyo.2.2.2.1, T.H_pos])
                (by simp only [Prod.snd_add, Int.cast_add, Int.cast_one]; linarith [hy30])
                (by simp only [Prod.snd_add, Int.cast_add, Int.cast_one]; linarith [hy30, T.H_pos])
                ⟨z, hz1, hz2⟩
    rw [hS] at h0_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0_in
    rcases h0_in with h | h | h
    · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) h
    · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) h
    · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) h
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hstep1 k hk with rfl | rfl | rfl
  · exact absurd hk hnot0
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Lemma 3 (Type I-R Left)**: if `(g, ord)` is Type I-R Left, then its paired separated
placement `typeIRPair T.hm g ord` has at most `1` valid slot! -/
theorem typeIR_sep_le_one_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hIR : IsTogTypeIRLeft T σ g ord) :
    (validSlots T σ (typeIRPair T.hm g ord)).card ≤ 1 := by
  set pl := togPl g ord
  set pl' := typeIRPair T.hm g ord
  set p := togP g
  set sh := irShift g
  have hm := T.hm
  have hyo := tog_y_order T σ g ord
  have hsub := typeIR_sep_subset_left T σ g ord hIR
  set w1 := modFin m (p + 1 + sh)
  set w2 := modFin m (p + 2 + sh)
  -- It suffices to show `w1` and `w2` cannot BOTH be in `validSlots T σ pl'`!
  by_contra hgt; push Not at hgt
  have hboth : w1 ∈ validSlots T σ pl' ∧ w2 ∈ validSlots T σ pl' := by
    by_contra hnb
    push Not at hnb
    by_cases h1 : w1 ∈ validSlots T σ pl'
    · have h2 : w2 ∉ validSlots T σ pl' := hnb h1
      have hsub1 : validSlots T σ pl' ⊆ {w1} := by
        intro k hk
        have := hsub hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · rfl
        · exact absurd hk h2
      have := Finset.card_le_card hsub1; simp at this; omega
    · have hsub1 : validSlots T σ pl' ⊆ {w2} := by
        intro k hk
        have := hsub hk; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · exact absurd hk h1
        · rfl
      have := Finset.card_le_card hsub1; simp at this; omega
  obtain ⟨hw1, hw2⟩ := hboth
  obtain ⟨_, hL1, hL2, _⟩ := hIR
  obtain ⟨C, hC⟩ := typeIRPair_liftVert T σ g ord
  have hV_eq : ∀ d : ℤ, -2 ≤ d → d ≤ 4 → d ≠ 2 →
      liftVert T σ pl' (p + d + sh) = liftVert T σ pl (p + d) + C := by
    intro d hd1 hd2 hdne
    have h := hC (p + d)
    have hne : modFin m (p + d) ≠ modFin m (togP g + 2) :=
      vSlot_ne_of_sub_lt T g hdne (by
        rcases lt_or_gt_of_ne hdne with hlt | hgt'
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega)
    simp only [hne, ↓reduceIte] at h; exact h
  have hV2 : liftVert T σ pl' (p + 2 + sh) =
      liftVert T σ pl (p + 1) + resStep T σ pl (modFin m (p + 2)) + C := by
    have h := hC (p + 2)
    dsimp only [p] at h; simp only [↓reduceIte] at h
    rwa [show togP g + 2 - 1 = togP g + 1 by ring] at h
  set R1 := resStep T σ pl (modFin m (p + 2))
  set tb := resStep T σ pl (modFin m (p + 1))
  set v2s : Plane := liftVert T σ pl (p + 1) + R1
  have hr2 : isRise σ pl (p + 2) := tog_isRise_of_range σ g ord (d := 2) le_rfl (by omega)
  have hr3 : isRise σ pl (p + 3) := tog_isRise_of_range σ g ord (d := 3) (by omega) (by omega)
  have hd1 : isDrop σ pl (p + 1) := tog_isDrop_one σ g ord
  have hR1_pos : 0 < R1.2 :=
    lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) (resStep_y_of_isRise T σ pl _ hr2)
  have htb_neg : tb.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ hd1
  have htb_b : -tb.2 ≤ max T.δ₁ T.δ₂ := by
    rcases resStep_y_of_isDrop T σ pl _ hd1 with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hv3_eq : liftVert T σ pl (p + 3) = v2s + tb := by
    have h1 := liftVert_succ T σ pl (p + 1)
    have h2 := liftVert_succ T σ pl (p + 2)
    rw [show p + 1 + 1 = p + 2 by ring] at h1
    rw [show p + 2 + 1 = p + 3 by ring, h1] at h2
    dsimp only [v2s, R1, tb]; rw [h2]; ext <;> simp <;> ring
  have hv4_eq : liftVert T σ pl (p + 4) =
      liftVert T σ pl (p + 3) + resStep T σ pl (modFin m (p + 3)) := by
    have h := liftVert_succ T σ pl (p + 3)
    rwa [show p + 3 + 1 = p + 4 by ring] at h
  have hy3_lt_v2s : (liftVert T σ pl (p + 3)).2 < v2s.2 := by
    rw [hv3_eq]; simp only [Prod.snd_add]; linarith
  have hy_v2s_lt4 : v2s.2 < (liftVert T σ pl (p + 4)).2 := by
    have hR2 := resStep_y_of_isRise T σ pl _ hr3
    rw [hv4_eq, hv3_eq]; simp only [Prod.snd_add]; linarith
  -- `R1.1 < 0` from `v_2 ∈ L` (`x(v_3) < x(v_2)`), hence `v2s.1 < x(v_1)`!
  have hv2s_lt_v1 : v2s.1 < (liftVert T σ pl (p + 1)).1 := by
    have hx32 := tog_U_comp_v3_of_left T σ g ord (d := 2) (Or.inr (Or.inr rfl)) hL2
    have h2 := congrArg Prod.fst (liftVert_succ T σ pl (p + 2))
    rw [show p + 2 + 1 = p + 3 by ring] at h2
    simp only [Prod.fst_add] at h2
    dsimp only [v2s, R1]; simp only [Prod.fst_add]; linarith
  -- Align `w2` shifts in `pl'`
  have hq2 : ∃ q₂ : ℤ, ∀ r : ℤ,
      liftVert T σ pl' ((w2.val : ℤ) + r) =
        liftVert T σ pl' (p + 2 + r + sh) + (0, (q₂ : ℝ) * T.H) := by
    let N : ℤ := ((m + 2 : ℕ) : ℤ)
    have hmod : (w2.val : ℤ) % N = (p + 2 + sh) % N :=
      (modFin_eq_iff _ _).mp (modFin_val_self w2)
    have hdiv : N ∣ ((w2.val : ℤ) - (p + 2 + sh)) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    rcases hdiv with ⟨q₂, hq₂⟩
    refine ⟨q₂, fun r => ?_⟩
    rw [show (w2.val : ℤ) + r = (p + 2 + r + sh) + ((m + 2 : ℕ) : ℤ) * q₂ by
      dsimp only [N] at hq₂; linarith, liftVert_add_mul_period]
  rcases hq2 with ⟨q₂, hq₂⟩
  have hshift_w2 : liftVert T σ pl' (w2.val : ℤ) = v2s + C + (0, (q₂ : ℝ) * T.H) := by
    have := hq₂ 0; rw [add_zero, add_zero, hV2] at this; exact this
  have hshift_w2_1 : liftVert T σ pl' ((w2.val : ℤ) + (1 : ℕ)) =
      liftVert T σ pl (p + 3) + C + (0, (q₂ : ℝ) * T.H) := by
    have := hq₂ 1
    rw [show p + 2 + 1 + sh = p + 3 + sh by ring, hV_eq 3 (by omega) (by omega) (by omega)] at this
    simpa using this
  have hshift_w2_2 : liftVert T σ pl' ((w2.val : ℤ) + (2 : ℕ)) =
      liftVert T σ pl (p + 4) + C + (0, (q₂ : ℝ) * T.H) := by
    have := hq₂ 2
    rw [show p + 2 + 2 + sh = p + 4 + sh by ring, hV_eq 4 (by omega) (by omega) (by omega)] at this
    simpa using this
  have hshift_w2_m1 : liftVert T σ pl' ((w2.val : ℤ) + (m + 1 : ℕ)) =
      liftVert T σ pl (p + 1) + C + (0, ((q₂ + 1 : ℤ) : ℝ) * T.H) := by
    have := hq₂ ((m + 1 : ℕ) : ℤ)
    rw [show p + 2 + ((m + 1 : ℕ) : ℤ) + sh = (p + 1 + sh) + ((m + 2 : ℕ) : ℤ) by
        push_cast; ring,
      liftVert_add_period, hV_eq 1 (by omega) (by omega) (by omega)] at this
    rw [this]; ext <;> simp; ring
  -- `w2` is `IsSepRight` (since `v_1 + H` is in its slab and `v2s.1 < x(v_1)`).
  have hw2_LR : IsSepLeft T σ pl' w2 ∨ IsSepRight T σ pl' w2 := by
    have hsep : ∃ (g₁ g₂ : Fin m) (hne : g₁ ≠ g₂), pl' = .dist g₁ g₂ hne := by
      dsimp only [pl', typeIRPair]; cases ord <;> exact ⟨_, _, _, rfl⟩
    rcases hsep with ⟨g₁, g₂, hne, hpl'⟩
    rw [hpl'] at hw2 ⊢
    exact sep_valid_left_or_right T σ g₁ g₂ hne w2 hw2
  have hw2_R : IsSepRight T σ pl' w2 := by
    rcases hw2_LR with hL | hR
    · have hslab_m1 : inSlab T σ pl' w2 (m + 1) := by
        constructor
        · rw [hshift_w2, hshift_w2_m1]
          simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
          have hH := tog_y4_lt_ym2_add_H T σ g ord
          linarith [hyo.1, hyo.2.1, hy_v2s_lt4]
        · rw [liftVert_add_period, hshift_w2, hshift_w2_m1]
          simp only [Prod.snd_add, Int.cast_add, Int.cast_one]
          dsimp only [v2s]; simp only [Prod.snd_add]; linarith
      have hlt := hL.2 (m + 1) (by omega) le_rfl hslab_m1
      rw [hshift_w2, hshift_w2_m1] at hlt
      simp only [Prod.fst_add, add_zero] at hlt
      linarith
    · exact hR
  -- `v_4` (`r = 2`) is in the slab of `w2`, so `v2s.1 < x(v_4)` and `v2s.1 < R_{i+2}(v2s.2)`!
  have hslab_2 : inSlab T σ pl' w2 2 := by
    constructor
    · rw [hshift_w2, hshift_w2_2]; simp only [Prod.snd_add]; linarith
    · rw [liftVert_add_period, hshift_w2, hshift_w2_2]; simp only [Prod.snd_add]
      have hH := tog_y4_lt_ym2_add_H T σ g ord
      linarith [hyo.1, hyo.2.1, hyo.2.2.2.2.2.1, hy3_lt_v2s]
  have hx_v2s_lt4 : v2s.1 < (liftVert T σ pl (p + 4)).1 := by
    have hlt := hw2_R.2 2 (by omega) (by omega) hslab_2
    rw [hshift_w2, hshift_w2_2] at hlt
    simp only [Prod.fst_add, add_zero] at hlt; linarith
  have htop_eq : liftVert T σ pl' ((w2.val : ℤ) + ((m + 2 : ℕ) : ℤ)) =
      ((liftVert T σ pl' (w2.val : ℤ)).1,
       (liftVert T σ pl' ((w2.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2) := by
    rw [liftVert_add_period]; ext <;> simp
  have hRi2_v2s : v2s.1 <
      segXAt (liftVert T σ pl (p + 3)) (liftVert T σ pl (p + 4)) v2s.2 := by
    have hs := segXAt_same_side_of_no_cross_u
      (p₁ := liftVert T σ pl' ((w2.val : ℤ) + (1 : ℕ)))
      (p₂ := liftVert T σ pl' ((w2.val : ℤ) + (2 : ℕ)))
      (x := (liftVert T σ pl' (w2.val : ℤ)).1)
      (yLo := (liftVert T σ pl' (w2.val : ℤ)).2)
      (yHi := (liftVert T σ pl' ((w2.val : ℤ) + ((m + 2 : ℕ) : ℤ))).2)
      (y₀ := (liftVert T σ pl' (w2.val : ℤ)).2)
      (by rw [hshift_w2_1, hshift_w2_2]; simp; linarith)
      ⟨by rw [hshift_w2_1, hshift_w2]; simp only [Prod.snd_add, add_le_add_iff_right]
          exact hy3_lt_v2s.le,
       by rw [hshift_w2_2, hshift_w2]; simp only [Prod.snd_add, add_le_add_iff_right]
          exact hy_v2s_lt4.le⟩
      ⟨le_rfl, by rw [liftVert_add_period]; simp; linarith [T.H_pos]⟩
      ⟨hslab_2.1, hslab_2.2⟩
      (fun ⟨z, hz1, hz2⟩ => valid_no_cross_u T σ pl' w2 hw2 (r := 1) le_rfl (by omega)
        ⟨z, by
          have hc : (w2.val : ℤ) + (1 : ℕ) + 1 = (w2.val : ℤ) + (2 : ℕ) := by push_cast; ring
          simpa only [hc] using hz1, by rwa [htop_eq]⟩)
    have hlt := hs.2 (by rw [hshift_w2, hshift_w2_2]
                         simp only [Prod.fst_add, add_zero]; linarith)
    rw [hshift_w2_1, hshift_w2_2, hshift_w2] at hlt
    have hseg_shift : ∀ (a b d : Plane) (y : ℝ),
        segXAt (a + d) (b + d) (y + d.2) = segXAt a b y + d.1 := by
      intro a b d y; unfold segXAt; simp only [Prod.fst_add, Prod.snd_add]; ring_nf
    have hlt' : v2s.1 + C.1 <
        segXAt (liftVert T σ pl (p + 3)) (liftVert T σ pl (p + 4)) v2s.2 + C.1 := by
      have h1 := hseg_shift (liftVert T σ pl (p + 3) + C) (liftVert T σ pl (p + 4) + C)
        (0, (q₂ : ℝ) * T.H) (v2s + C).2
      have h2 := hseg_shift (liftVert T σ pl (p + 3)) (liftVert T σ pl (p + 4)) C v2s.2
      have hy1 : (v2s + C + (0, (q₂ : ℝ) * T.H)).2 =
          (v2s + C).2 + ((0, (q₂ : ℝ) * T.H) : Plane).2 := rfl
      have hy2 : (v2s + C).2 = v2s.2 + C.2 := rfl
      rw [hy1, h1, hy2, h2] at hlt
      simp only [Prod.fst_add, add_zero] at hlt; exact hlt
    linarith
  -- At `y_3`: `x(v_3) < R_{i+1}^*(y_3)` by `tog_v1_slope_left` (`slope R1 < slope tb`)!
  have hRi1s_y3 : (liftVert T σ pl (p + 3)).1 <
      segXAt (liftVert T σ pl (p + 1)) v2s (liftVert T σ pl (p + 3)).2 := by
    have hsl := (tog_v1_slope_left T σ g ord hL1).2
    have hcalc : segXAt (liftVert T σ pl (p + 1)) v2s (liftVert T σ pl (p + 3)).2 -
        (liftVert T σ pl (p + 3)).1 = (-tb.2) * (slope tb - slope R1) := by
      unfold segXAt slope
      rw [hv3_eq]; dsimp only [v2s]; simp only [Prod.fst_add, Prod.snd_add]
      have h1 : R1.2 ≠ 0 := hR1_pos.ne'; have h2 : tb.2 ≠ 0 := htb_neg.ne
      field_simp [h1, h2]; ring
    have hpos : 0 < (-tb.2) * (slope tb - slope R1) := mul_pos (by linarith) (by linarith)
    linarith
  -- By `seg_cross_on_interval` on `[y_3, v2s.2]`, `R_{i+1}^*` crosses `R_{i+2}`.
  have hRi2_lo : segXAt (liftVert T σ pl (p + 3)) (liftVert T σ pl (p + 4))
      (liftVert T σ pl (p + 3)).2 = (liftVert T σ pl (p + 3)).1 := by simp [segXAt]
  have hRi1s_hi : segXAt (liftVert T σ pl (p + 1)) v2s v2s.2 = v2s.1 := by
    unfold segXAt
    have hne : v2s.2 - (liftVert T σ pl (p + 1)).2 ≠ 0 := by
      dsimp only [v2s]; simp only [Prod.snd_add]; linarith
    field_simp [hne]; ring
  obtain ⟨z, hz1, hz2⟩ := seg_cross_on_interval
    (p₁ := liftVert T σ pl (p + 1)) (p₂ := v2s)
    (q₁ := liftVert T σ pl (p + 3)) (q₂ := liftVert T σ pl (p + 4))
    hy3_lt_v2s hyo.2.2.2.2.2.1.le le_rfl le_rfl hy_v2s_lt4.le
    (Or.inr ⟨by rw [hRi2_lo]; exact hRi1s_y3.le, by rw [hRi1s_hi]; exact hRi2_v2s.le⟩)
  have hcross' : ∃ z' : Plane,
      z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (1 : ℤ)))
                     (liftVert T σ pl' ((p + sh) + (1 : ℤ) + 1)) ∧
      z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (3 : ℤ)))
                     (liftVert T σ pl' ((p + sh) + (3 : ℤ) + 1)) := by
    refine ⟨z + C, ?_, ?_⟩
    · rw [show p + sh + (1 : ℤ) = p + 1 + sh by ring,
        show p + 1 + sh + 1 = p + 2 + sh by ring,
        hV_eq 1 (by omega) (by omega) (by omega), hV2]
      exact mem_segment_add_const hz1
    · rw [show p + sh + (3 : ℤ) = p + 3 + sh by ring,
        show p + 3 + sh + 1 = p + 4 + sh by ring,
        hV_eq 3 (by omega) (by omega) (by omega),
        hV_eq 4 (by omega) (by omega) (by omega)]
      exact mem_segment_add_const hz2
  -- This crossing kills `w1`!
  exact any_not_valid_of_local_edge_cross T σ pl' (p + sh) (a := 1) (b := 3)
    (by omega) le_rfl (by omega) hcross' w1 (fun d hd1 hd2 => by
      have hd_cases : d = 2 ∨ d = 3 := by omega
      intro heq
      have heq' : modFin m (p + 1) = modFin m (p + d) := by
        have h1 := modFin_sub_congr heq sh
        rwa [show p + 1 + sh - sh = p + 1 by ring, show p + sh + d - sh = p + d by ring] at h1
      rcases hd_cases with rfl | rfl
      · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) heq'
      · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) heq') hw1

/-- **Lemma 3 (Type I-R Right)**: 2-line `reflectX` mirror of `typeIR_sep_le_one_left`. -/
theorem typeIR_sep_le_one_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hIR : IsTogTypeIRLeft T.reflectX σ g ord) :
    (validSlots T σ (typeIRPair T.hm g ord)).card ≤ 1 := by
  rw [← reflectX_validSlots]
  exact typeIR_sep_le_one_left T.reflectX σ g ord hIR


/-! ## Walk-reversal symmetry (`revRot`) and Lemma 3 for Type I-L -/

/-- Reversal involution on `Fin m` fixing `0`: `0 ↦ 0`, `j ↦ m - j` for `j > 0`. -/
def revRot {m : ℕ} [NeZero m] (j : Fin m) : Fin m :=
  ⟨(m - j.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩

lemma revRot_zero {m : ℕ} [NeZero m] : revRot (0 : Fin m) = 0 := by
  ext; simp [revRot]

lemma revRot_invol {m : ℕ} [NeZero m] (j : Fin m) : revRot (revRot j) = j := by
  ext
  dsimp only [revRot]
  by_cases hj : j.val = 0
  · simp [hj]
  · have h1 : m - j.val < m := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : m - (m - j.val) = j.val := by omega
    rw [h2, Nat.mod_eq_of_lt j.isLt]

/-- `revRot` as an `Equiv.Perm (Fin m)`. -/
def revRotPerm (m : ℕ) [NeZero m] : Equiv.Perm (Fin m) where
  toFun := revRot
  invFun := revRot
  left_inv := revRot_invol
  right_inv := revRot_invol

/-- Reversed rise order fixing `0`: `(revResOrder σ).val j = σ.val (revRot j)`. -/
def revResOrder {m : ℕ} [NeZero m] (σ : ResOrder m) : ResOrder m :=
  ⟨σ.val * revRotPerm m, by simp [revRotPerm, revRot_zero, σ.prop]⟩

/-- Paired gap under walk reversal: `revGap g = revRot (nextGap g)`. -/
def revGap {m : ℕ} [NeZero m] (g : Fin m) : Fin m :=
  revRot (nextGap g)

lemma revGap_val {m : ℕ} [NeZero m] (g : Fin m) :
    (revGap g).val = if g.val + 1 = m then 0 else m - 1 - g.val := by
  unfold revGap revRot nextGap
  by_cases hgm : g.val + 1 = m
  · simp [hgm]
  · have h1 : (g.val + 1) % m = g.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (m - (g.val + 1)) % m = m - (g.val + 1) := Nat.mod_eq_of_lt (by omega)
    simp only [hgm, ↓reduceIte, h1, h2]; omega

lemma revGap_invol {m : ℕ} [NeZero m] (hm : 2 ≤ m) (g : Fin m) :
    revGap (revGap g) = g := by
  ext
  rw [revGap_val, revGap_val]
  by_cases hgm : g.val + 1 = m
  · have h1 : ¬ (1 = m) := by omega
    simp only [hgm, ↓reduceIte, zero_add, h1]; omega
  · simp only [hgm, ↓reduceIte]
    by_cases hg0 : g.val = 0
    · simp only [hg0, Nat.sub_zero, show m - 1 + 1 = m by omega, ↓reduceIte]
    · have hne : m - 1 - g.val + 1 ≠ m := by omega
      simp only [hne, ↓reduceIte]; omega

/-- Paired slot under walk reversal: `revSlot k = modFin m (1 - k)`. -/
def revSlot {m : ℕ} (k : Fin (m + 2)) : Fin (m + 2) :=
  modFin m (1 - (k.val : ℤ))

lemma revSlot_invol {m : ℕ} (k : Fin (m + 2)) : revSlot (revSlot k) = k := by
  unfold revSlot
  have h1 : (((modFin m (1 - (k.val : ℤ))).val : ℤ)) % ((m + 2 : ℕ) : ℤ) =
      (1 - (k.val : ℤ)) % ((m + 2 : ℕ) : ℤ) :=
    (modFin_eq_iff _ _).mp (modFin_val_self _)
  have h2 : modFin m (1 - ((modFin m (1 - (k.val : ℤ))).val : ℤ)) =
      modFin m (k.val : ℤ) := by
    rw [modFin_eq_iff, Int.sub_emod, h1, ← Int.sub_emod]
    congr 1; ring
  rw [h2, modFin_val_self]

lemma revSlot_vSlot {m : ℕ} [NeZero m] (g : Fin m) (d : ℤ) :
    revSlot (vSlot g d) = vSlot (revGap g) (2 - d) := by
  unfold revSlot vSlot
  have h1 : (((modFin m (togP g + d)).val : ℤ)) % ((m + 2 : ℕ) : ℤ) =
      (togP g + d) % ((m + 2 : ℕ) : ℤ) :=
    (modFin_eq_iff _ _).mp (modFin_val_self _)
  rw [modFin_eq_iff, Int.sub_emod, h1, ← Int.sub_emod]
  have hsum : togP g + togP (revGap g) = (m + 1 : ℤ) := by
    unfold togP; rw [revGap_val]
    by_cases hgm : g.val + 1 = m
    · simp only [hgm, ↓reduceIte]; omega
    · simp only [hgm, ↓reduceIte]; omega
  have hdiff : (1 - (togP g + d)) = (togP (revGap g) + (2 - d)) + (-1) * ((m + 2 : ℕ) : ℤ) := by
    push_cast; linarith
  rw [hdiff, Int.add_mul_emod_self_right]

lemma revSlot_mem_remoteU {m : ℕ} [NeZero m] (g : Fin m) (u : Fin (m + 2))
    (hu : u ∈ remoteU g) : revSlot u ∈ remoteU (revGap g) := by
  unfold remoteU at hu ⊢
  simp only [Finset.mem_image, Finset.mem_Icc] at hu ⊢
  rcases hu with ⟨d, ⟨hd1, hd2⟩, rfl⟩
  refine ⟨m + 4 - d, ⟨by omega, by omega⟩, ?_⟩
  have h1 : revSlot (modFin m (togP g + (d : ℤ))) =
      modFin m (togP (revGap g) + (2 - (d : ℤ))) := revSlot_vSlot g (d : ℤ)
  rw [h1, modFin_eq_iff]
  have hdiff : togP (revGap g) + ((m + 4 - d : ℕ) : ℤ) =
      (togP (revGap g) + (2 - (d : ℤ))) + 1 * ((m + 2 : ℕ) : ℤ) := by omega
  rw [hdiff, Int.add_mul_emod_self_right]

/-- If two residual cycles satisfy `(resCycle σ' pl')[j] = (resCycle σ pl)[modFin m (-j)]`,
then `revSlot k ∈ validSlots T σ' pl' ↔ k ∈ validSlots T σ pl`. -/
lemma mem_validSlots_of_rev_resCycle {m : ℕ} [NeZero m] (T : NormIndDrop m)
    {σ σ' : ResOrder m} {pl pl' : Placement m}
    (hrev : ∀ j : Fin (m + 2),
      (resCycle σ' pl')[j.val]'(by rw [resCycle_length]; exact j.isLt) =
        (resCycle σ pl)[(modFin m (-(j.val : ℤ))).val]'(by
          rw [resCycle_length]; exact (modFin m _).isLt))
    (k : Fin (m + 2)) :
    revSlot k ∈ validSlots T σ' pl' ↔ k ∈ validSlots T σ pl := by
  rw [mem_validSlots_iff, mem_validSlots_iff]
  let g : Equiv.Perm (Fin (m + 3)) := reversePerm (m + 3) * (cyclicShift (m + 3))⁻¹
  have hg : g ∈ dihedralSubgroup (m + 3) :=
    Subgroup.mul_mem _ (reversePerm_mem_dihedralSubgroup _)
      (Subgroup.inv_mem _ (cyclicShift_mem_dihedralSubgroup _))
  have hperm : (rawInsertPerm σ' pl' (revSlot k)).val = (rawInsertPerm σ pl k).val * g := by
    ext i
    simp only [Equiv.Perm.mul_apply, g, reversePerm_apply]
    have hgi : (Fin.rev ((cyclicShift (m + 3))⁻¹ i)).val =
        if i.val = 0 then 0 else m + 3 - i.val := by
      have hcs : ((cyclicShift (m + 3))⁻¹ i).val =
          if i.val = 0 then m + 2 else i.val - 1 := by
        set x := (cyclicShift (m + 3))⁻¹ i
        have h : cyclicShift (m + 3) x = i := (cyclicShift (m + 3)).apply_symm_apply i
        rw [cyclicShift_apply] at h
        have hval := congrArg Fin.val h
        rw [Fin.val_add_one] at hval
        simp only [Fin.ext_iff, Fin.val_last] at hval
        split_ifs at hval ⊢ <;> omega
      simp only [Fin.val_rev, hcs]
      split_ifs <;> omega
    have hraw_zero : ∀ (σ₀ : ResOrder m) (pl₀ : Placement m) (k₀ : Fin (m + 2)),
        (rawInsertPerm σ₀ pl₀ k₀).val ⟨0, by omega⟩ = 0 := fun σ₀ pl₀ k₀ =>
      (rawInsertPerm σ₀ pl₀ k₀).prop
    have hraw_succ : ∀ (σ₀ : ResOrder m) (pl₀ : Placement m) (k₀ : Fin (m + 2))
        (r : ℕ) (hr : r < m + 2),
        (rawInsertPerm σ₀ pl₀ k₀).val ⟨r + 1, by omega⟩ =
          (resCycle σ₀ pl₀)[(k₀.val + r) % (m + 2)]'(by
            rw [resCycle_length]; exact Nat.mod_lt _ (by omega)) := by
      intro σ₀ pl₀ k₀ r hr
      change (rawInsert σ₀ pl₀ k₀)[r + 1]'(by rw [rawInsert_length]; omega) = _
      simp only [rawInsert, List.getElem_cons_succ]
      rw [List.getElem_append]
      have hdrop : (List.drop k₀.val (resCycle σ₀ pl₀)).length = m + 2 - k₀.val := by
        rw [List.length_drop, resCycle_length]
      split_ifs with hlt
      · rw [List.getElem_drop]; congr 1
        rw [Nat.mod_eq_of_lt (by omega)]
      · rw [List.getElem_take]; congr 1
        rw [hdrop, show k₀.val + r = (r - (m + 2 - k₀.val)) + (m + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hi0 : i.val = 0
    · have hrev0 : Fin.rev ((cyclicShift (m + 3))⁻¹ i) = ⟨0, by omega⟩ :=
        Fin.ext (by rw [hgi]; simp [hi0])
      have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hrev0, hi, hraw_zero, hraw_zero]
    · have hrev_i : Fin.rev ((cyclicShift (m + 3))⁻¹ i) = ⟨(m + 2 - i.val) + 1, by omega⟩ :=
        Fin.ext (by rw [hgi]; simp [hi0]; omega)
      have hi : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hrev_i]; conv_lhs => rw [hi]
      rw [hraw_succ _ _ _ _ (by omega), hraw_succ _ _ _ _ (by omega)]
      let j₀ : Fin (m + 2) := ⟨((revSlot k).val + (i.val - 1)) % (m + 2),
        Nat.mod_lt _ (by omega)⟩
      have hj₀ := congrArg Fin.val (hrev j₀)
      change ((resCycle σ' pl')[j₀.val]'(by rw [resCycle_length]; exact j₀.isLt)).val = _
      rw [hj₀]
      congr 1; congr 1
      set b : ℕ := (k.val + (m + 2 - i.val)) % (m + 2)
      have hb_lt : b < m + 2 := Nat.mod_lt _ (by omega)
      have hdiv_sum : ((m + 2 : ℕ) : ℤ) ∣ ((j₀.val : ℤ) + (b : ℤ)) := by
        have h1 : ((j₀.val : ℤ) - (((revSlot k).val : ℤ) + ((i.val - 1 : ℕ) : ℤ))) %
            ((m + 2 : ℕ) : ℤ) = 0 := by
          dsimp only [j₀]
          rw [Int.sub_emod, Int.natCast_emod, Nat.cast_add, Int.emod_emod, sub_self, Int.zero_emod]
        have h2 : ((b : ℤ) - ((k.val : ℤ) + ((m + 2 - i.val : ℕ) : ℤ))) %
            ((m + 2 : ℕ) : ℤ) = 0 := by
          dsimp only [b]
          rw [Int.sub_emod, Int.natCast_emod, Nat.cast_add, Int.emod_emod, sub_self, Int.zero_emod]
        have h3 : (((revSlot k).val : ℤ) - (1 - (k.val : ℤ))) % ((m + 2 : ℕ) : ℤ) = 0 := by
          have hrk : ((revSlot k).val : ℤ) % ((m + 2 : ℕ) : ℤ) =
              (1 - (k.val : ℤ)) % ((m + 2 : ℕ) : ℤ) :=
            (modFin_eq_iff _ _).mp (modFin_val_self _)
          rw [Int.sub_emod, hrk, sub_self, Int.zero_emod]
        rcases Int.dvd_of_emod_eq_zero h1 with ⟨q1, hq1⟩
        rcases Int.dvd_of_emod_eq_zero h2 with ⟨q2, hq2⟩
        rcases Int.dvd_of_emod_eq_zero h3 with ⟨q3, hq3⟩
        refine ⟨q1 + q2 + q3 + 1, ?_⟩
        have hi1 : ((i.val - 1 : ℕ) : ℤ) + ((m + 2 - i.val : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
        push_cast at hq1 hq2 hq3 hi1 ⊢; linarith
      rcases hdiv_sum with ⟨q, hq⟩
      have hmod2 : (-((j₀.val : ℤ))) % ((m + 2 : ℕ) : ℤ) = (b : ℤ) := by
        rw [show -(j₀.val : ℤ) = (b : ℤ) + (-q) * ((m + 2 : ℕ) : ℤ) by linarith,
          Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb_lt)]
      change ((-(j₀.val : ℤ)) % ((m + 2 : ℕ) : ℤ)).toNat = b
      rw [hmod2]; exact Int.toNat_natCast _
  rw [hperm]
  exact T.s.isSimpleWalk_comp_dihedral (rawInsertPerm σ pl k).val hg

/-- Constant-sum identity for reversed residual cycles:
`liftVert T σ' pl' (1 - z) + liftVert T σ pl z` is independent of `z : ℤ`. -/
lemma liftVert_rev_add_const {m : ℕ} [NeZero m] (T : NormIndDrop m)
    {σ σ' : ResOrder m} {pl pl' : Placement m}
    (hrev : ∀ j : Fin (m + 2),
      (resCycle σ' pl')[j.val]'(by rw [resCycle_length]; exact j.isLt) =
        (resCycle σ pl)[(modFin m (-(j.val : ℤ))).val]'(by
          rw [resCycle_length]; exact (modFin m _).isLt)) :
    ∀ z : ℤ, liftVert T σ' pl' (1 - z) + liftVert T σ pl z =
      liftVert T σ' pl' 1 + liftVert T σ pl 0 := by
  have hstep : ∀ z : ℤ,
      resStep T σ' pl' (modFin m (-z)) = resStep T σ pl (modFin m z) := by
    intro z
    unfold resStep
    rw [hrev]
    congr 2
    have hm_eq : modFin m (-((modFin m (-z)).val : ℤ)) = modFin m z := by
      rw [modFin_eq_iff]
      have h1 : (((modFin m (-z)).val : ℤ)) % ((m + 2 : ℕ) : ℤ) = (-z) % ((m + 2 : ℕ) : ℤ) :=
        (modFin_eq_iff _ _).mp (modFin_val_self _)
      have hdiv : ((m + 2 : ℕ) : ℤ) ∣ (((modFin m (-z)).val : ℤ) - (-z)) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
      rcases hdiv with ⟨q, hq⟩
      rw [show -((modFin m (-z)).val : ℤ) = z + (-q) * ((m + 2 : ℕ) : ℤ) by linarith,
        Int.add_mul_emod_self_right]
    exact congrArg Fin.val hm_eq
  have hsucc : ∀ z : ℤ,
      liftVert T σ' pl' (1 - (z + 1)) + liftVert T σ pl (z + 1) =
        liftVert T σ' pl' (1 - z) + liftVert T σ pl z := by
    intro z
    have h1 := liftVert_succ T σ' pl' (-z)
    have h2 := liftVert_succ T σ pl z
    rw [show -z + 1 = 1 - z by ring, hstep z] at h1
    rw [show 1 - (z + 1) = -z by ring, h1, h2]
    ext <;> simp <;> ring
  intro z
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hsucc, ih]
  | pred n ih =>
    have h1 := hsucc (-↑n - 1)
    rw [show -↑n - 1 + 1 = -(n : ℤ) by ring] at h1
    rw [← h1, ih]

lemma modFin_neg_val {m : ℕ} (j : Fin (m + 2)) :
    (modFin m (-(j.val : ℤ))).val = if j.val = 0 then 0 else m + 2 - j.val := by
  dsimp only [modFin]
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · have h1 : -(j.val : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 2 - j.val : ℕ) : ℤ) := by omega
    rw [← Int.add_emod_right (-(j.val : ℤ)) ((m + 2 : ℕ) : ℤ), h1]
    have hlt : m + 2 - j.val < m + 2 := by omega
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt), Int.toNat_natCast]
    simp [hj0]

lemma resCycle_revResOrder_togPl {m : ℕ} [NeZero m] (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    ∀ j : Fin (m + 2),
      (resCycle (revResOrder σ) (togPl (revGap g) (!ord)))[j.val]'(by
          rw [resCycle_length]; exact j.isLt) =
        (resCycle σ (togPl g ord))[(modFin m (-(j.val : ℤ))).val]'(by
          rw [resCycle_length]; exact (modFin m _).isLt) := by
  intro j
  rw [resCycle_togPl_getElem, resCycle_togPl_getElem]
  have hj' := modFin_neg_val j
  have hrg := revGap_val g
  have h0 : (revResOrder σ).val ⟨0, by omega⟩ = σ.val ⟨0, by omega⟩ := by
    simp [revResOrder, revRotPerm, revRot_zero]
  have hrev_idx : ∀ (a b : Fin m), a.val ≠ 0 → b.val = m - a.val →
      (revResOrder σ).val a = σ.val b := by
    intro a b ha hb
    change σ.val (revRot a) = σ.val b
    congr 1; apply Fin.ext; dsimp only [revRot]
    rw [Nat.mod_eq_of_lt (by omega), hb]
  by_cases hj0 : j.val = 0
  · have hj'_0 : (modFin m (-(j.val : ℤ))).val = 0 := by rw [hj']; simp [hj0]
    rw [dite_eq_left (by omega : j.val ≤ (revGap g).val),
      dite_eq_left (by omega : (modFin m (-(j.val : ℤ))).val ≤ g.val)]
    apply Fin.ext; dsimp only; congr 1
    have ha : (⟨j.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hj0
    have hb : (⟨(modFin m (-(j.val : ℤ))).val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hj'_0
    rw [ha, hb, h0]
  · simp only [hj0, ↓reduceIte] at hj'
    by_cases hgm : g.val + 1 = m
    · simp only [hgm, ↓reduceIte] at hrg
      split_ifs <;> first | omega | (cases ord <;> simp_all; done) | (
        apply Fin.ext; dsimp only; congr 1
        exact congrArg Fin.val (hrev_idx _ _ (by dsimp only; omega) (by dsimp only; omega)))
    · simp only [hgm, ↓reduceIte] at hrg
      split_ifs <;> first | omega | (cases ord <;> simp_all; done) | (
        apply Fin.ext; dsimp only; congr 1
        exact congrArg Fin.val (hrev_idx _ _ (by dsimp only; omega) (by dsimp only; omega)))

lemma resCycle_revResOrder_typeILPair {m : ℕ} [NeZero m] (hm : 6 ≤ m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    ∀ j : Fin (m + 2),
      (resCycle (revResOrder σ) (typeIRPair hm (revGap g) (!ord)))[j.val]'(by
          rw [resCycle_length]; exact j.isLt) =
        (resCycle σ (typeILPair hm g ord))[(modFin m (-(j.val : ℤ))).val]'(by
          rw [resCycle_length]; exact (modFin m _).isLt) := by
  intro j
  change (resCycle (revResOrder σ) (typeIRPair hm (revGap g) (!ord)))[j.val]'(by
      rw [resCycle_length]; exact j.isLt) =
    (resCycle σ (typeIRPair hm (prevGap g) ord))[(modFin m (-(j.val : ℤ))).val]'(by
      rw [resCycle_length]; exact (modFin m _).isLt)
  rw [resCycle_typeIRPair_getElem, resCycle_typeIRPair_getElem]
  have hj' := modFin_neg_val j
  have hrg := revGap_val g
  have hpg : (prevGap g).val = if g.val = 0 then m - 1 else g.val - 1 := by
    unfold prevGap
    by_cases hg0 : g.val = 0
    · simp [hg0, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    · simp only [hg0, ↓reduceIte]
      rw [show g.val + m - 1 = (g.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have h0 : (revResOrder σ).val ⟨0, by omega⟩ = σ.val ⟨0, by omega⟩ := by
    simp [revResOrder, revRotPerm, revRot_zero]
  have hrev_idx : ∀ (a b : Fin m), a.val ≠ 0 → b.val = m - a.val →
      (revResOrder σ).val a = σ.val b := by
    intro a b ha hb
    change σ.val (revRot a) = σ.val b
    congr 1; apply Fin.ext; dsimp only [revRot]
    rw [Nat.mod_eq_of_lt (by omega), hb]
  by_cases hj0 : j.val = 0
  · have hj'_0 : (modFin m (-(j.val : ℤ))).val = 0 := by rw [hj']; simp [hj0]
    by_cases hg0 : g.val = 0
    · simp only [hg0, ↓reduceIte] at hpg
      have hgm : ¬ g.val + 1 = m := by omega
      simp only [hgm, ↓reduceIte] at hrg
      have hw1 : (revGap g).val + 1 = m := by omega
      have hw2 : (prevGap g).val + 1 = m := by omega
      rw [dite_eq_left hw1, dite_eq_left hj0, dite_eq_left hw2, dite_eq_left hj'_0]
      simp only [h0]
    · simp only [hg0, ↓reduceIte] at hpg
      have hw1 : ¬ (revGap g).val + 1 = m := by by_cases hgm : g.val + 1 = m <;>
        (simp only [hgm, ↓reduceIte] at hrg; omega)
      have hw2 : ¬ (prevGap g).val + 1 = m := by omega
      rw [dite_eq_right hw1, dite_eq_left (by omega : j.val ≤ (revGap g).val),
        dite_eq_right hw2,
        dite_eq_left (by omega : (modFin m (-(j.val : ℤ))).val ≤ (prevGap g).val)]
      apply Fin.ext; dsimp only; congr 1
      have ha : (⟨j.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hj0
      have hb : (⟨(modFin m (-(j.val : ℤ))).val, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
        Fin.ext hj'_0
      rw [ha, hb, h0]
  · simp only [hj0, ↓reduceIte] at hj'
    by_cases hg0 : g.val = 0
    · simp only [hg0, ↓reduceIte] at hpg
      have hgm : ¬ g.val + 1 = m := by omega
      simp only [hgm, ↓reduceIte] at hrg
      have hw1 : (revGap g).val + 1 = m := by omega
      have hw2 : (prevGap g).val + 1 = m := by omega
      simp only [hw1, hw2, ↓reduceDIte]
      split_ifs <;> first | omega | (cases ord <;> simp_all; done) | (
        apply Fin.ext; dsimp only; congr 1
        exact congrArg Fin.val (hrev_idx _ _ (by dsimp only; omega) (by dsimp only; omega)))
    · simp only [hg0, ↓reduceIte] at hpg
      have hw2 : ¬ (prevGap g).val + 1 = m := by omega
      by_cases hgm : g.val + 1 = m
      · simp only [hgm, ↓reduceIte] at hrg
        have hw1 : ¬ (revGap g).val + 1 = m := by omega
        simp only [hw1, hw2, ↓reduceDIte]
        by_cases h1 : j.val ≤ (revGap g).val
        · omega
        · by_cases h2 : j.val = (revGap g).val + 1
          · rw [dite_eq_right h1, dite_eq_left h2,
              dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega)]
            cases ord <;> rfl
          · by_cases h3 : j.val = (revGap g).val + 2
            · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
              apply Fin.ext; dsimp only; congr 1
              exact congrArg Fin.val
                (hrev_idx _ _ (by dsimp only; omega) (by dsimp only; omega))
            · by_cases h4 : j.val = (revGap g).val + 3
              · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4,
                  dite_eq_right (by omega), dite_eq_left (by omega)]
                cases ord <;> rfl
              · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
                  dite_eq_left (by omega)]
                apply Fin.ext; dsimp only; congr 1
                exact congrArg Fin.val
                  (hrev_idx _ _ (by dsimp only; omega) (by dsimp only; omega))
      · simp only [hgm, ↓reduceIte] at hrg
        have hw1 : ¬ (revGap g).val + 1 = m := by omega
        simp only [hw1, hw2, ↓reduceDIte]
        by_cases h1 : j.val ≤ (revGap g).val
        · rw [dite_eq_left h1, dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega)]
          apply Fin.ext; dsimp only; congr 1
          exact congrArg Fin.val
            (hrev_idx _ _ (by dsimp only; omega) (by dsimp only; omega))
        · by_cases h2 : j.val = (revGap g).val + 1
          · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            cases ord <;> rfl
          · by_cases h3 : j.val = (revGap g).val + 2
            · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_left (by omega)]
              apply Fin.ext; dsimp only; congr 1
              exact congrArg Fin.val
                (hrev_idx _ _ (by dsimp only; omega) (by dsimp only; omega))
            · by_cases h4 : j.val = (revGap g).val + 3
              · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4,
                  dite_eq_right (by omega), dite_eq_left (by omega)]
                cases ord <;> rfl
              · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
                  dite_eq_left (by omega)]
                apply Fin.ext; dsimp only; congr 1
                exact congrArg Fin.val
                  (hrev_idx _ _ (by dsimp only; omega) (by dsimp only; omega))

/-- **Lemma 3 (Type I-L Left)**: walk-reversal corollary of `typeIR_sep_le_one_left`. -/
theorem typeIL_sep_le_one_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hIL : IsTogTypeILLeft T σ g ord) :
    (validSlots T σ (typeILPair T.hm g ord)).card ≤ 1 := by
  have hm := T.hm
  have hrg : revGap (revGap g) = g := revGap_invol (by omega) g
  have hrev_tog := resCycle_revResOrder_togPl σ g ord
  have hrev_il := resCycle_revResOrder_typeILPair T.hm σ g ord
  have hIR' : IsTogTypeIRLeft T.reflectX (revResOrder σ) (revGap g) (!ord) := by
    obtain ⟨hS, hLm1, hL0, hL1⟩ := hIL
    have hL_map : ∀ k : Fin (m + 2), IsTogLeft T σ g ord k →
        IsTogLeft T.reflectX (revResOrder σ) (revGap g) (!ord) (revSlot k) := by
      intro k hk
      refine ⟨?_, ?_⟩
      · rw [reflectX_validSlots]
        exact (mem_validSlots_of_rev_resCycle T hrev_tog k).mpr hk.1
      · intro u' hu' hne
        have hu_eq : u' = revSlot (revSlot u') := (revSlot_invol u').symm
        set u := revSlot u'
        have hu_rem : u ∈ remoteU g := by
          rw [← hrg]; exact revSlot_mem_remoteU (revGap g) u' hu'
        have huk : u ≠ k := fun h => hne (by rw [hu_eq, h])
        have hlt := hk.2 u hu_rem huk
        have hfst : ∀ x : Fin (m + 2),
            (liftVert T (revResOrder σ) (togPl (revGap g) (!ord)) ((revSlot x).val : ℤ)).1 +
            (liftVert T σ (togPl g ord) (x.val : ℤ)).1 =
            (liftVert T (revResOrder σ) (togPl (revGap g) (!ord)) 1).1 +
            (liftVert T σ (togPl g ord) 0).1 := by
          intro x
          have hper : ∃ q : ℤ, ((revSlot x).val : ℤ) =
              (1 - (x.val : ℤ)) + ((m + 2 : ℕ) : ℤ) * q := by
            have hmod : ((revSlot x).val : ℤ) % ((m + 2 : ℕ) : ℤ) =
                (1 - (x.val : ℤ)) % ((m + 2 : ℕ) : ℤ) :=
              (modFin_eq_iff _ _).mp (modFin_val_self _)
            have hdiv : ((m + 2 : ℕ) : ℤ) ∣ (((revSlot x).val : ℤ) - (1 - (x.val : ℤ))) :=
              Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
            rcases hdiv with ⟨q, hq⟩
            exact ⟨q, by linarith⟩
          rcases hper with ⟨q, hq⟩
          rw [hq, liftVert_add_mul_period]
          have hc := congrArg Prod.fst (liftVert_rev_add_const T hrev_tog (x.val : ℤ))
          simp only [Prod.fst_add, add_zero] at hc ⊢; exact hc
        rw [reflectX_liftVert, reflectX_liftVert]
        simp only [neg_lt_neg_iff, hu_eq]
        linarith [hfst u, hfst k]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [reflectX_validSlots]
      ext x
      have hx : x = revSlot (revSlot x) := (revSlot_invol x).symm
      rw [hx, mem_validSlots_of_rev_resCycle T hrev_tog, hS]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · right; right; rw [h, revSlot_vSlot]; norm_num
        · right; left; rw [h, revSlot_vSlot]; norm_num
        · left; rw [h, revSlot_vSlot]; norm_num
      · rintro (h | h | h)
        · right; right
          have := congrArg revSlot h
          rw [revSlot_invol, revSlot_vSlot, hrg] at this
          rwa [show (2 : ℤ) - 1 = 1 by ring] at this
        · right; left
          have := congrArg revSlot h
          rw [revSlot_invol, revSlot_vSlot, hrg] at this
          rwa [show (2 : ℤ) - 2 = 0 by ring] at this
        · left
          have := congrArg revSlot h
          rw [revSlot_invol, revSlot_vSlot, hrg] at this
          rwa [show (2 : ℤ) - 3 = -1 by ring] at this
    · have := hL_map (vSlot g 1) hL1; rwa [revSlot_vSlot, show (2 : ℤ) - 1 = 1 by ring] at this
    · have := hL_map (vSlot g 0) hL0; rwa [revSlot_vSlot, show (2 : ℤ) - 0 = 2 by ring] at this
    · have := hL_map (vSlot g (-1)) hLm1
      rwa [revSlot_vSlot, show (2 : ℤ) - (-1) = 3 by ring] at this
  have hcard_eq : (validSlots T σ (typeILPair T.hm g ord)).card =
      (validSlots T.reflectX (revResOrder σ) (typeIRPair T.hm (revGap g) (!ord))).card := by
    rw [reflectX_validSlots]
    refine Finset.card_bij (fun k _ => revSlot k) ?_ ?_ ?_
    · intro k hk; exact (mem_validSlots_of_rev_resCycle T hrev_il k).mpr hk
    · intro k₁ _ k₂ _ h; have := congrArg revSlot h; rwa [revSlot_invol, revSlot_invol] at this
    · intro k' hk'
      exact ⟨revSlot k', (mem_validSlots_of_rev_resCycle T hrev_il (revSlot k')).mp
        (by rwa [revSlot_invol]), revSlot_invol k'⟩
  rw [hcard_eq]
  exact typeIR_sep_le_one_left T.reflectX (revResOrder σ) (revGap g) (!ord) hIR'

/-- **Lemma 3 (Type I-L Right)**: 2-line `reflectX` mirror of `typeIL_sep_le_one_left`. -/
theorem typeIL_sep_le_one_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hIL : IsTogTypeILLeft T.reflectX σ g ord) :
    (validSlots T σ (typeILPair T.hm g ord)).card ≤ 1 := by
  rw [← reflectX_validSlots]
  exact typeIL_sep_le_one_left T.reflectX σ g ord hIL

/-! ## Collision Zero (`Type I-R` at `g` colliding with `Type I-L` at `nextGap g`) -/

/-- Helper: `togPl (nextGap g) ord` has the same `t_a, t_b` and shifted rises `R_{i+1}, R_{i+2}`
at `togP (nextGap g) - 1, togP (nextGap g), togP (nextGap g) + 1, togP (nextGap g) + 2`. -/
lemma togPl_nextGap_resStep {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool) :
    resStep T σ (togPl (nextGap g) ord) (modFin m (togP (nextGap g) - 1)) =
      resStep T σ (togPl g ord) (modFin m (togP g + 2)) ∧
    resStep T σ (togPl (nextGap g) ord) (modFin m (togP (nextGap g))) =
      resStep T σ (togPl g ord) (modFin m (togP g)) ∧
    resStep T σ (togPl (nextGap g) ord) (modFin m (togP (nextGap g) + 1)) =
      resStep T σ (togPl g ord) (modFin m (togP g + 1)) ∧
    resStep T σ (togPl (nextGap g) ord) (modFin m (togP (nextGap g) + 2)) =
      resStep T σ (togPl g ord) (modFin m (togP g + 3)) := by
  have hm := T.hm
  have hng : (nextGap g).val = if g.val + 1 = m then 0 else g.val + 1 := by
    unfold nextGap
    by_cases hgm : g.val + 1 = m
    · simp [hgm]
    · simp [hgm, Nat.mod_eq_of_lt (by omega : g.val + 1 < m)]
  have hval : ∀ (g₀ : Fin m) (d : ℤ), -1 ≤ d → d ≤ 3 →
      (modFin m (togP g₀ + d)).val =
        if (g₀.val : ℤ) + 1 + d < m + 2 then ((g₀.val : ℤ) + 1 + d).toNat
        else ((g₀.val : ℤ) + 1 + d - (m + 2)).toNat := by
    intro g₀ d hd1 hd2
    change (((g₀.val : ℤ) + 1 + d) % ((m + 2 : ℕ) : ℤ)).toNat = _
    split_ifs with hlt
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [← Int.sub_emod_right _ ((m + 2 : ℕ) : ℤ),
        Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1
  have h1 : (modFin m (togP (nextGap g) - 1)).val = (nextGap g).val := by
    have := hval (nextGap g) (-1) (by omega) (by omega)
    rw [show togP (nextGap g) + (-1 : ℤ) = togP (nextGap g) - 1 by ring] at this
    rw [this]; split_ifs <;> omega
  have h2 : (modFin m (togP (nextGap g))).val = (nextGap g).val + 1 := by
    have := hval (nextGap g) 0 (by omega) (by omega)
    rw [add_zero] at this; rw [this]; split_ifs <;> omega
  have h3 : (modFin m (togP (nextGap g) + 1)).val = (nextGap g).val + 2 := by
    have := hval (nextGap g) 1 (by omega) (by omega); rw [this]; split_ifs <;> omega
  have h4 : (modFin m (togP (nextGap g) + 2)).val =
      if (nextGap g).val + 1 = m then 0 else (nextGap g).val + 3 := by
    have := hval (nextGap g) 2 (by omega) (by omega); rw [this]; split_ifs <;> omega
  have hb0 : (modFin m (togP g)).val = g.val + 1 := by
    have := hval g 0 (by omega) (by omega); rw [add_zero] at this; rw [this]; split_ifs <;> omega
  have hb1 : (modFin m (togP g + 1)).val = g.val + 2 := by
    have := hval g 1 (by omega) (by omega); rw [this]; split_ifs <;> omega
  have hb2 : (modFin m (togP g + 2)).val = if g.val + 1 = m then 0 else g.val + 3 := by
    have := hval g 2 (by omega) (by omega); rw [this]; split_ifs <;> omega
  have hb3 : (modFin m (togP g + 3)).val =
      if g.val + 1 = m then 1 else if g.val + 2 = m then 0 else g.val + 4 := by
    have := hval g 3 (by omega) (by omega); rw [this]; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    unfold resStep; congr 1
    rw [resCycle_togPl_getElem, resCycle_togPl_getElem]
    split_ifs at hng h4 hb2 hb3 ⊢ <;>
      first
      | omega
      | (apply Fin.ext; dsimp only; congr 1
         exact congrArg Fin.val (congrArg σ.val (Fin.ext (by dsimp only; omega)))))

/-- **Same-side collision impossibility**: `(g, ord)` cannot be Type I-R Left while
`(nextGap g, ord)` is Type I-L Left (since `R_{i+1}.1` cannot be both `< 0` and `> 0`). -/
theorem typeIR_typeIL_same_side_impossible {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hIR : IsTogTypeIRLeft T σ g ord)
    (hIL : IsTogTypeILLeft T σ (nextGap g) ord) : False := by
  have h1 := tog_U_comp_v3_of_left T σ g ord (d := 2) (Or.inr (Or.inr rfl)) hIR.2.2.1
  have h2 := tog_U_comp_vm1_of_left T σ (nextGap g) ord (d := 0) (Or.inl rfl) hIL.2.2.1
  rw [add_zero] at h2
  have hs1 := congrArg Prod.fst (liftVert_succ T σ (togPl g ord) (togP g + 2))
  rw [show togP g + 2 + 1 = togP g + 3 by ring] at hs1
  have hs2 := congrArg Prod.fst (liftVert_succ T σ (togPl (nextGap g) ord) (togP (nextGap g) - 1))
  rw [show togP (nextGap g) - 1 + 1 = togP (nextGap g) by ring] at hs2
  have heq := (togPl_nextGap_resStep T σ g ord).1
  simp only [Prod.fst_add] at hs1 hs2
  linarith [congrArg Prod.fst heq]

/-- **Collision Zero (Left/Right)**: if `(g, ord)` is Type I-R Left and `(nextGap g, ord)` is
Type I-L Right, then `typeIRPair T.hm g ord` has `0` valid slots. -/
theorem typeIR_typeIL_collision_zero_left {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hIR : IsTogTypeIRLeft T σ g ord)
    (hIL : IsTogTypeILLeft T.reflectX σ (nextGap g) ord) :
    validSlots T σ (typeIRPair T.hm g ord) = ∅ := by
  set pl := togPl g ord
  set pl' := typeIRPair T.hm g ord
  set p := togP g
  set sh := irShift g
  have hm := T.hm
  have hyo := tog_y_order T σ g ord
  have hsub := typeIR_sep_subset_left T σ g ord hIR
  set w1 := modFin m (p + 1 + sh)
  set w2 := modFin m (p + 2 + sh)
  have hslL := tog_v1_slope_left T σ g ord hIR.2.1
  have hslR := tog_v1_slope_right T σ (nextGap g) ord
    ((isTogRight_iff_isTogLeft_reflectX T σ (nextGap g) ord _).mpr hIL.2.2.2)
  have hng_step := togPl_nextGap_resStep T σ g ord
  rw [hng_step.1, hng_step.2.1, hng_step.2.2.1, hng_step.2.2.2] at hslR
  set R0 := resStep T σ pl (modFin m (p - 1))
  set ta := resStep T σ pl (modFin m p)
  set tb := resStep T σ pl (modFin m (p + 1))
  set R1 := resStep T σ pl (modFin m (p + 2))
  set R2 := resStep T σ pl (modFin m (p + 3))
  set v2s : Plane := liftVert T σ pl (p + 1) + R1
  obtain ⟨C, hC⟩ := typeIRPair_liftVert T σ g ord
  have hV_eq : ∀ d : ℤ, -2 ≤ d → d ≤ 4 → d ≠ 2 →
      liftVert T σ pl' (p + d + sh) = liftVert T σ pl (p + d) + C := by
    intro d hd1 hd2 hdne
    have h := hC (p + d)
    have hne : modFin m (p + d) ≠ modFin m (togP g + 2) :=
      vSlot_ne_of_sub_lt T g hdne (by
        rcases lt_or_gt_of_ne hdne with hlt | hgt'
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega)
    simp only [hne, ↓reduceIte] at h; exact h
  have hV2 : liftVert T σ pl' (p + 2 + sh) = v2s + C := by
    have h := hC (p + 2)
    dsimp only [p] at h; simp only [↓reduceIte] at h
    rwa [show togP g + 2 - 1 = togP g + 1 by ring] at h
  have hR0_rise : max T.δ₁ T.δ₂ < R0.2 := by
    have h := resStep_y_of_isRise T σ pl _
      (tog_isRise_of_range σ g ord (d := m + 1) (by omega) le_rfl)
    have hmod : modFin m (togP g + ((m + 1 : ℕ) : ℤ)) = modFin m (p - 1) := by
      rw [modFin_eq_iff]
      have : togP g + ((m + 1 : ℕ) : ℤ) = (p - 1) + 1 * ((m + 2 : ℕ) : ℤ) := by
        dsimp only [p]; omega
      rw [this, Int.add_mul_emod_self_right]
    rwa [hmod] at h
  have hR1_rise : max T.δ₁ T.δ₂ < R1.2 :=
    resStep_y_of_isRise T σ pl _ (tog_isRise_of_range σ g ord (d := 2) le_rfl (by omega))
  have hR2_rise : max T.δ₁ T.δ₂ < R2.2 :=
    resStep_y_of_isRise T σ pl _ (tog_isRise_of_range σ g ord (d := 3) (by omega) (by omega))
  have hR0_pos : 0 < R0.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hR0_rise
  have hR1_pos : 0 < R1.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hR1_rise
  have hR2_pos : 0 < R2.2 := lt_trans (lt_max_iff.mpr (Or.inl T.δ₁_pos)) hR2_rise
  have hta_neg : ta.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ (tog_isDrop_zero σ g ord)
  have htb_neg : tb.2 < 0 := resStep_y_neg_of_isDrop T σ pl _ (tog_isDrop_one σ g ord)
  have htb_b : -tb.2 ≤ max T.δ₁ T.δ₂ := by
    rcases resStep_y_of_isDrop T σ pl _ (tog_isDrop_one σ g ord) with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hta_b : -ta.2 ≤ max T.δ₁ T.δ₂ := by
    rcases resStep_y_of_isDrop T σ pl _ (tog_isDrop_zero σ g ord) with h | h <;>
      linarith [le_max_left T.δ₁ T.δ₂, le_max_right T.δ₁ T.δ₂]
  have hv0_eq : liftVert T σ pl p = liftVert T σ pl (p - 1) + R0 := by
    have h := liftVert_succ T σ pl (p - 1); rwa [show p - 1 + 1 = p by ring] at h
  have hv1_eq : liftVert T σ pl (p + 1) = liftVert T σ pl p + ta := liftVert_succ T σ pl p
  have hv3_eq : liftVert T σ pl (p + 3) = v2s + tb := by
    have h1 := liftVert_succ T σ pl (p + 1)
    have h2 := liftVert_succ T σ pl (p + 2)
    rw [show p + 1 + 1 = p + 2 by ring] at h1
    rw [show p + 2 + 1 = p + 3 by ring, h1] at h2
    dsimp only [v2s, R1, tb]; rw [h2]; ext <;> simp <;> ring
  have hv4_eq : liftVert T σ pl (p + 4) = liftVert T σ pl (p + 3) + R2 := by
    have h := liftVert_succ T σ pl (p + 3); rwa [show p + 3 + 1 = p + 4 by ring] at h
  -- Kill `w1`: `R1^*` (`a = 1`) crosses `R2` (`b = 3`) on `[y_3, v2s.2]`!
  have hw1_not : w1 ∉ validSlots T σ pl' := by
    intro hw1
    have hy3_lt_v2s : (liftVert T σ pl (p + 3)).2 < v2s.2 := by
      rw [hv3_eq]; simp only [Prod.snd_add]; linarith
    have hy_v2s_lt4 : v2s.2 < (liftVert T σ pl (p + 4)).2 := by
      rw [hv4_eq, hv3_eq]; simp only [Prod.snd_add]; linarith
    have hRi1s_y3 : (liftVert T σ pl (p + 3)).1 <
        segXAt (liftVert T σ pl (p + 1)) v2s (liftVert T σ pl (p + 3)).2 := by
      have hcalc : segXAt (liftVert T σ pl (p + 1)) v2s (liftVert T σ pl (p + 3)).2 -
          (liftVert T σ pl (p + 3)).1 = (-tb.2) * (slope tb - slope R1) := by
        unfold segXAt slope
        rw [hv3_eq]; dsimp only [v2s]; simp only [Prod.fst_add, Prod.snd_add]
        have h1 : R1.2 ≠ 0 := hR1_pos.ne'; have h2 : tb.2 ≠ 0 := htb_neg.ne
        field_simp [h1, h2]; ring
      have hpos : 0 < (-tb.2) * (slope tb - slope R1) :=
        mul_pos (by linarith) (by linarith [hslL.2])
      linarith
    have hRi2_v2s : v2s.1 <
        segXAt (liftVert T σ pl (p + 3)) (liftVert T σ pl (p + 4)) v2s.2 := by
      have hcalc : segXAt (liftVert T σ pl (p + 3)) (liftVert T σ pl (p + 4)) v2s.2 - v2s.1 =
          (-tb.2) * (slope R2 - slope tb) := by
        unfold segXAt slope
        rw [hv4_eq, hv3_eq]; simp only [Prod.fst_add, Prod.snd_add]
        have h1 : R2.2 ≠ 0 := hR2_pos.ne'; have h2 : tb.2 ≠ 0 := htb_neg.ne
        field_simp [h1, h2]; ring
      have hpos : 0 < (-tb.2) * (slope R2 - slope tb) :=
        mul_pos (by linarith) (by linarith [hslR.2])
      linarith
    have hRi2_lo : segXAt (liftVert T σ pl (p + 3)) (liftVert T σ pl (p + 4))
        (liftVert T σ pl (p + 3)).2 = (liftVert T σ pl (p + 3)).1 := by simp [segXAt]
    have hRi1s_hi : segXAt (liftVert T σ pl (p + 1)) v2s v2s.2 = v2s.1 := by
      unfold segXAt
      have hne : v2s.2 - (liftVert T σ pl (p + 1)).2 ≠ 0 := by
        dsimp only [v2s]; simp only [Prod.snd_add]; linarith
      field_simp [hne]; ring
    obtain ⟨z, hz1, hz2⟩ := seg_cross_on_interval
      (p₁ := liftVert T σ pl (p + 1)) (p₂ := v2s)
      (q₁ := liftVert T σ pl (p + 3)) (q₂ := liftVert T σ pl (p + 4))
      hy3_lt_v2s hyo.2.2.2.2.2.1.le le_rfl le_rfl hy_v2s_lt4.le
      (Or.inr ⟨by rw [hRi2_lo]; exact hRi1s_y3.le, by rw [hRi1s_hi]; exact hRi2_v2s.le⟩)
    have hcross' : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (1 : ℤ)))
                       (liftVert T σ pl' ((p + sh) + (1 : ℤ) + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (3 : ℤ)))
                       (liftVert T σ pl' ((p + sh) + (3 : ℤ) + 1)) := by
      refine ⟨z + C, ?_, ?_⟩
      · rw [show p + sh + (1 : ℤ) = p + 1 + sh by ring,
          show p + 1 + sh + 1 = p + 2 + sh by ring,
          hV_eq 1 (by omega) (by omega) (by omega), hV2]
        exact mem_segment_add_const hz1
      · rw [show p + sh + (3 : ℤ) = p + 3 + sh by ring,
          show p + 3 + sh + 1 = p + 4 + sh by ring,
          hV_eq 3 (by omega) (by omega) (by omega),
          hV_eq 4 (by omega) (by omega) (by omega)]
        exact mem_segment_add_const hz2
    exact any_not_valid_of_local_edge_cross T σ pl' (p + sh) (a := 1) (b := 3)
      (by omega) le_rfl (by omega) hcross' w1 (fun d hd1 hd2 => by
        have hd_cases : d = 2 ∨ d = 3 := by omega
        intro heq
        have heq' : modFin m (p + 1) = modFin m (p + d) := by
          have h1 := modFin_sub_congr heq sh
          rwa [show p + 1 + sh - sh = p + 1 by ring, show p + sh + d - sh = p + d by ring] at h1
        rcases hd_cases with rfl | rfl
        · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) heq'
        · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) heq') hw1
  -- Kill `w2`: `R0` (`a = -1`) crosses `R1^*` (`b = 1`) on `[y_1, y_0]`!
  have hw2_not : w2 ∉ validSlots T σ pl' := by
    intro hw2
    have hy0_lt_v2s : (liftVert T σ pl p).2 < v2s.2 := by
      dsimp only [v2s]; rw [hv1_eq]; simp only [Prod.snd_add]; linarith
    have hR0_y1 : segXAt (liftVert T σ pl (p - 1)) (liftVert T σ pl p)
        (liftVert T σ pl (p + 1)).2 < (liftVert T σ pl (p + 1)).1 := by
      have hcalc : segXAt (liftVert T σ pl (p - 1)) (liftVert T σ pl p)
          (liftVert T σ pl (p + 1)).2 - (liftVert T σ pl (p + 1)).1 =
          (-ta.2) * (slope ta - slope R0) := by
        unfold segXAt slope
        rw [hv1_eq, hv0_eq]; simp only [Prod.fst_add, Prod.snd_add]
        have h1 : R0.2 ≠ 0 := hR0_pos.ne'; have h2 : ta.2 ≠ 0 := hta_neg.ne
        field_simp [h1, h2]; ring
      have hneg : (-ta.2) * (slope ta - slope R0) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith [hslL.1])
      linarith
    have hR1s_y0 : segXAt (liftVert T σ pl (p + 1)) v2s (liftVert T σ pl p).2 <
        (liftVert T σ pl p).1 := by
      have hcalc : segXAt (liftVert T σ pl (p + 1)) v2s (liftVert T σ pl p).2 -
          (liftVert T σ pl p).1 = (-ta.2) * (slope R1 - slope ta) := by
        unfold segXAt slope
        dsimp only [v2s]; rw [hv1_eq]; simp only [Prod.fst_add, Prod.snd_add]
        have h1 : R1.2 ≠ 0 := hR1_pos.ne'; have h2 : ta.2 ≠ 0 := hta_neg.ne
        field_simp [h1, h2]; ring
      have hneg : (-ta.2) * (slope R1 - slope ta) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith [hslR.1])
      linarith
    have hR1s_lo : segXAt (liftVert T σ pl (p + 1)) v2s (liftVert T σ pl (p + 1)).2 =
        (liftVert T σ pl (p + 1)).1 := by simp [segXAt]
    have hR0_hi : segXAt (liftVert T σ pl (p - 1)) (liftVert T σ pl p)
        (liftVert T σ pl p).2 = (liftVert T σ pl p).1 := by
      unfold segXAt
      have hne : (liftVert T σ pl p).2 - (liftVert T σ pl (p - 1)).2 ≠ 0 := by
        rw [hv0_eq]; simp only [Prod.snd_add]; linarith
      field_simp [hne]; ring
    obtain ⟨z, hz1, hz2⟩ := seg_cross_on_interval
      (p₁ := liftVert T σ pl (p - 1)) (p₂ := liftVert T σ pl p)
      (q₁ := liftVert T σ pl (p + 1)) (q₂ := v2s)
      hyo.2.2.1 hyo.2.1.le le_rfl le_rfl hy0_lt_v2s.le
      (Or.inl ⟨by rw [hR1s_lo]; exact hR0_y1.le, by rw [hR0_hi]; exact hR1s_y0.le⟩)
    have hcross' : ∃ z' : Plane,
        z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (-1 : ℤ)))
                       (liftVert T σ pl' ((p + sh) + (-1 : ℤ) + 1)) ∧
        z' ∈ segment ℝ (liftVert T σ pl' ((p + sh) + (1 : ℤ)))
                       (liftVert T σ pl' ((p + sh) + (1 : ℤ) + 1)) := by
      refine ⟨z + C, ?_, ?_⟩
      · rw [show p + sh + (-1 : ℤ) = p + (-1 : ℤ) + sh by ring,
          show p + (-1 : ℤ) + sh + 1 = p + 0 + sh by ring,
          hV_eq (-1) (by omega) (by omega) (by omega),
          hV_eq 0 (by omega) (by omega) (by omega),
          show p + (-1 : ℤ) = p - 1 by ring, add_zero]
        exact mem_segment_add_const hz1
      · rw [show p + sh + (1 : ℤ) = p + 1 + sh by ring,
          show p + 1 + sh + 1 = p + 2 + sh by ring,
          hV_eq 1 (by omega) (by omega) (by omega), hV2]
        exact mem_segment_add_const hz2
    exact any_not_valid_of_local_edge_cross T σ pl' (p + sh) (a := -1) (b := 1)
      (by omega) (by omega) (by omega) hcross' w2 (fun d hd1 hd2 => by
        have hd_cases : d = 0 ∨ d = 1 := by omega
        intro heq
        have heq' : modFin m (p + 2) = modFin m (p + d) := by
          have h1 := modFin_sub_congr heq sh
          rwa [show p + 2 + sh - sh = p + 2 by ring, show p + sh + d - sh = p + d by ring] at h1
        rcases hd_cases with rfl | rfl
        · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) heq'
        · exact vSlot_ne_of_sub_lt T g (by omega) (by norm_num; omega) heq') hw2
  ext k
  simp only [Finset.notMem_empty, iff_false]
  intro hk
  have hk' := hsub hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
  rcases hk' with rfl | rfl
  · exact hw1_not hk
  · exact hw2_not hk

/-- **Collision Zero (Right/Left)**: `reflectX` mirror of `typeIR_typeIL_collision_zero_left`. -/
theorem typeIR_typeIL_collision_zero_right {m : ℕ} [NeZero m] (T : NormIndDrop m)
    (σ : ResOrder m) (g : Fin m) (ord : Bool)
    (hIR : IsTogTypeIRLeft T.reflectX σ g ord)
    (hIL : IsTogTypeILLeft T σ (nextGap g) ord) :
    validSlots T σ (typeIRPair T.hm g ord) = ∅ := by
  rw [← reflectX_validSlots]
  exact typeIR_typeIL_collision_zero_left T.reflectX σ g ord hIR (by rwa [reflectX_reflectX])

end Rwd.IndividualDropTypeBounds
