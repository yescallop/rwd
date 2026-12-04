/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic
public import Rwd.Equivalences
public import Rwd.Symmetries

/-!
# Three-Run Geometric Exclusion on the Depth-Three Three-Ray Slice

This file formalizes the geometric exclusion of Theorem C from the compensated three-run count
on the depth-three three-ray slice:

1. **Residual chain and three-insertion walk model**
   (`gapHeight`, `residualWalk`, `threeInsertStepList`, `threeInsertPerm`):
   for an `m`-step residual chain `r : Fin m → Plane` advancing strictly in `u` (`0 < (r i).1`),
   with total horizontal advance `∑ (r i).1 = 2` and zero vertical sum `∑ (r i).2 = 0`,
   inserting three leftward horizontal steps `(-2 * w₀, 0)`, `(-2 * w₁, 0)`, `(-2 * w₂, 0)`
   (`w₀, w₁, w₂ > 0`, `w₀ + w₁ + w₂ = 1`) at three distinct cyclic gaps `g₀, g₁, g₂ : Fin m`
   defines an admissible closed `(m + 3)`-step walk.
2. **Cyclic shift and traversal-reversal / reflection symmetries**
   (`isSimpleWalk_threeInsert_shift`, `isSimpleWalk_threeInsert_revReflect`):
   cyclically shifting the residual chain preserves simplicity while shifting gap indices by `-s`,
   and reversing traversal together with vertical reflection `reflectV : (u, v) ↦ (u, -v)`
   preserves simplicity, preserves gap heights (`gapHeight rRev (-g) = gapHeight r g`),
   and reverses cyclic gap order (`g ↦ -g`), reducing Order 2 to Order 1.
3. **Standalone geometric exclusion lemma**
   (`not_both_isSimpleWalk_threeInsert_order1`, `not_both_isSimpleWalk_threeInsert`):
   for pairwise distinct gaps `g_max, g_min, g₁, g₂` with injective gap heights, `g_max` the
   global height maximum, `g_min` the global height minimum, `gapHeight r g₁ < gapHeight r g₂`,
   and positive weights `x, y, z` summing to `1`, the paired placements
   `(g_max ← x, g₁ ← y, g₂ ← z)` and `(g_min ← y, g₁ ← x, g₂ ← z)` cannot both be simple.
   The proof uses continuous piecewise-linear graphs, first/last height crossing times, and
   one-dimensional IVT.
4. **Involution and per-pair / per-fiber three-run count**
   (`card_simple_threeInsert_pair_le_six`, `sum_card_simple_threeInsert_le`):
   pairing the `6` assignments at `g_max` with the `6` assignments at `g_min` via `swap 0 1`
   shows that at most `6` of the `12` three-run placements on `{g₁, g₂}` are simple, giving
   at most `6 * |P|` simple placements across any set `P` of eligible gap pairs.
-/

@[expose] public section

namespace Rwd

/-! ### Residual Chain, Gap Heights, and Continuous Piecewise-Linear Path -/

/-- Transverse height (`v`-coordinate) of cyclic gap `g : Fin m` in a residual chain `r`. -/
def gapHeight {m : ℕ} (r : Fin m → Plane) (g : Fin m) : ℝ :=
  ∑ i : Fin m with i.val < g.val, (r i).2

/-- Partial sum (waypoint) of the residual chain `r` after `k` steps. -/
def residualVert {m : ℕ} (r : Fin m → Plane) (k : ℕ) : Plane :=
  ∑ i : Fin m with i.val < k, r i

lemma residualVert_zero {m : ℕ} (r : Fin m → Plane) : residualVert r 0 = 0 := by
  unfold residualVert
  have : (Finset.univ.filter fun i : Fin m ↦ i.val < 0) = ∅ := by ext i; simp
  rw [this, Finset.sum_empty]

lemma residualVert_succ {m : ℕ} (r : Fin m → Plane) (k : Fin m) :
    residualVert r (k.val + 1) = residualVert r k.val + r k := by
  unfold residualVert
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ i.val < k.val + 1) =
      insert k (Finset.univ.filter fun i : Fin m ↦ i.val < k.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

lemma residualVert_self {m : ℕ} (r : Fin m → Plane) :
    residualVert r m = ∑ i : Fin m, r i := by
  unfold residualVert
  have : (Finset.univ.filter fun i : Fin m ↦ i.val < m) = Finset.univ := by ext i; simp
  rw [this]

lemma residualVert_snd_eq_gapHeight {m : ℕ} (r : Fin m → Plane) (g : Fin m) :
    (residualVert r g.val).2 = gapHeight r g := by
  unfold residualVert gapHeight
  rw [Prod.snd_sum]

/-- Continuous piecewise-linear path of the residual chain `r : Fin m → Plane` on `[0, m]`,
clamped at `0` for `t < 0` and at `residualVert r m` for `t ≥ m`. -/
noncomputable def residualWalk {m : ℕ} (r : Fin m → Plane) (t : ℝ) : Plane :=
  if h0 : t < 0 then 0
  else if hm : (m : ℝ) ≤ t then residualVert r m
  else
    let k : ℕ := Nat.floor t
    have hk : k < m := (Nat.floor_lt (not_lt.mp h0)).mpr (not_le.mp hm)
    residualVert r k + (t - (k : ℝ)) • r ⟨k, hk⟩

lemma residualWalk_eq_on_Icc {m : ℕ} (r : Fin m → Plane) (k : Fin m) {t : ℝ}
    (ht0 : (k.val : ℝ) ≤ t) (ht1 : t ≤ (k.val : ℝ) + 1) :
    residualWalk r t = residualVert r k.val + (t - (k.val : ℝ)) • r k := by
  have hk0 : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg _) ht0
  have hnot0 : ¬ t < 0 := not_lt.mpr hk0
  by_cases htop : t = (k.val : ℝ) + 1
  · subst htop
    have h1 : ((k.val : ℝ) + 1) - (k.val : ℝ) = 1 := by ring
    rw [h1, one_smul, ← residualVert_succ r k]
    by_cases hlast : k.val + 1 = m
    · have hmle : (m : ℝ) ≤ (k.val : ℝ) + 1 := by
        have : (m : ℝ) = ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast hlast.symm
        push_cast at this; linarith
      simp only [residualWalk, hnot0, ↓reduceDIte, hmle, hlast]
    · have hltm : k.val + 1 < m := by have := k.isLt; omega
      have hnotm : ¬ (m : ℝ) ≤ (k.val : ℝ) + 1 := by
        have : ((k.val + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hltm
        push_cast at this; linarith
      have hfl : Nat.floor ((k.val : ℝ) + 1) = k.val + 1 := by
        have : (k.val : ℝ) + 1 = ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      simp only [residualWalk, hnot0, hnotm, ↓reduceDIte, hfl]
      push_cast; simp
  · have hlt1 : t < (k.val : ℝ) + 1 := lt_of_le_of_ne ht1 htop
    have hltm : t < (m : ℝ) := by
      have : ((k.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast k.isLt
      push_cast at this; linarith
    have hnotm : ¬ (m : ℝ) ≤ t := not_le.mpr hltm
    have hfl : Nat.floor t = k.val :=
      (Nat.floor_eq_iff hk0).mpr ⟨ht0, hlt1⟩
    simp only [residualWalk, hnot0, hnotm, ↓reduceDIte, hfl]

lemma residualWalk_nat {m : ℕ} (r : Fin m → Plane) {k : ℕ} (hk : k ≤ m) :
    residualWalk r (k : ℝ) = residualVert r k := by
  by_cases hkm : k = m
  · subst hkm
    have hnot0 : ¬ (k : ℝ) < 0 := not_lt.mpr (Nat.cast_nonneg _)
    simp [residualWalk, hnot0]
  · have hlt : k < m := lt_of_le_of_ne hk hkm
    have h := residualWalk_eq_on_Icc r ⟨k, hlt⟩ le_rfl (by linarith)
    simpa using h

lemma continuousOn_residualWalk_Icc_step {m : ℕ} (r : Fin m → Plane) (k : Fin m) :
    ContinuousOn (residualWalk r) (Set.Icc (k.val : ℝ) ((k.val : ℝ) + 1)) := by
  have hcont : Continuous fun t : ℝ ↦ residualVert r k.val + (t - (k.val : ℝ)) • r k :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  exact hcont.continuousOn.congr fun t ht ↦ residualWalk_eq_on_Icc r k ht.1 ht.2

lemma continuousOn_residualWalk_Icc {m : ℕ} (r : Fin m → Plane) :
    ContinuousOn (residualWalk r) (Set.Icc (0 : ℝ) (m : ℝ)) := by
  have hind : ∀ k : ℕ, k ≤ m → ContinuousOn (residualWalk r) (Set.Icc (0 : ℝ) (k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := continuousOn_residualWalk_Icc_step r ⟨k, by omega⟩
      have hunion : Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) =
          Set.Icc (0 : ℝ) (k : ℝ) ∪ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
        ext t; simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
        constructor
        · intro ⟨h0, hle⟩
          rcases le_total t (k : ℝ) with h | h
          · exact Or.inl ⟨h0, h⟩
          · exact Or.inr ⟨h, hle⟩
        · rintro (⟨h0, hle⟩ | ⟨hge, hle⟩)
          · exact ⟨h0, by linarith⟩
          · exact ⟨le_trans (Nat.cast_nonneg k) hge, hle⟩
      rw [hunion]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  exact hind m le_rfl

/-- If every step of `r` has positive first coordinate, `(residualWalk r t).1` is strictly
increasing on `[0, m]`. -/
lemma residualWalk_u_strictMonoOn {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1) :
    StrictMonoOn (fun t ↦ (residualWalk r t).1) (Set.Icc (0 : ℝ) (m : ℝ)) := by
  have hstep : ∀ k : Fin m, ∀ t₁ t₂ : ℝ,
      (k.val : ℝ) ≤ t₁ → t₁ < t₂ → t₂ ≤ (k.val : ℝ) + 1 →
      (residualWalk r t₁).1 < (residualWalk r t₂).1 := fun k t₁ t₂ h1 hlt h2 ↦ by
    rw [residualWalk_eq_on_Icc r k h1 (le_trans hlt.le h2),
        residualWalk_eq_on_Icc r k (le_trans h1 hlt.le) h2]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [hr_u k]
  have hnat : ∀ a b : ℕ, a ≤ b → b ≤ m →
      (residualVert r a).1 ≤ (residualVert r b).1 := by
    intro a b hab hbm
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases hEq : a = b + 1
      · subst hEq; exact le_rfl
      · have hle := ih (by omega) (by omega)
        rw [residualVert_succ r ⟨b, by omega⟩, Prod.fst_add]
        linarith [hr_u ⟨b, by omega⟩]
  intro t₁ ht₁ t₂ ht₂ hlt
  by_cases ht2m : t₂ = (m : ℝ)
  · subst ht2m
    have hfl1 : Nat.floor t₁ < m := (Nat.floor_lt ht₁.1).mpr hlt
    let k₁ : Fin m := ⟨Nat.floor t₁, hfl1⟩
    have h1a : (k₁.val : ℝ) ≤ t₁ := Nat.floor_le ht₁.1
    have h1b : t₁ < (k₁.val : ℝ) + 1 := Nat.lt_floor_add_one t₁
    have hlt1 : (residualWalk r t₁).1 < (residualWalk r ((k₁.val : ℝ) + 1)).1 :=
      hstep k₁ t₁ ((k₁.val : ℝ) + 1) h1a h1b le_rfl
    have hcast : ((k₁.val + 1 : ℕ) : ℝ) = (k₁.val : ℝ) + 1 := by push_cast; ring
    rw [← hcast, residualWalk_nat r (by omega)] at hlt1
    change (residualWalk r t₁).1 < (residualWalk r (m : ℝ)).1
    rw [residualWalk_nat r le_rfl]
    exact lt_of_lt_of_le hlt1 (hnat (k₁.val + 1) m (by omega) le_rfl)
  · have ht2_lt : t₂ < (m : ℝ) := lt_of_le_of_ne ht₂.2 ht2m
    have hfl1 : Nat.floor t₁ < m := (Nat.floor_lt ht₁.1).mpr (lt_trans hlt ht2_lt)
    have hfl2 : Nat.floor t₂ < m := (Nat.floor_lt ht₂.1).mpr ht2_lt
    let k₁ : Fin m := ⟨Nat.floor t₁, hfl1⟩
    let k₂ : Fin m := ⟨Nat.floor t₂, hfl2⟩
    have hk_le : k₁.val ≤ k₂.val := Nat.floor_mono hlt.le
    by_cases hkeq : k₁.val = k₂.val
    · exact hstep k₁ t₁ t₂ (Nat.floor_le ht₁.1) hlt
        (by rw [hkeq]; exact (Nat.lt_floor_add_one t₂).le)
    · have hk_lt : k₁.val + 1 ≤ k₂.val := by omega
      have h1 : (residualWalk r t₁).1 < (residualWalk r ((k₁.val : ℝ) + 1)).1 :=
        hstep k₁ t₁ ((k₁.val : ℝ) + 1) (Nat.floor_le ht₁.1) (Nat.lt_floor_add_one t₁) le_rfl
      have hcast1 : ((k₁.val + 1 : ℕ) : ℝ) = (k₁.val : ℝ) + 1 := by push_cast; ring
      rw [← hcast1, residualWalk_nat r (by omega)] at h1
      have h2 : (residualVert r (k₁.val + 1)).1 ≤ (residualVert r k₂.val).1 :=
        hnat (k₁.val + 1) k₂.val hk_lt k₂.isLt.le
      have h3 : (residualVert r k₂.val).1 ≤ (residualWalk r t₂).1 := by
        rw [residualWalk_eq_on_Icc r k₂ (Nat.floor_le ht₂.1) (Nat.lt_floor_add_one t₂).le]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hdiff : 0 ≤ t₂ - (k₂.val : ℝ) := sub_nonneg.mpr (Nat.floor_le ht₂.1)
        nlinarith [hr_u k₂]
      linarith

/-! ### Three-Insertion Admissible Step List and Canonical Permutation -/

/-- The `(m + 3)`-step list consisting of residual steps `r 0, ..., r (m - 1)` followed by three
leftward horizontal steps `(-2 * w₀, 0)`, `(-2 * w₁, 0)`, `(-2 * w₂, 0)`. -/
def threeInsertStepList {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw_sum : w₀ + w₁ + w₂ = 1) : StepList (m + 3) where
  steps i :=
    if h : i.val < m then r ⟨i.val, h⟩
    else if i.val = m then (-2 * w₀, 0)
    else if i.val = m + 1 then (-2 * w₁, 0)
    else (-2 * w₂, 0)
  nonzero i := by
    split_ifs with h1 h2 h3
    · intro h0; have := congrArg Prod.fst h0; simp at this; linarith [hr_u ⟨i.val, h1⟩]
    · intro h0; have := congrArg Prod.fst h0; simp at this; linarith
    · intro h0; have := congrArg Prod.fst h0; simp at this; linarith
    · intro h0; have := congrArg Prod.fst h0; simp at this; linarith
  sum_eq_zero := by
    have hsplit : (Finset.univ : Finset (Fin (m + 3))) =
        (Finset.univ.filter fun i : Fin (m + 3) ↦ i.val < m) ∪
        {⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, true_and, true_iff, Fin.ext_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (m + 3) ↦ i.val < m)
        ({⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} : Finset (Fin (m + 3))) := by
      rw [Finset.disjoint_left]
      intro i hi hmem
      have hilt : i.val < m := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 3) ↦ i.val < m),
          (if h : i.val < m then r ⟨i.val, h⟩
           else if i.val = m then (-2 * w₀, 0)
           else if i.val = m + 1 then (-2 * w₁, 0)
           else (-2 * w₂, 0)) = ∑ i : Fin m, r i := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro i hi; have hilt : i.val < m := (Finset.mem_filter.mp hi).2; simp [hilt]
    have hne01 : (⟨m, by omega⟩ : Fin (m + 3)) ≠ ⟨m + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hne02 : (⟨m, by omega⟩ : Fin (m + 3)) ≠ ⟨m + 2, by omega⟩ := by simp [Fin.ext_iff]
    have hne12 : (⟨m + 1, by omega⟩ : Fin (m + 3)) ≠ ⟨m + 2, by omega⟩ := by simp [Fin.ext_iff]
    rw [hpart1, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
    ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero, lt_self_iff_false, ↓reduceDIte,
        ↓reduceIte, show ¬ (m + 1 < m) by omega, show ¬ (m + 1 = m) by omega,
        show ¬ (m + 2 < m) by omega, show ¬ (m + 2 = m) by omega, show ¬ (m + 2 = m + 1) by omega]
      linarith [hr_sum_u, hw_sum]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_zero, lt_self_iff_false, ↓reduceDIte,
        ↓reduceIte, show ¬ (m + 1 < m) by omega, show ¬ (m + 1 = m) by omega,
        show ¬ (m + 2 < m) by omega, show ¬ (m + 2 = m) by omega, show ¬ (m + 2 = m + 1) by omega]
      linarith [hr_sum_v]

/-- Number of insertions among `{g₀, g₁, g₂}` occurring strictly before step `k`. -/
def insCount {m : ℕ} (g₀ g₁ g₂ : Fin m) (k : ℕ) : ℕ :=
  (if g₀.val < k then 1 else 0) + (if g₁.val < k then 1 else 0) + (if g₂.val < k then 1 else 0)

/-- Flattened list of `m + 3` step labels placing insertion `m` at gap `g₀`, `m + 1` at gap `g₁`,
and `m + 2` at gap `g₂` in the residual chain `0, ..., m - 1`. -/
def threeInsertList {m : ℕ} (g₀ g₁ g₂ : Fin m) : List (Fin (m + 3)) :=
  (List.finRange m).flatMap fun i ↦
    (if i = g₀ then [⟨m, by omega⟩] else []) ++
    (if i = g₁ then [⟨m + 1, by omega⟩] else []) ++
    (if i = g₂ then [⟨m + 2, by omega⟩] else []) ++
    [⟨i.val, by omega⟩]

lemma threeInsertList_take_length {m : ℕ} (g₀ g₁ g₂ : Fin m) (k : ℕ) (hk : k ≤ m) :
    (((List.finRange m).take k).flatMap fun i ↦
      (if i = g₀ then [⟨m, by omega⟩] else []) ++
      (if i = g₁ then [⟨m + 1, by omega⟩] else []) ++
      (if i = g₂ then [⟨m + 2, by omega⟩] else []) ++
      ([⟨i.val, by omega⟩] : List (Fin (m + 3)))).length =
    k + insCount g₀ g₁ g₂ k := by
  induction k with
  | zero => simp [insCount]
  | succ k ih =>
    have htake : (List.finRange m).take (k + 1) =
        (List.finRange m).take k ++ [⟨k, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
    rw [htake, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_singleton, insCount]
    have h0 : (if (⟨k, by omega⟩ : Fin m) = g₀ then 1 else 0) + (if g₀.val < k then 1 else 0) =
        if g₀.val < k + 1 then 1 else 0 := by
      simp only [Fin.ext_iff]; split_ifs <;> omega
    have h1 : (if (⟨k, by omega⟩ : Fin m) = g₁ then 1 else 0) + (if g₁.val < k then 1 else 0) =
        if g₁.val < k + 1 then 1 else 0 := by
      simp only [Fin.ext_iff]; split_ifs <;> omega
    have h2 : (if (⟨k, by omega⟩ : Fin m) = g₂ then 1 else 0) + (if g₂.val < k then 1 else 0) =
        if g₂.val < k + 1 then 1 else 0 := by
      simp only [Fin.ext_iff]; split_ifs <;> omega
    have hl0 : (if (⟨k, by omega⟩ : Fin m) = g₀ then ([⟨m, by omega⟩] : List (Fin (m + 3)))
        else []).length = if (⟨k, by omega⟩ : Fin m) = g₀ then 1 else 0 := by split_ifs <;> rfl
    have hl1 : (if (⟨k, by omega⟩ : Fin m) = g₁ then ([⟨m + 1, by omega⟩] : List (Fin (m + 3)))
        else []).length = if (⟨k, by omega⟩ : Fin m) = g₁ then 1 else 0 := by split_ifs <;> rfl
    have hl2 : (if (⟨k, by omega⟩ : Fin m) = g₂ then ([⟨m + 2, by omega⟩] : List (Fin (m + 3)))
        else []).length = if (⟨k, by omega⟩ : Fin m) = g₂ then 1 else 0 := by split_ifs <;> rfl
    rw [hl0, hl1, hl2]; omega

lemma threeInsertList_length {m : ℕ} (g₀ g₁ g₂ : Fin m) :
    (threeInsertList g₀ g₁ g₂).length = m + 3 := by
  have h := threeInsertList_take_length g₀ g₁ g₂ m le_rfl
  rw [List.take_of_length_le (by simp)] at h
  change (threeInsertList g₀ g₁ g₂).length = m + insCount g₀ g₁ g₂ m at h
  rw [h]; simp [insCount, g₀.isLt, g₁.isLt, g₂.isLt]

lemma mem_threeInsertList {m : ℕ} (g₀ g₁ g₂ : Fin m) (x : Fin (m + 3)) :
    x ∈ threeInsertList g₀ g₁ g₂ := by
  unfold threeInsertList
  rw [List.mem_flatMap]
  by_cases hx : x.val < m
  · refine ⟨⟨x.val, hx⟩, List.mem_finRange _, ?_⟩
    simp [Fin.ext_iff]
  · by_cases h0 : x.val = m
    · refine ⟨g₀, List.mem_finRange _, ?_⟩
      simp [Fin.ext_iff, h0]
    · by_cases h1 : x.val = m + 1
      · refine ⟨g₁, List.mem_finRange _, ?_⟩
        simp [Fin.ext_iff, h1]
      · have h2 : x.val = m + 2 := by have := x.isLt; omega
        refine ⟨g₂, List.mem_finRange _, ?_⟩
        simp [Fin.ext_iff, h2]

/-- Canonical permutation of `Fin (m + 3)` inserting `m` at `g₀`, `m + 1` at `g₁`, and `m + 2` at
`g₂` in the residual order `0, ..., m - 1`. -/
noncomputable def threeInsertPerm {m : ℕ} (g₀ g₁ g₂ : Fin m) : Equiv.Perm (Fin (m + 3)) :=
  let L := threeInsertList g₀ g₁ g₂
  have hlen : L.length = m + 3 := threeInsertList_length g₀ g₁ g₂
  let f : Fin (m + 3) → Fin (m + 3) := fun i ↦ L[i.val]'(by omega)
  have hf_surj : Function.Surjective f := fun x ↦ by
    obtain ⟨idx, hidx, hx⟩ := List.mem_iff_getElem.mp (mem_threeInsertList g₀ g₁ g₂ x)
    have hidx' : idx < m + 3 := by change idx < L.length at hidx; omega
    exact ⟨⟨idx, hidx'⟩, hx⟩
  Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)

lemma threeInsertList_split {m : ℕ} (g₀ g₁ g₂ : Fin m) (i : Fin m) :
    threeInsertList g₀ g₁ g₂ =
      (((List.finRange m).take i.val).flatMap fun j ↦
        (if j = g₀ then [⟨m, by omega⟩] else []) ++
        (if j = g₁ then [⟨m + 1, by omega⟩] else []) ++
        (if j = g₂ then [⟨m + 2, by omega⟩] else []) ++
        [⟨j.val, by omega⟩]) ++
      ((if i = g₀ then [⟨m, by omega⟩] else []) ++
       (if i = g₁ then [⟨m + 1, by omega⟩] else []) ++
       (if i = g₂ then [⟨m + 2, by omega⟩] else []) ++
       [⟨i.val, by omega⟩]) ++
      (((List.finRange m).drop (i.val + 1)).flatMap fun j ↦
        (if j = g₀ then [⟨m, by omega⟩] else []) ++
        (if j = g₁ then [⟨m + 1, by omega⟩] else []) ++
        (if j = g₂ then [⟨m + 2, by omega⟩] else []) ++
        [⟨j.val, by omega⟩]) := by
  have hsplit : List.finRange m =
      (List.finRange m).take i.val ++ [i] ++ (List.finRange m).drop (i.val + 1) := by
    have h1 := List.take_append_drop (i.val + 1) (List.finRange m)
    have h2 : (List.finRange m).take (i.val + 1) = (List.finRange m).take i.val ++ [i] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [i.isLt])]; simp
    rw [← h2, h1]
  unfold threeInsertList
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

lemma insCount_le_three {m : ℕ} (g₀ g₁ g₂ : Fin m) (k : ℕ) :
    insCount g₀ g₁ g₂ k ≤ 3 := by
  unfold insCount; split_ifs <;> omega

lemma insCount_succ {m : ℕ} (g₀ g₁ g₂ : Fin m) (i : Fin m) :
    insCount g₀ g₁ g₂ (i.val + 1) =
      insCount g₀ g₁ g₂ i.val +
      (if i = g₀ then 1 else 0) + (if i = g₁ then 1 else 0) + (if i = g₂ then 1 else 0) := by
  unfold insCount
  have h0 : (if g₀.val < i.val + 1 then 1 else 0) =
      (if g₀.val < i.val then 1 else 0) + (if i = g₀ then 1 else 0) := by
    simp only [Fin.ext_iff]; split_ifs <;> omega
  have h1 : (if g₁.val < i.val + 1 then 1 else 0) =
      (if g₁.val < i.val then 1 else 0) + (if i = g₁ then 1 else 0) := by
    simp only [Fin.ext_iff]; split_ifs <;> omega
  have h2 : (if g₂.val < i.val + 1 then 1 else 0) =
      (if g₂.val < i.val then 1 else 0) + (if i = g₂ then 1 else 0) := by
    simp only [Fin.ext_iff]; split_ifs <;> omega
  omega

/-- Slot values of `threeInsertPerm` when `g₀, g₁, g₂` are pairwise distinct. -/
lemma threeInsertPerm_apply_step {m : ℕ} {g₀ g₁ g₂ : Fin m}
    (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) (h12 : g₁ ≠ g₂) (i : Fin m) :
    threeInsertPerm g₀ g₁ g₂
      ⟨i.val + insCount g₀ g₁ g₂ (i.val + 1), by
        have := insCount_le_three g₀ g₁ g₂ (i.val + 1); have := i.isLt; omega⟩ =
      ⟨i.val, by omega⟩ := by
  change (threeInsertList g₀ g₁ g₂)[i.val + insCount g₀ g₁ g₂ (i.val + 1)]'_ = _
  have hsplit := threeInsertList_split g₀ g₁ g₂ i
  have hpre := threeInsertList_take_length g₀ g₁ g₂ i.val i.isLt.le
  have hsucc := insCount_succ g₀ g₁ g₂ i
  have hidx_ge : (((List.finRange m).take i.val).flatMap fun j ↦
      (if j = g₀ then [⟨m, by omega⟩] else []) ++
      (if j = g₁ then [⟨m + 1, by omega⟩] else []) ++
      (if j = g₂ then [⟨m + 2, by omega⟩] else []) ++
      ([⟨j.val, by omega⟩] : List (Fin (m + 3)))).length ≤
      i.val + insCount g₀ g₁ g₂ (i.val + 1) := by
    rw [hpre, hsucc]; omega
  rw [List.getElem_of_eq hsplit, List.getElem_of_eq (List.append_assoc _ _ _),
      List.getElem_append_right hidx_ge]
  by_cases hi0 : i = g₀
  · subst hi0
    have h1 : i ≠ g₁ := h01
    have h2 : i ≠ g₂ := h02
    simp only [↓reduceIte, h1, h2] at hsucc
    have hmid : ((if i = i then [⟨m, by omega⟩] else []) ++
        (if i = g₁ then [⟨m + 1, by omega⟩] else []) ++
        (if i = g₂ then [⟨m + 2, by omega⟩] else []) ++
        ([⟨i.val, by omega⟩] : List (Fin (m + 3)))) = [⟨m, by omega⟩, ⟨i.val, by omega⟩] := by
      simp [h1, h2]
    rw [List.getElem_append_left (by rw [hmid, hpre, hsucc]; simp; omega)]
    rw [List.getElem_of_eq hmid]
    simp only [hpre, hsucc]
    have hsub : i.val + (insCount i g₁ g₂ i.val + 1 + 0 + 0) -
        (i.val + insCount i g₁ g₂ i.val) = 1 := by omega
    simp [hsub]
  · by_cases hi1 : i = g₁
    · subst hi1
      have h2 : i ≠ g₂ := h12
      simp only [hi0, ↓reduceIte, h2] at hsucc
      have hmid : ((if i = g₀ then [⟨m, by omega⟩] else []) ++
          (if i = i then [⟨m + 1, by omega⟩] else []) ++
          (if i = g₂ then [⟨m + 2, by omega⟩] else []) ++
          ([⟨i.val, by omega⟩] : List (Fin (m + 3)))) =
          [⟨m + 1, by omega⟩, ⟨i.val, by omega⟩] := by
        simp [hi0, h2]
      rw [List.getElem_append_left (by rw [hmid, hpre, hsucc]; simp; omega)]
      rw [List.getElem_of_eq hmid]
      simp only [hpre, hsucc]
      have hsub : i.val + (insCount g₀ i g₂ i.val + 0 + 1 + 0) -
          (i.val + insCount g₀ i g₂ i.val) = 1 := by omega
      simp [hsub]
    · by_cases hi2 : i = g₂
      · subst hi2
        simp only [hi0, hi1, ↓reduceIte] at hsucc
        have hmid : ((if i = g₀ then [⟨m, by omega⟩] else []) ++
            (if i = g₁ then [⟨m + 1, by omega⟩] else []) ++
            (if i = i then [⟨m + 2, by omega⟩] else []) ++
            ([⟨i.val, by omega⟩] : List (Fin (m + 3)))) =
            [⟨m + 2, by omega⟩, ⟨i.val, by omega⟩] := by
          simp [hi0, hi1]
        rw [List.getElem_append_left (by rw [hmid, hpre, hsucc]; simp; omega)]
        rw [List.getElem_of_eq hmid]
        simp only [hpre, hsucc]
        have hsub : i.val + (insCount g₀ g₁ i i.val + 0 + 0 + 1) -
            (i.val + insCount g₀ g₁ i i.val) = 1 := by omega
        simp [hsub]
      · simp only [hi0, hi1, hi2, ↓reduceIte] at hsucc
        have hmid : ((if i = g₀ then [⟨m, by omega⟩] else []) ++
            (if i = g₁ then [⟨m + 1, by omega⟩] else []) ++
            (if i = g₂ then [⟨m + 2, by omega⟩] else []) ++
            ([⟨i.val, by omega⟩] : List (Fin (m + 3)))) = [⟨i.val, by omega⟩] := by
          simp [hi0, hi1, hi2]
        rw [List.getElem_append_left (by rw [hmid, hpre, hsucc]; simp)]
        rw [List.getElem_of_eq hmid]
        simp only [hpre, hsucc]
        simp

lemma threeInsertPerm_apply_ins0 {m : ℕ} {g₀ g₁ g₂ : Fin m}
    (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) :
    threeInsertPerm g₀ g₁ g₂
      ⟨g₀.val + insCount g₀ g₁ g₂ g₀.val, by
        have := insCount_le_three g₀ g₁ g₂ g₀.val; have := g₀.isLt; omega⟩ =
      ⟨m, by omega⟩ := by
  change (threeInsertList g₀ g₁ g₂)[g₀.val + insCount g₀ g₁ g₂ g₀.val]'_ = _
  have hsplit := threeInsertList_split g₀ g₁ g₂ g₀
  have hpre := threeInsertList_take_length g₀ g₁ g₂ g₀.val g₀.isLt.le
  have hmid : ((if g₀ = g₀ then [⟨m, by omega⟩] else []) ++
      (if g₀ = g₁ then [⟨m + 1, by omega⟩] else []) ++
      (if g₀ = g₂ then [⟨m + 2, by omega⟩] else []) ++
      ([⟨g₀.val, by omega⟩] : List (Fin (m + 3)))) = [⟨m, by omega⟩, ⟨g₀.val, by omega⟩] := by
    simp [h01, h02]
  rw [List.getElem_of_eq hsplit, List.getElem_of_eq (List.append_assoc _ _ _),
      List.getElem_append_right hpre.le,
      List.getElem_append_left (by rw [hmid, hpre]; simp),
      List.getElem_of_eq hmid]
  simp only [hpre, Nat.sub_self]; rfl

lemma threeInsertPerm_apply_ins1 {m : ℕ} {g₀ g₁ g₂ : Fin m}
    (h01 : g₀ ≠ g₁) (h12 : g₁ ≠ g₂) :
    threeInsertPerm g₀ g₁ g₂
      ⟨g₁.val + insCount g₀ g₁ g₂ g₁.val, by
        have := insCount_le_three g₀ g₁ g₂ g₁.val; have := g₁.isLt; omega⟩ =
      ⟨m + 1, by omega⟩ := by
  change (threeInsertList g₀ g₁ g₂)[g₁.val + insCount g₀ g₁ g₂ g₁.val]'_ = _
  have hsplit := threeInsertList_split g₀ g₁ g₂ g₁
  have hpre := threeInsertList_take_length g₀ g₁ g₂ g₁.val g₁.isLt.le
  have hmid : ((if g₁ = g₀ then [⟨m, by omega⟩] else []) ++
      (if g₁ = g₁ then [⟨m + 1, by omega⟩] else []) ++
      (if g₁ = g₂ then [⟨m + 2, by omega⟩] else []) ++
      ([⟨g₁.val, by omega⟩] : List (Fin (m + 3)))) = [⟨m + 1, by omega⟩, ⟨g₁.val, by omega⟩] := by
    simp [h01.symm, h12]
  rw [List.getElem_of_eq hsplit, List.getElem_of_eq (List.append_assoc _ _ _),
      List.getElem_append_right hpre.le,
      List.getElem_append_left (by rw [hmid, hpre]; simp),
      List.getElem_of_eq hmid]
  simp only [hpre, Nat.sub_self]; rfl

lemma threeInsertPerm_apply_ins2 {m : ℕ} {g₀ g₁ g₂ : Fin m}
    (h02 : g₀ ≠ g₂) (h12 : g₁ ≠ g₂) :
    threeInsertPerm g₀ g₁ g₂
      ⟨g₂.val + insCount g₀ g₁ g₂ g₂.val, by
        have := insCount_le_three g₀ g₁ g₂ g₂.val; have := g₂.isLt; omega⟩ =
      ⟨m + 2, by omega⟩ := by
  change (threeInsertList g₀ g₁ g₂)[g₂.val + insCount g₀ g₁ g₂ g₂.val]'_ = _
  have hsplit := threeInsertList_split g₀ g₁ g₂ g₂
  have hpre := threeInsertList_take_length g₀ g₁ g₂ g₂.val g₂.isLt.le
  have hmid : ((if g₂ = g₀ then [⟨m, by omega⟩] else []) ++
      (if g₂ = g₁ then [⟨m + 1, by omega⟩] else []) ++
      (if g₂ = g₂ then [⟨m + 2, by omega⟩] else []) ++
      ([⟨g₂.val, by omega⟩] : List (Fin (m + 3)))) = [⟨m + 2, by omega⟩, ⟨g₂.val, by omega⟩] := by
    simp [h02.symm, h12.symm]
  rw [List.getElem_of_eq hsplit, List.getElem_of_eq (List.append_assoc _ _ _),
      List.getElem_append_right hpre.le,
      List.getElem_append_left (by rw [hmid, hpre]; simp),
      List.getElem_of_eq hmid]
  simp only [hpre, Nat.sub_self]; rfl

/-- Waypoint formula for `threeInsertStepList` under `threeInsertPerm`: right before any
insertion at gap `k` (i.e. at slot `k + insCount g₀ g₁ g₂ k`), the waypoint equals
`residualVert r k` shifted left by the sum of `2 * w_j` for insertions strictly before `k`. -/
lemma waypoint_threeInsert_before {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw_sum : w₀ + w₁ + w₂ = 1)
    {g₀ g₁ g₂ : Fin m} (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) (h12 : g₁ ≠ g₂) :
    ∀ k : ℕ, k ≤ m →
      (threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum).waypoint
        (threeInsertPerm g₀ g₁ g₂) (k + insCount g₀ g₁ g₂ k) =
      residualVert r k +
        (-(if g₀.val < k then 2 * w₀ else 0) -
         (if g₁.val < k then 2 * w₁ else 0) -
         (if g₂.val < k then 2 * w₂ else 0), 0) := by
  let s := threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum
  let π := threeInsertPerm g₀ g₁ g₂
  intro k
  induction k with
  | zero =>
    intro _
    simp [insCount, residualVert_zero, StepList.waypoint_zero]; rfl
  | succ k ih =>
    intro hk
    let i : Fin m := ⟨k, by omega⟩
    have hprev := ih (by omega)
    have hsucc := insCount_succ g₀ g₁ g₂ i
    have hstep_slot := threeInsertPerm_apply_step h01 h02 h12 i
    have hstep_val : s.steps ⟨i.val, by omega⟩ = r i := by
      simp [s, threeInsertStepList, i.isLt]
    have h0_val : s.steps ⟨m, by omega⟩ = (-2 * w₀, 0) := by simp [s, threeInsertStepList]
    have h1_val : s.steps ⟨m + 1, by omega⟩ = (-2 * w₁, 0) := by
      simp [s, threeInsertStepList, show ¬ (m + 1 < m) by omega]
    have h2_val : s.steps ⟨m + 2, by omega⟩ = (-2 * w₂, 0) := by
      simp [s, threeInsertStepList, show ¬ (m + 2 < m) by omega]
    have hres_succ := residualVert_succ r i
    have hlt_k1 : k + 1 + insCount g₀ g₁ g₂ (k + 1) =
        (k + insCount g₀ g₁ g₂ (k + 1)) + 1 := by omega
    have hwp_step : s.waypoint π (k + 1 + insCount g₀ g₁ g₂ (k + 1)) =
        s.waypoint π (k + insCount g₀ g₁ g₂ (k + 1)) + r i := by
      rw [hlt_k1]
      have hlt : k + insCount g₀ g₁ g₂ (k + 1) < m + 3 := by
        have := insCount_le_three g₀ g₁ g₂ (k + 1); omega
      have hw := s.waypoint_succ π ⟨k + insCount g₀ g₁ g₂ (k + 1), hlt⟩
      change s.waypoint π (k + insCount g₀ g₁ g₂ (k + 1) + 1) = _ at hw
      rw [hw]
      congr 1
      change s.steps (π ⟨i.val + insCount g₀ g₁ g₂ (i.val + 1), _⟩) = r i
      rw [hstep_slot, hstep_val]
    rw [hwp_step]
    by_cases hi0 : i = g₀
    · have hni1 : i ≠ g₁ := hi0 ▸ h01
      have hni2 : i ≠ g₂ := hi0 ▸ h02
      have hcnt : insCount g₀ g₁ g₂ (k + 1) = insCount g₀ g₁ g₂ k + 1 := by
        change insCount g₀ g₁ g₂ (i.val + 1) = insCount g₀ g₁ g₂ i.val + 1
        rw [hsucc]; simp [hi0, h01, h02]
      have hlt : k + insCount g₀ g₁ g₂ k < m + 3 := by
        have := insCount_le_three g₀ g₁ g₂ k; omega
      have hwp_ins : s.waypoint π (k + insCount g₀ g₁ g₂ (k + 1)) =
          s.waypoint π (k + insCount g₀ g₁ g₂ k) + (-2 * w₀, 0) := by
        rw [hcnt, show k + (insCount g₀ g₁ g₂ k + 1) = (k + insCount g₀ g₁ g₂ k) + 1 by omega]
        have hw := s.waypoint_succ π ⟨k + insCount g₀ g₁ g₂ k, hlt⟩
        change s.waypoint π (k + insCount g₀ g₁ g₂ k + 1) = _ at hw
        rw [hw]
        congr 1
        have heq : (⟨k + insCount g₀ g₁ g₂ k, hlt⟩ : Fin (m + 3)) =
            ⟨g₀.val + insCount g₀ g₁ g₂ g₀.val, by
              have := insCount_le_three g₀ g₁ g₂ g₀.val; have := g₀.isLt; omega⟩ := by
          apply Fin.ext; have : g₀.val = k := congrArg Fin.val hi0.symm; simp [this]
        rw [heq, threeInsertPerm_apply_ins0 h01 h02, h0_val]
      rw [hwp_ins, hprev, hres_succ]
      have hg0 : g₀.val = k := congrArg Fin.val hi0.symm
      have hg1 : g₁.val ≠ k := fun h ↦ hni1 (Fin.ext h.symm)
      have hg2 : g₂.val ≠ k := fun h ↦ hni2 (Fin.ext h.symm)
      ext
      · simp only [Prod.fst_add, hg0, lt_self_iff_false, lt_add_iff_pos_right,
          Nat.zero_lt_one, ↓reduceIte, show (g₁.val < k + 1) ↔ (g₁.val < k) by omega,
          show (g₂.val < k + 1) ↔ (g₂.val < k) by omega]; ring
      · simp only [Prod.snd_add, add_zero]; ring
    · by_cases hi1 : i = g₁
      · have hni2 : i ≠ g₂ := hi1 ▸ h12
        have hcnt : insCount g₀ g₁ g₂ (k + 1) = insCount g₀ g₁ g₂ k + 1 := by
          change insCount g₀ g₁ g₂ (i.val + 1) = insCount g₀ g₁ g₂ i.val + 1
          rw [hsucc]; simp [hi1, h01.symm, h12]
        have hlt : k + insCount g₀ g₁ g₂ k < m + 3 := by
          have := insCount_le_three g₀ g₁ g₂ k; omega
        have hwp_ins : s.waypoint π (k + insCount g₀ g₁ g₂ (k + 1)) =
            s.waypoint π (k + insCount g₀ g₁ g₂ k) + (-2 * w₁, 0) := by
          rw [hcnt, show k + (insCount g₀ g₁ g₂ k + 1) = (k + insCount g₀ g₁ g₂ k) + 1 by omega]
          have hw := s.waypoint_succ π ⟨k + insCount g₀ g₁ g₂ k, hlt⟩
          change s.waypoint π (k + insCount g₀ g₁ g₂ k + 1) = _ at hw
          rw [hw]
          congr 1
          have heq : (⟨k + insCount g₀ g₁ g₂ k, hlt⟩ : Fin (m + 3)) =
              ⟨g₁.val + insCount g₀ g₁ g₂ g₁.val, by
                have := insCount_le_three g₀ g₁ g₂ g₁.val; have := g₁.isLt; omega⟩ := by
            apply Fin.ext; have : g₁.val = k := congrArg Fin.val hi1.symm; simp [this]
          rw [heq, threeInsertPerm_apply_ins1 h01 h12, h1_val]
        rw [hwp_ins, hprev, hres_succ]
        have hg0 : g₀.val ≠ k := fun h ↦ hi0 (Fin.ext h.symm)
        have hg1 : g₁.val = k := congrArg Fin.val hi1.symm
        have hg2 : g₂.val ≠ k := fun h ↦ hni2 (Fin.ext h.symm)
        ext
        · simp only [Prod.fst_add, hg1, lt_self_iff_false, lt_add_iff_pos_right,
            Nat.zero_lt_one, ↓reduceIte, show (g₀.val < k + 1) ↔ (g₀.val < k) by omega,
            show (g₂.val < k + 1) ↔ (g₂.val < k) by omega]; ring
        · simp only [Prod.snd_add, add_zero]; ring
      · by_cases hi2 : i = g₂
        · have hcnt : insCount g₀ g₁ g₂ (k + 1) = insCount g₀ g₁ g₂ k + 1 := by
            change insCount g₀ g₁ g₂ (i.val + 1) = insCount g₀ g₁ g₂ i.val + 1
            rw [hsucc]; simp [hi2, h02.symm, h12.symm]
          have hlt : k + insCount g₀ g₁ g₂ k < m + 3 := by
            have := insCount_le_three g₀ g₁ g₂ k; omega
          have hwp_ins : s.waypoint π (k + insCount g₀ g₁ g₂ (k + 1)) =
              s.waypoint π (k + insCount g₀ g₁ g₂ k) + (-2 * w₂, 0) := by
            rw [hcnt, show k + (insCount g₀ g₁ g₂ k + 1) = (k + insCount g₀ g₁ g₂ k) + 1 by omega]
            have hw := s.waypoint_succ π ⟨k + insCount g₀ g₁ g₂ k, hlt⟩
            change s.waypoint π (k + insCount g₀ g₁ g₂ k + 1) = _ at hw
            rw [hw]
            congr 1
            have heq : (⟨k + insCount g₀ g₁ g₂ k, hlt⟩ : Fin (m + 3)) =
                ⟨g₂.val + insCount g₀ g₁ g₂ g₂.val, by
                  have := insCount_le_three g₀ g₁ g₂ g₂.val; have := g₂.isLt; omega⟩ := by
              apply Fin.ext; have : g₂.val = k := congrArg Fin.val hi2.symm; simp [this]
            rw [heq, threeInsertPerm_apply_ins2 h02 h12, h2_val]
          rw [hwp_ins, hprev, hres_succ]
          have hg0 : g₀.val ≠ k := fun h ↦ hi0 (Fin.ext h.symm)
          have hg1 : g₁.val ≠ k := fun h ↦ hi1 (Fin.ext h.symm)
          have hg2 : g₂.val = k := congrArg Fin.val hi2.symm
          ext
          · simp only [Prod.fst_add, hg2, lt_self_iff_false, lt_add_iff_pos_right,
              Nat.zero_lt_one, ↓reduceIte, show (g₀.val < k + 1) ↔ (g₀.val < k) by omega,
              show (g₁.val < k + 1) ↔ (g₁.val < k) by omega]; ring
          · simp; ring
        · have hcnt : insCount g₀ g₁ g₂ (k + 1) = insCount g₀ g₁ g₂ k := by
            change insCount g₀ g₁ g₂ (i.val + 1) = insCount g₀ g₁ g₂ i.val
            rw [hsucc]; simp [hi0, hi1, hi2]
          rw [hcnt, hprev, hres_succ]
          have hg0 : g₀.val ≠ k := fun h ↦ hi0 (Fin.ext h.symm)
          have hg1 : g₁.val ≠ k := fun h ↦ hi1 (Fin.ext h.symm)
          have hg2 : g₂.val ≠ k := fun h ↦ hi2 (Fin.ext h.symm)
          ext
          · simp only [Prod.fst_add, show (g₀.val < k + 1) ↔ (g₀.val < k) by omega,
              show (g₁.val < k + 1) ↔ (g₁.val < k) by omega,
              show (g₂.val < k + 1) ↔ (g₂.val < k) by omega]; ring
          · simp; ring

/-- Continuous walk formula on any residual step `[k, k + 1]`: for `t ∈ [k, k + 1]`, the
three-insertion walk at time `t + insCount g₀ g₁ g₂ (k + 1)` equals `residualWalk r t` shifted
left by the sum of `2 * w_j` for insertions at gaps `≤ k`. -/
lemma walk_threeInsert_on_step {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw_sum : w₀ + w₁ + w₂ = 1)
    {g₀ g₁ g₂ : Fin m} (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) (h12 : g₁ ≠ g₂)
    (k : Fin m) {t : ℝ} (ht0 : (k.val : ℝ) ≤ t) (ht1 : t ≤ (k.val : ℝ) + 1) :
    (threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum).walk
      (threeInsertPerm g₀ g₁ g₂) (t + (insCount g₀ g₁ g₂ (k.val + 1) : ℝ)) =
    residualWalk r t +
      (-(if g₀.val ≤ k.val then 2 * w₀ else 0) -
       (if g₁.val ≤ k.val then 2 * w₁ else 0) -
       (if g₂.val ≤ k.val then 2 * w₂ else 0), 0) := by
  let s := threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum
  let π := threeInsertPerm g₀ g₁ g₂
  let slot : Fin (m + 3) := ⟨k.val + insCount g₀ g₁ g₂ (k.val + 1), by
    have := insCount_le_three g₀ g₁ g₂ (k.val + 1); have := k.isLt; omega⟩
  have hslot_val : (slot.val : ℝ) = (k.val : ℝ) + (insCount g₀ g₁ g₂ (k.val + 1) : ℝ) := by
    dsimp [slot]; push_cast; ring
  have hwalk := s.walk_eq_on_Icc π slot (t := t + (insCount g₀ g₁ g₂ (k.val + 1) : ℝ))
    ⟨by rw [hslot_val]; linarith, by rw [hslot_val]; linarith⟩
  have hstep_eq : s.steps (π slot) = r k := by
    have h1 := threeInsertPerm_apply_step h01 h02 h12 k
    change s.steps (π ⟨k.val + insCount g₀ g₁ g₂ (k.val + 1), _⟩) = r k
    rw [h1]; simp [s, threeInsertStepList, k.isLt]
  have hwp_after : s.waypoint π slot.val =
      residualVert r k.val +
        (-(if g₀.val ≤ k.val then 2 * w₀ else 0) -
         (if g₁.val ≤ k.val then 2 * w₁ else 0) -
         (if g₂.val ≤ k.val then 2 * w₂ else 0), 0) := by
    have hnext := waypoint_threeInsert_before r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum
      h01 h02 h12 (k.val + 1) k.isLt
    have hsucc := s.waypoint_succ π slot
    have hidx : slot.val + 1 = k.val + 1 + insCount g₀ g₁ g₂ (k.val + 1) := by dsimp [slot]; omega
    rw [hidx] at hsucc
    rw [hnext, residualVert_succ r k, hstep_eq] at hsucc
    have hle0 : (g₀.val < k.val + 1) ↔ (g₀.val ≤ k.val) := by omega
    have hle1 : (g₁.val < k.val + 1) ↔ (g₁.val ≤ k.val) := by omega
    have hle2 : (g₂.val < k.val + 1) ↔ (g₂.val ≤ k.val) := by omega
    ext
    · have h := congrArg Prod.fst hsucc
      simp only [Prod.fst_add, hle0, hle1, hle2] at h ⊢; linarith
    · have h := congrArg Prod.snd hsucc
      simp only [Prod.snd_add, hle0, hle1, hle2] at h ⊢; linarith
  rw [hwalk, hwp_after, hstep_eq, residualWalk_eq_on_Icc r k ht0 ht1, hslot_val]
  have hsub : t + (insCount g₀ g₁ g₂ (k.val + 1) : ℝ) -
      ((k.val : ℝ) + (insCount g₀ g₁ g₂ (k.val + 1) : ℝ)) = t - (k.val : ℝ) := by ring
  rw [hsub]
  ext <;> simp; ring

/-- Continuous walk formula on an interval `[a, b] ⊆ [0, m]` that contains no insertion in `(a, b)`
(meaning every gap `g ∈ {g₀, g₁, g₂}` satisfies `g.val ≤ a` or `b ≤ g.val`), where `c` is the
constant number of insertions at gaps `≤ a`. -/
lemma walk_threeInsert_on_gapfree {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw_sum : w₀ + w₁ + w₂ = 1)
    {g₀ g₁ g₂ : Fin m} (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) (h12 : g₁ ≠ g₂)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbm : b ≤ (m : ℝ))
    (hg0 : (g₀.val : ℝ) ≤ a ∨ b ≤ (g₀.val : ℝ))
    (hg1 : (g₁.val : ℝ) ≤ a ∨ b ≤ (g₁.val : ℝ))
    (hg2 : (g₂.val : ℝ) ≤ a ∨ b ≤ (g₂.val : ℝ)) :
    let c : ℕ :=
      (if (g₀.val : ℝ) ≤ a then 1 else 0) +
      (if (g₁.val : ℝ) ≤ a then 1 else 0) +
      (if (g₂.val : ℝ) ≤ a then 1 else 0)
    let sh : ℝ :=
      (if (g₀.val : ℝ) ≤ a then 2 * w₀ else 0) +
      (if (g₁.val : ℝ) ≤ a then 2 * w₁ else 0) +
      (if (g₂.val : ℝ) ≤ a then 2 * w₂ else 0)
    ∀ t ∈ Set.Icc a b,
      (threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum).walk
        (threeInsertPerm g₀ g₁ g₂) (t + (c : ℝ)) =
      residualWalk r t + (-sh, 0) := by
  intro c sh t ht
  by_cases htb : t = b
  · subst htb
    let k : ℕ := Nat.ceil t - 1
    have hb_pos : 0 < t := lt_of_le_of_lt ha0 hab
    have hceil_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    have hceil_le : Nat.ceil t ≤ m := Nat.ceil_le.mpr hbm
    have hk_lt : k < m := by dsimp [k]; omega
    have hk_le_b : (k : ℝ) ≤ t := by
      have : (Nat.ceil t : ℝ) - 1 < t := by
        have := Nat.ceil_lt_add_one hb_pos.le; linarith
      have hcast : (k : ℝ) = (Nat.ceil t : ℝ) - 1 := by
        dsimp [k]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      linarith
    have hb_le_k1 : t ≤ (k : ℝ) + 1 := by
      have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
      have hcast : (k : ℝ) + 1 = (Nat.ceil t : ℝ) := by
        dsimp [k]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
      linarith
    have hk_lt_b : (k : ℝ) < t := by
      have := Nat.ceil_lt_add_one hb_pos.le
      have hcast : (k : ℝ) = (Nat.ceil t : ℝ) - 1 := by
        dsimp [k]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      linarith
    have hiff : ∀ g : Fin m, ((g.val : ℝ) ≤ a ∨ t ≤ (g.val : ℝ)) →
        (g.val ≤ k ↔ (g.val : ℝ) ≤ a) := fun g hg ↦ by
      rcases hg with hle | hge
      · constructor
        · intro _; exact hle
        · intro _
          have : (g.val : ℝ) < (k : ℝ) + 1 := by linarith
          have hnat : g.val < k + 1 := by exact_mod_cast this
          omega
      · constructor
        · intro hgk
          have : (g.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgk
          linarith
        · intro hga; linarith
    have hc_eq : insCount g₀ g₁ g₂ (k + 1) = c := by
      unfold insCount
      simp only [show ∀ x : ℕ, (x < k + 1) ↔ (x ≤ k) by intro x; omega,
        hiff g₀ hg0, hiff g₁ hg1, hiff g₂ hg2, c]
    have hstep := walk_threeInsert_on_step r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum
      h01 h02 h12 ⟨k, hk_lt⟩ hk_le_b hb_le_k1
    rw [hc_eq] at hstep
    rw [hstep]
    simp only [hiff g₀ hg0, hiff g₁ hg1, hiff g₂ hg2, sh]
    ext <;> simp; ring
  · have ht_lt_b : t < b := lt_of_le_of_ne ht.2 htb
    have ht_nonneg : 0 ≤ t := le_trans ha0 ht.1
    have ht_lt_m : t < (m : ℝ) := lt_of_lt_of_le ht_lt_b hbm
    let k : Fin m := ⟨Nat.floor t, (Nat.floor_lt ht_nonneg).mpr ht_lt_m⟩
    have hk_le_t : (k.val : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have ht_le_k1 : t ≤ (k.val : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have hiff : ∀ g : Fin m, ((g.val : ℝ) ≤ a ∨ b ≤ (g.val : ℝ)) →
        (g.val ≤ k.val ↔ (g.val : ℝ) ≤ a) := fun g hg ↦ by
      rcases hg with hle | hge
      · constructor
        · intro _; exact hle
        · intro _
          have : (g.val : ℝ) < (k.val : ℝ) + 1 := by linarith [ht.1, Nat.lt_floor_add_one t]
          have hnat : g.val < k.val + 1 := by exact_mod_cast this
          omega
      · constructor
        · intro hgk
          have : (g.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hgk
          linarith
        · intro hga; linarith
    have hc_eq : insCount g₀ g₁ g₂ (k.val + 1) = c := by
      unfold insCount
      simp only [show ∀ x : ℕ, (x < k.val + 1) ↔ (x ≤ k.val) by intro x; omega,
        hiff g₀ hg0, hiff g₁ hg1, hiff g₂ hg2, c]
    have hstep := walk_threeInsert_on_step r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum
      h01 h02 h12 k hk_le_t ht_le_k1
    rw [hc_eq] at hstep
    rw [hstep]
    simp only [hiff g₀ hg0, hiff g₁ hg1, hiff g₂ hg2, sh]
    ext <;> simp; ring

/-! ### Continuous Inverse Helper for 1D IVT Graph Crossing -/

/-- A continuous strictly increasing function `u : ℝ → ℝ` on a compact interval `[a, b]`
has a continuous inverse `φ : ℝ → ℝ` mapping `[u a, u b]` into `[a, b]`. -/
private lemma exists_continuousOn_inv_of_strictMonoOn {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn u (Set.Icc a b)) (hmono : StrictMonoOn u (Set.Icc a b)) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc (u a) (u b)) ∧
      (∀ y ∈ Set.Icc (u a) (u b), φ y ∈ Set.Icc a b ∧ u (φ y) = y) ∧
      (∀ y ∈ Set.Ioo (u a) (u b), φ y ∈ Set.Ioo a b) := by
  classical
  have hsurj : ∀ y ∈ Set.Icc (u a) (u b), ∃ t ∈ Set.Icc a b, u t = y := fun y hy ↦
    intermediate_value_Icc hab hcont hy
  let φ : ℝ → ℝ := fun y ↦ if hy : y ∈ Set.Icc (u a) (u b) then Classical.choose (hsurj y hy) else a
  have hφ_prop : ∀ y ∈ Set.Icc (u a) (u b), φ y ∈ Set.Icc a b ∧ u (φ y) = y := fun y hy ↦ by
    simp only [φ, hy, ↓reduceDIte]
    exact Classical.choose_spec (hsurj y hy)
  have hφ_Ioo : ∀ y ∈ Set.Ioo (u a) (u b), φ y ∈ Set.Ioo a b := fun y hy ↦ by
    have hp := hφ_prop y ⟨hy.1.le, hy.2.le⟩
    refine ⟨lt_of_le_of_ne hp.1.1 ?_, lt_of_le_of_ne hp.1.2 ?_⟩
    · intro hEq; have h := hp.2; rw [← hEq] at h; rw [← h] at hy; exact lt_irrefl _ hy.1
    · intro hEq; have h := hp.2; rw [hEq] at h; rw [← h] at hy; exact lt_irrefl _ hy.2
  have hφ_mono : StrictMonoOn φ (Set.Icc (u a) (u b)) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    by_contra hge; push Not at hge
    have hp1 := hφ_prop y₁ hy₁
    have hp2 := hφ_prop y₂ hy₂
    have hle : u (φ y₂) ≤ u (φ y₁) := hmono.monotoneOn hp2.1 hp1.1 hge
    rw [hp1.2, hp2.2] at hle
    linarith
  have hφ_cont : ContinuousOn φ (Set.Icc (u a) (u b)) := by
    rw [Metric.continuousOn_iff]
    intro y₀ hy₀ ε hε
    have hp0 := hφ_prop y₀ hy₀
    -- Left and right clamping points in `[a, b]` at distance `≤ ε / 2` from `φ y₀`.
    let tL : ℝ := max a (φ y₀ - ε / 2)
    let tR : ℝ := min b (φ y₀ + ε / 2)
    have htL_mem : tL ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hp0.1.2])⟩
    have htR_mem : tR ∈ Set.Icc a b := ⟨le_min (by linarith [hp0.1.1]) (by linarith [hp0.1.1]),
      min_le_left _ _⟩
    let δL : ℝ := if a < φ y₀ then y₀ - u tL else 1
    let δR : ℝ := if φ y₀ < b then u tR - y₀ else 1
    have hδL_pos : 0 < δL := by
      dsimp only [δL]; split_ifs with hlt
      · have htL_lt : tL < φ y₀ := max_lt hlt (by linarith)
        have := hmono htL_mem hp0.1 htL_lt
        rw [hp0.2] at this; linarith
      · exact zero_lt_one
    have hδR_pos : 0 < δR := by
      dsimp only [δR]; split_ifs with hlt
      · have h_lt_tR : φ y₀ < tR := lt_min hlt (by linarith)
        have := hmono hp0.1 htR_mem h_lt_tR
        rw [hp0.2] at this; linarith
      · exact zero_lt_one
    refine ⟨min δL δR, lt_min hδL_pos hδR_pos, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 : |y - y₀| < δL := lt_of_lt_of_le hdist (min_le_left _ _)
    have h2 : |y - y₀| < δR := lt_of_lt_of_le hdist (min_le_right _ _)
    have hp := hφ_prop y hy
    have hlo : φ y₀ - ε < φ y := by
      by_cases ha_lt : a < φ y₀
      · have hδL_eq : δL = y₀ - u tL := by simp [δL, ha_lt]
        rw [hδL_eq] at h1
        have hy_gt : u tL < y := by linarith [(abs_lt.mp h1).1]
        have hlt_φ : tL < φ y := by
          by_contra hge; push Not at hge
          have := hmono.monotoneOn hp.1 htL_mem hge
          rw [hp.2] at this; linarith
        have : φ y₀ - ε / 2 ≤ tL := le_max_right _ _
        linarith
      · have ha_eq : φ y₀ = a := le_antisymm (not_lt.mp ha_lt) hp0.1.1
        linarith [hp.1.1]
    have hhi : φ y < φ y₀ + ε := by
      by_cases hb_lt : φ y₀ < b
      · have hδR_eq : δR = u tR - y₀ := by simp [δR, hb_lt]
        rw [hδR_eq] at h2
        have hy_lt : y < u tR := by linarith [(abs_lt.mp h2).2]
        have hφ_lt : φ y < tR := by
          by_contra hge; push Not at hge
          have := hmono.monotoneOn htR_mem hp.1 hge
          rw [hp.2] at this; linarith
        have : tR ≤ φ y₀ + ε / 2 := min_le_right _ _
        linarith
      · have hb_eq : φ y₀ = b := le_antisymm hp0.1.2 (not_lt.mp hb_lt)
        linarith [hp.1.2]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨φ, hφ_cont, hφ_prop, hφ_Ioo⟩

/-! ### Standalone Geometric Exclusion Lemma (Order 1) -/

/-- **Standalone Geometric Exclusion (Order 1)**: for a residual chain `r : Fin m → Plane` with
`0 < (r i).1`, `∑ (r i).1 = 2`, `∑ (r i).2 = 0`, and injective gap heights, let `g_max, g_min, g₂`
be distinct nonzero gaps with `g_max.val < g_min.val`, `g_max` the global height maximum, `g_min`
the global height minimum, and `0 = gapHeight r 0 < gapHeight r g₂`. For any positive `x, y, z`
with `x + y + z = 1`, the CCW placement `(g_max ← x, 0 ← y, g₂ ← z)` and the CW placement
`(g_min ← y, 0 ← x, g₂ ← z)` cannot both be simple. -/
theorem not_both_isSimpleWalk_threeInsert_order1 {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (hinj : Function.Injective (gapHeight r))
    (g_max g_min g₂ : Fin m)
    (hmax0 : g_max ≠ 0) (hmin0 : g_min ≠ 0) (hg20 : g₂ ≠ 0)
    (hord : g_max.val < g_min.val) (hg2_max : g₂ ≠ g_max) (hg2_min : g₂ ≠ g_min)
    (hmax : ∀ g : Fin m, gapHeight r g ≤ gapHeight r g_max)
    (hmin : ∀ g : Fin m, gapHeight r g_min ≤ gapHeight r g)
    (hh2 : 0 < gapHeight r g₂)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxyz : x + y + z = 1) :
    ¬ ((threeInsertStepList r hr_u hr_sum_u hr_sum_v hx hy hz hxyz).IsSimpleWalk
          (threeInsertPerm g_max 0 g₂) ∧
       (threeInsertStepList r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)).IsSimpleWalk
          (threeInsertPerm g_min 0 g₂)) := by
  intro ⟨hsimpC, hsimpW⟩
  let g₁ : Fin m := 0
  have hmax_g1 : g_max ≠ g₁ := hmax0
  have hmin_g1 : g_min ≠ g₁ := hmin0
  have hg2_g1 : g₂ ≠ g₁ := hg20
  have hmax_min : g_max ≠ g_min := fun h ↦ by rw [h] at hord; exact lt_irrefl _ hord
  let sC := threeInsertStepList r hr_u hr_sum_u hr_sum_v hx hy hz hxyz
  let sW := threeInsertStepList r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)
  let πC := threeInsertPerm g_max g₁ g₂
  let πW := threeInsertPerm g_min g₁ g₂
  have hinjC : Set.InjOn (sC.walk πC) (Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ)) :=
    (sC.isSimpleWalk_iff_injOn_Ico (by omega) πC).mp hsimpC
  have hinjW : Set.InjOn (sW.walk πW) (Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ)) :=
    (sW.isSimpleWalk_iff_injOn_Ico (by omega) πW).mp hsimpW
  -- Basic height facts.
  have hg1_h : gapHeight r g₁ = 0 := by
    unfold gapHeight g₁; simp
  have hmax_gt_h2 : gapHeight r g₂ < gapHeight r g_max :=
    lt_of_le_of_ne (hmax g₂) (fun h ↦ hg2_max (hinj h))
  have hmax_pos : 0 < gapHeight r g_max := lt_trans hh2 hmax_gt_h2
  have hmin_neg : gapHeight r g_min < 0 := by
    rw [← hg1_h]; exact lt_of_le_of_ne (hmin g₁) (fun h ↦ hmin_g1 (hinj h))
  have hcontR : ContinuousOn (residualWalk r) (Set.Icc (0 : ℝ) (m : ℝ)) :=
    continuousOn_residualWalk_Icc r
  have hcontV : ContinuousOn (fun t ↦ (residualWalk r t).2) (Set.Icc (0 : ℝ) (m : ℝ)) :=
    continuous_snd.comp_continuousOn hcontR
  have hmonoU : StrictMonoOn (fun t ↦ (residualWalk r t).1) (Set.Icc (0 : ℝ) (m : ℝ)) :=
    residualWalk_u_strictMonoOn r hr_u
  have hR_zero : residualWalk r 0 = 0 := by
    rw [← Nat.cast_zero, residualWalk_nat r (Nat.zero_le _), residualVert_zero]
  have hR_m : residualWalk r (m : ℝ) = (2, 0) := by
    rw [residualWalk_nat r le_rfl, residualVert_self]
    ext
    · rw [Prod.fst_sum]; exact hr_sum_u
    · rw [Prod.snd_sum]; exact hr_sum_v
  -- Construct `t*` = first zero of `v` on `[g_max, g_min]`.
  let Z : Set ℝ := {t ∈ Set.Icc (g_max.val : ℝ) (g_min.val : ℝ) | (residualWalk r t).2 = 0}
  have hgmax_le_gmin : (g_max.val : ℝ) ≤ (g_min.val : ℝ) := by exact_mod_cast hord.le
  have hIcc_sub : Set.Icc (g_max.val : ℝ) (g_min.val : ℝ) ⊆ Set.Icc (0 : ℝ) (m : ℝ) :=
    Set.Icc_subset_Icc (Nat.cast_nonneg _) (by exact_mod_cast g_min.isLt.le)
  have hZ_ne : Z.Nonempty := by
    have hcontZ : ContinuousOn (fun t ↦ (residualWalk r t).2)
        (Set.Icc (g_max.val : ℝ) (g_min.val : ℝ)) := hcontV.mono hIcc_sub
    have h1 : (residualWalk r (g_min.val : ℝ)).2 ≤ 0 := by
      rw [residualWalk_nat r g_min.isLt.le, residualVert_snd_eq_gapHeight]; exact hmin_neg.le
    have h2 : 0 ≤ (residualWalk r (g_max.val : ℝ)).2 := by
      rw [residualWalk_nat r g_max.isLt.le, residualVert_snd_eq_gapHeight]; exact hmax_pos.le
    obtain ⟨t, ht, hvt⟩ := intermediate_value_Icc' hgmax_le_gmin hcontZ ⟨h1, h2⟩
    exact ⟨t, ht, hvt⟩
  have hZ_closed : IsClosed Z := by
    have hcontZ : ContinuousOn (fun t ↦ (residualWalk r t).2)
        (Set.Icc (g_max.val : ℝ) (g_min.val : ℝ)) := hcontV.mono hIcc_sub
    have hpre : Z = Set.Icc (g_max.val : ℝ) (g_min.val : ℝ) ∩
        (fun t ↦ (residualWalk r t).2) ⁻¹' {0} := rfl
    rw [hpre]
    exact hcontZ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZ_bdd : BddBelow Z := ⟨(g_max.val : ℝ), fun t ht ↦ ht.1.1⟩
  let tstar : ℝ := sInf Z
  have htstar_mem : tstar ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have htstar_v : (residualWalk r tstar).2 = 0 := htstar_mem.2
  have htstar_ge : (g_max.val : ℝ) ≤ tstar := htstar_mem.1.1
  have htstar_le : tstar ≤ (g_min.val : ℝ) := htstar_mem.1.2
  have htstar_ne_nat : ∀ k : Fin m, k ≠ 0 → tstar ≠ (k.val : ℝ) := fun k hk hEq ↦ by
    have hv := htstar_v
    rw [hEq, residualWalk_nat r k.isLt.le, residualVert_snd_eq_gapHeight] at hv
    exact hk (hinj (hv.trans hg1_h.symm))
  have hgmax_lt_tstar : (g_max.val : ℝ) < tstar :=
    lt_of_le_of_ne htstar_ge (htstar_ne_nat g_max hmax0).symm
  have htstar_lt_gmin : tstar < (g_min.val : ℝ) :=
    lt_of_le_of_ne htstar_le (htstar_ne_nat g_min hmin0)
  have htstar_ne_g2 : tstar ≠ (g₂.val : ℝ) := htstar_ne_nat g₂ hg20
  have htstar_pos : 0 < tstar := lt_of_le_of_lt (Nat.cast_nonneg _) hgmax_lt_tstar
  have htstar_lt_m : tstar < (m : ℝ) :=
    lt_of_lt_of_le htstar_lt_gmin (by exact_mod_cast g_min.isLt.le)
  have hv_pos_before : ∀ t ∈ Set.Ico (g_max.val : ℝ) tstar, 0 < (residualWalk r t).2 := by
    intro t ht
    by_contra hle; push Not at hle
    have hcont_t : ContinuousOn (fun s ↦ (residualWalk r s).2)
        (Set.Icc (g_max.val : ℝ) t) := hcontV.mono (Set.Icc_subset_Icc (Nat.cast_nonneg _)
          (le_trans ht.2.le htstar_lt_m.le))
    have hmax_v : 0 ≤ (residualWalk r (g_max.val : ℝ)).2 := by
      rw [residualWalk_nat r g_max.isLt.le, residualVert_snd_eq_gapHeight]; exact hmax_pos.le
    obtain ⟨s, hs, hvs⟩ := intermediate_value_Icc' ht.1 hcont_t ⟨hle, hmax_v⟩
    have hsZ : s ∈ Z := ⟨⟨hs.1, le_trans hs.2 (le_trans ht.2.le htstar_le)⟩, hvs⟩
    have hle_s : tstar ≤ s := csInf_le hZ_bdd hsZ
    linarith [hs.2, ht.2]
  -- Explicit formula for the horizontal segment `H₁` (at slot `0` in both `sC` and `sW`).
  have hH1C : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * y →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, sC.walk πC s = (u - 2 * y, 0) := fun u hu0 hu1 ↦ by
    let s : ℝ := (2 * y - u) / (2 * y)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
    have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    have hw := sC.walk_eq_on_Icc πC ⟨0, by omega⟩ ⟨by simpa using hs0, by simpa using hs1⟩
    have hslot0 : πC ⟨0, by omega⟩ = ⟨m + 1, by omega⟩ := by
      have h := threeInsertPerm_apply_ins1 (g₀ := g_max) (g₁ := g₁) (g₂ := g₂) hmax_g1 hg2_g1.symm
      have h0 : g₁.val + insCount g_max g₁ g₂ g₁.val = 0 := by simp [g₁, insCount]
      simpa [πC, h0] using h
    have hst : sC.steps ⟨m + 1, by omega⟩ = (-2 * y, 0) := by
      simp [sC, threeInsertStepList, show ¬ (m + 1 < m) by omega]
    rw [hw, sC.waypoint_zero, hslot0, hst]
    ext
    · simp only [Nat.cast_zero, sub_zero, zero_add, Prod.smul_fst, smul_eq_mul, s]
      field_simp [hy.ne']; ring
    · simp
  have hH1W : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * x →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, sW.walk πW s = (u - 2 * x, 0) := fun u hu0 hu1 ↦ by
    let s : ℝ := (2 * x - u) / (2 * x)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
    have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    have hw := sW.walk_eq_on_Icc πW ⟨0, by omega⟩ ⟨by simpa using hs0, by simpa using hs1⟩
    have hslot0 : πW ⟨0, by omega⟩ = ⟨m + 1, by omega⟩ := by
      have h := threeInsertPerm_apply_ins1 (g₀ := g_min) (g₁ := g₁) (g₂ := g₂) hmin_g1 hg2_g1.symm
      have h0 : g₁.val + insCount g_min g₁ g₂ g₁.val = 0 := by simp [g₁, insCount]
      simpa [πW, h0] using h
    have hst : sW.steps ⟨m + 1, by omega⟩ = (-2 * x, 0) := by
      simp [sW, threeInsertStepList, show ¬ (m + 1 < m) by omega]
    rw [hw, sW.waypoint_zero, hslot0, hst]
    ext
    · simp only [Nat.cast_zero, sub_zero, zero_add, Prod.smul_fst, smul_eq_mul, s]
      field_simp [hx.ne']; ring
    · simp
  -- Define shifted `u`-coordinates of `p* = residualWalk r tstar` (left endpoint of `H₁` at `0`).
  let uC : ℝ := (residualWalk r tstar).1 - 2 * x - (if (g₂.val : ℝ) < tstar then 2 * z else 0)
  let uW : ℝ := (residualWalk r tstar).1 - (if (g₂.val : ℝ) < tstar then 2 * z else 0)
  have huW_eq : uW = uC + 2 * x := by dsimp [uC, uW]; ring
  -- Split into Case 1 (`g₂ < t*`) and Case 2 (`t* < g₂`).
  rcases lt_or_gt_of_ne htstar_ne_g2.symm with hg2_lt | htstar_lt_g2
  · -- **Case 1**: `g₂.val < t*`.
    have huC_val : uC = (residualWalk r tstar).1 - 2 * x - 2 * z := by simp [uC, hg2_lt]
    have huW_val : uW = (residualWalk r tstar).1 - 2 * z := by simp [uW, hg2_lt]
    -- Claim A: `uC < 0`.
    have hClaimA : uC < 0 := by
      have hgap := walk_threeInsert_on_gapfree r hr_u hr_sum_u hr_sum_v hx hy hz hxyz
        hmax_g1 hg2_max.symm hg2_g1.symm htstar_pos.le htstar_lt_m le_rfl
        (Or.inl hgmax_lt_tstar.le) (Or.inl (by simpa [g₁] using htstar_pos.le)) (Or.inl hg2_lt.le)
      have hpt_tstar := hgap tstar ⟨le_rfl, htstar_lt_m.le⟩
      simp only [hgmax_lt_tstar.le, htstar_pos.le, hg2_lt.le, ↓reduceIte, g₁, Fin.val_zero,
        Nat.cast_zero] at hpt_tstar
      have huC_lt_2y : uC < 2 * y := by
        have hlt := hmonoU ⟨htstar_pos.le, htstar_lt_m.le⟩ ⟨Nat.cast_nonneg _, le_rfl⟩ htstar_lt_m
        dsimp only at hlt; rw [hR_m] at hlt
        simp only at hlt
        linarith [huC_val, hxyz]
      by_contra hge; push Not at hge
      obtain ⟨s, hs, hwalk_s⟩ := hH1C uC hge huC_lt_2y.le
      have hpt_eq : sC.walk πC (tstar + (3 : ℝ)) = (uC - 2 * y, 0) := by
        have h3 : (((1 + 1 + 1 : ℕ) : ℝ)) = 3 := by norm_num
        rw [h3] at hpt_tstar
        rw [hpt_tstar]
        ext
        · simp [huC_val]; ring
        · simp [htstar_v]
      have hts_mem : tstar + (3 : ℝ) ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
        refine ⟨by linarith, ?_⟩; push_cast; linarith
      have hs_mem : s ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
        refine ⟨hs.1, ?_⟩; push_cast; linarith [hs.2]
      have heq := hinjC hs_mem hts_mem (hwalk_s.trans hpt_eq.symm)
      linarith [hs.2]
    -- Claim B: `uW > 2 * x`.
    have hClaimB : 2 * x < uW := by
      -- First rule out `0 ≤ uW ≤ 2 * x` using `H₁^CW`.
      have hnot_in_H1 : ¬ (0 ≤ uW ∧ uW ≤ 2 * x) := by
        rintro ⟨h0, h1⟩
        have hgap := walk_threeInsert_on_gapfree r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)
          hmin_g1 hg2_min.symm hg2_g1.symm (Nat.cast_nonneg _) hg2_lt htstar_lt_m.le
          (Or.inr htstar_lt_gmin.le) (Or.inl (by simp [g₁])) (Or.inl le_rfl)
        have hpt := hgap tstar ⟨hg2_lt.le, le_rfl⟩
        have hmin_not : ¬ (g_min.val : ℝ) ≤ (g₂.val : ℝ) := by linarith
        simp only [hmin_not, Nat.cast_nonneg, le_rfl, ↓reduceIte, g₁, Fin.val_zero,
          Nat.cast_zero] at hpt
        have hpt_eq : sW.walk πW (tstar + (2 : ℝ)) = (uW - 2 * x, 0) := by
          have h2 : (((0 + 1 + 1 : ℕ) : ℝ)) = 2 := by norm_num
          rw [h2] at hpt
          rw [hpt]
          ext
          · simp [huW_val]; ring
          · simp [htstar_v]
        obtain ⟨s, hs, hwalk_s⟩ := hH1W uW h0 h1
        have hts_mem : tstar + (2 : ℝ) ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨by linarith, ?_⟩; push_cast; linarith
        have hs_mem : s ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨hs.1, ?_⟩; push_cast; linarith [hs.2]
        have heq := hinjW hs_mem hts_mem (hwalk_s.trans hpt_eq.symm)
        linarith [hs.2]
      by_contra hle; push Not at hle
      have huW_neg : uW < 0 := by
        by_contra h0; push Not at h0; exact hnot_in_H1 ⟨h0, hle⟩
      -- Explicit formula for `H₂^CW` at slot `g₂.val + 1` in `sW`.
      let W₁ : ℝ := (residualWalk r (g₂.val : ℝ)).1
      have hW1_pos : 0 < W₁ := by
        have h := hmonoU ⟨le_rfl, Nat.cast_nonneg _⟩
          ⟨Nat.cast_nonneg _, by exact_mod_cast g₂.isLt.le⟩
          (by exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ hg20 (Fin.ext h)))
        dsimp only at h; rw [hR_zero] at h; simpa [W₁] using h
      have hW1_sub_lt : W₁ - 2 * z < uW := by
        have h := hmonoU ⟨Nat.cast_nonneg _, by exact_mod_cast g₂.isLt.le⟩
          ⟨htstar_pos.le, htstar_lt_m.le⟩ hg2_lt
        linarith [huW_val]
      have hH2W : ∀ u : ℝ, W₁ - 2 * z < u → u < W₁ →
          ∃ s ∈ Set.Ioo ((g₂.val : ℝ) + 1) ((g₂.val : ℝ) + 2),
            sW.walk πW s = (u - 2 * x, gapHeight r g₂) := fun u hu0 hu1 ↦ by
        let slot2 : Fin (m + 3) := ⟨g₂.val + insCount g_min g₁ g₂ g₂.val, by
          have := insCount_le_three g_min g₁ g₂ g₂.val; have := g₂.isLt; omega⟩
        have hcnt2 : insCount g_min g₁ g₂ g₂.val = 1 := by
          unfold insCount
          have hmin_nlt : ¬ g_min.val < g₂.val := by
            have : (g₂.val : ℝ) < (g_min.val : ℝ) := lt_trans hg2_lt htstar_lt_gmin
            have hnat : g₂.val < g_min.val := by exact_mod_cast this
            omega
          have hg1_lt : g₁.val < g₂.val := Nat.pos_of_ne_zero (fun h ↦ hg20 (Fin.ext h))
          simp [hmin_nlt, hg1_lt]
        have hslot2_val : slot2.val = g₂.val + 1 := by dsimp [slot2]; rw [hcnt2]
        let s : ℝ := (g₂.val : ℝ) + 1 + (W₁ - u) / (2 * z)
        have hfrac0 : 0 < (W₁ - u) / (2 * z) := div_pos (by linarith) (by positivity)
        have hfrac1 : (W₁ - u) / (2 * z) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        refine ⟨s, ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, ?_⟩
        have hw := sW.walk_eq_on_Icc πW slot2 (t := s)
          ⟨by rw [hslot2_val]; push_cast; dsimp [s]; linarith,
           by rw [hslot2_val]; push_cast; dsimp [s]; linarith⟩
        have hperm2 : πW slot2 = ⟨m + 2, by omega⟩ :=
          threeInsertPerm_apply_ins2 (g₀ := g_min) (g₁ := g₁) (g₂ := g₂) hg2_min.symm hg2_g1.symm
        have hst2 : sW.steps ⟨m + 2, by omega⟩ = (-2 * z, 0) := by
          simp [sW, threeInsertStepList, show ¬ (m + 2 < m) by omega]
        have hwp2 := waypoint_threeInsert_before r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)
          hmin_g1 hg2_min.symm hg2_g1.symm g₂.val g₂.isLt.le
        have hmin_nlt : ¬ g_min.val < g₂.val := by
          have : (g₂.val : ℝ) < (g_min.val : ℝ) := lt_trans hg2_lt htstar_lt_gmin
          have hnat : g₂.val < g_min.val := by exact_mod_cast this
          omega
        have hg1_lt : g₁.val < g₂.val := Nat.pos_of_ne_zero (fun h ↦ hg20 (Fin.ext h))
        simp only [hmin_nlt, hg1_lt, lt_self_iff_false, ↓reduceIte] at hwp2
        rw [hw, hperm2, hst2]
        change sW.waypoint πW (g₂.val + insCount g_min g₁ g₂ g₂.val) + _ = _
        rw [hwp2, hslot2_val]
        have hW1_eq : (residualVert r g₂.val).1 = W₁ := by
          dsimp [W₁]; rw [residualWalk_nat r g₂.isLt.le]
        have hv2_eq : (residualVert r g₂.val).2 = gapHeight r g₂ :=
          residualVert_snd_eq_gapHeight r g₂
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hW1_eq, Nat.cast_add,
            Nat.cast_one, s]
          field_simp [hz.ne']; ring
        · simp [hv2_eq]
      -- Subcases on whether `g_max < g₂` or `g₂ < g_max`.
      rcases lt_or_gt_of_ne (fun h : g_max.val = g₂.val ↦ hg2_max (Fin.ext h.symm)) with
        hmax_lt_g2 | hg2_lt_max
      · -- Subcase 1a: `g_max < g₂`. IVT on `[0, g_max]` gives `q ∈ (0, g_max)` with `v(q) = h₂`.
        have hcont_q : ContinuousOn (fun t ↦ (residualWalk r t).2)
            (Set.Icc (0 : ℝ) (g_max.val : ℝ)) :=
          hcontV.mono (Set.Icc_subset_Icc le_rfl (by exact_mod_cast g_max.isLt.le))
        have h0_v : (residualWalk r 0).2 ≤ gapHeight r g₂ := by rw [hR_zero]; exact hh2.le
        have hmax_v : gapHeight r g₂ ≤ (residualWalk r (g_max.val : ℝ)).2 := by
          rw [residualWalk_nat r g_max.isLt.le, residualVert_snd_eq_gapHeight]
          exact hmax_gt_h2.le
        obtain ⟨q, hq, hqv⟩ := intermediate_value_Icc (Nat.cast_nonneg _) hcont_q ⟨h0_v, hmax_v⟩
        have hq_pos : 0 < q := lt_of_le_of_ne hq.1 (fun h ↦ by
          dsimp only at hqv; rw [← h, hR_zero] at hqv; simp at hqv; linarith)
        have hq_lt_g2 : q < (g₂.val : ℝ) := lt_of_le_of_lt hq.2 (by exact_mod_cast hmax_lt_g2)
        have hq_u_pos : 0 < (residualWalk r q).1 := by
          have h := hmonoU ⟨le_rfl, Nat.cast_nonneg _⟩
            ⟨hq.1, le_trans hq.2 (by exact_mod_cast g_max.isLt.le)⟩ hq_pos
          dsimp only at h; rw [hR_zero] at h; simpa using h
        have hq_u_lt : (residualWalk r q).1 < W₁ :=
          hmonoU ⟨hq.1, le_trans hq.2 (by exact_mod_cast g_max.isLt.le)⟩
            ⟨Nat.cast_nonneg _, by exact_mod_cast g₂.isLt.le⟩ hq_lt_g2
        obtain ⟨s, hs, hwalk_s⟩ := hH2W (residualWalk r q).1 (by linarith) hq_u_lt
        have hgap1 := walk_threeInsert_on_gapfree r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)
          hmin_g1 hg2_min.symm hg2_g1.symm le_rfl
          (by exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ hg20 (Fin.ext h)))
          (by exact_mod_cast g₂.isLt.le)
          (Or.inr (by exact_mod_cast (show g₂.val ≤ g_min.val by
            have : (g₂.val : ℝ) < (g_min.val : ℝ) := lt_trans hg2_lt htstar_lt_gmin
            have hnat : g₂.val < g_min.val := by exact_mod_cast this
            omega)))
          (Or.inl (by simp [g₁])) (Or.inr le_rfl)
        have hpt_q := hgap1 q ⟨hq.1, hq_lt_g2.le⟩
        have hmin_not0 : ¬ (g_min.val : ℝ) ≤ 0 := by
          have : 0 < g_min.val := Nat.pos_of_ne_zero (fun h ↦ hmin0 (Fin.ext h))
          have : (0 : ℝ) < (g_min.val : ℝ) := by exact_mod_cast this
          linarith
        have hg2_not0 : ¬ (g₂.val : ℝ) ≤ 0 := by
          have : 0 < g₂.val := Nat.pos_of_ne_zero (fun h ↦ hg20 (Fin.ext h))
          have : (0 : ℝ) < (g₂.val : ℝ) := by exact_mod_cast this
          linarith
        simp only [hmin_not0, hg2_not0, g₁, Fin.val_zero, Nat.cast_zero, le_rfl,
          ↓reduceIte] at hpt_q
        have hq1_eq : sW.walk πW (q + 1) = ((residualWalk r q).1 - 2 * x, gapHeight r g₂) := by
          have h1 : (((0 + 1 + 0 : ℕ) : ℝ)) = 1 := by norm_num
          rw [h1] at hpt_q; rw [hpt_q]
          ext
          · simp; ring
          · simp [hqv]
        have hq1_mem : q + 1 ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨by linarith, ?_⟩; push_cast
          linarith [g₂.isLt, show (g₂.val : ℝ) < (m : ℝ) from by
            exact_mod_cast g₂.isLt]
        have hs_mem : s ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨by linarith [hs.1], ?_⟩; push_cast
          linarith [hs.2, show (g₂.val : ℝ) + 1 ≤ (m : ℝ) from by exact_mod_cast g₂.isLt]
        have heq := hinjW hq1_mem hs_mem (hq1_eq.trans hwalk_s.symm)
        linarith [hs.1]
      · -- Subcase 1b: `g₂ < g_max`. IVT on `[g_max, t*]` gives `q ∈ (g_max, t*)` with `v(q) = h₂`.
        have hcont_q : ContinuousOn (fun t ↦ (residualWalk r t).2)
            (Set.Icc (g_max.val : ℝ) tstar) :=
          hcontV.mono (Set.Icc_subset_Icc (Nat.cast_nonneg _) htstar_lt_m.le)
        have htstar_le_h2 : (residualWalk r tstar).2 ≤ gapHeight r g₂ := by
          rw [htstar_v]; exact hh2.le
        have hmax_ge_h2 : gapHeight r g₂ ≤ (residualWalk r (g_max.val : ℝ)).2 := by
          rw [residualWalk_nat r g_max.isLt.le, residualVert_snd_eq_gapHeight]
          exact hmax_gt_h2.le
        obtain ⟨q, hq, hqv⟩ :=
          intermediate_value_Icc' hgmax_lt_tstar.le hcont_q ⟨htstar_le_h2, hmax_ge_h2⟩
        have hg2_lt_q : (g₂.val : ℝ) < q := lt_of_lt_of_le (by exact_mod_cast hg2_lt_max) hq.1
        have hq_lt_tstar : q < tstar := lt_of_le_of_ne hq.2 (fun h ↦ by
          dsimp only at hqv; rw [h, htstar_v] at hqv; linarith)
        have hu_gt : W₁ - 2 * z < (residualWalk r q).1 - 2 * z := by
          have h := hmonoU ⟨Nat.cast_nonneg _, by exact_mod_cast g₂.isLt.le⟩
            ⟨le_trans (Nat.cast_nonneg _) hq.1, le_trans hq.2 htstar_lt_m.le⟩ hg2_lt_q
          linarith
        have hu_lt : (residualWalk r q).1 - 2 * z < uW := by
          have h := hmonoU ⟨le_trans (Nat.cast_nonneg _) hq.1, le_trans hq.2 htstar_lt_m.le⟩
            ⟨htstar_pos.le, htstar_lt_m.le⟩ hq_lt_tstar
          linarith [huW_val]
        obtain ⟨s, hs, hwalk_s⟩ := hH2W ((residualWalk r q).1 - 2 * z) hu_gt (by linarith)
        have hgap2 := walk_threeInsert_on_gapfree r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)
          hmin_g1 hg2_min.symm hg2_g1.symm (Nat.cast_nonneg _) hg2_lt htstar_lt_m.le
          (Or.inr htstar_lt_gmin.le) (Or.inl (by simp [g₁])) (Or.inl le_rfl)
        have hpt_q := hgap2 q ⟨hg2_lt_q.le, hq.2⟩
        have hmin_not : ¬ (g_min.val : ℝ) ≤ (g₂.val : ℝ) := by linarith
        simp only [hmin_not, Nat.cast_nonneg, le_rfl, ↓reduceIte, g₁, Fin.val_zero,
          Nat.cast_zero] at hpt_q
        have hq2_eq : sW.walk πW (q + 2) =
            ((residualWalk r q).1 - 2 * z - 2 * x, gapHeight r g₂) := by
          have h2 : (((0 + 1 + 1 : ℕ) : ℝ)) = 2 := by norm_num
          rw [h2] at hpt_q; rw [hpt_q]
          ext
          · simp; ring
          · simp [hqv]
        have hq2_mem : q + 2 ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨by linarith [hq.1], ?_⟩; push_cast; linarith
        have hs_mem : s ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨by linarith [hs.1], ?_⟩; push_cast
          linarith [hs.2, show (g₂.val : ℝ) + 1 ≤ (m : ℝ) from by exact_mod_cast g₂.isLt]
        have heq := hinjW hq2_mem hs_mem (hq2_eq.trans hwalk_s.symm)
        linarith [hs.2]
    linarith [huW_eq]
  · -- **Case 2**: `t* < g₂.val`.
    have hg2_nlt : ¬ (g₂.val : ℝ) < tstar := not_lt.mpr htstar_lt_g2.le
    have huC_val : uC = (residualWalk r tstar).1 - 2 * x := by simp [uC, hg2_nlt]
    have huW_val : uW = (residualWalk r tstar).1 := by simp [uW, hg2_nlt]
    -- Claim B: `uW > 2 * x`.
    have hClaimB : 2 * x < uW := by
      have hgap := walk_threeInsert_on_gapfree r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)
        hmin_g1 hg2_min.symm hg2_g1.symm le_rfl htstar_pos htstar_lt_m.le
        (Or.inr htstar_lt_gmin.le) (Or.inl (by simp [g₁])) (Or.inr htstar_lt_g2.le)
      have hpt := hgap tstar ⟨htstar_pos.le, le_rfl⟩
      have hmin_not0 : ¬ (g_min.val : ℝ) ≤ 0 := by
        have : 0 < g_min.val := Nat.pos_of_ne_zero (fun h ↦ hmin0 (Fin.ext h))
        have : (0 : ℝ) < (g_min.val : ℝ) := by exact_mod_cast this
        linarith
      have hg2_not0 : ¬ (g₂.val : ℝ) ≤ 0 := by
        have : 0 < g₂.val := Nat.pos_of_ne_zero (fun h ↦ hg20 (Fin.ext h))
        have : (0 : ℝ) < (g₂.val : ℝ) := by exact_mod_cast this
        linarith
      simp only [hmin_not0, hg2_not0, g₁, Fin.val_zero, Nat.cast_zero, le_rfl, ↓reduceIte] at hpt
      have hpt_eq : sW.walk πW (tstar + 1) = (uW - 2 * x, 0) := by
        have h1 : (((0 + 1 + 0 : ℕ) : ℝ)) = 1 := by norm_num
        rw [h1] at hpt; rw [hpt]
        ext
        · simp [huW_val]; ring
        · simp [htstar_v]
      have huW_pos : 0 < uW := by
        have h := hmonoU ⟨le_rfl, Nat.cast_nonneg _⟩ ⟨htstar_pos.le, htstar_lt_m.le⟩ htstar_pos
        dsimp only at h; rw [hR_zero] at h; simpa [huW_val] using h
      by_contra hle; push Not at hle
      obtain ⟨s, hs, hwalk_s⟩ := hH1W uW huW_pos.le hle
      have hts_mem : tstar + 1 ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
        refine ⟨by linarith, ?_⟩; push_cast; linarith
      have hs_mem : s ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
        refine ⟨hs.1, ?_⟩; push_cast; linarith [hs.2]
      have heq := hinjW hs_mem hts_mem (hwalk_s.trans hpt_eq.symm)
      linarith [hs.2]
    -- Claim A: `uC < 0`.
    have hClaimA : uC < 0 := by
      have hgmax_lt_g2 : (g_max.val : ℝ) < (g₂.val : ℝ) := lt_trans hgmax_lt_tstar htstar_lt_g2
      have hgap_mid := walk_threeInsert_on_gapfree r hr_u hr_sum_u hr_sum_v hx hy hz hxyz
        hmax_g1 hg2_max.symm hg2_g1.symm (Nat.cast_nonneg _) hgmax_lt_g2
        (by exact_mod_cast g₂.isLt.le)
        (Or.inl le_rfl) (Or.inl (by simp [g₁])) (Or.inr le_rfl)
      have hg2_not_max : ¬ (g₂.val : ℝ) ≤ (g_max.val : ℝ) := by linarith
      have hmid_eq : ∀ t ∈ Set.Icc (g_max.val : ℝ) (g₂.val : ℝ),
          sC.walk πC (t + 2) = ((residualWalk r t).1 - 2 * x - 2 * y, (residualWalk r t).2) := by
        intro t ht
        have hpt := hgap_mid t ht
        simp only [le_rfl, Nat.cast_nonneg, hg2_not_max, ↓reduceIte, g₁, Fin.val_zero,
          Nat.cast_zero] at hpt
        have h2 : (((1 + 1 + 0 : ℕ) : ℝ)) = 2 := by norm_num
        rw [h2] at hpt; rw [hpt]
        ext <;> simp; ring
      -- First rule out `0 ≤ uC ≤ 2 * y` using `H₁^CCW`.
      have hnot_in_H1 : ¬ (0 ≤ uC ∧ uC ≤ 2 * y) := by
        rintro ⟨h0, h1⟩
        have hpt := hmid_eq tstar ⟨hgmax_lt_tstar.le, htstar_lt_g2.le⟩
        rw [htstar_v] at hpt
        obtain ⟨s, hs, hwalk_s⟩ := hH1C uC h0 h1
        have hts_mem : tstar + 2 ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨by linarith, ?_⟩; push_cast; linarith
        have hs_mem : s ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨hs.1, ?_⟩; push_cast; linarith [hs.2]
        have heq := hinjC hs_mem hts_mem (hwalk_s.trans (by simpa [huC_val] using hpt.symm))
        linarith [hs.2]
      by_contra hge; push Not at hge
      have huC_gt_2y : 2 * y < uC := by
        by_contra hle; push Not at hle; exact hnot_in_H1 ⟨hge, hle⟩
      -- Explicit formula for `H₂^CCW` at slot `g₂.val + 2` in `sC`.
      let u₂ : ℝ := (residualWalk r (g₂.val : ℝ)).1 - 2 * x
      have huC_lt_u2 : uC < u₂ := by
        have h := hmonoU ⟨htstar_pos.le, htstar_lt_m.le⟩
          ⟨Nat.cast_nonneg _, by exact_mod_cast g₂.isLt.le⟩ htstar_lt_g2
        linarith [huC_val]
      have hH2C : ∀ u : ℝ, u₂ - 2 * z ≤ u → u ≤ u₂ →
          ∃ s ∈ Set.Icc ((g₂.val : ℝ) + 2) ((g₂.val : ℝ) + 3),
            sC.walk πC s = (u - 2 * y, gapHeight r g₂) := fun u hu0 hu1 ↦ by
        let slot2 : Fin (m + 3) := ⟨g₂.val + insCount g_max g₁ g₂ g₂.val, by
          have := insCount_le_three g_max g₁ g₂ g₂.val; have := g₂.isLt; omega⟩
        have hmax_lt2 : g_max.val < g₂.val := by exact_mod_cast hgmax_lt_g2
        have hg1_lt2 : g₁.val < g₂.val := Nat.pos_of_ne_zero (fun h ↦ hg20 (Fin.ext h))
        have hcnt2 : insCount g_max g₁ g₂ g₂.val = 2 := by
          unfold insCount; simp [hmax_lt2, hg1_lt2]
        have hslot2_val : slot2.val = g₂.val + 2 := by dsimp [slot2]; rw [hcnt2]
        let s : ℝ := (g₂.val : ℝ) + 2 + (u₂ - u) / (2 * z)
        have hfrac0 : 0 ≤ (u₂ - u) / (2 * z) := div_nonneg (by linarith) (by positivity)
        have hfrac1 : (u₂ - u) / (2 * z) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        refine ⟨s, ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, ?_⟩
        have hw := sC.walk_eq_on_Icc πC slot2 (t := s)
          ⟨by rw [hslot2_val]; push_cast; dsimp [s]; linarith,
           by rw [hslot2_val]; push_cast; dsimp [s]; linarith⟩
        have hperm2 : πC slot2 = ⟨m + 2, by omega⟩ :=
          threeInsertPerm_apply_ins2 (g₀ := g_max) (g₁ := g₁) (g₂ := g₂) hg2_max.symm hg2_g1.symm
        have hst2 : sC.steps ⟨m + 2, by omega⟩ = (-2 * z, 0) := by
          simp [sC, threeInsertStepList, show ¬ (m + 2 < m) by omega]
        have hwp2 := waypoint_threeInsert_before r hr_u hr_sum_u hr_sum_v hx hy hz hxyz
          hmax_g1 hg2_max.symm hg2_g1.symm g₂.val g₂.isLt.le
        simp only [hmax_lt2, hg1_lt2, lt_self_iff_false, ↓reduceIte] at hwp2
        rw [hw, hperm2, hst2]
        change sC.waypoint πC (g₂.val + insCount g_max g₁ g₂ g₂.val) + _ = _
        rw [hwp2, hslot2_val]
        have hu2_eq : (residualVert r g₂.val).1 = u₂ + 2 * x := by
          dsimp [u₂]; rw [residualWalk_nat r g₂.isLt.le]; ring
        have hv2_eq : (residualVert r g₂.val).2 = gapHeight r g₂ :=
          residualVert_snd_eq_gapHeight r g₂
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hu2_eq, Nat.cast_add,
            Nat.cast_ofNat, s]
          field_simp [hz.ne']; ring
        · simp [hv2_eq]
      -- Define `s₂` = last time on `[g_max, t*]` where `v = h₂`.
      let S2 : Set ℝ := {t ∈ Set.Icc (g_max.val : ℝ) tstar | (residualWalk r t).2 = gapHeight r g₂}
      have hS2_ne : S2.Nonempty := by
        have hcont_s : ContinuousOn (fun t ↦ (residualWalk r t).2)
            (Set.Icc (g_max.val : ℝ) tstar) :=
          hcontV.mono (Set.Icc_subset_Icc (Nat.cast_nonneg _) htstar_lt_m.le)
        have h1 : (residualWalk r tstar).2 ≤ gapHeight r g₂ := by rw [htstar_v]; exact hh2.le
        have h2 : gapHeight r g₂ ≤ (residualWalk r (g_max.val : ℝ)).2 := by
          rw [residualWalk_nat r g_max.isLt.le, residualVert_snd_eq_gapHeight]; exact hmax_gt_h2.le
        obtain ⟨t, ht, hvt⟩ := intermediate_value_Icc' hgmax_lt_tstar.le hcont_s ⟨h1, h2⟩
        exact ⟨t, ht, hvt⟩
      have hS2_closed : IsClosed S2 := by
        have hcont_s : ContinuousOn (fun t ↦ (residualWalk r t).2)
            (Set.Icc (g_max.val : ℝ) tstar) :=
          hcontV.mono (Set.Icc_subset_Icc (Nat.cast_nonneg _) htstar_lt_m.le)
        exact hcont_s.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hS2_bdd : BddAbove S2 := ⟨tstar, fun t ht ↦ ht.1.2⟩
      let s₂ : ℝ := sSup S2
      have hs2_mem : s₂ ∈ S2 := hS2_closed.csSup_mem hS2_ne hS2_bdd
      have hs2_v : (residualWalk r s₂).2 = gapHeight r g₂ := hs2_mem.2
      have hs2_ge : (g_max.val : ℝ) ≤ s₂ := hs2_mem.1.1
      have hs2_lt_tstar : s₂ < tstar := lt_of_le_of_ne hs2_mem.1.2 (fun h ↦ by
        rw [h, htstar_v] at hs2_v; linarith)
      have hv_lt_h2_after_s2 : ∀ t ∈ Set.Ioo s₂ tstar, (residualWalk r t).2 < gapHeight r g₂ := by
        intro t ht
        by_contra hge; push Not at hge
        have hcont_t : ContinuousOn (fun s ↦ (residualWalk r s).2) (Set.Icc t tstar) :=
          hcontV.mono (Set.Icc_subset_Icc (le_trans (Nat.cast_nonneg _) (le_trans hs2_ge ht.1.le))
            htstar_lt_m.le)
        have h1 : (residualWalk r tstar).2 ≤ gapHeight r g₂ := by rw [htstar_v]; exact hh2.le
        obtain ⟨s, hs, hvs⟩ := intermediate_value_Icc' ht.2.le hcont_t ⟨h1, hge⟩
        have hsS2 : s ∈ S2 := ⟨⟨le_trans hs2_ge (le_trans ht.1.le hs.1), hs.2⟩, hvs⟩
        have hle := le_csSup hS2_bdd hsS2
        linarith [ht.1, hs.1]
      -- Show `(residualWalk r s₂).1 - 2 * x < u₂ - 2 * z`.
      have hs2_u_lt : (residualWalk r s₂).1 - 2 * x < u₂ - 2 * z := by
        have hs2_u_lt_u2 : (residualWalk r s₂).1 - 2 * x < u₂ := by
          have h := hmonoU
            ⟨le_trans (Nat.cast_nonneg _) hs2_ge, le_trans hs2_lt_tstar.le htstar_lt_m.le⟩
            ⟨Nat.cast_nonneg _, by exact_mod_cast g₂.isLt.le⟩ (lt_trans hs2_lt_tstar htstar_lt_g2)
          linarith
        by_contra hge; push Not at hge
        obtain ⟨s, hs, hwalk_s⟩ := hH2C ((residualWalk r s₂).1 - 2 * x) hge hs2_u_lt_u2.le
        have hpt_s2 := hmid_eq s₂ ⟨hs2_ge, (lt_trans hs2_lt_tstar htstar_lt_g2).le⟩
        rw [hs2_v] at hpt_s2
        have hs2_mem_Ico : s₂ + 2 ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) g_max.val], ?_⟩
          push_cast; linarith [hs2_lt_tstar, htstar_lt_m]
        have hs_mem_Ico : s ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
          refine ⟨by linarith [hs.1], ?_⟩
          have hs_lt_m3 : s < ((m + 3 : ℕ) : ℝ) := by
            by_cases htop : s = (g₂.val : ℝ) + 3
            · have : g₂.val + 1 ≤ m := g₂.isLt
              -- `s = g₂ + 3` would mean `u = u₂ - 2z`, wait: could `g₂ + 3 = m + 3`? No, `g₂ < m`!
              have hlt : (g₂.val : ℝ) < (m : ℝ) := by exact_mod_cast g₂.isLt
              push_cast; linarith
            · have hlt : (g₂.val : ℝ) < (m : ℝ) := by exact_mod_cast g₂.isLt
              push_cast; linarith [hs.2]
          exact hs_lt_m3
        have heq := hinjC hs2_mem_Ico hs_mem_Ico (hpt_s2.trans hwalk_s.symm)
        linarith [hs.1, hs2_lt_tstar, htstar_lt_g2]
      -- Define `t₂` = last `h₂`-crossing on `[g₂, m]`, `t₁` = first `0`-crossing on `[t₂, m]`.
      have hg2_lt_m : (g₂.val : ℝ) < (m : ℝ) := by exact_mod_cast g₂.isLt
      let T2 : Set ℝ := {t ∈ Set.Icc (g₂.val : ℝ) (m : ℝ) | (residualWalk r t).2 = gapHeight r g₂}
      have hT2_ne : T2.Nonempty := ⟨(g₂.val : ℝ), ⟨le_rfl, hg2_lt_m.le⟩, by
        rw [residualWalk_nat r g₂.isLt.le, residualVert_snd_eq_gapHeight]⟩
      have hT2_closed : IsClosed T2 :=
        (hcontV.mono (Set.Icc_subset_Icc (Nat.cast_nonneg _) le_rfl)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hT2_bdd : BddAbove T2 := ⟨(m : ℝ), fun t ht ↦ ht.1.2⟩
      let t₂ : ℝ := sSup T2
      have ht2_mem : t₂ ∈ T2 := hT2_closed.csSup_mem hT2_ne hT2_bdd
      have ht2_v : (residualWalk r t₂).2 = gapHeight r g₂ := ht2_mem.2
      have ht2_ge : (g₂.val : ℝ) ≤ t₂ := ht2_mem.1.1
      have ht2_lt_m : t₂ < (m : ℝ) := lt_of_le_of_ne ht2_mem.1.2 (fun h ↦ by
        rw [h, hR_m] at ht2_v; simp at ht2_v; linarith)
      let T1 : Set ℝ := {t ∈ Set.Icc t₂ (m : ℝ) | (residualWalk r t).2 = 0}
      have hT1_ne : T1.Nonempty := ⟨(m : ℝ), ⟨ht2_lt_m.le, le_rfl⟩, by rw [hR_m]⟩
      have hT1_closed : IsClosed T1 :=
        (hcontV.mono (Set.Icc_subset_Icc
          (le_trans (Nat.cast_nonneg _) ht2_ge) le_rfl)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hT1_bdd : BddBelow T1 := ⟨t₂, fun t ht ↦ ht.1.1⟩
      let t₁ : ℝ := sInf T1
      have ht1_mem : t₁ ∈ T1 := hT1_closed.csInf_mem hT1_ne hT1_bdd
      have ht1_v : (residualWalk r t₁).2 = 0 := ht1_mem.2
      have ht2_lt_t1 : t₂ < t₁ := lt_of_le_of_ne ht1_mem.1.1 (fun h ↦ by
        rw [← h, ht2_v] at ht1_v; linarith)
      have ht1_le_m : t₁ ≤ (m : ℝ) := ht1_mem.1.2
      -- Continuous `u`-coordinates on the two arcs `γ̃₂ = [s₂, t*]` and `β̃₂ = [t₂, t₁]`.
      let u1 : ℝ → ℝ := fun t ↦ (residualWalk r t).1 - 2 * x
      let u2 : ℝ → ℝ := fun t ↦ (residualWalk r t).1 - 2 * x - 2 * z
      have hu1_cont : ContinuousOn u1 (Set.Icc s₂ tstar) :=
        (continuous_fst.comp_continuousOn (hcontR.mono
          (Set.Icc_subset_Icc (le_trans (Nat.cast_nonneg _) hs2_ge) htstar_lt_m.le))).sub
          continuousOn_const
      have hu1_mono : StrictMonoOn u1 (Set.Icc s₂ tstar) := fun a ha b hb hlt ↦ by
        have h := hmonoU ⟨le_trans (Nat.cast_nonneg _) (le_trans hs2_ge ha.1),
          le_trans ha.2 htstar_lt_m.le⟩
          ⟨le_trans (Nat.cast_nonneg _) (le_trans hs2_ge hb.1),
          le_trans hb.2 htstar_lt_m.le⟩ hlt
        dsimp [u1]; linarith
      obtain ⟨φ, hφ_cont, hφ_prop, hφ_Ioo⟩ :=
        exists_continuousOn_inv_of_strictMonoOn hs2_lt_tstar.le hu1_cont hu1_mono
      -- Verify `[u2 t₂, u2 t₁] ⊂ (u1 s₂, u1 t*)`.
      have hu2_t2_gt : u1 s₂ < u2 t₂ := by
        have hle : (residualWalk r (g₂.val : ℝ)).1 ≤ (residualWalk r t₂).1 :=
          hmonoU.monotoneOn ⟨Nat.cast_nonneg _, hg2_lt_m.le⟩
            ⟨le_trans (Nat.cast_nonneg _) ht2_ge, ht2_lt_m.le⟩ ht2_ge
        dsimp [u1, u2]; linarith [hs2_u_lt]
      have hu2_t1_lt : u2 t₁ < u1 tstar := by
        have hle : (residualWalk r t₁).1 ≤ (residualWalk r (m : ℝ)).1 :=
          hmonoU.monotoneOn ⟨le_trans (Nat.cast_nonneg _) (le_trans ht2_ge ht2_lt_t1.le), ht1_le_m⟩
            ⟨Nat.cast_nonneg _, le_rfl⟩ ht1_le_m
        rw [hR_m] at hle
        dsimp [u1, u2]
        linarith [huC_val, huC_gt_2y, hxyz]
      have hu2_cont : ContinuousOn u2 (Set.Icc t₂ t₁) :=
        ((continuous_fst.comp_continuousOn (hcontR.mono
          (Set.Icc_subset_Icc (le_trans (Nat.cast_nonneg _) ht2_ge) ht1_le_m))).sub
          continuousOn_const).sub continuousOn_const
      have hu2_maps : Set.MapsTo u2 (Set.Icc t₂ t₁) (Set.Ioo (u1 s₂) (u1 tstar)) := fun τ hτ ↦ by
        have h1 : u2 t₂ ≤ u2 τ := by
          have h := hmonoU.monotoneOn ⟨le_trans (Nat.cast_nonneg _) ht2_ge, ht2_lt_m.le⟩
            ⟨le_trans (Nat.cast_nonneg _) (le_trans ht2_ge hτ.1), le_trans hτ.2 ht1_le_m⟩ hτ.1
          dsimp [u2]; linarith
        have h2 : u2 τ ≤ u2 t₁ := by
          have h := hmonoU.monotoneOn
            ⟨le_trans (Nat.cast_nonneg _) (le_trans ht2_ge hτ.1), le_trans hτ.2 ht1_le_m⟩
            ⟨le_trans (Nat.cast_nonneg _) (le_trans ht2_ge ht2_lt_t1.le), ht1_le_m⟩ hτ.2
          dsimp [u2]; linarith
        exact ⟨lt_of_lt_of_le hu2_t2_gt h1, lt_of_le_of_lt h2 hu2_t1_lt⟩
      -- Apply 1D IVT to `g(τ) := v(φ(u2(τ))) - v(τ)` on `[t₂, t₁]`.
      let gfun : ℝ → ℝ := fun τ ↦ (residualWalk r (φ (u2 τ))).2 - (residualWalk r τ).2
      have hgfun_cont : ContinuousOn gfun (Set.Icc t₂ t₁) := by
        have h1 : ContinuousOn (fun τ ↦ φ (u2 τ)) (Set.Icc t₂ t₁) :=
          hφ_cont.comp hu2_cont (fun τ hτ ↦ Set.Ioo_subset_Icc_self (hu2_maps hτ))
        have h2 : Set.MapsTo (fun τ ↦ φ (u2 τ)) (Set.Icc t₂ t₁) (Set.Icc (0 : ℝ) (m : ℝ)) :=
          fun τ hτ ↦ by
            have hp := (hφ_prop (u2 τ) (Set.Ioo_subset_Icc_self (hu2_maps hτ))).1
            exact ⟨le_trans (Nat.cast_nonneg _) (le_trans hs2_ge hp.1),
              le_trans hp.2 htstar_lt_m.le⟩
        exact (hcontV.comp h1 h2).sub (hcontV.mono
          (Set.Icc_subset_Icc (le_trans (Nat.cast_nonneg _) ht2_ge) ht1_le_m))
      have hg_t2 : gfun t₂ < 0 := by
        have hφ2 := hφ_Ioo (u2 t₂) (hu2_maps ⟨le_rfl, ht2_lt_t1.le⟩)
        have hv_lt := hv_lt_h2_after_s2 (φ (u2 t₂)) hφ2
        dsimp [gfun]; linarith [ht2_v]
      have hg_t1 : 0 < gfun t₁ := by
        have hφ1 := hφ_Ioo (u2 t₁) (hu2_maps ⟨ht2_lt_t1.le, le_rfl⟩)
        have hv_pos := hv_pos_before (φ (u2 t₁)) ⟨le_trans hs2_ge hφ1.1.le, hφ1.2⟩
        dsimp [gfun]; linarith [ht1_v]
      obtain ⟨τstar, hτstar, hg0⟩ :=
        intermediate_value_Icc ht2_lt_t1.le hgfun_cont ⟨hg_t2.le, hg_t1.le⟩
      have hτstar_lt_t1 : τstar < t₁ := lt_of_le_of_ne hτstar.2 (fun h ↦ by rw [h] at hg0; linarith)
      have hτstar_lt_m : τstar < (m : ℝ) := lt_of_lt_of_le hτstar_lt_t1 ht1_le_m
      let σstar : ℝ := φ (u2 τstar)
      have hσ_Ioo : σstar ∈ Set.Ioo s₂ tstar := hφ_Ioo (u2 τstar) (hu2_maps hτstar)
      have hσ_u : u1 σstar = u2 τstar :=
        (hφ_prop (u2 τstar) (Set.Ioo_subset_Icc_self (hu2_maps hτstar))).2
      have hσ_v : (residualWalk r σstar).2 = (residualWalk r τstar).2 := by
        dsimp [gfun] at hg0; linarith
      -- Compare `sC.walk πC (σstar + 2)` and `sC.walk πC (τstar + 3)`.
      have hpt1 := hmid_eq σstar ⟨le_trans hs2_ge hσ_Ioo.1.le,
        (lt_trans hσ_Ioo.2 htstar_lt_g2).le⟩
      have hgap_tail := walk_threeInsert_on_gapfree r hr_u hr_sum_u hr_sum_v hx hy hz hxyz
        hmax_g1 hg2_max.symm hg2_g1.symm (Nat.cast_nonneg _) hg2_lt_m le_rfl
        (Or.inl hgmax_lt_g2.le) (Or.inl (by simp [g₁])) (Or.inl le_rfl)
      have hpt2 := hgap_tail τstar ⟨le_trans ht2_ge hτstar.1, hτstar_lt_m.le⟩
      simp only [hgmax_lt_g2.le, Nat.cast_nonneg, le_rfl, ↓reduceIte, g₁, Fin.val_zero,
        Nat.cast_zero] at hpt2
      have h3 : (((1 + 1 + 1 : ℕ) : ℝ)) = 3 := by norm_num
      rw [h3] at hpt2
      have hwalk_eq : sC.walk πC (σstar + 2) = sC.walk πC (τstar + 3) := by
        rw [hpt1, hpt2]
        ext
        · dsimp [u1, u2] at hσ_u; simp; linarith
        · simp [hσ_v]
      have h1_mem : σstar + 2 ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
        refine ⟨by linarith [hσ_Ioo.1, hs2_ge, Nat.cast_nonneg (α := ℝ) g_max.val], ?_⟩
        push_cast; linarith [hσ_Ioo.2, htstar_lt_m]
      have h2_mem : τstar + 3 ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ) := by
        refine ⟨by linarith [hτstar.1, ht2_ge, Nat.cast_nonneg (α := ℝ) g₂.val], ?_⟩
        push_cast; linarith
      have heq := hinjC h1_mem h2_mem hwalk_eq
      linarith [hσ_Ioo.2, htstar_lt_g2, ht2_ge, hτstar.1]
    linarith [huW_eq]

/-! ### Cyclic Shift and Traversal-Reversal / Reflection Symmetries -/

/-- Vertical reflection `reflectV : (u, v) ↦ (u, -v)` as a linear equivalence of `Plane`. -/
def reflectV : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  map_add' a b := by ext <;> simp; ring
  map_smul' c a := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Cyclically shifted residual chain `i ↦ r (i + s)`. -/
def shiftResidual {m : ℕ} [NeZero m] (r : Fin m → Plane) (s : Fin m) : Fin m → Plane :=
  fun i ↦ r (i + s)

/-- Reversed and vertically reflected residual chain `i ↦ reflectV (r (Fin.rev i))`. -/
def revReflectResidual {m : ℕ} (r : Fin m → Plane) : Fin m → Plane :=
  fun i ↦ reflectV (r (Fin.rev i))

lemma gapHeight_shiftResidual {m : ℕ} [NeZero m] (r : Fin m → Plane)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0) (s g : Fin m) :
    gapHeight (shiftResidual r s) g = gapHeight r (g + s) - gapHeight r s := by
  unfold gapHeight shiftResidual
  let A : Finset (Fin m) := (Finset.univ.filter fun i : Fin m ↦ i.val < g.val).image (· + s)
  have hsumA : ∑ i : Fin m with i.val < g.val, (r (i + s)).2 = ∑ j ∈ A, (r j).2 := by
    refine (Finset.sum_image (f := fun j : Fin m ↦ (r j).2) fun a _ b _ h ↦
      add_right_cancel h).symm
  rw [hsumA]
  by_cases hwrap : g.val + s.val < m
  · have hgs_val : (g + s).val = g.val + s.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hwrap]
    have hA_eq : A = Finset.univ.filter fun j : Fin m ↦ s.val ≤ j.val ∧ j.val < (g + s).val := by
      ext j
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hlt : i.val + s.val < m := by omega
        have hval : (i + s).val = i.val + s.val := by rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
        rw [hval, hgs_val]; omega
      · intro ⟨h1, h2⟩
        refine ⟨j - s, ?_, sub_add_cancel j s⟩
        have hval : (j - s).val = j.val - s.val := by
          have := congrArg Fin.val (sub_add_cancel j s)
          rw [Fin.val_add] at this
          have hj_lt : j.val < m := j.isLt
          have hsub_lt : (j - s).val < m := (j - s).isLt
          by_cases hlt : (j - s).val + s.val < m
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        rw [hval]; omega
    rw [hA_eq]
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ j.val < s.val)
        (Finset.univ.filter fun j : Fin m ↦ s.val ≤ j.val ∧ j.val < (g + s).val) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion : (Finset.univ.filter fun j : Fin m ↦ j.val < (g + s).val) =
        (Finset.univ.filter fun j : Fin m ↦ j.val < s.val) ∪
        (Finset.univ.filter fun j : Fin m ↦ s.val ≤ j.val ∧ j.val < (g + s).val) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  · have hgs_val : (g + s).val = g.val + s.val - m := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by have := g.isLt; have := s.isLt; omega)]
    have hA_eq : A = (Finset.univ.filter fun j : Fin m ↦ s.val ≤ j.val) ∪
        (Finset.univ.filter fun j : Fin m ↦ j.val < (g + s).val) := by
      ext j
      simp only [A, Finset.mem_image, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hlt : i.val + s.val < m
        · left; rw [Fin.val_add, Nat.mod_eq_of_lt hlt]; omega
        · right
          rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by have := i.isLt; have := s.isLt; omega), hgs_val]
          omega
      · rintro (hge | hlt)
        · refine ⟨j - s, ?_, sub_add_cancel j s⟩
          have hval : (j - s).val = j.val - s.val := by
            have := congrArg Fin.val (sub_add_cancel j s)
            rw [Fin.val_add] at this
            have hj_lt : j.val < m := j.isLt
            have hsub_lt : (j - s).val < m := (j - s).isLt
            by_cases hlt' : (j - s).val + s.val < m
            · rw [Nat.mod_eq_of_lt hlt'] at this; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          have := j.isLt; omega
        · refine ⟨j - s, ?_, sub_add_cancel j s⟩
          have hval : (j - s).val = j.val + m - s.val := by
            have := congrArg Fin.val (sub_add_cancel j s)
            rw [Fin.val_add] at this
            have hj_lt : j.val < m := j.isLt
            have hsub_lt : (j - s).val < m := (j - s).isLt
            by_cases hlt' : (j - s).val + s.val < m
            · rw [Nat.mod_eq_of_lt hlt'] at this; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          omega
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ s.val ≤ j.val)
        (Finset.univ.filter fun j : Fin m ↦ j.val < (g + s).val) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have := g.isLt; omega
    have hcomp : (∑ j : Fin m with s.val ≤ j.val, (r j).2) =
        -(∑ j : Fin m with j.val < s.val, (r j).2) := by
      have hd2 : Disjoint (Finset.univ.filter fun j : Fin m ↦ j.val < s.val)
          (Finset.univ.filter fun j : Fin m ↦ s.val ≤ j.val) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hu2 : (Finset.univ : Finset (Fin m)) =
          (Finset.univ.filter fun j : Fin m ↦ j.val < s.val) ∪
          (Finset.univ.filter fun j : Fin m ↦ s.val ≤ j.val) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have htot := hr_sum_v
      rw [hu2, Finset.sum_union hd2] at htot
      linarith
    rw [hA_eq, Finset.sum_union hdisj, hcomp]
    ring

lemma gapHeight_revReflectResidual {m : ℕ} [NeZero m] (r : Fin m → Plane)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0) (g : Fin m) :
    gapHeight (revReflectResidual r) g = gapHeight r (-g) := by
  unfold gapHeight revReflectResidual reflectV
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_neg_distrib]
  by_cases hg0 : g = 0
  · subst hg0
    have : (Finset.univ.filter fun i : Fin m ↦ i.val < (0 : Fin m).val) = ∅ := by ext i; simp
    simp
  · have hgv : 0 < g.val := Nat.pos_of_ne_zero (fun h ↦ hg0 (Fin.ext h))
    have hng_val : (-g).val = m - g.val := by
      rw [Fin.val_neg' g, Nat.mod_eq_of_lt (by omega)]
    have hbij : ∑ i : Fin m with i.val < g.val, (r (Fin.rev i)).2 =
        ∑ j : Fin m with (-g).val ≤ j.val, (r j).2 := by
      refine Finset.sum_bij (fun i _ ↦ Fin.rev i) ?_ ?_ ?_ ?_
      · intro i hi
        have hilt : i.val < g.val := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.val_rev, hng_val]; omega
      · intro _ _ _ _ h; exact Fin.rev_injective h
      · intro j hj
        have hjge : (-g).val ≤ j.val := (Finset.mem_filter.mp hj).2
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; have := j.isLt; omega
      · intro _ _; rfl
    rw [hbij]
    have hd2 : Disjoint (Finset.univ.filter fun j : Fin m ↦ j.val < (-g).val)
        (Finset.univ.filter fun j : Fin m ↦ (-g).val ≤ j.val) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hu2 : (Finset.univ : Finset (Fin m)) =
        (Finset.univ.filter fun j : Fin m ↦ j.val < (-g).val) ∪
        (Finset.univ.filter fun j : Fin m ↦ (-g).val ≤ j.val) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have htot := hr_sum_v
    rw [hu2, Finset.sum_union hd2] at htot
    linarith

/-- Helper: cyclic shift on `Fin (m + 3)` preserves simplicity via `dihedralSubgroup`. -/
private lemma isSimpleWalk_comp_addRight_three {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) (k : ℕ) :
    s.IsSimpleWalk (π * (cyclicShift n) ^ k) ↔ s.IsSimpleWalk π := by
  exact s.isSimpleWalk_comp_dihedral π
    (Subgroup.pow_mem _ (cyclicShift_mem_dihedralSubgroup n) k)

/-- List rotation equivalence: if two permutations `π₁, π₂` of `Fin n` are related by a step
relabeling `ρ` and a cyclic rotation of their step lists, then `(s.relabel ρ).IsSimpleWalk π₂ ↔
s.IsSimpleWalk π₁`. -/
private lemma isSimpleWalk_of_list_rotate {n : ℕ} [NeZero n] (s : StepList n)
    (ρ π₁ π₂ : Equiv.Perm (Fin n)) (k : ℕ)
    (hrot : ∀ j : Fin n, ρ (π₂ j) = π₁ (((cyclicShift n) ^ k) j)) :
    (s.relabel ρ).IsSimpleWalk π₂ ↔ s.IsSimpleWalk π₁ := by
  rw [s.isSimpleWalk_relabel ρ π₂]
  have heq : ρ * π₂ = π₁ * (cyclicShift n) ^ k := Equiv.ext fun j ↦ hrot j
  rw [heq]
  exact isSimpleWalk_comp_addRight_three s π₁ k

/-- Lifting a permutation `σ : Equiv.Perm (Fin m)` to `Fin (m + 3)` fixing `m, m + 1, m + 2`. -/
private def liftResidualPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 3)) where
  toFun i := if h : i.val < m then
    ⟨(σ ⟨i.val, h⟩).val, by have := (σ ⟨i.val, h⟩).isLt; omega⟩ else i
  invFun i := if h : i.val < m then ⟨(σ.symm ⟨i.val, h⟩).val, by
    have := (σ.symm ⟨i.val, h⟩).isLt; omega⟩ else i
  left_inv i := by
    by_cases h : i.val < m
    · have hlt : (σ ⟨i.val, h⟩).val < m := (σ ⟨i.val, h⟩).isLt
      simp [h, hlt]
    · simp [h]
  right_inv i := by
    by_cases h : i.val < m
    · have hlt : (σ.symm ⟨i.val, h⟩).val < m := (σ.symm ⟨i.val, h⟩).isLt
      simp [h, hlt]
    · simp [h]

/-- Relabeling `threeInsertStepList` by `liftResidualPerm σ` replaces `r` by `r ∘ σ`. -/
private lemma stepList_eq_of_steps_eq {n : ℕ} {s₁ s₂ : StepList n} (h : s₁.steps = s₂.steps) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr

private lemma threeInsertStepList_relabel {m : ℕ} (r : Fin m → Plane) (σ : Equiv.Perm (Fin m))
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw_sum : w₀ + w₁ + w₂ = 1) :
    (threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum).relabel
      (liftResidualPerm σ) =
    threeInsertStepList (fun i ↦ r (σ i)) (fun i ↦ hr_u (σ i))
      (by rw [Equiv.sum_comp σ (fun i ↦ (r i).1)]; exact hr_sum_u)
      (by rw [Equiv.sum_comp σ (fun i ↦ (r i).2)]; exact hr_sum_v)
      hw₀ hw₁ hw₂ hw_sum := by
  apply stepList_eq_of_steps_eq
  funext i
  change (threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum).steps
      (liftResidualPerm σ i) = _
  by_cases h : i.val < m
  · have hlt : (σ ⟨i.val, h⟩).val < m := (σ ⟨i.val, h⟩).isLt
    simp [liftResidualPerm, threeInsertStepList, h, hlt]
  · simp [liftResidualPerm, threeInsertStepList, h]

/-- Cyclic shift invariance of three-insertion simplicity: shifting `r` by `s` shifts all three
gap indices by `-s`. -/
lemma isSimpleWalk_threeInsert_shift {m : ℕ} [NeZero m] (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw_sum : w₀ + w₁ + w₂ = 1)
    (g₀ g₁ g₂ s : Fin m) :
    (threeInsertStepList (shiftResidual r s) (fun i ↦ hr_u (i + s))
      (by exact (Equiv.sum_comp (Equiv.addRight s) (fun i ↦ (r i).1)).trans hr_sum_u)
      (by exact (Equiv.sum_comp (Equiv.addRight s) (fun i ↦ (r i).2)).trans hr_sum_v)
      hw₀ hw₁ hw₂ hw_sum).IsSimpleWalk (threeInsertPerm (g₀ - s) (g₁ - s) (g₂ - s)) ↔
    (threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum).IsSimpleWalk
      (threeInsertPerm g₀ g₁ g₂) := by
  let ρ : Equiv.Perm (Fin (m + 3)) := liftResidualPerm (Equiv.addRight s)
  have hrel_eq := threeInsertStepList_relabel r (Equiv.addRight s) hr_u hr_sum_u hr_sum_v
    hw₀ hw₁ hw₂ hw_sum
  change (threeInsertStepList (fun i ↦ r ((Equiv.addRight s) i)) _ _ _
    hw₀ hw₁ hw₂ hw_sum).IsSimpleWalk _ ↔ _
  rw [← hrel_eq]
  let k : ℕ := s.val + insCount g₀ g₁ g₂ s.val
  refine isSimpleWalk_of_list_rotate _ ρ (threeInsertPerm g₀ g₁ g₂)
    (threeInsertPerm (g₀ - s) (g₁ - s) (g₂ - s)) k fun j ↦ ?_
  -- Express `threeInsertList` of shifted gaps mapped by `ρ` as `List.rotate` of `threeInsertList`.
  let block (a b c : Fin m) (i : Fin m) : List (Fin (m + 3)) :=
    (if i = a then [⟨m, by omega⟩] else []) ++
    (if i = b then [⟨m + 1, by omega⟩] else []) ++
    (if i = c then [⟨m + 2, by omega⟩] else []) ++
    [⟨i.val, by omega⟩]
  have hmap_block : ∀ i : Fin m, (block (g₀ - s) (g₁ - s) (g₂ - s) i).map ρ =
      block g₀ g₁ g₂ (i + s) := fun i ↦ by
    dsimp [block]
    have h0 : (i = g₀ - s) ↔ (i + s = g₀) := eq_sub_iff_add_eq
    have h1 : (i = g₁ - s) ↔ (i + s = g₁) := eq_sub_iff_add_eq
    have h2 : (i = g₂ - s) ↔ (i + s = g₂) := eq_sub_iff_add_eq
    have hρm : ρ ⟨m, by omega⟩ = ⟨m, by omega⟩ := by simp [ρ, liftResidualPerm]
    have hρm1 : ρ ⟨m + 1, by omega⟩ = ⟨m + 1, by omega⟩ := by
      simp [ρ, liftResidualPerm, show ¬ (m + 1 < m) by omega]
    have hρm2 : ρ ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩ := by
      simp [ρ, liftResidualPerm, show ¬ (m + 2 < m) by omega]
    have hρi : ρ ⟨i.val, by omega⟩ = ⟨(i + s).val, by have := (i + s).isLt; omega⟩ := by
      simp [ρ, liftResidualPerm, i.isLt]
    simp only [List.map_append, List.map_cons, List.map_nil, h0, h1, h2, hρi]
    split_ifs <;> simp [hρm, hρm1, hρm2]
  have hlist_eq : (threeInsertList (g₀ - s) (g₁ - s) (g₂ - s)).map ρ =
      (threeInsertList g₀ g₁ g₂).rotate k := by
    have hfr_rot : (List.finRange m).map (· + s) = (List.finRange m).rotate s.val := by
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
      rw [List.getElem_map, List.getElem_rotate, List.getElem_finRange, List.getElem_finRange]
      simp only [List.length_finRange]
      simp [Fin.ext_iff, Fin.val_add]
    have hlhs : (threeInsertList (g₀ - s) (g₁ - s) (g₂ - s)).map ρ =
        ((List.finRange m).rotate s.val).flatMap (block g₀ g₁ g₂) := by
      unfold threeInsertList
      rw [List.map_flatMap, ← hfr_rot, List.flatMap_map]
      refine List.flatMap_congr fun i _ ↦ hmap_block i
    rw [hlhs, List.rotate_eq_drop_append_take (by simp [s.isLt.le]), List.flatMap_append]
    have hlen_take : (((List.finRange m).take s.val).flatMap (block g₀ g₁ g₂)).length = k :=
      threeInsertList_take_length g₀ g₁ g₂ s.val s.isLt.le
    have hfull : threeInsertList g₀ g₁ g₂ =
        ((List.finRange m).take s.val).flatMap (block g₀ g₁ g₂) ++
        ((List.finRange m).drop s.val).flatMap (block g₀ g₁ g₂) := by
      unfold threeInsertList
      rw [← List.flatMap_append, List.take_append_drop]
    have hk_le : k ≤ (threeInsertList g₀ g₁ g₂).length := by
      rw [threeInsertList_length]; dsimp [k]
      have := insCount_le_three g₀ g₁ g₂ s.val; have := s.isLt; omega
    rw [List.rotate_eq_drop_append_take hk_le]
    conv_rhs => rw [hfull]
    rw [List.drop_append_of_le_length hlen_take.ge, List.take_append_of_le_length hlen_take.ge,
      ← hlen_take, List.drop_length, List.nil_append, List.take_length]
  have hcyc : (((cyclicShift (m + 3)) ^ k) j).val = (j.val + k) % (m + 3) := by
    have hpow : ∀ t : ℕ, (((cyclicShift (m + 3)) ^ t) j).val = (j.val + t) % (m + 3) := by
      intro t
      induction t with
      | zero => simp [Nat.mod_eq_of_lt j.isLt]
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, cyclicShift_apply, Fin.val_add, ih,
          Nat.mod_add_mod, Nat.add_assoc]; simp
    exact hpow k
  change ρ ((threeInsertList (g₀ - s) (g₁ - s) (g₂ - s))[j.val]'_) =
    (threeInsertList g₀ g₁ g₂)[(((cyclicShift (m + 3)) ^ k) j).val]'_
  have hget : ((threeInsertList (g₀ - s) (g₁ - s) (g₂ - s)).map ρ)[j.val]'(by
      rw [List.length_map, threeInsertList_length]; exact j.isLt) =
      ρ ((threeInsertList (g₀ - s) (g₁ - s) (g₂ - s))[j.val]'(by
        rw [threeInsertList_length]; exact j.isLt)) := List.getElem_map ..
  rw [← hget]
  simp only [hlist_eq, List.getElem_rotate, threeInsertList_length, hcyc]

/-- Traversal-reversal and vertical-reflection symmetry: reversing traversal and applying
`reflectV : (u, v) ↦ (u, -v)` preserves simplicity while mapping `r` to `revReflectResidual r`
and each gap `g` to `-g`. -/
lemma isSimpleWalk_threeInsert_revReflect {m : ℕ} [NeZero m] (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw_sum : w₀ + w₁ + w₂ = 1)
    {g₀ g₁ g₂ : Fin m} (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) (h12 : g₁ ≠ g₂) :
    (threeInsertStepList (revReflectResidual r)
      (fun i ↦ by simpa [revReflectResidual, reflectV] using hr_u (Fin.rev i))
      (by
        have h := Equiv.sum_comp (reversePerm m) (fun i : Fin m ↦ (r i).1)
        simpa [revReflectResidual, reflectV, reversePerm_apply] using h.trans hr_sum_u)
      (by
        have h := Equiv.sum_comp (reversePerm m) (fun i : Fin m ↦ (r i).2)
        have hneg : ∑ i : Fin m, -(r (Fin.rev i)).2 = -(∑ i : Fin m, (r (Fin.rev i)).2) :=
          Finset.sum_neg_distrib (f := fun i : Fin m ↦ (r (Fin.rev i)).2)
        have h2 : ∑ i : Fin m, (r (Fin.rev i)).2 = 0 := by
          simpa [reversePerm_apply] using h.trans hr_sum_v
        simp only [revReflectResidual, reflectV, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, hneg, h2, neg_zero])
      hw₀ hw₁ hw₂ hw_sum).IsSimpleWalk (threeInsertPerm (-g₀) (-g₁) (-g₂)) ↔
    (threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum).IsSimpleWalk
      (threeInsertPerm g₀ g₁ g₂) := by
  let s := threeInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw₂ hw_sum
  let revF : Equiv.Perm (Fin m) := reversePerm m
  let ρ : Equiv.Perm (Fin (m + 3)) := liftResidualPerm revF
  have hmap_eq : (s.mapLinear reflectV).relabel ρ =
      threeInsertStepList (revReflectResidual r)
        (fun i ↦ by simpa [revReflectResidual, reflectV] using hr_u (Fin.rev i))
        (by
          have h := Equiv.sum_comp revF (fun i : Fin m ↦ (r i).1)
          simpa [revReflectResidual, reflectV, revF] using h.trans hr_sum_u)
        (by
          have h := Equiv.sum_comp revF (fun i : Fin m ↦ (r i).2)
          have : ∑ i : Fin m, -(r (Fin.rev i)).2 = -(∑ i : Fin m, (r (Fin.rev i)).2) :=
            Finset.sum_neg_distrib (f := fun i : Fin m ↦ (r (Fin.rev i)).2)
          simp only [revReflectResidual, reflectV, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, this]
          have h2 : ∑ i : Fin m, (r (Fin.rev i)).2 = 0 := by simpa [revF] using h.trans hr_sum_v
          rw [h2, neg_zero])
        hw₀ hw₁ hw₂ hw_sum := by
    apply stepList_eq_of_steps_eq
    funext i
    change reflectV (s.steps (ρ i)) = _
    by_cases h : i.val < m
    · have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have hrev_eq : (⟨m - (i.val + 1), by omega⟩ : Fin m) = Fin.rev ⟨i.val, h⟩ :=
        Fin.ext (by simp [Fin.val_rev])
      simp [s, ρ, liftResidualPerm, revF, reversePerm_apply, threeInsertStepList,
        revReflectResidual, reflectV, h, hm0, hrev_eq]
    · simp [s, ρ, liftResidualPerm, threeInsertStepList, reflectV, h]
      split_ifs <;> simp
  rw [← hmap_eq, (s.mapLinear reflectV).isSimpleWalk_relabel ρ,
      s.isSimpleWalk_mapLinear reflectV]
  -- Compare `ρ * threeInsertPerm (-g₀) (-g₁) (-g₂)` with `threeInsertPerm g₀ g₁ g₂ * reversePerm`
  -- up to a cyclic shift by `k` (equal to `1` if `0 ∈ {g₀, g₁, g₂}` and `0` otherwise).
  let k : ℕ := (if g₀ = 0 then 1 else 0) + (if g₁ = 0 then 1 else 0) + (if g₂ = 0 then 1 else 0)
  have hk_le1 : k ≤ 1 := by
    dsimp [k]
    by_cases h0 : g₀ = 0
    · have h1 : g₁ ≠ 0 := h0 ▸ h01.symm
      have h2 : g₂ ≠ 0 := h0 ▸ h02.symm
      simp [h0, h1, h2]
    · by_cases h1 : g₁ = 0
      · have h2 : g₂ ≠ 0 := h1 ▸ h12.symm
        simp [h0, h1, h2]
      · by_cases h2 : g₂ = 0 <;> simp [h0, h1, h2]
  have hrev_rot :
      (threeInsertList (-g₀) (-g₁) (-g₂)).map ρ =
      (threeInsertList g₀ g₁ g₂).reverse.rotate (m + 3 - k) := by
    let ins (a b c : Fin m) (i : Fin m) : List (Fin (m + 3)) :=
      (if i = a then [⟨m, by omega⟩] else []) ++
      (if i = b then [⟨m + 1, by omega⟩] else []) ++
      (if i = c then [⟨m + 2, by omega⟩] else [])
    have hins_len0 : (ins g₀ g₁ g₂ 0).length = k := by
      dsimp [ins, k]
      simp only [List.length_append]
      have hl0 : (if (0 : Fin m) = g₀ then ([⟨m, by omega⟩] : List (Fin (m + 3)))
          else []).length = if g₀ = 0 then 1 else 0 := by
        by_cases h : g₀ = 0 <;> simp [h, eq_comm]
      have hl1 : (if (0 : Fin m) = g₁ then ([⟨m + 1, by omega⟩] : List (Fin (m + 3)))
          else []).length = if g₁ = 0 then 1 else 0 := by
        by_cases h : g₁ = 0 <;> simp [h, eq_comm]
      have hl2 : (if (0 : Fin m) = g₂ then ([⟨m + 2, by omega⟩] : List (Fin (m + 3)))
          else []).length = if g₂ = 0 then 1 else 0 := by
        by_cases h : g₂ = 0 <;> simp [h, eq_comm]
      rw [hl0, hl1, hl2]
    have hins_rev : ∀ i : Fin m, (ins g₀ g₁ g₂ i).reverse = ins g₀ g₁ g₂ i := fun i ↦ by
      dsimp [ins]
      by_cases h0 : i = g₀
      · subst h0; simp [h01, h02]
      · by_cases h1 : i = g₁
        · subst h1; simp [h0, h12]
        · by_cases h2 : i = g₂
          · subst h2; simp [h0, h1]
          · simp [h0, h1, h2]
    have hρ_ins : ∀ i : Fin m, (ins (-g₀) (-g₁) (-g₂) i).map ρ = ins g₀ g₁ g₂ (-i) := fun i ↦ by
      dsimp [ins]
      have hρm : ρ ⟨m, by omega⟩ = ⟨m, by omega⟩ := by simp [ρ, liftResidualPerm]
      have hρm1 : ρ ⟨m + 1, by omega⟩ = ⟨m + 1, by omega⟩ := by
        simp [ρ, liftResidualPerm, show ¬ (m + 1 < m) by omega]
      have hρm2 : ρ ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩ := by
        simp [ρ, liftResidualPerm, show ¬ (m + 2 < m) by omega]
      have h0 : (i = -g₀) ↔ (-i = g₀) := ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩
      have h1 : (i = -g₁) ↔ (-i = g₁) := ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩
      have h2 : (i = -g₂) ↔ (-i = g₂) := ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩
      simp only [List.map_append, h0, h1, h2]
      split_ifs <;> simp [hρm, hρm1, hρm2]
    -- Show by induction on `List.finRange m` that `threeInsertList.reverse` equals
    -- `mid ++ ins 0` where `(threeInsertList (-g₀) (-g₁) (-g₂)).map ρ = ins 0 ++ mid`.
    have hfr_rev : (List.finRange m).reverse = (List.finRange m).map Fin.rev := by
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
      rw [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      simp [Fin.ext_iff, Fin.val_rev]; omega
    have hrev_expand : (threeInsertList g₀ g₁ g₂).reverse =
        (List.finRange m).flatMap fun j ↦
          [⟨(Fin.rev j).val, by omega⟩] ++ ins g₀ g₁ g₂ (Fin.rev j) := by
      unfold threeInsertList
      rw [List.reverse_flatMap, hfr_rev, List.flatMap_map]
      refine List.flatMap_congr fun j _ ↦ ?_
      change (ins g₀ g₁ g₂ (Fin.rev j) ++
        ([⟨(Fin.rev j).val, by omega⟩] : List (Fin (m + 3)))).reverse = _
      rw [List.reverse_append, List.reverse_singleton, hins_rev]
    have hlhs_expand : (threeInsertList (-g₀) (-g₁) (-g₂)).map ρ =
        (List.finRange m).flatMap fun j ↦ ins g₀ g₁ g₂ (-j) ++ [⟨(Fin.rev j).val, by omega⟩] := by
      unfold threeInsertList
      rw [List.map_flatMap]
      refine List.flatMap_congr fun j _ ↦ ?_
      change (ins (-g₀) (-g₁) (-g₂) j ++ ([⟨j.val, by omega⟩] : List (Fin (m + 3)))).map ρ = _
      rw [List.map_append, hρ_ins j, List.map_singleton]
      have hρj : ρ ⟨j.val, by omega⟩ = ⟨(Fin.rev j).val, by omega⟩ := by
        simp [ρ, liftResidualPerm, revF, j.isLt]
      rw [hρj]
    -- Key telescoping identity on `m`:
    -- `flatMap (fun j => ins(-j) ++ [rev j]) = ins 0 ++ mid` and
    -- `flatMap (fun j => [rev j] ++ ins(rev j)) = mid ++ ins 0`!
    have htele : ∀ t : ℕ, t ≤ m →
        (((List.finRange m).take t).flatMap fun j ↦
            ins g₀ g₁ g₂ (-j) ++ [⟨(Fin.rev j).val, by omega⟩]) ++
          (if h : t < m then ins g₀ g₁ g₂ (-⟨t, h⟩) else ins g₀ g₁ g₂ 0) =
        ins g₀ g₁ g₂ 0 ++
          (((List.finRange m).take t).flatMap fun j ↦
            [⟨(Fin.rev j).val, by omega⟩] ++ ins g₀ g₁ g₂ (Fin.rev j)) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
        simp [hm0]
      | succ t ih =>
        intro ht
        have htake : (List.finRange m).take (t + 1) =
            (List.finRange m).take t ++ [⟨t, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
        rw [htake, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hih := ih (by omega)
        have ht_lt : t < m := by omega
        simp only [ht_lt, ↓reduceDIte] at hih
        have hrev_eq : Fin.rev (⟨t, ht_lt⟩ : Fin m) =
            if h : t + 1 < m then -(⟨t + 1, h⟩ : Fin m) else 0 := by
          split_ifs with h1
          · apply Fin.ext
            rw [Fin.val_rev, Fin.val_neg', Nat.mod_eq_of_lt (by dsimp; omega)]
          · apply Fin.ext
            rw [Fin.val_rev]; dsimp; omega
        have hins_eq : (if h : t + 1 < m then ins g₀ g₁ g₂ (-⟨t + 1, h⟩) else ins g₀ g₁ g₂ 0) =
            ins g₀ g₁ g₂ (Fin.rev ⟨t, ht_lt⟩) := by
          rw [hrev_eq]; split_ifs <;> rfl
        rw [hins_eq]
        simp only [← List.append_assoc]; rw [hih]
    have htele_m := htele m le_rfl
    simp only [lt_self_iff_false, ↓reduceDIte,
      List.take_of_length_le (show (List.finRange m).length ≤ m by simp)] at htele_m
    rw [← hlhs_expand, ← hrev_expand] at htele_m
    have hlen_rev : (threeInsertList g₀ g₁ g₂).reverse.length = m + 3 := by
      rw [List.length_reverse, threeInsertList_length]
    have hrot_eq :
        ((threeInsertList g₀ g₁ g₂).reverse).rotate (m + 3 - k) =
        ins g₀ g₁ g₂ 0 ++ ((threeInsertList g₀ g₁ g₂).reverse).take (m + 3 - k) := by
      rw [List.rotate_eq_drop_append_take (by rw [hlen_rev]; omega)]
      congr 1
      -- Since `lhs ++ ins 0 = ins 0 ++ rev`, `rev.drop (m + 3 - k) = ins 0`.
      have hlen_lhs : ((threeInsertList (-g₀) (-g₁) (-g₂)).map ρ).length = m + 3 := by
        rw [List.length_map, threeInsertList_length]
      have hdrop := congrArg (List.drop (m + 3)) htele_m
      rw [List.drop_append, List.drop_eq_nil_of_le hlen_lhs.le, List.nil_append, hlen_lhs,
        Nat.sub_self, List.drop_zero, List.drop_append,
        List.drop_eq_nil_of_le (by rw [hins_len0]; omega), List.nil_append, hins_len0] at hdrop
      exact hdrop.symm
    have htake_eq :
        ins g₀ g₁ g₂ 0 ++ ((threeInsertList g₀ g₁ g₂).reverse).take (m + 3 - k) =
        (threeInsertList (-g₀) (-g₁) (-g₂)).map ρ := by
      have hlen_lhs : ((threeInsertList (-g₀) (-g₁) (-g₂)).map ρ).length = m + 3 := by
        rw [List.length_map, threeInsertList_length]
      have htake := congrArg (List.take (m + 3)) htele_m
      rw [List.take_append_of_le_length hlen_lhs.ge, List.take_of_length_le hlen_lhs.le,
        List.take_append, hins_len0,
        List.take_of_length_le (by rw [hins_len0]; omega)] at htake
      exact htake.symm
    rw [hrot_eq, htake_eq]
  have hperm_eq : ρ * threeInsertPerm (-g₀) (-g₁) (-g₂) =
      threeInsertPerm g₀ g₁ g₂ * (reversePerm (m + 3) * (cyclicShift (m + 3)) ^ (m + 3 - k)) :=
    Equiv.ext fun j ↦ by
    have hcyc : (((cyclicShift (m + 3)) ^ (m + 3 - k)) j).val =
        (j.val + (m + 3 - k)) % (m + 3) := by
      have hpow : ∀ t : ℕ, (((cyclicShift (m + 3)) ^ t) j).val = (j.val + t) % (m + 3) := by
        intro t
        induction t with
        | zero => simp [Nat.mod_eq_of_lt j.isLt]
        | succ t ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, cyclicShift_apply, Fin.val_add, ih,
            Nat.mod_add_mod, Nat.add_assoc]; simp
      exact hpow (m + 3 - k)
    simp only [Equiv.Perm.mul_apply, reversePerm_apply]
    change ρ ((threeInsertList (-g₀) (-g₁) (-g₂))[j.val]'_) =
      (threeInsertList g₀ g₁ g₂)[(Fin.rev (((cyclicShift (m + 3)) ^ (m + 3 - k)) j)).val]'_
    have hget : ((threeInsertList (-g₀) (-g₁) (-g₂)).map ρ)[j.val]'(by
        rw [List.length_map, threeInsertList_length]; exact j.isLt) =
        ρ ((threeInsertList (-g₀) (-g₁) (-g₂))[j.val]'(by
          rw [threeInsertList_length]; exact j.isLt)) := List.getElem_map ..
    rw [← hget]
    simp only [hrev_rot, List.getElem_rotate, List.getElem_reverse, List.length_reverse,
      threeInsertList_length, Fin.val_rev, hcyc]
    congr 1; omega
  rw [hperm_eq]
  exact s.isSimpleWalk_comp_dihedral (threeInsertPerm g₀ g₁ g₂)
    (Subgroup.mul_mem _ (reversePerm_mem_dihedralSubgroup _)
      (Subgroup.pow_mem _ (cyclicShift_mem_dihedralSubgroup _) _))

/-! ### Standalone Geometric Exclusion Lemma (General Cyclic Order) -/

/-- **Standalone Geometric Exclusion (Theorem C)**: for a residual chain `r : Fin m → Plane`
(`4 ≤ m`) advancing strictly in `u` (`0 < (r i).1`) with `∑ (r i).1 = 2`, `∑ (r i).2 = 0`,
and injective gap heights, let `g_max, g_min, g₁, g₂ : Fin m` be pairwise distinct gaps with
`g_max` the global height maximum, `g_min` the global height minimum, and
`gapHeight r g₁ < gapHeight r g₂`. For any positive weights `x, y, z` summing to `1`, the paired
placements `(g_max ← x, g₁ ← y, g₂ ← z)` and `(g_min ← y, g₁ ← x, g₂ ← z)` cannot both be
simple. -/
theorem not_both_isSimpleWalk_threeInsert {m : ℕ} (hm : 4 ≤ m) (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (hinj : Function.Injective (gapHeight r))
    (g_max g_min g₁ g₂ : Fin m)
    (hmax_min : g_max ≠ g_min) (hmax_g1 : g_max ≠ g₁) (hmax_g2 : g_max ≠ g₂)
    (hmin_g1 : g_min ≠ g₁) (hmin_g2 : g_min ≠ g₂) (hg1_g2 : g₁ ≠ g₂)
    (hmax : ∀ g : Fin m, gapHeight r g ≤ gapHeight r g_max)
    (hmin : ∀ g : Fin m, gapHeight r g_min ≤ gapHeight r g)
    (hh12 : gapHeight r g₁ < gapHeight r g₂)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxyz : x + y + z = 1) :
    ¬ ((threeInsertStepList r hr_u hr_sum_u hr_sum_v hx hy hz hxyz).IsSimpleWalk
          (threeInsertPerm g_max g₁ g₂) ∧
       (threeInsertStepList r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)).IsSimpleWalk
          (threeInsertPerm g_min g₁ g₂)) := by
  have : NeZero m := ⟨by omega⟩
  -- Step 1: Cyclically shift `r` by `g₁` so that `g₁` becomes `0`.
  let r' : Fin m → Plane := shiftResidual r g₁
  have hr'_u : ∀ i : Fin m, 0 < (r' i).1 := fun i ↦ hr_u (i + g₁)
  have hr'_sum_u : ∑ i : Fin m, (r' i).1 = 2 :=
    (Equiv.sum_comp (Equiv.addRight g₁) (fun i ↦ (r i).1)).trans hr_sum_u
  have hr'_sum_v : ∑ i : Fin m, (r' i).2 = 0 :=
    (Equiv.sum_comp (Equiv.addRight g₁) (fun i ↦ (r i).2)).trans hr_sum_v
  have hinj' : Function.Injective (gapHeight r') := fun a b hab ↦ by
    rw [gapHeight_shiftResidual r hr_sum_v g₁ a, gapHeight_shiftResidual r hr_sum_v g₁ b] at hab
    exact add_right_cancel (hinj (by linarith))
  let gmax' : Fin m := g_max - g₁
  let gmin' : Fin m := g_min - g₁
  let g2' : Fin m := g₂ - g₁
  have hmax'0 : gmax' ≠ 0 := sub_ne_zero.mpr hmax_g1
  have hmin'0 : gmin' ≠ 0 := sub_ne_zero.mpr hmin_g1
  have hg2'0 : g2' ≠ 0 := sub_ne_zero.mpr hg1_g2.symm
  have hmax'_min' : gmax' ≠ gmin' := fun h ↦ hmax_min (sub_left_inj.mp h)
  have hg2'_max' : g2' ≠ gmax' := fun h ↦ hmax_g2 (sub_left_inj.mp h.symm)
  have hg2'_min' : g2' ≠ gmin' := fun h ↦ hmin_g2 (sub_left_inj.mp h.symm)
  have hmax' : ∀ g : Fin m, gapHeight r' g ≤ gapHeight r' gmax' := fun g ↦ by
    rw [gapHeight_shiftResidual r hr_sum_v g₁ g, gapHeight_shiftResidual r hr_sum_v g₁ gmax']
    dsimp [gmax']; rw [sub_add_cancel]; linarith [hmax (g + g₁)]
  have hmin' : ∀ g : Fin m, gapHeight r' gmin' ≤ gapHeight r' g := fun g ↦ by
    rw [gapHeight_shiftResidual r hr_sum_v g₁ g, gapHeight_shiftResidual r hr_sum_v g₁ gmin']
    dsimp [gmin']; rw [sub_add_cancel]; linarith [hmin (g + g₁)]
  have hh2' : 0 < gapHeight r' g2' := by
    rw [gapHeight_shiftResidual r hr_sum_v g₁ g2']
    dsimp [g2']; rw [sub_add_cancel]; linarith
  rintro ⟨hsimpC, hsimpW⟩
  have hsimpC' : (threeInsertStepList r' hr'_u hr'_sum_u hr'_sum_v hx hy hz hxyz).IsSimpleWalk
      (threeInsertPerm gmax' 0 g2') := by
    have h := (isSimpleWalk_threeInsert_shift r hr_u hr_sum_u hr_sum_v hx hy hz hxyz
      g_max g₁ g₂ g₁).mpr hsimpC
    simpa [r', gmax', g2', sub_self] using h
  have hsimpW' :
      (threeInsertStepList r' hr'_u hr'_sum_u hr'_sum_v hy hx hz (by linarith)).IsSimpleWalk
      (threeInsertPerm gmin' 0 g2') := by
    have h := (isSimpleWalk_threeInsert_shift r hr_u hr_sum_u hr_sum_v hy hx hz (by linarith)
      g_min g₁ g₂ g₁).mpr hsimpW
    simpa [r', gmin', g2', sub_self] using h
  -- Step 2: Split on Order 1 (`gmax' < gmin'`) vs Order 2 (`gmin' < gmax'`).
  rcases lt_or_gt_of_ne (fun h : gmax'.val = gmin'.val ↦ hmax'_min' (Fin.ext h)) with hord1 | hord2
  · exact not_both_isSimpleWalk_threeInsert_order1 hm r' hr'_u hr'_sum_u hr'_sum_v hinj'
      gmax' gmin' g2' hmax'0 hmin'0 hg2'0 hord1 hg2'_max' hg2'_min' hmax' hmin' hh2'
      hx hy hz hxyz ⟨hsimpC', hsimpW'⟩
  · -- Order 2: apply traversal reversal + `reflectV` to reduce to Order 1.
    let r'' : Fin m → Plane := revReflectResidual r'
    have hr''_u : ∀ i : Fin m, 0 < (r'' i).1 := fun i ↦ by
      simpa [r'', revReflectResidual, reflectV] using hr'_u (Fin.rev i)
    have hr''_sum_u : ∑ i : Fin m, (r'' i).1 = 2 := by
      have h := Equiv.sum_comp (reversePerm m) (fun i : Fin m ↦ (r' i).1)
      simpa [r'', revReflectResidual, reflectV, reversePerm_apply] using h.trans hr'_sum_u
    have hr''_sum_v : ∑ i : Fin m, (r'' i).2 = 0 := by
      have h := Equiv.sum_comp (reversePerm m) (fun i : Fin m ↦ (r' i).2)
      have hneg : ∑ i : Fin m, -(r' (Fin.rev i)).2 = -(∑ i : Fin m, (r' (Fin.rev i)).2) :=
        Finset.sum_neg_distrib (f := fun i : Fin m ↦ (r' (Fin.rev i)).2)
      have h2 : ∑ i : Fin m, (r' (Fin.rev i)).2 = 0 := by
        simpa [reversePerm_apply] using h.trans hr'_sum_v
      simp only [r'', revReflectResidual, reflectV, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, hneg, h2, neg_zero]
    have hinj'' : Function.Injective (gapHeight r'') := fun a b hab ↦ by
      rw [gapHeight_revReflectResidual r' hr'_sum_v a,
          gapHeight_revReflectResidual r' hr'_sum_v b] at hab
      exact neg_injective (hinj' hab)
    have hmax''0 : -gmax' ≠ 0 := neg_ne_zero.mpr hmax'0
    have hmin''0 : -gmin' ≠ 0 := neg_ne_zero.mpr hmin'0
    have hg2''0 : -g2' ≠ 0 := neg_ne_zero.mpr hg2'0
    have hord1'' : (-gmax').val < (-gmin').val := by
      have h1 : gmax'.val ≠ 0 := fun h ↦ hmax'0 (Fin.ext h)
      have h2 : gmin'.val ≠ 0 := fun h ↦ hmin'0 (Fin.ext h)
      rw [Fin.val_neg', Fin.val_neg', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have := gmax'.isLt; have := gmin'.isLt; omega
    have hg2''_max'' : -g2' ≠ -gmax' := fun h ↦ hg2'_max' (neg_injective h)
    have hg2''_min'' : -g2' ≠ -gmin' := fun h ↦ hg2'_min' (neg_injective h)
    have hmax'' : ∀ g : Fin m, gapHeight r'' g ≤ gapHeight r'' (-gmax') := fun g ↦ by
      rw [gapHeight_revReflectResidual r' hr'_sum_v g,
          gapHeight_revReflectResidual r' hr'_sum_v (-gmax'), neg_neg]
      exact hmax' (-g)
    have hmin'' : ∀ g : Fin m, gapHeight r'' (-gmin') ≤ gapHeight r'' g := fun g ↦ by
      rw [gapHeight_revReflectResidual r' hr'_sum_v g,
          gapHeight_revReflectResidual r' hr'_sum_v (-gmin'), neg_neg]
      exact hmin' (-g)
    have hh2'' : 0 < gapHeight r'' (-g2') := by
      rw [gapHeight_revReflectResidual r' hr'_sum_v (-g2'), neg_neg]; exact hh2'
    have hsimpC'' :
        (threeInsertStepList r'' hr''_u hr''_sum_u hr''_sum_v hx hy hz hxyz).IsSimpleWalk
        (threeInsertPerm (-gmax') 0 (-g2')) := by
      have h := (isSimpleWalk_threeInsert_revReflect r' hr'_u hr'_sum_u hr'_sum_v hx hy hz hxyz
        hmax'0 hg2'_max'.symm hg2'0.symm).mpr hsimpC'
      simpa [r'', neg_zero] using h
    have hsimpW'' :
        (threeInsertStepList r'' hr''_u hr''_sum_u hr''_sum_v hy hx hz (by linarith)).IsSimpleWalk
        (threeInsertPerm (-gmin') 0 (-g2')) := by
      have h := (isSimpleWalk_threeInsert_revReflect r' hr'_u hr'_sum_u hr'_sum_v hy hx hz
        (by linarith)
        hmin'0 hg2'_min'.symm hg2'0.symm).mpr hsimpW'
      simpa [r'', neg_zero] using h
    exact not_both_isSimpleWalk_threeInsert_order1 hm r'' hr''_u hr''_sum_u hr''_sum_v hinj''
      (-gmax') (-gmin') (-g2') hmax''0 hmin''0 hg2''0 hord1'' hg2''_max'' hg2''_min''
      hmax'' hmin'' hh2'' hx hy hz hxyz ⟨hsimpC'', hsimpW''⟩

/-! ### Involution on Labeled Assignments and Per-Pair / Per-Fiber Three-Run Bound -/

/-- Whether a labeled three-run placement `(useMax, σ) : Bool × Equiv.Perm (Fin 3)` on a pair
`(g₁, g₂)` with weights `a : Fin 3 → ℝ` is simple. -/
def IsSimpleThreeInsertAssignment {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (g_max g_min g₁ g₂ : Fin m)
    {a : Fin 3 → ℝ} (ha : ∀ i : Fin 3, 0 < a i) (ha_sum : ∑ i : Fin 3, a i = 1)
    (useMax : Bool) (σ : Equiv.Perm (Fin 3)) : Prop :=
  have hsum : a (σ 0) + a (σ 1) + a (σ 2) = 1 := by
    have h := Equiv.sum_comp σ a
    rw [Fin.sum_univ_three] at h
    exact h.trans ha_sum
  (threeInsertStepList r hr_u hr_sum_u hr_sum_v (ha (σ 0)) (ha (σ 1)) (ha (σ 2)) hsum).IsSimpleWalk
    (threeInsertPerm (if useMax then g_max else g_min) g₁ g₂)

open Classical in
/-- **Per-Pair Three-Run Bound**: for any distinct gaps `g₁, g₂ ∉ {g_max, g_min}` with
`gapHeight r g₁ < gapHeight r g₂` and any positive weights `a : Fin 3 → ℝ` summing to `1`,
at most `6` of the `12` labeled three-run placements (`Bool × Equiv.Perm (Fin 3)`) on `{g₁, g₂}`
are simple. -/
theorem card_simple_threeInsert_pair_le_six {m : ℕ} (hm : 4 ≤ m) (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (hinj : Function.Injective (gapHeight r))
    (g_max g_min g₁ g₂ : Fin m)
    (hmax_min : g_max ≠ g_min) (hmax_g1 : g_max ≠ g₁) (hmax_g2 : g_max ≠ g₂)
    (hmin_g1 : g_min ≠ g₁) (hmin_g2 : g_min ≠ g₂) (hg1_g2 : g₁ ≠ g₂)
    (hmax : ∀ g : Fin m, gapHeight r g ≤ gapHeight r g_max)
    (hmin : ∀ g : Fin m, gapHeight r g_min ≤ gapHeight r g)
    (hh12 : gapHeight r g₁ < gapHeight r g₂)
    {a : Fin 3 → ℝ} (ha : ∀ i : Fin 3, 0 < a i) (ha_sum : ∑ i : Fin 3, a i = 1) :
    (Finset.univ.filter fun p : Bool × Equiv.Perm (Fin 3) ↦
      IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min g₁ g₂
        ha ha_sum p.1 p.2).card ≤ 6 := by
  let S_max : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
    IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min g₁ g₂ ha ha_sum true σ
  let S_min : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
    IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min g₁ g₂ ha ha_sum false σ
  have hsplit : (Finset.univ.filter fun p : Bool × Equiv.Perm (Fin 3) ↦
      IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min g₁ g₂
        ha ha_sum p.1 p.2).card = S_max.card + S_min.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, S_max, S_min, Finset.card_filter]
  rw [hsplit]
  let sw : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  have hdisj : Disjoint S_max (S_min.image (· * sw)) := by
    rw [Finset.disjoint_left]
    intro σ hσ_max hσ_img
    obtain ⟨τ, hτ_min, hτ_eq⟩ := Finset.mem_image.mp hσ_img
    have hτ : τ = σ * sw := by
      have := congrArg (· * sw) hτ_eq
      simpa [sw, mul_assoc] using this
    have hC := (Finset.mem_filter.mp hσ_max).2
    have hW := (Finset.mem_filter.mp hτ_min).2
    rw [hτ] at hW
    have hsum : a (σ 0) + a (σ 1) + a (σ 2) = 1 := by
      have h := Equiv.sum_comp σ a; rw [Fin.sum_univ_three] at h; exact h.trans ha_sum
    have hsw0 : (σ * sw) 0 = σ 1 := by simp [sw]
    have hsw1 : (σ * sw) 1 = σ 0 := by simp [sw]
    have hsw2 : (σ * sw) 2 = σ 2 := by
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp [sw, Equiv.swap_apply_of_ne_of_ne h20 h21]
    have hC' : (threeInsertStepList r hr_u hr_sum_u hr_sum_v
        (ha (σ 0)) (ha (σ 1)) (ha (σ 2)) hsum).IsSimpleWalk
        (threeInsertPerm g_max g₁ g₂) := by
      simpa [IsSimpleThreeInsertAssignment] using hC
    have hW' : (threeInsertStepList r hr_u hr_sum_u hr_sum_v
        (ha (σ 1)) (ha (σ 0)) (ha (σ 2)) (by linarith)).IsSimpleWalk
        (threeInsertPerm g_min g₁ g₂) := by
      simpa [IsSimpleThreeInsertAssignment, hsw0, hsw1, hsw2] using hW
    exact not_both_isSimpleWalk_threeInsert hm r hr_u hr_sum_u hr_sum_v hinj
      g_max g_min g₁ g₂ hmax_min hmax_g1 hmax_g2 hmin_g1 hmin_g2 hg1_g2
      hmax hmin hh12 (ha (σ 0)) (ha (σ 1)) (ha (σ 2)) hsum ⟨hC', hW'⟩
  have himg_card : (S_min.image (· * sw)).card = S_min.card :=
    Finset.card_image_of_injective S_min (mul_left_injective sw)
  calc S_max.card + S_min.card
      = S_max.card + (S_min.image (· * sw)).card := by rw [himg_card]
    _ = (S_max ∪ S_min.image (· * sw)).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin 3))).card := Finset.card_le_univ _
    _ = 6 := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide

open Classical in
/-- **Per-Fiber Three-Run Bound**: summing `card_simple_threeInsert_pair_le_six` over any finite
set `P` of height-ordered eligible gap pairs `(g₁, g₂)` with `g₁, g₂ ∉ {g_max, g_min}` and
`gapHeight r g₁ < gapHeight r g₂` yields at most `6 * P.card` simple three-run placements. -/
theorem sum_card_simple_threeInsert_le {m : ℕ} (hm : 4 ≤ m) (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (hinj : Function.Injective (gapHeight r))
    (g_max g_min : Fin m) (hmax_min : g_max ≠ g_min)
    (hmax : ∀ g : Fin m, gapHeight r g ≤ gapHeight r g_max)
    (hmin : ∀ g : Fin m, gapHeight r g_min ≤ gapHeight r g)
    {a : Fin 3 → ℝ} (ha : ∀ i : Fin 3, 0 < a i) (ha_sum : ∑ i : Fin 3, a i = 1)
    (P : Finset (Fin m × Fin m))
    (hP : ∀ q ∈ P, q.1 ≠ g_max ∧ q.1 ≠ g_min ∧ q.2 ≠ g_max ∧ q.2 ≠ g_min ∧
      gapHeight r q.1 < gapHeight r q.2) :
    ∑ q ∈ P, (Finset.univ.filter fun p : Bool × Equiv.Perm (Fin 3) ↦
      IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min q.1 q.2
        ha ha_sum p.1 p.2).card ≤ 6 * P.card := by
  calc ∑ q ∈ P, (Finset.univ.filter fun p : Bool × Equiv.Perm (Fin 3) ↦
          IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min q.1 q.2
            ha ha_sum p.1 p.2).card
      ≤ ∑ _q ∈ P, 6 := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        obtain ⟨h1max, h1min, h2max, h2min, hlt⟩ := hP q hq
        have h12 : q.1 ≠ q.2 := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
        exact card_simple_threeInsert_pair_le_six hm r hr_u hr_sum_u hr_sum_v hinj
          g_max g_min q.1 q.2 hmax_min h1max.symm h2max.symm h1min.symm h2min.symm h12
          hmax hmin hlt ha ha_sum
    _ = 6 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Rwd
