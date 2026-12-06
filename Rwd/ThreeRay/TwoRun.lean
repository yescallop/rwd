/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.ThreeRunExclusion

/-!
# Two-Run Geometric Exclusion and Fiberwise Bound (Theorem B)

This module formalizes the two-run geometric exclusion and fiberwise bound from Theorem B of
`notes/2026-12-04/010-compensated-three-run-count.md`, reusing the normalized residual-chain
machinery (`gapHeight`, `residualWalk`, `shiftResidual`, `revReflectResidual`) from
`Rwd.ThreeRunExclusion`:

* `twoInsertStepList` and `twoInsertPerm`: inserting two leftward horizontal steps `(-2*w₀, 0)`
  and `(-2*w₁, 0)` (`w₀, w₁ > 0`, `w₀ + w₁ = 1`) at distinct gaps `g₀, g₁` of a strictly
  `u`-monotone residual chain `r : Fin m → Plane`.
* `not_both_isSimpleWalk_twoInsert`: for any non-extremal gap `g` and weights `α + β = 1`, the
  paired placements `(g_max ← α, g ← β)` and `(g_min ← β, g ← α)` cannot both be simple.
* `card_simple_twoInsert_gap_le_two` and `sum_card_simple_twoInsert_le`: at most `2` of the `4`
  placements per `(g, {α, β})` are simple, yielding at most `6 * |I|` simple two-run placements
  across the `3` size-`{2, 1}` splits of three `A`-weights over any eligible gap set `I`.
-/

@[expose] public section

namespace Rwd

open Finset

/-! ### Section 1: Two-Insertion Step List and Permutation -/

/-- The `(m + 2)`-step list consisting of residual steps `r 0, ..., r (m - 1)` followed by two
leftward horizontal steps `(-2 * w₀, 0)` and `(-2 * w₁, 0)`. -/
def twoInsertStepList {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw_sum : w₀ + w₁ = 1) :
    StepList (m + 2) where
  steps := fun i ↦
    if h : i.val < m then r ⟨i.val, h⟩
    else if i.val = m then (-2 * w₀, 0)
    else (-2 * w₁, 0)
  nonzero := fun i ↦ by
    split_ifs with h1 h2
    · intro h0; have := hr_u ⟨i.val, h1⟩; rw [h0] at this; simp at this
    · intro h0; have := congrArg Prod.fst h0; simp at this; linarith
    · intro h0; have := congrArg Prod.fst h0; simp at this; linarith
  sum_eq_zero := by
    have hsum : ∀ f : Fin (m + 2) → Plane,
        ∑ i : Fin (m + 2), f i =
          (∑ j : Fin m, f ⟨j.val, by omega⟩) + f ⟨m, by omega⟩ + f ⟨m + 1, by omega⟩ := by
      intro f
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsum]
    have h1 : (∑ j : Fin m,
        (if h : j.val < m then r ⟨j.val, h⟩
         else if j.val = m then (-2 * w₀, 0) else (-2 * w₁, 0))) = ∑ j : Fin m, r j := by
      refine Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [h1]
    simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
      show ¬ (m + 1 < m) by omega, show ¬ (m + 1 = m) by omega]
    ext
    · simp only [Prod.fst_add, Prod.fst_sum, hr_sum_u, Prod.fst_zero]; linarith
    · simp only [Prod.snd_add, Prod.snd_sum, hr_sum_v, Prod.snd_zero]; ring

/-- Number of insertions from `{g₀, g₁}` strictly before position `k`. -/
def insCount2 {m : ℕ} (g₀ g₁ : Fin m) (k : ℕ) : ℕ :=
  (if g₀.val < k then 1 else 0) + (if g₁.val < k then 1 else 0)

lemma insCount2_le_two {m : ℕ} (g₀ g₁ : Fin m) (k : ℕ) : insCount2 g₀ g₁ k ≤ 2 := by
  unfold insCount2; split_ifs <;> omega

lemma insCount2_succ {m : ℕ} (g₀ g₁ : Fin m) (i : Fin m) :
    insCount2 g₀ g₁ (i.val + 1) =
      insCount2 g₀ g₁ i.val + (if i = g₀ then 1 else 0) + (if i = g₁ then 1 else 0) := by
  unfold insCount2
  have h0 : (g₀.val < i.val + 1) ↔ (g₀.val < i.val ∨ i = g₀) := by
    constructor
    · intro h; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext heq.symm)
    · rintro (h | rfl) <;> omega
  have h1 : (g₁.val < i.val + 1) ↔ (g₁.val < i.val ∨ i = g₁) := by
    constructor
    · intro h; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext heq.symm)
    · rintro (h | rfl) <;> omega
  by_cases hi0 : i = g₀ <;> by_cases hi1 : i = g₁ <;>
    simp [hi0, hi1, show g₀.val < i.val + 1 ↔ g₀.val < i.val ∨ i = g₀ from h0,
      show g₁.val < i.val + 1 ↔ g₁.val < i.val ∨ i = g₁ from h1] <;>
    split_ifs <;> omega

/-- List of labels in `Fin (m + 2)` placing `m` before `g₀` and `m + 1` before `g₁`. -/
def twoInsertList {m : ℕ} (g₀ g₁ : Fin m) : List (Fin (m + 2)) :=
  (List.finRange m).flatMap fun i ↦
    (if i = g₀ then [⟨m, by omega⟩] else []) ++
    (if i = g₁ then [⟨m + 1, by omega⟩] else []) ++
    [⟨i.val, by omega⟩]

lemma twoInsertList_take_length {m : ℕ} (g₀ g₁ : Fin m) (k : ℕ) (hk : k ≤ m) :
    ((List.finRange m).take k |>.flatMap fun i ↦
      (if i = g₀ then [(⟨m, by omega⟩ : Fin (m + 2))] else []) ++
      (if i = g₁ then [(⟨m + 1, by omega⟩ : Fin (m + 2))] else []) ++
      [(⟨i.val, by omega⟩ : Fin (m + 2))]).length = k + insCount2 g₀ g₁ k := by
  induction k with
  | zero => simp [insCount2]
  | succ k ih =>
    have hlt : k < m := by omega
    have htake : (List.finRange m).take (k + 1) =
        (List.finRange m).take k ++ [⟨k, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hlt])]
      simp
    rw [htake, List.flatMap_append, List.length_append, ih (by omega), List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have hsucc := insCount2_succ g₀ g₁ ⟨k, hlt⟩
    change insCount2 g₀ g₁ (k + 1) =
      insCount2 g₀ g₁ k + (if (⟨k, hlt⟩ : Fin m) = g₀ then 1 else 0) +
        (if (⟨k, hlt⟩ : Fin m) = g₁ then 1 else 0) at hsucc
    simp only [List.length_append, List.length_singleton]
    by_cases h0 : (⟨k, hlt⟩ : Fin m) = g₀ <;> by_cases h1 : (⟨k, hlt⟩ : Fin m) = g₁
    · simp only [ite_eq_left h0, ite_eq_left h1] at hsucc ⊢; simp; omega
    · simp only [ite_eq_left h0, ite_eq_right h1] at hsucc ⊢; simp; omega
    · simp only [ite_eq_right h0, ite_eq_left h1] at hsucc ⊢; simp; omega
    · simp only [ite_eq_right h0, ite_eq_right h1] at hsucc ⊢; simp; omega

lemma twoInsertList_length {m : ℕ} (g₀ g₁ : Fin m) :
    (twoInsertList g₀ g₁).length = m + 2 := by
  have h := twoInsertList_take_length g₀ g₁ m le_rfl
  rw [show (List.finRange m).take m = List.finRange m by simp] at h
  change (twoInsertList g₀ g₁).length = m + insCount2 g₀ g₁ m at h
  rw [h]; unfold insCount2; simp [g₀.isLt, g₁.isLt]

lemma mem_twoInsertList {m : ℕ} (g₀ g₁ : Fin m) (x : Fin (m + 2)) :
    x ∈ twoInsertList g₀ g₁ := by
  simp only [twoInsertList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
    List.mem_singleton]
  by_cases hx : x.val < m
  · exact ⟨⟨x.val, hx⟩, Or.inr (Fin.ext rfl)⟩
  · by_cases hxm : x.val = m
    · exact ⟨g₀, Or.inl (Or.inl (by simp [show x = ⟨m, by omega⟩ from Fin.ext hxm]))⟩
    · have hxm1 : x.val = m + 1 := by omega
      exact ⟨g₁, Or.inl (Or.inr (by simp [show x = ⟨m + 1, by omega⟩ from Fin.ext hxm1]))⟩

lemma twoInsertList_split {m : ℕ} (g₀ g₁ : Fin m) (i : Fin m) :
    ∃ pre suf : List (Fin (m + 2)),
      twoInsertList g₀ g₁ = pre ++
        ((if i = g₀ then [⟨m, by omega⟩] else []) ++
         (if i = g₁ then [⟨m + 1, by omega⟩] else []) ++
         [⟨i.val, by omega⟩]) ++ suf ∧
      pre.length = i.val + insCount2 g₀ g₁ i.val := by
  have hsplit : List.finRange m =
      (List.finRange m).take i.val ++ [i] ++ (List.finRange m).drop (i.val + 1) := by
    have h1 := (List.take_append_drop i.val (List.finRange m)).symm
    have h2 : (List.finRange m).drop i.val = i :: (List.finRange m).drop (i.val + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp [i.isLt])]; simp
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  let f : Fin m → List (Fin (m + 2)) := fun j ↦
    (if j = g₀ then [⟨m, by omega⟩] else []) ++
    (if j = g₁ then [⟨m + 1, by omega⟩] else []) ++
    [⟨j.val, by omega⟩]
  refine ⟨((List.finRange m).take i.val).flatMap f,
    ((List.finRange m).drop (i.val + 1)).flatMap f, ?_,
    twoInsertList_take_length g₀ g₁ i.val (le_of_lt i.isLt)⟩
  unfold twoInsertList
  conv_lhs => rw [hsplit]
  simp [f, List.flatMap_append, List.append_assoc]

/-- The permutation of `Fin (m + 2)` inserting `m` before `g₀` and `m + 1` before `g₁`. -/
noncomputable def twoInsertPerm {m : ℕ} (g₀ g₁ : Fin m) : Equiv.Perm (Fin (m + 2)) :=
  let L := twoInsertList g₀ g₁
  have hlen : L.length = m + 2 := twoInsertList_length g₀ g₁
  let f : Fin (m + 2) → Fin (m + 2) := fun k ↦ L[k.val]'(by omega)
  have hsurj : Function.Surjective f := fun x ↦ by
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp (mem_twoInsertList g₀ g₁ x)
    exact ⟨⟨k, hlen ▸ hk⟩, hxk⟩
  Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)

lemma twoInsertPerm_apply_step {m : ℕ} {g₀ g₁ : Fin m} (h01 : g₀ ≠ g₁) (i : Fin m) :
    twoInsertPerm g₀ g₁ ⟨i.val + insCount2 g₀ g₁ (i.val + 1), by
      have := insCount2_le_two g₀ g₁ (i.val + 1); have := i.isLt; omega⟩ = ⟨i.val, by omega⟩ := by
  obtain ⟨pre, suf, hEq, hpre⟩ := twoInsertList_split g₀ g₁ i
  have hsucc := insCount2_succ g₀ g₁ i
  change (twoInsertList g₀ g₁)[i.val + insCount2 g₀ g₁ (i.val + 1)]'_ = ⟨i.val, by omega⟩
  simp only [hEq]
  by_cases hi0 : i = g₀
  · subst hi0
    have hidx : i.val + insCount2 i g₁ (i.val + 1) = pre.length + 1 := by
      rw [hpre, hsucc]; simp [h01]; omega
    simp only [h01, ↓reduceIte, List.append_nil, List.singleton_append, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp [hidx]
  · by_cases hi1 : i = g₁
    · subst hi1
      have hidx : i.val + insCount2 g₀ i (i.val + 1) = pre.length + 1 := by
        rw [hpre, hsucc]; simp [h01.symm]; omega
      simp only [h01.symm, ↓reduceIte, List.nil_append, List.singleton_append, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp [hidx]
    · have hidx : i.val + insCount2 g₀ g₁ (i.val + 1) = pre.length := by
        rw [hpre, hsucc]; simp [hi0, hi1]
      simp only [hi0, hi1, ↓reduceIte, List.append_nil, List.nil_append, List.singleton_append,
        List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp [hpre, hsucc, hi0, hi1]

lemma twoInsertPerm_apply_ins0 {m : ℕ} {g₀ g₁ : Fin m} (h01 : g₀ ≠ g₁) :
    twoInsertPerm g₀ g₁ ⟨g₀.val + insCount2 g₀ g₁ g₀.val, by
      have := insCount2_le_two g₀ g₁ g₀.val; have := g₀.isLt; omega⟩ = ⟨m, by omega⟩ := by
  obtain ⟨pre, suf, hEq, hpre⟩ := twoInsertList_split g₀ g₁ g₀
  change (twoInsertList g₀ g₁)[g₀.val + insCount2 g₀ g₁ g₀.val]'_ = ⟨m, by omega⟩
  simp only [hEq, h01, ↓reduceIte, List.append_nil, List.singleton_append, List.append_assoc]
  rw [List.getElem_append_right (by omega)]
  simp [hpre]

lemma twoInsertPerm_apply_ins1 {m : ℕ} {g₀ g₁ : Fin m} (h01 : g₀ ≠ g₁) :
    twoInsertPerm g₀ g₁ ⟨g₁.val + insCount2 g₀ g₁ g₁.val, by
      have := insCount2_le_two g₀ g₁ g₁.val; have := g₁.isLt; omega⟩ = ⟨m + 1, by omega⟩ := by
  obtain ⟨pre, suf, hEq, hpre⟩ := twoInsertList_split g₀ g₁ g₁
  change (twoInsertList g₀ g₁)[g₁.val + insCount2 g₀ g₁ g₁.val]'_ = ⟨m + 1, by omega⟩
  simp only [hEq, h01.symm, ↓reduceIte, List.nil_append, List.singleton_append, List.append_assoc]
  rw [List.getElem_append_right (by omega)]
  simp [hpre]

/-- Waypoint formula for `twoInsertPerm` before any residual step `k ≤ m`. -/
lemma waypoint_twoInsert_before {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw_sum : w₀ + w₁ = 1)
    {g₀ g₁ : Fin m} (h01 : g₀ ≠ g₁) :
    ∀ k : ℕ, k ≤ m →
      (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).waypoint
        (twoInsertPerm g₀ g₁) (k + insCount2 g₀ g₁ k) =
      residualVert r k +
        (-(if g₀.val < k then 2 * w₀ else 0) - (if g₁.val < k then 2 * w₁ else 0), 0) := by
  let s := twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum
  let π := twoInsertPerm g₀ g₁
  intro k
  induction k with
  | zero =>
    intro _
    simp [insCount2, residualVert_zero, StepList.waypoint_zero]; rfl
  | succ k ih =>
    intro hk
    let i : Fin m := ⟨k, by omega⟩
    have hprev := ih (by omega)
    have hsucc := insCount2_succ g₀ g₁ i
    have hstep_slot := twoInsertPerm_apply_step h01 i
    have hstep_val : s.steps ⟨i.val, by omega⟩ = r i := by simp [s, twoInsertStepList, i.isLt]
    have h0_val : s.steps ⟨m, by omega⟩ = (-2 * w₀, 0) := by simp [s, twoInsertStepList]
    have h1_val : s.steps ⟨m + 1, by omega⟩ = (-2 * w₁, 0) := by
      simp [s, twoInsertStepList, show ¬ (m + 1 < m) by omega]
    have hres_succ := residualVert_succ r i
    have hlt_k1 : k + 1 + insCount2 g₀ g₁ (k + 1) = (k + insCount2 g₀ g₁ (k + 1)) + 1 := by omega
    have hwp_step : s.waypoint π (k + 1 + insCount2 g₀ g₁ (k + 1)) =
        s.waypoint π (k + insCount2 g₀ g₁ (k + 1)) + r i := by
      rw [hlt_k1]
      have hlt : k + insCount2 g₀ g₁ (k + 1) < m + 2 := by
        have := insCount2_le_two g₀ g₁ (k + 1); omega
      have hw := s.waypoint_succ π ⟨k + insCount2 g₀ g₁ (k + 1), hlt⟩
      change s.waypoint π (k + insCount2 g₀ g₁ (k + 1) + 1) = _ at hw
      rw [hw]; congr 1
      change s.steps (π ⟨i.val + insCount2 g₀ g₁ (i.val + 1), _⟩) = r i
      rw [hstep_slot, hstep_val]
    rw [hwp_step]
    by_cases hi0 : i = g₀
    · have hni1 : i ≠ g₁ := hi0 ▸ h01
      have hcnt : insCount2 g₀ g₁ (k + 1) = insCount2 g₀ g₁ k + 1 := by
        change insCount2 g₀ g₁ (i.val + 1) = insCount2 g₀ g₁ i.val + 1
        rw [hsucc]; simp [hi0, h01]
      have hlt : k + insCount2 g₀ g₁ k < m + 2 := by
        have := insCount2_le_two g₀ g₁ k; omega
      have hwp_ins : s.waypoint π (k + insCount2 g₀ g₁ (k + 1)) =
          s.waypoint π (k + insCount2 g₀ g₁ k) + (-2 * w₀, 0) := by
        rw [hcnt, show k + (insCount2 g₀ g₁ k + 1) = (k + insCount2 g₀ g₁ k) + 1 by omega]
        have hw := s.waypoint_succ π ⟨k + insCount2 g₀ g₁ k, hlt⟩
        change s.waypoint π (k + insCount2 g₀ g₁ k + 1) = _ at hw
        rw [hw]; congr 1
        have heq : (⟨k + insCount2 g₀ g₁ k, hlt⟩ : Fin (m + 2)) =
            ⟨g₀.val + insCount2 g₀ g₁ g₀.val, by
              have := insCount2_le_two g₀ g₁ g₀.val; have := g₀.isLt; omega⟩ := by
          apply Fin.ext; have : g₀.val = k := congrArg Fin.val hi0.symm; simp [this]
        rw [heq, twoInsertPerm_apply_ins0 h01, h0_val]
      rw [hwp_ins, hprev, hres_succ]
      have hg0 : g₀.val = k := congrArg Fin.val hi0.symm
      have hg1 : g₁.val ≠ k := fun h ↦ hni1 (Fin.ext h.symm)
      ext
      · simp only [Prod.fst_add, hg0, lt_self_iff_false, lt_add_iff_pos_right,
          Nat.zero_lt_one, ↓reduceIte, show (g₁.val < k + 1) ↔ (g₁.val < k) by omega]; ring
      · simp only [Prod.snd_add, add_zero]; ring
    · by_cases hi1 : i = g₁
      · have hcnt : insCount2 g₀ g₁ (k + 1) = insCount2 g₀ g₁ k + 1 := by
          change insCount2 g₀ g₁ (i.val + 1) = insCount2 g₀ g₁ i.val + 1
          rw [hsucc]; simp [hi1, h01.symm]
        have hlt : k + insCount2 g₀ g₁ k < m + 2 := by
          have := insCount2_le_two g₀ g₁ k; omega
        have hwp_ins : s.waypoint π (k + insCount2 g₀ g₁ (k + 1)) =
            s.waypoint π (k + insCount2 g₀ g₁ k) + (-2 * w₁, 0) := by
          rw [hcnt, show k + (insCount2 g₀ g₁ k + 1) = (k + insCount2 g₀ g₁ k) + 1 by omega]
          have hw := s.waypoint_succ π ⟨k + insCount2 g₀ g₁ k, hlt⟩
          change s.waypoint π (k + insCount2 g₀ g₁ k + 1) = _ at hw
          rw [hw]; congr 1
          have heq : (⟨k + insCount2 g₀ g₁ k, hlt⟩ : Fin (m + 2)) =
              ⟨g₁.val + insCount2 g₀ g₁ g₁.val, by
                have := insCount2_le_two g₀ g₁ g₁.val; have := g₁.isLt; omega⟩ := by
            apply Fin.ext; have : g₁.val = k := congrArg Fin.val hi1.symm; simp [this]
          rw [heq, twoInsertPerm_apply_ins1 h01, h1_val]
        rw [hwp_ins, hprev, hres_succ]
        have hg0 : g₀.val ≠ k := fun h ↦ hi0 (Fin.ext h.symm)
        have hg1 : g₁.val = k := congrArg Fin.val hi1.symm
        ext
        · simp only [Prod.fst_add, hg1, lt_self_iff_false, lt_add_iff_pos_right,
            Nat.zero_lt_one, ↓reduceIte, show (g₀.val < k + 1) ↔ (g₀.val < k) by omega]; ring
        · simp only [Prod.snd_add, add_zero]; ring
      · have hcnt : insCount2 g₀ g₁ (k + 1) = insCount2 g₀ g₁ k := by
          change insCount2 g₀ g₁ (i.val + 1) = insCount2 g₀ g₁ i.val
          rw [hsucc]; simp [hi0, hi1]
        rw [hcnt, hprev, hres_succ]
        have hg0 : g₀.val ≠ k := fun h ↦ hi0 (Fin.ext h.symm)
        have hg1 : g₁.val ≠ k := fun h ↦ hi1 (Fin.ext h.symm)
        ext
        · simp only [Prod.fst_add, show (g₀.val < k + 1) ↔ (g₀.val < k) by omega,
            show (g₁.val < k + 1) ↔ (g₁.val < k) by omega]; ring
        · simp; ring

/-- Continuous walk formula for `twoInsertStepList` on any residual step `[k, k + 1]`. -/
lemma walk_twoInsert_on_step {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw_sum : w₀ + w₁ = 1)
    {g₀ g₁ : Fin m} (h01 : g₀ ≠ g₁)
    (k : Fin m) {t : ℝ} (ht0 : (k.val : ℝ) ≤ t) (ht1 : t ≤ (k.val : ℝ) + 1) :
    (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).walk (twoInsertPerm g₀ g₁)
      (t + (insCount2 g₀ g₁ (k.val + 1) : ℝ)) =
    residualWalk r t +
      (-(if g₀.val ≤ k.val then 2 * w₀ else 0) - (if g₁.val ≤ k.val then 2 * w₁ else 0), 0) := by
  let s := twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum
  let π := twoInsertPerm g₀ g₁
  set c := insCount2 g₀ g₁ (k.val + 1)
  have hc_lt : k.val + c < m + 2 := by have := insCount2_le_two g₀ g₁ (k.val + 1); omega
  let slot : Fin (m + 2) := ⟨k.val + c, hc_lt⟩
  have hslot_lo : (slot.val : ℝ) ≤ t + (c : ℝ) := by simp [slot]; linarith
  have hslot_hi : t + (c : ℝ) ≤ (slot.val : ℝ) + 1 := by simp [slot]; linarith
  have hwalk_eq := s.walk_eq_on_Icc π slot ⟨hslot_lo, hslot_hi⟩
  have hstep_eq : s.steps (π slot) = r k := by
    change s.steps (twoInsertPerm g₀ g₁ ⟨k.val + insCount2 g₀ g₁ (k.val + 1), _⟩) = r k
    rw [twoInsertPerm_apply_step h01 k]
    simp [s, twoInsertStepList, k.isLt]
  have hwp_after : s.waypoint π (k.val + c) =
      residualVert r k.val +
        (-(if g₀.val ≤ k.val then 2 * w₀ else 0) - (if g₁.val ≤ k.val then 2 * w₁ else 0), 0) := by
    have hwp_k1 := waypoint_twoInsert_before r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum h01
      (k.val + 1) (by omega)
    have hlt_k1 : k.val + 1 + c = (k.val + c) + 1 := by omega
    have hw := s.waypoint_succ π slot
    change s.waypoint π (k.val + c + 1) = s.waypoint π (k.val + c) + s.steps (π slot) at hw
    rw [hstep_eq] at hw
    have hres_succ := residualVert_succ r k
    rw [hlt_k1, hw, hres_succ] at hwp_k1
    have hle0 : (g₀.val < k.val + 1) ↔ (g₀.val ≤ k.val) := by omega
    have hle1 : (g₁.val < k.val + 1) ↔ (g₁.val ≤ k.val) := by omega
    simp only [hle0, hle1] at hwp_k1
    ext
    · have := congrArg Prod.fst hwp_k1; simp at this ⊢; linarith
    · have := congrArg Prod.snd hwp_k1; simp at this ⊢; linarith
  rw [hwalk_eq, hstep_eq, show slot.val = k.val + c from rfl, hwp_after,
    residualWalk_eq_on_Icc r k ht0 ht1]
  have htsub : t + (c : ℝ) - ((k.val + c : ℕ) : ℝ) = t - (k.val : ℝ) := by push_cast; ring
  rw [htsub]
  ext
  · simp; ring
  · simp

/-! ### Section 2: Two-Run Exclusion (Order 1 and General Cyclic Order) -/

/-- Order 1 two-run geometric exclusion: when `g = 0` and `g_max.val < g_min.val`, the walks
`(g_max ← α, 0 ← β)` and `(g_min ← β, 0 ← α)` cannot both be simple. -/
theorem not_both_isSimpleWalk_twoInsert_order1 {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (hgh_inj : Function.Injective (gapHeight r))
    (g_max g_min : Fin m)
    (hmax : ∀ g : Fin m, gapHeight r g ≤ gapHeight r g_max)
    (hmin : ∀ g : Fin m, gapHeight r g_min ≤ gapHeight r g)
    (hmax0 : g_max ≠ 0) (hmin0 : g_min ≠ 0) (hord : g_max.val < g_min.val)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) :
    ¬ ((twoInsertStepList r hr_u hr_sum_u hr_sum_v hα hβ hsum).IsSimpleWalk
        (twoInsertPerm g_max 0) ∧
       (twoInsertStepList r hr_u hr_sum_u hr_sum_v hβ hα (by linarith)).IsSimpleWalk
        (twoInsertPerm g_min 0)) := by
  rintro ⟨hsimp1, hsimp4⟩
  let s1 := twoInsertStepList r hr_u hr_sum_u hr_sum_v hα hβ hsum
  let π1 := twoInsertPerm g_max 0
  let s4 := twoInsertStepList r hr_u hr_sum_u hr_sum_v hβ hα (by linarith)
  let π4 := twoInsertPerm g_min 0
  -- Height `h0 = gapHeight r 0 = 0`, with `gapHeight r g_min < 0 < gapHeight r g_max`.
  have h0_eq : gapHeight r 0 = 0 := by simp [gapHeight]
  have hmax_pos : 0 < gapHeight r g_max := by
    rw [← h0_eq]; exact lt_of_le_of_ne (hmax 0) (fun h ↦ hmax0 (hgh_inj h.symm))
  have hmin_neg : gapHeight r g_min < 0 := by
    rw [← h0_eq]; exact lt_of_le_of_ne (hmin 0) (fun h ↦ hmin0 (hgh_inj h))
  -- By IVT on `[g_max, g_min]`, some `t* ∈ (g_max, g_min)` has `(residualWalk r t*).2 = 0`.
  have hcont_v : ContinuousOn (fun t ↦ (residualWalk r t).2)
      (Set.Icc (g_max.val : ℝ) (g_min.val : ℝ)) :=
    continuous_snd.comp_continuousOn ((continuousOn_residualWalk_Icc r).mono fun t ht ↦
      ⟨le_trans (Nat.cast_nonneg _) ht.1,
     le_trans ht.2 (by exact_mod_cast le_of_lt g_min.isLt)⟩)
  have hv_max : (residualWalk r (g_max.val : ℝ)).2 = gapHeight r g_max := by
    rw [residualWalk_nat r (le_of_lt g_max.isLt), residualVert_snd_eq_gapHeight]
  have hv_min : (residualWalk r (g_min.val : ℝ)).2 = gapHeight r g_min := by
    rw [residualWalk_nat r (le_of_lt g_min.isLt), residualVert_snd_eq_gapHeight]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (residualWalk r (g_min.val : ℝ)).2
      (residualWalk r (g_max.val : ℝ)).2 := by
    rw [hv_min, hv_max]; exact ⟨le_of_lt hmin_neg, le_of_lt hmax_pos⟩
  obtain ⟨tstar, htstar_Icc, htstar_v⟩ :=
    intermediate_value_Icc' (by exact_mod_cast le_of_lt hord) hcont_v h0_mem
  have htstar_gt_max : (g_max.val : ℝ) < tstar := lt_of_le_of_ne htstar_Icc.1 fun h ↦ by
    dsimp only at htstar_v; rw [← h, hv_max] at htstar_v; linarith
  have htstar_lt_min : tstar < (g_min.val : ℝ) := lt_of_le_of_ne htstar_Icc.2 fun h ↦ by
    dsimp only at htstar_v; rw [h, hv_min] at htstar_v; linarith
  -- Locate the step `k : Fin m` containing `tstar` (`g_max.val ≤ k.val < g_min.val`).
  let k_nat : ℕ := ⌊tstar⌋₊
  have hk_ge_max : g_max.val ≤ k_nat := Nat.le_floor (le_of_lt htstar_gt_max)
  have hk_lt_min : k_nat < g_min.val :=
    (Nat.floor_lt (le_trans (Nat.cast_nonneg _) htstar_Icc.1)).mpr htstar_lt_min
  let k : Fin m := ⟨k_nat, lt_trans hk_lt_min g_min.isLt⟩
  have ht_lo : (k.val : ℝ) ≤ tstar := Nat.floor_le (le_trans (Nat.cast_nonneg _) htstar_Icc.1)
  have ht_hi : tstar ≤ (k.val : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one tstar)
  -- `L := (residualWalk r tstar).1` satisfies `0 < L < 2`.
  set L : ℝ := (residualWalk r tstar).1
  have hL_pos : 0 < L := by
    have h0 : (residualWalk r 0).1 = 0 := by
      rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, residualWalk_nat r (Nat.zero_le m),
        residualVert_zero]; simp
    rw [← h0]
    exact residualWalk_u_strictMonoOn r hr_u ⟨le_rfl, by exact_mod_cast Nat.zero_le m⟩
      ⟨le_trans (Nat.cast_nonneg _) htstar_Icc.1,
       le_trans htstar_Icc.2 (by exact_mod_cast le_of_lt g_min.isLt)⟩
      (lt_of_le_of_lt (Nat.cast_nonneg _) htstar_gt_max)
  have hL_lt2 : L < 2 := by
    have hm_u : (residualWalk r (m : ℝ)).1 = 2 := by
      rw [residualWalk_nat r le_rfl, residualVert_self r, Prod.fst_sum, hr_sum_u]
    rw [← hm_u]
    exact residualWalk_u_strictMonoOn r hr_u
      ⟨le_trans (Nat.cast_nonneg _) htstar_Icc.1,
       le_trans htstar_Icc.2 (by exact_mod_cast le_of_lt g_min.isLt)⟩
      ⟨by exact_mod_cast Nat.zero_le m, le_rfl⟩
      (lt_of_lt_of_le htstar_lt_min (by exact_mod_cast le_of_lt g_min.isLt))
  -- Check the horizontal segment at gap `0` in `s1` (`H1 = [-2*β, 0] × {0}` at time `[0, 1]`)
  -- and in `s4` (`H4 = [-2*α, 0] × {0}` at time `[0, 1]`).
  have hslot0_1 : π1 ⟨0, by omega⟩ = ⟨m + 1, by omega⟩ := by
    have h := twoInsertPerm_apply_ins1 (m := m) (g₀ := g_max) (g₁ := 0) hmax0
    simpa [insCount2] using h
  have hslot0_4 : π4 ⟨0, by omega⟩ = ⟨m + 1, by omega⟩ := by
    have h := twoInsertPerm_apply_ins1 (m := m) (g₀ := g_min) (g₁ := 0) hmin0
    simpa [insCount2] using h
  have hwalk1_0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, s1.walk π1 u = (-2 * β * u, 0) := by
    intro u hu
    rw [s1.walk_eq_on_Icc π1 ⟨0, by omega⟩ ⟨by simpa using hu.1, by simpa using hu.2⟩,
      hslot0_1]
    simp [s1, twoInsertStepList, StepList.waypoint_zero, show ¬ (m + 1 < m) by omega]
    ring
  have hwalk4_0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, s4.walk π4 u = (-2 * α * u, 0) := by
    intro u hu
    rw [s4.walk_eq_on_Icc π4 ⟨0, by omega⟩ ⟨by simpa using hu.1, by simpa using hu.2⟩,
      hslot0_4]
    simp [s4, twoInsertStepList, StepList.waypoint_zero, show ¬ (m + 1 < m) by omega]
    ring
  -- In `s1`: at time `t1 = tstar + 2`, `s1.walk π1 t1 = (L - 2*α - 2*β, 0) = (L - 2, 0)`.
  -- Wait: `L - 2 ∈ (-2, 0)`! If `L - 2 ≥ -2*β` (i.e., `L ≥ 2*α`), then `(L - 2, 0)` hits `H1`!
  have hk_ge_max' : g_max.val ≤ k.val := hk_ge_max
  have hk_lt_min' : k.val < g_min.val := hk_lt_min
  have hcnt1 : insCount2 g_max 0 (k.val + 1) = 2 := by
    unfold insCount2
    have h1 : g_max.val < k.val + 1 := by omega
    simp [h1]
  have hw1_tstar : s1.walk π1 (tstar + 2) = (L - 2, 0) := by
    have h := walk_twoInsert_on_step r hr_u hr_sum_u hr_sum_v hα hβ hsum hmax0 k ht_lo ht_hi
    rw [hcnt1] at h
    push_cast at h
    rw [h]
    have h0le : (0 : Fin m).val ≤ k.val := Nat.zero_le _
    ext
    · simp only [Prod.fst_add, ite_eq_left hk_ge_max', ite_eq_left h0le, L]; linarith
    · simp only [Prod.snd_add, htstar_v, add_zero]
  have hcnt4 : insCount2 g_min 0 (k.val + 1) = 1 := by
    unfold insCount2
    have h1 : ¬ (g_min.val < k.val + 1) := by omega
    simp [h1]
  have hw4_tstar : s4.walk π4 (tstar + 1) = (L - 2 * α, 0) := by
    have h := walk_twoInsert_on_step r hr_u hr_sum_u hr_sum_v hβ hα (by linarith)
      hmin0 k ht_lo ht_hi
    rw [hcnt4] at h
    push_cast at h
    rw [h]
    have hnot : ¬ (g_min.val ≤ k.val) := by omega
    have h0le : (0 : Fin m).val ≤ k.val := Nat.zero_le _
    ext
    · simp only [Prod.fst_add, ite_eq_right hnot, ite_eq_left h0le, L]; ring
    · simp only [Prod.snd_add, htstar_v, add_zero]
  -- Now compare `L` with `2 * α`!
  by_cases hL : 2 * α ≤ L
  · -- Contradict `hsimp1` via `u = (2 - L) / (2 * β) ∈ (0, 1]`.
    let u : ℝ := (2 - L) / (2 * β)
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
    have hu_lt : u < (m + 2 : ℕ) :=
      lt_of_le_of_lt hu_mem.2 (by exact_mod_cast (by omega : 1 < m + 2))
    have ht1_lt : tstar + 2 < (m + 2 : ℕ) := by
      have : tstar < (m : ℝ) :=
        lt_of_lt_of_le htstar_lt_min (by exact_mod_cast le_of_lt g_min.isLt)
      push_cast; linarith
    have heq_w : s1.walk π1 u = s1.walk π1 (tstar + 2) := by
      rw [hwalk1_0 u hu_mem, hw1_tstar]
      ext
      · simp only [u]; field_simp [ne_of_gt hβ]; ring
      · rfl
    have hinj := (s1.isSimpleWalk_iff_injOn_Ico (by omega) π1).mp hsimp1
    have hu_eq : u = tstar + 2 := hinj ⟨hu_mem.1, hu_lt⟩
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) g_max.val], ht1_lt⟩ heq_w
    linarith [hu_mem.2, Nat.cast_nonneg (α := ℝ) g_max.val]
  · -- `L < 2 * α`: contradict `hsimp4` via `u = (2 * α - L) / (2 * α) ∈ (0, 1)`!
    push Not at hL
    let u : ℝ := (2 * α - L) / (2 * α)
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
    have hu_lt : u < (m + 2 : ℕ) :=
      lt_of_le_of_lt hu_mem.2 (by exact_mod_cast (by omega : 1 < m + 2))
    have ht4_lt : tstar + 1 < (m + 2 : ℕ) := by
      have : tstar < (m : ℝ) :=
        lt_of_lt_of_le htstar_lt_min (by exact_mod_cast le_of_lt g_min.isLt)
      push_cast; linarith
    have heq_w : s4.walk π4 u = s4.walk π4 (tstar + 1) := by
      rw [hwalk4_0 u hu_mem, hw4_tstar]
      ext
      · simp only [u]; field_simp [ne_of_gt hα]; ring
      · rfl
    have hinj := (s4.isSimpleWalk_iff_injOn_Ico (by omega) π4).mp hsimp4
    have hu_eq : u = tstar + 1 := hinj ⟨hu_mem.1, hu_lt⟩
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) g_max.val], ht4_lt⟩ heq_w
    have hgmax_pos : (1 : ℝ) ≤ (g_max.val : ℝ) := by
      have : 1 ≤ g_max.val := Nat.pos_of_ne_zero fun h ↦ hmax0 (Fin.ext h)
      exact_mod_cast this
    linarith [hu_mem.2]

/-- Cyclic shift invariance for two-insertion walks. -/
lemma isSimpleWalk_twoInsert_shift {m : ℕ} [NeZero m] (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw_sum : w₀ + w₁ = 1)
    (g₀ g₁ sh : Fin m) (h01 : g₀ ≠ g₁)
    (hsimp : (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).IsSimpleWalk
      (twoInsertPerm g₀ g₁)) :
    (twoInsertStepList (shiftResidual r sh)
      (fun i ↦ hr_u (i + sh))
      (by simpa [shiftResidual] using
        (Equiv.sum_comp (Equiv.addRight sh) fun i ↦ (r i).1).trans hr_sum_u)
      (by simpa [shiftResidual] using
        (Equiv.sum_comp (Equiv.addRight sh) fun i ↦ (r i).2).trans hr_sum_v)
      hw₀ hw₁ hw_sum).IsSimpleWalk (twoInsertPerm (g₀ - sh) (g₁ - sh)) := by
  let s := twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum
  let r' := shiftResidual r sh
  have hr'_u : ∀ i : Fin m, 0 < (r' i).1 := fun i ↦ hr_u (i + sh)
  have hr'_sum_u : ∑ i : Fin m, (r' i).1 = 2 := by
    simpa [r', shiftResidual] using
      (Equiv.sum_comp (Equiv.addRight sh) fun i ↦ (r i).1).trans hr_sum_u
  have hr'_sum_v : ∑ i : Fin m, (r' i).2 = 0 := by
    simpa [r', shiftResidual] using
      (Equiv.sum_comp (Equiv.addRight sh) fun i ↦ (r i).2).trans hr_sum_v
  let s' := twoInsertStepList r' hr'_u hr'_sum_u hr'_sum_v hw₀ hw₁ hw_sum
  let ρ : Equiv.Perm (Fin (m + 2)) :=
    { toFun := fun x ↦ if hx : x.val < m then ⟨((⟨x.val, hx⟩ : Fin m) + sh).val,
        lt_trans ((⟨x.val, hx⟩ : Fin m) + sh).isLt (by omega)⟩ else x
      invFun := fun x ↦ if hx : x.val < m then ⟨((⟨x.val, hx⟩ : Fin m) - sh).val,
        lt_trans ((⟨x.val, hx⟩ : Fin m) - sh).isLt (by omega)⟩ else x
      left_inv := fun x ↦ by
        by_cases hx : x.val < m
        · simp only [dite_eq_left hx, dite_eq_left ((⟨x.val, hx⟩ : Fin m) + sh).isLt]
          apply Fin.ext; simp only [Fin.val_mk, Fin.eta, add_sub_cancel_right]
        · simp only [dite_eq_right hx]
      right_inv := fun x ↦ by
        by_cases hx : x.val < m
        · simp only [dite_eq_left hx, dite_eq_left ((⟨x.val, hx⟩ : Fin m) - sh).isLt]
          apply Fin.ext; simp only [Fin.val_mk, Fin.eta, sub_add_cancel]
        · simp only [dite_eq_right hx] }
  have hs'_eq : s' = s.relabel ρ := by
    have hsteps : s'.steps = (s.relabel ρ).steps := by
      funext x
      simp only [StepList.relabel, s', s, twoInsertStepList, ρ, Equiv.coe_fn_mk]
      by_cases hx : x.val < m
      · simp only [dite_eq_left hx, dite_eq_left ((⟨x.val, hx⟩ : Fin m) + sh).isLt]; rfl
      · simp only [dite_eq_right hx]
    have : ∀ (a b : StepList (m + 2)), a.steps = b.steps → a = b := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
    exact this _ _ hsteps
  have hshift_pos : ∃ k : Fin (m + 2),
      ∀ j : Fin (m + 2), ρ (twoInsertPerm (g₀ - sh) (g₁ - sh) j) = twoInsertPerm g₀ g₁ (j + k) := by
    let k : Fin (m + 2) := ⟨sh.val + insCount2 g₀ g₁ sh.val, by
      have := insCount2_le_two g₀ g₁ sh.val; have := sh.isLt; omega⟩
    refine ⟨k, ?_⟩
    -- Both sides are bijections `Fin (m + 2) → Fin (m + 2)` matching at every residual step and
    -- both insertion slots.
    have h01' : g₀ - sh ≠ g₁ - sh := fun h ↦ h01 (sub_left_inj.mp h)
    -- Verify the cyclic list rotation identity directly on `twoInsertList`.
    let L := twoInsertList g₀ g₁
    let L' := twoInsertList (g₀ - sh) (g₁ - sh)
    have hL_len : L.length = m + 2 := twoInsertList_length g₀ g₁
    have hL'_len : L'.length = m + 2 := twoInsertList_length (g₀ - sh) (g₁ - sh)
    have hrot_list : L'.map ρ = L.drop k.val ++ L.take k.val := by
      have hfin : (List.finRange m).map (fun i : Fin m ↦ i + sh) =
          (List.finRange m).drop sh.val ++ (List.finRange m).take sh.val := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_append,
            List.length_drop, List.length_finRange, List.getElem_drop, List.getElem_take]
          have hidx_lt : idx < m := by simpa using h1
          by_cases hlt : idx < m - sh.val
          · rw [dite_eq_left hlt]
            apply Fin.ext; simp only [Fin.val_add, Fin.val_cast]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [dite_eq_right hlt]
            apply Fin.ext; simp only [Fin.val_add, Fin.val_cast]
            have h1' : idx + sh.val = m + (idx - (m - sh.val)) := by omega
            rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hmap_block : ∀ i : Fin m,
          ((if i = g₀ - sh then [(⟨m, by omega⟩ : Fin (m + 2))] else []) ++
           (if i = g₁ - sh then [(⟨m + 1, by omega⟩ : Fin (m + 2))] else []) ++
           [(⟨i.val, by omega⟩ : Fin (m + 2))]).map ρ =
          (if i + sh = g₀ then [(⟨m, by omega⟩ : Fin (m + 2))] else []) ++
          (if i + sh = g₁ then [(⟨m + 1, by omega⟩ : Fin (m + 2))] else []) ++
          [(⟨(i + sh).val, lt_trans (i + sh).isLt (by omega)⟩ : Fin (m + 2))] := by
        intro i
        have h0 : (i = g₀ - sh) ↔ (i + sh = g₀) := eq_sub_iff_add_eq
        have h1 : (i = g₁ - sh) ↔ (i + sh = g₁) := eq_sub_iff_add_eq
        simp only [List.map_append, List.map_cons, List.map_nil, h0, h1]
        congr 1
        · congr 1
          · by_cases hc : i + sh = g₀ <;> simp [hc, ρ]
          · by_cases hc : i + sh = g₁ <;> simp [hc, ρ, show ¬ (m + 1 < m) by omega]
        · simp [ρ, i.isLt]
      have hL'_map : L'.map ρ = ((List.finRange m).map (fun i : Fin m ↦ i + sh)).flatMap
          (fun j : Fin m ↦
            (if j = g₀ then [⟨m, by omega⟩] else []) ++
            (if j = g₁ then [⟨m + 1, by omega⟩] else []) ++
            [⟨j.val, by omega⟩]) := by
        simp only [L', twoInsertList, List.map_flatMap, List.flatMap_map]
        congr 1; funext i; exact hmap_block i
      rw [hL'_map, hfin, List.flatMap_append]
      have htake_drop : L = ((List.finRange m).take sh.val).flatMap
          (fun j : Fin m ↦
            (if j = g₀ then [(⟨m, by omega⟩ : Fin (m + 2))] else []) ++
            (if j = g₁ then [(⟨m + 1, by omega⟩ : Fin (m + 2))] else []) ++
            [(⟨j.val, by omega⟩ : Fin (m + 2))]) ++
          ((List.finRange m).drop sh.val).flatMap
          (fun j : Fin m ↦
            (if j = g₀ then [(⟨m, by omega⟩ : Fin (m + 2))] else []) ++
            (if j = g₁ then [(⟨m + 1, by omega⟩ : Fin (m + 2))] else []) ++
            [(⟨j.val, by omega⟩ : Fin (m + 2))]) := by
        unfold L twoInsertList
        rw [← List.flatMap_append, List.take_append_drop]
      have htake_len : (((List.finRange m).take sh.val).flatMap
          (fun j : Fin m ↦
            (if j = g₀ then [(⟨m, by omega⟩ : Fin (m + 2))] else []) ++
            (if j = g₁ then [(⟨m + 1, by omega⟩ : Fin (m + 2))] else []) ++
            [(⟨j.val, by omega⟩ : Fin (m + 2))])).length = k.val :=
        twoInsertList_take_length g₀ g₁ sh.val (le_of_lt sh.isLt)
      conv_rhs => rw [htake_drop]
      rw [← htake_len, List.drop_left' rfl, List.take_left' rfl]
    intro j
    change ρ (L'[j.val]'_) = L[(j + k).val]'_
    have hlhs : ρ (L'[j.val]'(by omega)) = (L'.map ρ)[j.val]'(by simp [hL'_len]) := by
      simp [List.getElem_map]
    rw [hlhs]
    have hidx : (L'.map ρ)[j.val]'(by simp [hL'_len]) =
        (L.drop k.val ++ L.take k.val)[j.val]'(by rw [← hrot_list]; simp [hL'_len]) := by
      congr 1
    rw [hidx, List.getElem_append]
    by_cases hlt : j.val < (L.drop k.val).length
    · rw [dite_eq_left hlt, List.getElem_drop]
      have hadd : (j + k).val = k.val + j.val := by
        simp only [Fin.val_add]
        have : j.val + k.val < m + 2 := by simp [hL_len] at hlt; omega
        rw [Nat.mod_eq_of_lt this]; omega
      congr 1; exact hadd.symm
    · rw [dite_eq_right hlt, List.getElem_take]
      have hadd : (j + k).val = j.val - (m + 2 - k.val) := by
        simp only [Fin.val_add]
        have hge : m + 2 ≤ j.val + k.val := by simp [hL_len] at hlt; omega
        have h1 : j.val + k.val = (m + 2) + (j.val - (m + 2 - k.val)) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [List.length_drop, hL_len]
      congr 1; exact hadd.symm
  obtain ⟨k, hk⟩ := hshift_pos
  change s'.IsSimpleWalk (twoInsertPerm (g₀ - sh) (g₁ - sh))
  rw [hs'_eq, StepList.isSimpleWalk_relabel]
  have hperm_eq : ρ * twoInsertPerm (g₀ - sh) (g₁ - sh) =
      twoInsertPerm g₀ g₁ * dihedralHom (m + 1) (.r k) := by
    ext j; exact congrArg Fin.val (hk j)
  rw [hperm_eq]
  exact (s.isSimpleWalk_comp_dihedral (twoInsertPerm g₀ g₁)
    (by rw [← range_dihedralHom (m + 1)]; exact ⟨.r k, rfl⟩)).mpr hsimp

/-- Reversal + vertical reflection invariance for two-insertion walks. -/
lemma isSimpleWalk_twoInsert_revReflect {m : ℕ} [NeZero m] (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw_sum : w₀ + w₁ = 1)
    (g₀ g₁ : Fin m) (h01 : g₀ ≠ g₁)
    (hsimp : (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).IsSimpleWalk
      (twoInsertPerm g₀ g₁)) :
    (twoInsertStepList (revReflectResidual r)
      (fun i ↦ by simpa [revReflectResidual, reflectV] using hr_u i.rev)
      (by
        have h1 : ∀ i : Fin m, (revReflectResidual r i).1 = (r i.rev).1 :=
          fun _ ↦ by simp [revReflectResidual, reflectV]
        simp_rw [h1]
        exact (Equiv.sum_comp Fin.revPerm fun i ↦ (r i).1).trans hr_sum_u)
      (by
        have h1 : ∀ i : Fin m, (revReflectResidual r i).2 = -(r i.rev).2 :=
          fun _ ↦ by simp [revReflectResidual, reflectV]
        simp_rw [h1, Finset.sum_neg_distrib]
        have h2 : ∑ x : Fin m, (r x.rev).2 = ∑ x : Fin m, (r x).2 :=
          Equiv.sum_comp Fin.revPerm fun i ↦ (r i).2
        rw [h2, hr_sum_v, neg_zero])
      hw₀ hw₁ hw_sum).IsSimpleWalk (twoInsertPerm (-g₀) (-g₁)) := by
  let s := twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum
  let r' := revReflectResidual r
  have hr'_u : ∀ i : Fin m, 0 < (r' i).1 :=
    fun i ↦ by simpa [r', revReflectResidual, reflectV] using hr_u i.rev
  have hr'_sum_u : ∑ i : Fin m, (r' i).1 = 2 := by
    have h1 : ∀ i : Fin m, (r' i).1 = (r i.rev).1 :=
      fun _ ↦ by simp [r', revReflectResidual, reflectV]
    simp_rw [h1]
    exact (Equiv.sum_comp Fin.revPerm fun i ↦ (r i).1).trans hr_sum_u
  have hr'_sum_v : ∑ i : Fin m, (r' i).2 = 0 := by
    have h1 : ∀ i : Fin m, (r' i).2 = -(r i.rev).2 :=
      fun _ ↦ by simp [r', revReflectResidual, reflectV]
    simp_rw [h1, Finset.sum_neg_distrib]
    have h2 : ∑ x : Fin m, (r x.rev).2 = ∑ x : Fin m, (r x).2 :=
      Equiv.sum_comp Fin.revPerm fun i ↦ (r i).2
    rw [h2, hr_sum_v, neg_zero]
  have hrev_eq : ∀ i : Fin m, i.rev = -(i + 1) := fun i ↦ by
    apply Fin.ext
    have h1val : (1 : Fin m).val = 1 := by
      by_cases hm1 : m = 1
      · subst hm1; omega
      · rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_rev, Fin.val_neg]
    by_cases hlast : i.val + 1 = m
    · have h0 : i + 1 = 0 := by apply Fin.ext; rw [Fin.val_add, h1val, hlast, Nat.mod_self]; rfl
      simp [h0]; omega
    · have hlt : i.val + 1 < m := by omega
      have hadd : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      have hne0 : i + 1 ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; rw [hadd] at this; simp at this
      simp [hne0, hadd]
  let s' := twoInsertStepList r' hr'_u hr'_sum_u hr'_sum_v hw₀ hw₁ hw_sum
  -- Reflect `s` vertically (`reflectV`), then reverse & shift via dihedral group `D_{m+2}`.
  let sRefl : StepList (m + 2) := s.mapLinear reflectV
  have hsimp_refl : sRefl.IsSimpleWalk (twoInsertPerm g₀ g₁) :=
    (s.isSimpleWalk_mapLinear reflectV (twoInsertPerm g₀ g₁)).mpr hsimp
  -- Relabeling `ρ` on `Fin (m + 2)`: `i < m ↦ (-(i + 1))`, and fixes `m, m + 1`.
  let ρ : Equiv.Perm (Fin (m + 2)) :=
    { toFun := fun x ↦
        if hx : x.val < m then ⟨(-((⟨x.val, hx⟩ : Fin m) + 1)).val, by omega⟩ else x
      invFun := fun x ↦
        if hx : x.val < m then ⟨(-((⟨x.val, hx⟩ : Fin m) + 1)).val, by omega⟩ else x
      left_inv := fun x ↦ by
        by_cases hx : x.val < m
        · simp only [dite_eq_left hx, Fin.is_lt, dite_eq_left]
          apply Fin.ext; simp only
          have : -(-(⟨x.val, hx⟩ + 1) + 1) = (⟨x.val, hx⟩ : Fin m) := by abel
          rw [this]
        · simp only [dite_eq_right hx]
      right_inv := fun x ↦ by
        by_cases hx : x.val < m
        · simp only [dite_eq_left hx, Fin.is_lt, dite_eq_left]
          apply Fin.ext; simp only
          have : -(-(⟨x.val, hx⟩ + 1) + 1) = (⟨x.val, hx⟩ : Fin m) := by abel
          rw [this]
        · simp only [dite_eq_right hx] }
  have hs'_eq : s' = sRefl.relabel ρ := by
    have hsteps : s'.steps = (sRefl.relabel ρ).steps := by
      funext x
      simp only [StepList.relabel, s', sRefl, StepList.mapLinear, s, twoInsertStepList, ρ,
        Equiv.coe_fn_mk]
      by_cases hx : x.val < m
      · simp only [dite_eq_left hx, dite_eq_left (-(⟨x.val, hx⟩ + 1 : Fin m)).isLt, r',
          revReflectResidual]
        congr 2; exact hrev_eq ⟨x.val, hx⟩
      · simp only [dite_eq_right hx]
        split_ifs <;> simp [reflectV]
    have : ∀ (a b : StepList (m + 2)), a.steps = b.steps → a = b := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
    exact this _ _ hsteps
  -- Show `(twoInsertList (-g₀) (-g₁)).map ρ` is the reverse of a cyclic shift of `L`.
  let L := twoInsertList g₀ g₁
  let L' := twoInsertList (-g₀) (-g₁)
  have hL_len : L.length = m + 2 := twoInsertList_length g₀ g₁
  have hL'_len : L'.length = m + 2 := twoInsertList_length (-g₀) (-g₁)
  -- Key reversal identity: reversing `twoInsertList g₀ g₁` puts insertion `m` AFTER `g₀ - 1`,
  -- i.e. BEFORE `-(g₀ - 1) - 1 = -g₀` in the reversed order!
  let sh : Fin (m + 2) := ⟨insCount2 g₀ g₁ 1, by
    have := insCount2_le_two g₀ g₁ 1; omega⟩
  have hrev_list : L'.map ρ = (L.drop sh.val ++ L.take sh.val).reverse := by
    -- Compute `((List.finRange m).drop 1 ++ (List.finRange m).take 1).reverse`:
    -- Wait: for `i : Fin m`, `-(i + 1)` maps `0 ↦ m-1, 1 ↦ m-2, ..., m-1 ↦ 0`!
    -- Wait: in `L`, each `j` has `[ins_j] ++ [j]`. Reversing gives `[j] ++ [ins_j].reverse`.
    -- Shifting by `1` element (moving `[ins_0]` to the end) aligns `[j] ++ [ins_{j+1}]`!
    -- Actually, `[ins_j]` has length ≤ 1 (since `g₀ ≠ g₁`), so `[ins_j].reverse = [ins_j]`!
    have hfin_rev :
        (List.finRange m).map (fun i : Fin m ↦ -(i + 1)) = (List.finRange m).reverse := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_reverse,
          List.length_finRange]
        apply Fin.ext
        have h1val : (1 : Fin m).val = 1 := by
          by_cases hm1 : m = 1
          · subst hm1; omega
          · rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have hidx_lt : idx < m := by simpa using h1
        have hcast : Fin.cast (List.length_finRange) ⟨idx, by simp at h1; simpa using h1⟩ =
            (⟨idx, hidx_lt⟩ : Fin m) := Fin.ext rfl
        rw [hcast]
        by_cases hlast : idx + 1 = m
        · have h0 : (⟨idx, hidx_lt⟩ + 1 : Fin m) = 0 := by
            apply Fin.ext; rw [Fin.val_add, h1val, hlast, Nat.mod_self]; rfl
          rw [h0, neg_zero]; simp; omega
        · have hlt : idx + 1 < m := by omega
          have hadd : (⟨idx, hidx_lt⟩ + 1 : Fin m).val = idx + 1 := by
            rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
          have hne0 : (⟨idx, hidx_lt⟩ + 1 : Fin m) ≠ 0 := fun h ↦ by
            have := congrArg Fin.val h; rw [hadd] at this; simp at this
          rw [Fin.val_neg, ite_eq_right hne0, hadd]; simp; omega
    -- Write `L.drop sh.val ++ L.take sh.val` explicitly as `flatMap` over `finRange m` where
    -- each `j` emits `[j] ++ [ins_{j+1}]`!
    let insOf : Fin m → List (Fin (m + 2)) := fun g ↦
      (if g = g₀ then [⟨m, by omega⟩] else []) ++
      (if g = g₁ then [⟨m + 1, by omega⟩] else [])
    have hins_rev : ∀ g : Fin m, (insOf g).reverse = insOf g := by
      intro g; unfold insOf
      by_cases h0 : g = g₀
      · simp [h0, h01]
      · by_cases h1 : g = g₁
        · simp [h1, h01.symm]
        · simp [h0, h1]
    have hL_shift : L.drop sh.val ++ L.take sh.val =
        (List.finRange m).flatMap (fun j : Fin m ↦ [⟨j.val, by omega⟩] ++ insOf (j + 1)) := by
      -- Show `insOf 0 ++ ((finRange m).flatMap (fun j ↦ [j] ++ insOf (j + 1))) = L ++ insOf 0`.
      have hkey : ∀ k : ℕ, (hk : k ≤ m) →
          insOf 0 ++ ((List.finRange m).take k).flatMap
            (fun j : Fin m ↦ [⟨j.val, by omega⟩] ++ insOf (j + 1)) =
          ((List.finRange m).take k).flatMap (fun j : Fin m ↦ insOf j ++ [⟨j.val, by omega⟩]) ++
            insOf (Fin.ofNat m k) := by
        intro k
        induction k with
        | zero => intro _; simp [Fin.ofNat]
        | succ k ih =>
          intro hk
          have htake : (List.finRange m).take (k + 1) =
              (List.finRange m).take k ++ [⟨k, by omega⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          rw [htake, List.flatMap_append, List.flatMap_append, ← List.append_assoc, ih (by omega)]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
          have hfk : Fin.ofNat m k = ⟨k, by omega⟩ := by
            apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : k < m)]
          have hfk1 : (⟨k, by omega⟩ : Fin m) + 1 = Fin.ofNat m (k + 1) := by
            apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
          rw [hfk, hfk1]
      have hfull := hkey m le_rfl
      rw [show (List.finRange m).take m = List.finRange m by simp,
        show Fin.ofNat m m = (0 : Fin m) by apply Fin.ext; simp [Fin.ofNat]] at hfull
      have hL_eq :
          L = (List.finRange m).flatMap (fun j : Fin m ↦ insOf j ++ [⟨j.val, by omega⟩]) := by
        rfl
      rw [← hL_eq] at hfull
      have hsh_len : (insOf 0).length = sh.val := by
        simp only [insOf, sh, insCount2, List.length_append]
        have h0 : (0 = g₀) ↔ (g₀.val < 1) := by
          constructor
          · rintro rfl; simp
          · intro h; exact (Fin.ext (by omega : g₀.val = 0)).symm
        have h1 : (0 = g₁) ↔ (g₁.val < 1) := by
          constructor
          · rintro rfl; simp
          · intro h; exact (Fin.ext (by omega : g₁.val = 0)).symm
        by_cases c0 : 0 = g₀
        · have c1 : 0 ≠ g₁ := c0 ▸ h01
          simp only [ite_eq_left c0, ite_eq_right c1, ite_eq_left (h0.mp c0),
            ite_eq_right (mt h1.mpr c1), List.length_singleton, List.length_nil]
        · by_cases c1 : 0 = g₁
          · simp only [ite_eq_right c0, ite_eq_left c1, ite_eq_right (mt h0.mpr c0),
              ite_eq_left (h1.mp c1), List.length_singleton, List.length_nil]
          · simp only [ite_eq_right c0, ite_eq_right c1, ite_eq_right (mt h0.mpr c0),
              ite_eq_right (mt h1.mpr c1), List.length_nil]
      have htake_eq : L.take sh.val = insOf 0 := by
        have h1 : (insOf 0 ++ ((List.finRange m).flatMap
            (fun j : Fin m ↦ [(⟨j.val, by omega⟩ : Fin (m + 2))] ++ insOf (j + 1)))).take sh.val =
            insOf 0 := by
          rw [← hsh_len, List.take_left]
        have h2 : (L ++ insOf 0).take sh.val = L.take sh.val :=
          List.take_append_of_le_length (by rw [hL_len]; exact le_of_lt sh.isLt)
        rw [← h2, ← hfull, h1]
      have hL_split : L = insOf 0 ++ L.drop sh.val := by
        rw [← htake_eq, List.take_append_drop]
      have hcancel : insOf 0 ++ (L.drop sh.val ++ L.take sh.val) = L ++ insOf 0 := by
        rw [htake_eq, ← List.append_assoc, ← hL_split]
      exact List.append_cancel_left (hcancel.trans hfull.symm)
    rw [hL_shift, List.reverse_flatMap, ← hfin_rev, List.flatMap_map]
    simp only [L', twoInsertList, List.map_flatMap]
    congr 1; funext i
    have h0 : (i = -g₀) ↔ (-(i + 1) + 1 = g₀) := by
      constructor
      · rintro rfl; abel
      · intro h; rw [← h]; abel
    have h1 : (i = -g₁) ↔ (-(i + 1) + 1 = g₁) := by
      constructor
      · rintro rfl; abel
      · intro h; rw [← h]; abel
    have hrev_item : ([(⟨(-(i + 1)).val, lt_trans (-(i + 1)).isLt (by omega)⟩ : Fin (m + 2))] ++
        insOf (-(i + 1) + 1)).reverse =
        insOf (-(i + 1) + 1) ++ [⟨(-(i + 1)).val, lt_trans (-(i + 1)).isLt (by omega)⟩] := by
      rw [List.reverse_append, List.reverse_singleton, hins_rev]
    change (((if i = -g₀ then [(⟨m, by omega⟩ : Fin (m + 2))] else []) ++
      (if i = -g₁ then [(⟨m + 1, by omega⟩ : Fin (m + 2))] else []) ++
      [(⟨i.val, by omega⟩ : Fin (m + 2))]).map ρ) =
      ([(⟨(-(i + 1)).val, lt_trans (-(i + 1)).isLt (by omega)⟩ : Fin (m + 2))] ++
        insOf (-(i + 1) + 1)).reverse
    rw [hrev_item]
    simp only [List.map_append, List.map_cons, List.map_nil, insOf, h0, h1]
    congr 1
    · congr 1
      · by_cases hc : -i = g₀ <;> simp [hc, ρ]
      · by_cases hc : -i = g₁ <;> simp [hc, ρ, show ¬ (m + 1 < m) by omega]
    · simp [ρ, i.isLt]
  let d : Equiv.Perm (Fin (m + 2)) := dihedralHom (m + 1) (.sr (-sh))
  have hperm_eq : ρ * twoInsertPerm (-g₀) (-g₁) = twoInsertPerm g₀ g₁ * d := by
    ext j
    change (ρ (L'[j.val]'_)).val = (L[(d j).val]'_).val
    congr 1
    have hlhs : ρ (L'[j.val]'(by omega)) = (L'.map ρ)[j.val]'(by simp [hL'_len]) := by
      simp [List.getElem_map]
    rw [hlhs]
    have h1 : (L'.map ρ)[j.val]'(by simp [hL'_len]) =
        ((L.drop sh.val ++ L.take sh.val).reverse)[j.val]'(by
          rw [← hrev_list]; simp [hL'_len]) := by
      congr 1
    rw [h1, List.getElem_reverse]
    have hlen_app : (L.drop sh.val ++ L.take sh.val).length = m + 2 := by
      rw [← List.length_reverse, ← hrev_list, List.length_map, hL'_len]
    rw [List.getElem_append]
    have hd_val : (d j).val = (sh.val + (m + 1 - j.val)) % (m + 2) := by
      have hd_eq : d j = Fin.rev j + sh := by
        change Fin.rev j - (-sh) = Fin.rev j + sh
        abel
      rw [hd_eq, Fin.val_add, Fin.val_rev, add_comm]; congr 1; omega
    by_cases hlt : (L.drop sh.val ++ L.take sh.val).length - 1 - j.val < (L.drop sh.val).length
    · rw [dite_eq_left hlt, List.getElem_drop]
      congr 1
      rw [hd_val, hlen_app]
      have hlt' : sh.val + (m + 1 - j.val) < m + 2 := by
        simp only [hlen_app, List.length_drop, hL_len] at hlt; omega
      rw [Nat.mod_eq_of_lt hlt']; omega
    · rw [dite_eq_right hlt, List.getElem_take]
      congr 1
      rw [hd_val, hlen_app, List.length_drop, hL_len]
      have hge : m + 2 ≤ sh.val + (m + 1 - j.val) := by
        simp only [hlen_app, List.length_drop, hL_len] at hlt; omega
      have h2 : sh.val + (m + 1 - j.val) = (m + 2) + (m + 1 - j.val - (m + 2 - sh.val)) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  change s'.IsSimpleWalk (twoInsertPerm (-g₀) (-g₁))
  rw [hs'_eq, StepList.isSimpleWalk_relabel, hperm_eq]
  exact (sRefl.isSimpleWalk_comp_dihedral (twoInsertPerm g₀ g₁)
    (by rw [← range_dihedralHom (m + 1)]; exact ⟨.sr (-sh), rfl⟩)).mpr hsimp_refl

/-- General cyclic-order two-run geometric exclusion (Theorem B): for any non-extremal gap `g`
and positive weights `α + β = 1`, the paired walks `(g_max ← α, g ← β)` and `(g_min ← β, g ← α)`
cannot both be simple. -/
theorem not_both_isSimpleWalk_twoInsert {m : ℕ} (hm : 3 ≤ m) (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (hgh_inj : Function.Injective (gapHeight r))
    (g_max g_min g : Fin m)
    (hmax : ∀ x : Fin m, gapHeight r x ≤ gapHeight r g_max)
    (hmin : ∀ x : Fin m, gapHeight r g_min ≤ gapHeight r x)
    (hmax_ne : g_max ≠ g) (hmin_ne : g_min ≠ g)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) :
    ¬ ((twoInsertStepList r hr_u hr_sum_u hr_sum_v hα hβ hsum).IsSimpleWalk
        (twoInsertPerm g_max g) ∧
       (twoInsertStepList r hr_u hr_sum_u hr_sum_v hβ hα (by linarith)).IsSimpleWalk
        (twoInsertPerm g_min g)) := by
  have : NeZero m := ⟨by omega⟩
  rintro ⟨hsimp1, hsimp4⟩
  -- Shift by `g` so `g` moves to `0`.
  have h1s := isSimpleWalk_twoInsert_shift r hr_u hr_sum_u hr_sum_v hα hβ hsum g_max g g
    hmax_ne hsimp1
  have h4s := isSimpleWalk_twoInsert_shift r hr_u hr_sum_u hr_sum_v hβ hα (by linarith) g_min g g
    hmin_ne hsimp4
  rw [sub_self] at h1s h4s
  let r' := shiftResidual r g
  have hr'_u : ∀ i : Fin m, 0 < (r' i).1 := fun i ↦ hr_u (i + g)
  have hr'_sum_u : ∑ i : Fin m, (r' i).1 = 2 := by
    simpa [r', shiftResidual] using
      (Equiv.sum_comp (Equiv.addRight g) fun i ↦ (r i).1).trans hr_sum_u
  have hr'_sum_v : ∑ i : Fin m, (r' i).2 = 0 := by
    simpa [r', shiftResidual] using
      (Equiv.sum_comp (Equiv.addRight g) fun i ↦ (r i).2).trans hr_sum_v
  have hgh'_eq : ∀ x : Fin m, gapHeight r' x = gapHeight r (x + g) - gapHeight r g :=
    fun x ↦ gapHeight_shiftResidual r hr_sum_v g x
  have hgh'_inj : Function.Injective (gapHeight r') := fun x y h ↦ by
    rw [hgh'_eq, hgh'_eq] at h
    exact add_right_cancel (hgh_inj (by linarith))
  have hmax' : ∀ x : Fin m, gapHeight r' x ≤ gapHeight r' (g_max - g) := fun x ↦ by
    rw [hgh'_eq, hgh'_eq, sub_add_cancel]; linarith [hmax (x + g)]
  have hmin' : ∀ x : Fin m, gapHeight r' (g_min - g) ≤ gapHeight r' x := fun x ↦ by
    rw [hgh'_eq, hgh'_eq, sub_add_cancel]; linarith [hmin (x + g)]
  have hmax0 : g_max - g ≠ 0 := sub_ne_zero.mpr hmax_ne
  have hmin0 : g_min - g ≠ 0 := sub_ne_zero.mpr hmin_ne
  have hmax_min_ne : g_max - g ≠ g_min - g := by
    intro h
    have heq : g_max = g_min := sub_left_inj.mp h
    have h0le : gapHeight r g ≤ gapHeight r g_max := hmax g
    have h0ge : gapHeight r g_max ≤ gapHeight r g := heq ▸ hmin g
    exact hmax_ne (hgh_inj (le_antisymm h0ge h0le))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmax_min_ne) with hlt | hgt
  · exact not_both_isSimpleWalk_twoInsert_order1 hm r' hr'_u hr'_sum_u hr'_sum_v hgh'_inj
      (g_max - g) (g_min - g) hmax' hmin' hmax0 hmin0 hlt hα hβ hsum ⟨h1s, h4s⟩
  · -- Order 2: apply `revReflectResidual` to reduce to Order 1!
    have h1r := isSimpleWalk_twoInsert_revReflect r' hr'_u hr'_sum_u hr'_sum_v hα hβ hsum
      (g_max - g) 0 hmax0 h1s
    have h4r := isSimpleWalk_twoInsert_revReflect r' hr'_u hr'_sum_u hr'_sum_v hβ hα (by linarith)
      (g_min - g) 0 hmin0 h4s
    rw [neg_zero] at h1r h4r
    let r'' := revReflectResidual r'
    have hgh''_eq : ∀ x : Fin m, gapHeight r'' x = gapHeight r' (-x) :=
      fun x ↦ gapHeight_revReflectResidual r' hr'_sum_v x
    have hgh''_inj : Function.Injective (gapHeight r'') := fun x y h ↦ by
      rw [hgh''_eq, hgh''_eq] at h; exact neg_inj.mp (hgh'_inj h)
    have hmax'' : ∀ x : Fin m, gapHeight r'' x ≤ gapHeight r'' (-(g_max - g)) := fun x ↦ by
      rw [hgh''_eq, hgh''_eq, neg_neg]; exact hmax' (-x)
    have hmin'' : ∀ x : Fin m, gapHeight r'' (-(g_min - g)) ≤ gapHeight r'' x := fun x ↦ by
      rw [hgh''_eq, hgh''_eq, neg_neg]; exact hmin' (-x)
    have hmax0'' : -(g_max - g) ≠ 0 := neg_ne_zero.mpr hmax0
    have hmin0'' : -(g_min - g) ≠ 0 := neg_ne_zero.mpr hmin0
    have hord'' : (-(g_max - g)).val < (-(g_min - g)).val := by
      have h1 : (g_max - g).val ≠ 0 := fun h ↦ hmax0 (Fin.ext h)
      have h2 : (g_min - g).val ≠ 0 := fun h ↦ hmin0 (Fin.ext h)
      rw [Fin.val_neg, Fin.val_neg]
      simp only [ite_eq_right hmax0, ite_eq_right hmin0]; omega
    exact not_both_isSimpleWalk_twoInsert_order1 hm r'' _ _ _ hgh''_inj
      (-(g_max - g)) (-(g_min - g)) hmax'' hmin'' hmax0'' hmin0'' hord'' hα hβ hsum ⟨h1r, h4r⟩

/-! ### Section 3: Per-Gap and Per-Fiber Two-Run Bounds -/

/-- Predicate that placing weight `w₀` at `g_ext` and `w₁` at `g` gives a simple walk. -/
def IsSimpleTwoInsert {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw_sum : w₀ + w₁ = 1)
    (g_ext g : Fin m) : Prop :=
  (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).IsSimpleWalk
    (twoInsertPerm g_ext g)

open Classical in
/-- For any fixed non-extremal gap `g` and fixed positive split `α + β = 1`, at most `2` of the
`4` extremal two-run placements (`g_max` or `g_min`, `(α, β)` or `(β, α)`) are simple. -/
theorem card_simple_twoInsert_gap_le_two {m : ℕ} (hm : 3 ≤ m) (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (hgh_inj : Function.Injective (gapHeight r))
    (g_max g_min g : Fin m)
    (hmax : ∀ x : Fin m, gapHeight r x ≤ gapHeight r g_max)
    (hmin : ∀ x : Fin m, gapHeight r g_min ≤ gapHeight r x)
    (hmax_ne : g_max ≠ g) (hmin_ne : g_min ≠ g)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) :
    (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ hsum g_max g then 1 else 0) +
    (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by linarith) g_max g then 1 else 0) +
    (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ hsum g_min g then 1 else 0) +
    (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by linarith) g_min g then 1 else 0) ≤
      2 := by
  have h14 := not_both_isSimpleWalk_twoInsert hm r hr_u hr_sum_u hr_sum_v hgh_inj
    g_max g_min g hmax hmin hmax_ne hmin_ne hα hβ hsum
  have h23 := not_both_isSimpleWalk_twoInsert hm r hr_u hr_sum_u hr_sum_v hgh_inj
    g_max g_min g hmax hmin hmax_ne hmin_ne hβ hα (by linarith)
  have hA :
      (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ hsum g_max g then 1 else 0) +
      (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by linarith) g_min g then 1 else 0)
      ≤ 1 := by
    by_cases c1 : IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ hsum g_max g
    · have c4 : ¬ IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by linarith) g_min g :=
        fun h ↦ h14 ⟨c1, h⟩
      simp [c1, c4]
    · by_cases c4 : IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by linarith) g_min g <;>
        simp [c1, c4]
  have hB :
      (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by linarith) g_max g then 1 else 0) +
      (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ hsum g_min g then 1 else 0)
      ≤ 1 := by
    by_cases c2 : IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by linarith) g_max g
    · have c3 : ¬ IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ hsum g_min g :=
        fun h ↦ h23 ⟨c2, h⟩
      simp [c2, c3]
    · by_cases c3 : IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ hsum g_min g <;>
        simp [c2, c3]
  omega

open Classical in
/-- Fiberwise two-run bound (Theorem B): summing across all `3` size-`{2, 1}` splits of three
positive weights `a : Fin 3 → ℝ` summing to `1` and any finite set `I` of non-extremal gaps
gives at most `6 * I.card` simple two-run placements. -/
theorem sum_card_simple_twoInsert_le {m : ℕ} (hm : 3 ≤ m) (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    (hgh_inj : Function.Injective (gapHeight r))
    (g_max g_min : Fin m)
    (hmax : ∀ x : Fin m, gapHeight r x ≤ gapHeight r g_max)
    (hmin : ∀ x : Fin m, gapHeight r g_min ≤ gapHeight r x)
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = 1)
    (I : Finset (Fin m)) (hI : ∀ g ∈ I, g_max ≠ g ∧ g_min ≠ g) :
    (∑ g ∈ I, ∑ i : Fin 3,
      let α := a i
      let β := 1 - a i
      have hα : 0 < α := ha i
      have hβ : 0 < β := by
        have hsum3 : a 0 + a 1 + a 2 = 1 := by simpa [Fin.sum_univ_three] using ha_sum
        fin_cases i
        · change 0 < 1 - a 0; linarith [ha 1, ha 2]
        · change 0 < 1 - a 1; linarith [ha 0, ha 2]
        · change 0 < 1 - a 2; linarith [ha 0, ha 1]
      ((if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ (by ring) g_max g then (1 : ℕ) else 0) +
       (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by ring) g_max g then 1 else 0) +
       (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hα hβ (by ring) g_min g then 1 else 0) +
       (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hβ hα (by ring) g_min g then 1 else 0)))
    ≤ 6 * I.card := by
  calc
    _ ≤ ∑ g ∈ I, ∑ _i : Fin 3, 2 := by
      refine Finset.sum_le_sum fun g hg ↦ Finset.sum_le_sum fun i _ ↦ ?_
      have hne := hI g hg
      exact card_simple_twoInsert_gap_le_two hm r hr_u hr_sum_u hr_sum_v hgh_inj
        g_max g_min g hmax hmin hne.1 hne.2 _ _ _
    _ = 6 * I.card := by simp [Finset.sum_const, smul_eq_mul]; ring

end Rwd
