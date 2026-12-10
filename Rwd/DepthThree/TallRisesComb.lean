/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Rwd.Basic

/-!
# Combinatorial & Perturbation Toolkit for Tall-Rise Depth-3 Lists

This module provides the pure algebraic, combinatorial, and zero-sum hyperplane-avoidance
ingredients for the all-`n`, arbitrary-direction tall-rise depth-3 theorem (`042`):

1. `length2_pair_surplus_le`: the 5-rank order-type inequality bounding the combined preimage
   count of the two together orders `(t₁, t₂)` and `(t₂, t₁)` in a gap `(B, C)` by
   `4 + bracketCount B C s t`.
2. `two_mul_bracket_saving_ge` and `sum_placements_le_two_mul`: the per-rising-cycle double
   counting showing that double-defective distinct placements cover the together-placement
   surplus whenever both secondary slopes lie strictly inside the rising slope range
   (`2 ≤ A₁.card`, `2 ≤ A₂.card`).
3. `exists_zeroSum_avoid_hyperplanes`: moment-curve avoidance of finitely many proper affine
   hyperplanes inside the zero-sum `x`-subspace (keeping all `y`-coordinates fixed).
-/

@[expose] public section

namespace Rwd

namespace TallRisesComb

open Finset

/-! ### Section 1: 5-Rank Order-Type Surplus Bound for Length-2 Runs -/

/-- Embeddedness sign condition for a length-2 descending run `(x, y)` with weighted slope `v`
between rising slopes `B` and `C`. -/
def isEmbedded (B C x y v : ℝ) : Prop :=
  (0 < x - B ∧ 0 < v - B ∧ 0 < y - C ∧ 0 < v - C) ∨
  (x - B < 0 ∧ v - B < 0 ∧ y - C < 0 ∧ v - C < 0)

/-- Number of cut slots `{0, 1, 2}` passing the `L_b`/`L_c` sign test in at least one sense. -/
noncomputable def kBound (B C x y v : ℝ) : ℕ :=
  open Classical in
  (if 0 < (x - C) * (v - C) then 1 else 0) +
  (if (x - B) * (y - C) < 0 then 1 else 0) +
  (if 0 < (v - B) * (y - B) then 1 else 0)

/-- Preimage upper bound on a single together placement `(x, y)` in gap `(B, C)`. -/
noncomputable def runBound (B C x y v : ℝ) : ℕ :=
  open Classical in
  if isEmbedded B C x y v then 2 else kBound B C x y v

/-- Number of secondary slopes in `{s, t}` strictly between `B` and `C`. -/
noncomputable def bracketCount (B C s t : ℝ) : ℕ :=
  open Classical in
  (if (s - B) * (s - C) < 0 then 1 else 0) +
  (if (t - B) * (t - C) < 0 then 1 else 0)

private def embB (xb vb yc vc : Bool) : Bool :=
  (xb && vb && yc && vc) || (!xb && !vb && !yc && !vc)

private def kB (xb vb yb xc vc yc : Bool) : ℕ :=
  (if xc == vc then 1 else 0) +
  (if xb != yc then 1 else 0) +
  (if vb == yb then 1 else 0)

private def runB (xb vb yb xc vc yc : Bool) : ℕ :=
  if embB xb vb yc vc then 2 else kB xb vb yb xc vc yc

private def brkB (sb tb sc tc : Bool) : ℕ :=
  (if sb != sc then 1 else 0) + (if tb != tc then 1 else 0)

/-- Finite 16-case check: for `s < v < t` and `B, C` each in one of the 4 open intervals
`(-∞, s), (s, v), (v, t), (t, ∞)` (indexed by `b, c : Fin 4`), the boolean surplus bound holds. -/
private lemma bool_surplus_le :
    ∀ b c : Fin 4,
      let sb := decide (b.val < 1)
      let vb := decide (b.val < 2)
      let tb := decide (b.val < 3)
      let sc := decide (c.val < 1)
      let vc := decide (c.val < 2)
      let tc := decide (c.val < 3)
      runB sb vb tb sc vc tc + runB tb vb sb tc vc sc ≤ 4 + brkB sb tb sc tc := by
  decide

private lemma bool_false_iff_lt {a b : ℝ} {p : Bool} (hp : p = true ↔ b < a) (hne : b ≠ a) :
    p = false ↔ a < b := by
  cases p
  · simp only [Bool.false_eq_true, false_iff, true_iff, not_lt] at hp ⊢
    exact lt_of_le_of_ne hp hne.symm
  · simp only [true_iff, Bool.true_eq_false, false_iff] at hp ⊢
    exact not_lt_of_gt hp

private lemma mul_pos_iff_beq {a₁ a₂ c : ℝ} {p₁ p₂ : Bool}
    (hp₁ : p₁ = true ↔ c < a₁) (hp₂ : p₂ = true ↔ c < a₂)
    (h1 : c ≠ a₁) (h2 : c ≠ a₂) :
    0 < (a₁ - c) * (a₂ - c) ↔ (p₁ == p₂) = true := by
  cases p₁ <;> cases p₂
  · have h1' := (bool_false_iff_lt hp₁ h1).mp rfl
    have h2' := (bool_false_iff_lt hp₂ h2).mp rfl
    simp [mul_pos_of_neg_of_neg (sub_neg.mpr h1') (sub_neg.mpr h2')]
  · have h1' := (bool_false_iff_lt hp₁ h1).mp rfl
    have h2' := hp₂.mp rfl
    simp [not_lt_of_gt (mul_neg_of_neg_of_pos (sub_neg.mpr h1') (sub_pos.mpr h2'))]
  · have h1' := hp₁.mp rfl
    have h2' := (bool_false_iff_lt hp₂ h2).mp rfl
    simp [not_lt_of_gt (mul_neg_of_pos_of_neg (sub_pos.mpr h1') (sub_neg.mpr h2'))]
  · have h1' := hp₁.mp rfl
    have h2' := hp₂.mp rfl
    simp [mul_pos (sub_pos.mpr h1') (sub_pos.mpr h2')]

private lemma mul_neg_iff_bne {a₁ a₂ c₁ c₂ : ℝ} {p₁ p₂ : Bool}
    (hp₁ : p₁ = true ↔ c₁ < a₁) (hp₂ : p₂ = true ↔ c₂ < a₂)
    (h1 : c₁ ≠ a₁) (h2 : c₂ ≠ a₂) :
    (a₁ - c₁) * (a₂ - c₂) < 0 ↔ (p₁ != p₂) = true := by
  cases p₁ <;> cases p₂
  · have h1' := (bool_false_iff_lt hp₁ h1).mp rfl
    have h2' := (bool_false_iff_lt hp₂ h2).mp rfl
    simp [not_lt_of_gt (mul_pos_of_neg_of_neg (sub_neg.mpr h1') (sub_neg.mpr h2'))]
  · have h1' := (bool_false_iff_lt hp₁ h1).mp rfl
    have h2' := hp₂.mp rfl
    simp [mul_neg_of_neg_of_pos (sub_neg.mpr h1') (sub_pos.mpr h2')]
  · have h1' := hp₁.mp rfl
    have h2' := (bool_false_iff_lt hp₂ h2).mp rfl
    simp [mul_neg_of_pos_of_neg (sub_pos.mpr h1') (sub_neg.mpr h2')]
  · have h1' := hp₁.mp rfl
    have h2' := hp₂.mp rfl
    simp [not_lt_of_gt (mul_pos (sub_pos.mpr h1') (sub_pos.mpr h2'))]

private lemma runBound_eq_runB {B C x y v : ℝ} {xb vb yb xc vc yc : Bool}
    (hxb : xb = true ↔ B < x) (hvb : vb = true ↔ B < v) (hyb : yb = true ↔ B < y)
    (hxc : xc = true ↔ C < x) (hvc : vc = true ↔ C < v) (hyc : yc = true ↔ C < y)
    (hBx : B ≠ x) (hBv : B ≠ v) (hBy : B ≠ y)
    (hCx : C ≠ x) (hCv : C ≠ v) (hCy : C ≠ y) :
    runBound B C x y v = runB xb vb yb xc vc yc := by
  classical
  have hemb : isEmbedded B C x y v ↔ embB xb vb yc vc = true := by
    simp only [isEmbedded, embB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      sub_pos, sub_lt_zero, hxb, hvb, hyc, hvc, bool_false_iff_lt hxb hBx,
      bool_false_iff_lt hvb hBv, bool_false_iff_lt hyc hCy, bool_false_iff_lt hvc hCv]
    tauto
  unfold runBound runB kBound kB
  simp only [hemb, mul_pos_iff_beq hxc hvc hCx hCv, mul_neg_iff_bne hxb hyc hBx hCy,
    mul_pos_iff_beq hvb hyb hBv hBy]

private lemma bracketCount_eq_brkB {B C s t : ℝ} {sb tb sc tc : Bool}
    (hsb : sb = true ↔ B < s) (htb : tb = true ↔ B < t)
    (hsc : sc = true ↔ C < s) (htc : tc = true ↔ C < t)
    (hBs : B ≠ s) (hBt : B ≠ t) (hCs : C ≠ s) (hCt : C ≠ t) :
    bracketCount B C s t = brkB sb tb sc tc := by
  classical
  unfold bracketCount brkB
  simp only [mul_neg_iff_bne hsb hsc hBs hCs, mul_neg_iff_bne htb htc hBt hCt]

private lemma exists_interval_idx {x s v t : ℝ} (hsv : s < v) (hvt : v < t)
    (hxs : x ≠ s) (hxv : x ≠ v) (hxt : x ≠ t) :
    ∃ idx : Fin 4,
      (decide (idx.val < 1) = true ↔ x < s) ∧
      (decide (idx.val < 2) = true ↔ x < v) ∧
      (decide (idx.val < 3) = true ↔ x < t) := by
  rcases lt_or_gt_of_ne hxs with h1 | h1
  · exact ⟨0, by simp [h1, h1.trans hsv, (h1.trans hsv).trans hvt]⟩
  · rcases lt_or_gt_of_ne hxv with h2 | h2
    · exact ⟨1, by simp [not_lt_of_gt h1, h2, h2.trans hvt]⟩
    · rcases lt_or_gt_of_ne hxt with h3 | h3
      · exact ⟨2, by simp [not_lt_of_gt h1, not_lt_of_gt h2, h3]⟩
      · exact ⟨3, by simp [not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]⟩

private lemma length2_pair_surplus_le_of_lt {B C s t v : ℝ}
    (hsv : s < v) (hvt : v < t)
    (hBs : B ≠ s) (hBv : B ≠ v) (hBt : B ≠ t)
    (hCs : C ≠ s) (hCv : C ≠ v) (hCt : C ≠ t) :
    runBound B C s t v + runBound B C t s v ≤ 4 + bracketCount B C s t := by
  obtain ⟨b, hsb, hvb, htb⟩ := exists_interval_idx hsv hvt hBs hBv hBt
  obtain ⟨c, hsc, hvc, htc⟩ := exists_interval_idx hsv hvt hCs hCv hCt
  rw [runBound_eq_runB hsb hvb htb hsc hvc htc hBs hBv hBt hCs hCv hCt,
      runBound_eq_runB htb hvb hsb htc hvc hsc hBt hBv hBs hCt hCv hCs,
      bracketCount_eq_brkB hsb htb hsc htc hBs hBt hCs hCt]
  exact bool_surplus_le b c

/-- **5-Rank Order-Type Surplus Bound**: Across the two together orders `(s, t)` and `(t, s)`
in a gap `(B, C)`, the combined preimage bound exceeds `4` by at most `bracketCount B C s t`. -/
theorem length2_pair_surplus_le {B C s t v : ℝ}
    (hv : (s < v ∧ v < t) ∨ (t < v ∧ v < s))
    (hBs : B ≠ s) (hBv : B ≠ v) (hBt : B ≠ t)
    (hCs : C ≠ s) (hCv : C ≠ v) (hCt : C ≠ t) :
    runBound B C s t v + runBound B C t s v ≤ 4 + bracketCount B C s t := by
  rcases hv with ⟨hsv, hvt⟩ | ⟨htv, hvs⟩
  · exact length2_pair_surplus_le_of_lt hsv hvt hBs hBv hBt hCs hCv hCt
  · have h := length2_pair_surplus_le_of_lt htv hvs hBt hBv hBs hCt hCv hCs
    have hbc : bracketCount B C t s = bracketCount B C s t := by
      unfold bracketCount; omega
    omega

/-! ### Section 2: Per-Rising-Cycle Bracket Saving & Double-Counting -/

/-- For any two finite sets `A₁, A₂` of size at least `2`,
`A₁.card + A₂.card ≤ 2 * (A₁.card * A₂.card - (A₁ ∩ A₂).card)`. -/
theorem two_mul_bracket_saving_ge {α : Type*} [DecidableEq α]
    (A₁ A₂ : Finset α) (h1 : 2 ≤ A₁.card) (h2 : 2 ≤ A₂.card) :
    A₁.card + A₂.card ≤ 2 * (A₁.card * A₂.card - (A₁ ∩ A₂).card) := by
  have hi1 : (A₁ ∩ A₂).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
  have hi2 : (A₁ ∩ A₂).card ≤ A₂.card := Finset.card_le_card Finset.inter_subset_right
  have hle : (A₁ ∩ A₂).card ≤ A₁.card * A₂.card := by
    calc (A₁ ∩ A₂).card ≤ A₁.card := hi1
    _ = A₁.card * 1 := (mul_one _).symm
    _ ≤ A₁.card * A₂.card := Nat.mul_le_mul_left _ (by omega)
  zify [hle]
  nlinarith

/-- **Per-Rising-Cycle Counting Bound**: On a fixed rising cyclic order of length `m`,
if together placements have surplus bounded by `A₁, A₂` indicators and distinct placements
with `(g₁ ∈ A₁ ∧ g₂ ∈ A₂)` vanish (saving `2` each), then the sum over all `m(m + 1)`
placements is at most `2 * m * (m + 1)`. -/
theorem sum_placements_le_two_mul {m : ℕ}
    (A₁ A₂ : Finset (Fin m)) (h1 : 2 ≤ A₁.card) (h2 : 2 ≤ A₂.card)
    (tog₁ tog₂ : Fin m → ℕ) (dist : Fin m → Fin m → ℕ)
    (htog : ∀ g : Fin m,
      tog₁ g + tog₂ g ≤ 4 + (if g ∈ A₁ then 1 else 0) + (if g ∈ A₂ then 1 else 0))
    (hdist : ∀ g₁ g₂ : Fin m, g₁ ≠ g₂ →
      dist g₁ g₂ ≤ if g₁ ∈ A₁ ∧ g₂ ∈ A₂ then 0 else 2) :
    (∑ g : Fin m, (tog₁ g + tog₂ g)) +
      (∑ g₁ : Fin m, ∑ g₂ ∈ Finset.univ.erase g₁, dist g₁ g₂) ≤
      2 * m * (m + 1) := by
  have hsum_tog : ∑ g : Fin m, (tog₁ g + tog₂ g) ≤ 4 * m + A₁.card + A₂.card := by
    calc ∑ g : Fin m, (tog₁ g + tog₂ g)
        ≤ ∑ g : Fin m, (4 + (if g ∈ A₁ then 1 else 0) + (if g ∈ A₂ then 1 else 0)) :=
          Finset.sum_le_sum fun g _ => htog g
      _ = (∑ _g : Fin m, 4) + (∑ g : Fin m, if g ∈ A₁ then 1 else 0) +
            (∑ g : Fin m, if g ∈ A₂ then 1 else 0) := by
          simp [Finset.sum_add_distrib]
      _ = 4 * m + A₁.card + A₂.card := by
          simp [mul_comm]
  let P : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 ≠ p.2
  let Bad : Finset (Fin m × Fin m) :=
    P.filter fun p => p.1 ∈ A₁ ∧ p.2 ∈ A₂
  have hsum_eq :
      (∑ g₁ : Fin m, ∑ g₂ ∈ Finset.univ.erase g₁, dist g₁ g₂) =
        ∑ p ∈ P, dist p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext g₂; simp [ne_comm]
  have hP_card : P.card = m * (m - 1) := by
    have h1' : (∑ _p ∈ P, 1) = ∑ g₁ : Fin m, ∑ _g₂ ∈ Finset.univ.erase g₁, 1 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext g₂; simp [ne_comm]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem,
      Finset.mem_univ, Finset.card_univ, Fintype.card_fin] at h1'
    exact h1'
  have hBad_card : Bad.card = A₁.card * A₂.card - (A₁ ∩ A₂).card := by
    let Diag : Finset (Fin m × Fin m) :=
      (A₁ ×ˢ A₂).filter fun p => p.1 = p.2
    have hdisj : Disjoint Bad Diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have heq := (Finset.mem_filter.mp hp2).2
      exact hne heq
    have hunion : Bad ∪ Diag = A₁ ×ˢ A₂ := by
      ext ⟨a, b⟩
      simp only [Bad, Diag, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      tauto
    have hDiag : Diag.card = (A₁ ∩ A₂).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        have h1' := Finset.mem_filter.mp hp
        have h2' := Finset.mem_product.mp h1'.1
        exact Finset.mem_inter.mpr ⟨h2'.1, h1'.2 ▸ h2'.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have e1 := (Finset.mem_filter.mp hp₁).2
        have e2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (e1.symm.trans (h.trans e2))
      · intro a ha
        have h1' := Finset.mem_inter.mp ha
        exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h1', rfl⟩, rfl⟩
    have hprod : (A₁ ×ˢ A₂).card = Bad.card + (A₁ ∩ A₂).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hDiag]
    rw [Finset.card_product] at hprod
    omega
  have hBad_le : Bad.card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_dist :
      ∑ g₁ : Fin m, ∑ g₂ ∈ Finset.univ.erase g₁, dist g₁ g₂ ≤
        2 * (P.card - Bad.card) := by
    rw [hsum_eq]
    calc ∑ p ∈ P, dist p.1 p.2
        ≤ ∑ p ∈ P, (if p.1 ∈ A₁ ∧ p.2 ∈ A₂ then 0 else 2) :=
          Finset.sum_le_sum fun p hp => hdist p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = ∑ p ∈ P \ Bad, 2 := by
          rw [← Finset.sum_sdiff (Finset.filter_subset (fun p : Fin m × Fin m =>
            p.1 ∈ A₁ ∧ p.2 ∈ A₂) P)]
          have hzero : ∑ p ∈ Bad, (if p.1 ∈ A₁ ∧ p.2 ∈ A₂ then 0 else 2) = 0 :=
            Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
          have htwo : ∑ p ∈ P \ Bad, (if p.1 ∈ A₁ ∧ p.2 ∈ A₂ then 0 else 2) =
              ∑ _p ∈ P \ Bad, 2 :=
            Finset.sum_congr rfl fun p hp => by
              have hnot : ¬ (p.1 ∈ A₁ ∧ p.2 ∈ A₂) := fun h =>
                (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)
              simp [hnot]
          rw [hzero, add_zero, htwo]
      _ = 2 * (P.card - Bad.card) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
  have hsave := two_mul_bracket_saving_ge A₁ A₂ h1 h2
  have hm_ge2 : 2 ≤ m := by
    have : A₁.card ≤ m := (Finset.card_le_univ A₁).trans (by simp)
    omega
  have hm_eq : 4 * m + 2 * (m * (m - 1)) = 2 * m * (m + 1) := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.mul_add, Nat.add_mul]; ring
  omega

/-! ### Section 3: Zero-Sum Hyperplane Avoidance via Moment Curve -/

/-- Given `n ≥ 2`, `δ > 0`, and a finite list `L` of affine constraints `(c, r)` where each `c`
is non-constant (`∃ i j, c i ≠ c j`), there exists a zero-sum vector `dx : Fin n → ℝ` with
`∀ i, |dx i| < δ` that avoids every affine hyperplane `∑ i, c i * dx i = r` in `L`. -/
theorem exists_zeroSum_avoid_hyperplanes {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (L : List ((Fin n → ℝ) × ℝ))
    (hL : ∀ cr ∈ L, ∃ i j : Fin n, cr.1 i ≠ cr.1 j) :
    ∃ dx : Fin n → ℝ, (∑ i : Fin n, dx i = 0) ∧ (∀ i : Fin n, |dx i| < δ) ∧
      (∀ cr ∈ L, ∑ i : Fin n, cr.1 i * dx i ≠ cr.2) := by
  classical
  let last : Fin n := ⟨n - 1, by omega⟩
  let mkPoly : (Fin n → ℝ) × ℝ → Polynomial ℝ := fun cr =>
    (∑ i ∈ Finset.univ.erase last,
      Polynomial.C (cr.1 i - cr.1 last) * Polynomial.X ^ (i.val + 1)) - Polynomial.C cr.2
  have hne : ∀ cr ∈ L, mkPoly cr ≠ 0 := by
    intro cr hcr h0
    obtain ⟨i, j, hij⟩ := hL cr hcr
    have hex : ∃ k ∈ Finset.univ.erase last, cr.1 k - cr.1 last ≠ 0 := by
      by_cases hi : i = last
      · refine ⟨j, Finset.mem_erase.mpr ⟨fun hj => hij (congrArg cr.1 (hi.trans hj.symm)),
          Finset.mem_univ _⟩, sub_ne_zero.mpr (fun h => hij (hi ▸ h.symm))⟩
      · by_cases h1 : cr.1 i = cr.1 last
        · refine ⟨j, Finset.mem_erase.mpr ⟨fun hj => hij (h1.trans (hj ▸ rfl)),
            Finset.mem_univ _⟩, sub_ne_zero.mpr (fun h => hij (h1.trans h.symm))⟩
        · exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, sub_ne_zero.mpr h1⟩
    obtain ⟨k, hk, hck⟩ := hex
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (k.val + 1)) h0
    have hsum_coeff :
        (∑ i ∈ Finset.univ.erase last,
          Polynomial.C (cr.1 i - cr.1 last) * Polynomial.X ^ (i.val + 1)).coeff (k.val + 1) =
        ∑ i ∈ Finset.univ.erase last,
          (Polynomial.C (cr.1 i - cr.1 last) * Polynomial.X ^ (i.val + 1)).coeff (k.val + 1) := by
      change Polynomial.lcoeff ℝ (k.val + 1) _ = _
      exact map_sum (Polynomial.lcoeff ℝ (k.val + 1)) _ _
    simp only [mkPoly, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_zero,
      hsum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
    have hzero_c : (if k.val + 1 = 0 then cr.2 else 0) = 0 := by simp
    rw [hzero_c, sub_zero] at hcoeff
    have hsum_k : (∑ i ∈ Finset.univ.erase last,
        (cr.1 i - cr.1 last) * if k.val + 1 = i.val + 1 then (1 : ℝ) else 0) =
        cr.1 k - cr.1 last := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        simp only [Nat.add_right_cancel_iff]
        rw [ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h.symm) hbk), mul_zero]
      · intro hnk; exact absurd hk hnk
    rw [hsum_k] at hcoeff
    exact hck hcoeff
  let bad : Finset ℝ := L.toFinset.biUnion fun cr => (mkPoly cr).roots.toFinset
  let ε : ℝ := min 1 (δ / (n : ℝ))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
  obtain ⟨t, ht_mem, ht_not_bad⟩ := hinf.exists_notMem_finset bad
  have ht0 : 0 < t := ht_mem.1
  have htε : t < ε := ht_mem.2
  have ht1 : t < 1 := lt_of_lt_of_le htε (min_le_left _ _)
  have ht_dn : t < δ / (n : ℝ) := lt_of_lt_of_le htε (min_le_right _ _)
  let dx : Fin n → ℝ := fun i =>
    if i = last then -(∑ j ∈ Finset.univ.erase last, t ^ (j.val + 1))
    else t ^ (i.val + 1)
  refine ⟨dx, ?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hrest : ∑ i ∈ Finset.univ.erase last, dx i =
        ∑ j ∈ Finset.univ.erase last, t ^ (j.val + 1) :=
      Finset.sum_congr rfl fun i hi => by
        simp [dx, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp [dx]
  · intro i
    have hpow_le : ∀ j : Fin n, t ^ (j.val + 1) ≤ t := fun j => by
      rw [pow_succ']
      calc t * t ^ j.val ≤ t * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1.le) ht0.le
        _ = t := mul_one t
    have hpow_pos : ∀ j : Fin n, 0 < t ^ (j.val + 1) := fun j => pow_pos ht0 _
    by_cases hi : i = last
    · rw [hi]; simp only [dx, ite_true, abs_neg]
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase last, t ^ (j.val + 1) :=
        Finset.sum_nonneg fun j _ => (hpow_pos j).le
      rw [abs_of_nonneg hnn]
      calc ∑ j ∈ Finset.univ.erase last, t ^ (j.val + 1)
          ≤ ∑ _j ∈ Finset.univ.erase last, t :=
            Finset.sum_le_sum fun j _ => hpow_le j
        _ = ((Finset.univ.erase last).card : ℝ) * t := by simp
        _ ≤ (n : ℝ) * t := by
            gcongr
            have : (Finset.univ.erase last).card ≤ n := by simp
            exact_mod_cast this
        _ < (n : ℝ) * (δ / (n : ℝ)) := by
            exact mul_lt_mul_of_pos_left ht_dn (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    · simp only [dx, hi, ite_false, abs_of_pos (hpow_pos i)]
      calc t ^ (i.val + 1) ≤ t := hpow_le i
        _ < δ / (n : ℝ) := ht_dn
        _ ≤ δ := div_le_self hδ.le (by exact_mod_cast (show 1 ≤ n by omega))
  · intro cr hcr heq
    have hval : Polynomial.eval t (mkPoly cr) = 0 := by
      have heval_sum :
          Polynomial.eval t (∑ i ∈ Finset.univ.erase last,
            Polynomial.C (cr.1 i - cr.1 last) * Polynomial.X ^ (i.val + 1)) =
            ∑ i ∈ Finset.univ.erase last, (cr.1 i - cr.1 last) * t ^ (i.val + 1) := by
        change Polynomial.evalRingHom t _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      have hsum_dx : ∑ i : Fin n, cr.1 i * dx i =
          ∑ i ∈ Finset.univ.erase last, (cr.1 i - cr.1 last) * t ^ (i.val + 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
        have h1' : dx last = -(∑ j ∈ Finset.univ.erase last, t ^ (j.val + 1)) := by simp [dx]
        rw [h1', mul_neg, Finset.mul_sum]
        have h2' : ∑ i ∈ Finset.univ.erase last, cr.1 i * dx i =
            ∑ i ∈ Finset.univ.erase last, cr.1 i * t ^ (i.val + 1) :=
          Finset.sum_congr rfl fun i hi => by simp [dx, (Finset.mem_erase.mp hi).1]
        rw [h2', ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp only [mkPoly, Polynomial.eval_sub, Polynomial.eval_C, heval_sum]
      linarith
    have hmem_bad : t ∈ bad := by
      refine Finset.mem_biUnion.mpr ⟨cr, List.mem_toFinset.mpr hcr, ?_⟩
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (hne cr hcr)).mpr (Polynomial.IsRoot.def.mpr hval))
    exact ht_not_bad hmem_bad

end TallRisesComb

end Rwd
