/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Basic

/-!
# Circular Arc-Count Duality and the One-Gap Bound

This module formalizes the circular arc-count duality behind the one-gap (`m = 2`, all `k ≥ 1`)
and fixed-spacing (`m = 3`, all `k ≥ 1`) three-ray bounds:

* `arcSum`: cyclic forward arc sum `∑ t ∈ range r, x (i + Fin.ofNat m t)` on `Fin m`.
* `fwdArcCount` / `bwdArcCount`: numbers of strict forward / backward arcs from `i` of length `< u`.
* `card_fwdArcCount_ge_eq_bwdArcCount_ge`: exact bijection `i ↦ i + Fin.ofNat m r` showing that the
  multisets of forward and backward `u`-arc counts are **identical** (requiring no continuity or
  genericity).
* `fwdArcCount_one_sub_add_bwdArcCount`: pointwise complementation
  `fwdArcCount x (1 - u) i + bwdArcCount x u i = m - 1` for generic `u`.
* `card_circleCount_add_complement_eq`: for any positive `A : Fin k → ℝ` and `B : Fin (k + 1) → ℝ`
  summing to `1` and generic `u ∈ (0, 1)`,
  `#{(i, j) | fwdArcCount B u j ≤ fwdArcCount A u i} +
   #{(i, j) | fwdArcCount B (1 - u) j ≤ fwdArcCount A (1 - u) i} = k * (k + 1)`.
-/

@[expose] public section

namespace Rwd

/-- Forward cyclic arc sum of `r` consecutive entries of `x : Fin m → ℝ` starting at `i`. -/
def arcSum {m : ℕ} [NeZero m] (x : Fin m → ℝ) (i : Fin m) (r : ℕ) : ℝ :=
  ∑ t ∈ Finset.range r, x (i + Fin.ofNat m t)

lemma arcSum_zero {m : ℕ} [NeZero m] (x : Fin m → ℝ) (i : Fin m) :
    arcSum x i 0 = 0 := by
  simp [arcSum]

lemma arcSum_succ {m : ℕ} [NeZero m] (x : Fin m → ℝ) (i : Fin m) (r : ℕ) :
    arcSum x i (r + 1) = arcSum x i r + x (i + Fin.ofNat m r) := by
  simp [arcSum, Finset.sum_range_succ]

lemma arcSum_strictMono {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) (i : Fin m) :
    StrictMono (arcSum x i) := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  rw [arcSum_succ]
  linarith [hx (i + Fin.ofNat m r)]

lemma arcSum_add_compl {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hsum : ∑ j : Fin m, x j = 1)
    (i : Fin m) {r : ℕ} (hr : r ≤ m) :
    arcSum x i r + arcSum x (i + Fin.ofNat m r) (m - r) = 1 := by
  have hmerge :
      arcSum x i r + arcSum x (i + Fin.ofNat m r) (m - r) = arcSum x i m := by
    unfold arcSum
    have hshift :
        ∑ t ∈ Finset.range (m - r), x (i + Fin.ofNat m r + Fin.ofNat m t) =
        ∑ t ∈ Finset.range (m - r), x (i + Fin.ofNat m (r + t)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      rw [add_assoc]
      congr 1
      apply Fin.ext
      simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    rw [hshift, ← Finset.sum_range_add, Nat.add_sub_of_le hr]
  rw [hmerge]
  unfold arcSum
  have hbij : ∑ t ∈ Finset.range m, x (i + Fin.ofNat m t) = ∑ j : Fin m, x j := by
    refine Finset.sum_bij (fun t _ => i + Fin.ofNat m t) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 : t₁ < m := Finset.mem_range.mp ht₁
      have h2 : t₂ < m := Finset.mem_range.mp ht₂
      have heq : Fin.ofNat m t₁ = Fin.ofNat m t₂ := add_left_cancel h
      have hval := congrArg Fin.val heq
      simp only [Fin.ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      exact hval
    · intro j _
      refine ⟨(j - i).val, Finset.mem_range.mpr (j - i).isLt, ?_⟩
      have hof : Fin.ofNat m (j - i).val = j - i := by
        apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (j - i).isLt]
      rw [hof]; abel
    · intro _ _; rfl
  rw [hbij, hsum]

open Classical in
/-- Number of strict forward cyclic arcs `1 ≤ r < m` starting at `i` with `arcSum x i r < u`. -/
noncomputable def fwdArcCount {m : ℕ} [NeZero m] (x : Fin m → ℝ) (u : ℝ) (i : Fin m) : ℕ :=
  ((Finset.Ico 1 m).filter fun r => arcSum x i r < u).card

open Classical in
/-- Number of strict backward cyclic arcs `1 ≤ r < m` ending at `i` with
`arcSum x (i - Fin.ofNat m r) r < u`. -/
noncomputable def bwdArcCount {m : ℕ} [NeZero m] (x : Fin m → ℝ) (u : ℝ) (i : Fin m) : ℕ :=
  ((Finset.Ico 1 m).filter fun r => arcSum x (i - Fin.ofNat m r) r < u).card

lemma fwdArcCount_lt {m : ℕ} [NeZero m] (x : Fin m → ℝ) (u : ℝ) (i : Fin m) :
    fwdArcCount x u i ≤ m - 1 := by
  classical
  unfold fwdArcCount
  calc ((Finset.Ico 1 m).filter fun r => arcSum x i r < u).card
      ≤ (Finset.Ico 1 m).card := Finset.card_filter_le _ _
    _ = m - 1 := by simp

lemma bwdArcCount_lt {m : ℕ} [NeZero m] (x : Fin m → ℝ) (u : ℝ) (i : Fin m) :
    bwdArcCount x u i ≤ m - 1 := by
  classical
  unfold bwdArcCount
  calc ((Finset.Ico 1 m).filter fun r => arcSum x (i - Fin.ofNat m r) r < u).card
      ≤ (Finset.Ico 1 m).card := Finset.card_filter_le _ _
    _ = m - 1 := by simp

lemma le_fwdArcCount_iff {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (u : ℝ) (i : Fin m) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    r ≤ fwdArcCount x u i ↔ arcSum x i r < u := by
  classical
  have hmono := arcSum_strictMono hx i
  unfold fwdArcCount
  constructor
  · intro hle
    by_contra hge
    push Not at hge
    have hsub : ((Finset.Ico 1 m).filter fun t => arcSum x i t < u) ⊆ Finset.Ico 1 r := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_Ico] at ht ⊢
      refine ⟨ht.1.1, ?_⟩
      by_contra htr
      push Not at htr
      have : arcSum x i r ≤ arcSum x i t := hmono.monotone htr
      linarith [ht.2]
    have hcard : ((Finset.Ico 1 m).filter fun t => arcSum x i t < u).card ≤ r - 1 := by
      calc _ ≤ (Finset.Ico 1 r).card := Finset.card_le_card hsub
        _ = r - 1 := by simp
    omega
  · intro hlt
    have hsub : Finset.Ico 1 (r + 1) ⊆ (Finset.Ico 1 m).filter fun t => arcSum x i t < u := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨ht.1, by omega⟩, ?_⟩
      have : arcSum x i t ≤ arcSum x i r := hmono.monotone (by omega)
      linarith
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Ico, add_tsub_cancel_right] at hcard
    exact hcard

lemma le_bwdArcCount_iff {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (u : ℝ) (i : Fin m) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    r ≤ bwdArcCount x u i ↔ arcSum x (i - Fin.ofNat m r) r < u := by
  classical
  have hmono : StrictMono (fun t => arcSum x (i - Fin.ofNat m t) t) := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    have heq : arcSum x (i - Fin.ofNat m (t + 1)) (t + 1) =
        x (i - Fin.ofNat m (t + 1)) + arcSum x (i - Fin.ofNat m t) t := by
      unfold arcSum
      rw [Finset.sum_range_succ']
      have h0 : Fin.ofNat m 0 = 0 := by apply Fin.ext; simp [Fin.ofNat]
      rw [h0, add_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have h1 : i - Fin.ofNat m (t + 1) + Fin.ofNat m (s + 1) =
          i - Fin.ofNat m t + Fin.ofNat m s := by
        have ht1 : Fin.ofNat m (t + 1) = Fin.ofNat m t + Fin.ofNat m 1 := by
          apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
        have hs1 : Fin.ofNat m (s + 1) = Fin.ofNat m s + Fin.ofNat m 1 := by
          apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
        rw [ht1, hs1]; abel
      rw [h1]
    rw [heq]
    linarith [hx (i - Fin.ofNat m (t + 1))]
  unfold bwdArcCount
  constructor
  · intro hle
    by_contra hge
    push Not at hge
    have hsub : ((Finset.Ico 1 m).filter fun t => arcSum x (i - Fin.ofNat m t) t < u) ⊆
        Finset.Ico 1 r := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_Ico] at ht ⊢
      refine ⟨ht.1.1, ?_⟩
      by_contra htr
      push Not at htr
      have : arcSum x (i - Fin.ofNat m r) r ≤ arcSum x (i - Fin.ofNat m t) t :=
        hmono.monotone htr
      linarith [ht.2]
    have hcard : ((Finset.Ico 1 m).filter fun t => arcSum x (i - Fin.ofNat m t) t < u).card ≤
        r - 1 := by
      calc _ ≤ (Finset.Ico 1 r).card := Finset.card_le_card hsub
        _ = r - 1 := by simp
    omega
  · intro hlt
    have hsub : Finset.Ico 1 (r + 1) ⊆
        (Finset.Ico 1 m).filter fun t => arcSum x (i - Fin.ofNat m t) t < u := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨ht.1, by omega⟩, ?_⟩
      have : arcSum x (i - Fin.ofNat m t) t ≤ arcSum x (i - Fin.ofNat m r) r :=
        hmono.monotone (by omega)
      linarith
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Ico, add_tsub_cancel_right] at hcard
    exact hcard

/-- **Circular Arc-Count Multiset Equality (Tail Form)**:
for every positive `x : Fin m → ℝ`, every `u : ℝ`, and every `r : ℕ`, the number of starting
indices with `fwdArcCount x u i ≥ r` equals the number with `bwdArcCount x u i ≥ r`. -/
theorem card_fwdArcCount_ge_eq_bwdArcCount_ge {m : ℕ} [NeZero m] {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) (u : ℝ) (r : ℕ) :
    (Finset.univ.filter fun i : Fin m => r ≤ fwdArcCount x u i).card =
      (Finset.univ.filter fun i : Fin m => r ≤ bwdArcCount x u i).card := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hrm : m ≤ r
    · have h1 : (Finset.univ.filter fun i : Fin m => r ≤ fwdArcCount x u i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _
        have := fwdArcCount_lt x u i; omega
      have h2 : (Finset.univ.filter fun i : Fin m => r ≤ bwdArcCount x u i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _
        have := bwdArcCount_lt x u i; omega
      rw [h1, h2]
    · have hr1 : 1 ≤ r := by omega
      have hrm' : r < m := by omega
      refine Finset.card_bij (fun i _ => i + Fin.ofNat m r) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [le_bwdArcCount_iff hx u _ hr1 hrm', add_sub_cancel_right]
        exact (le_fwdArcCount_iff hx u i hr1 hrm').mp hi.2
      · intro i₁ _ i₂ _ h; exact add_right_cancel h
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨j - Fin.ofNat m r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          sub_add_cancel j _⟩
        rw [le_fwdArcCount_iff hx u _ hr1 hrm']
        exact (le_bwdArcCount_iff hx u j hr1 hrm').mp hj.2

/-- **Circular Arc-Count Multiset Equality (Exact Level Form)**:
for every positive `x : Fin m → ℝ`, every `u : ℝ`, and every `c : ℕ`, the number of indices
with `fwdArcCount x u i = c` equals the number with `bwdArcCount x u i = c`. -/
theorem card_fwdArcCount_eq_bwdArcCount {m : ℕ} [NeZero m] {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) (u : ℝ) (c : ℕ) :
    (Finset.univ.filter fun i : Fin m => fwdArcCount x u i = c).card =
      (Finset.univ.filter fun i : Fin m => bwdArcCount x u i = c).card := by
  have hsplit : ∀ f : Fin m → ℕ,
      (Finset.univ.filter fun i : Fin m => c ≤ f i).card =
      (Finset.univ.filter fun i : Fin m => f i = c).card +
      (Finset.univ.filter fun i : Fin m => c + 1 ≤ f i).card := by
    intro f
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h1 := card_fwdArcCount_ge_eq_bwdArcCount_ge hx u c
  have h2 := card_fwdArcCount_ge_eq_bwdArcCount_ge hx u (c + 1)
  have hf := hsplit (fwdArcCount x u)
  have hb := hsplit (bwdArcCount x u)
  omega

private lemma fin_ofNat_add_sub_eq_zero {m : ℕ} [NeZero m] {r : ℕ} (hr : r ≤ m) :
    Fin.ofNat m r + Fin.ofNat m (m - r) = 0 := by
  apply Fin.ext
  change (r % m + (m - r) % m) % m = 0
  rw [← Nat.add_mod, Nat.add_sub_of_le hr, Nat.mod_self]

private lemma card_filter_not_add_card_filter {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter fun x => ¬ p x).card + (s.filter p).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

/-- **Pointwise Complementation Identity**:
if `x : Fin m → ℝ` is positive, sums to `1`, and no strict arc sum equals `u`, then
`fwdArcCount x (1 - u) i + bwdArcCount x u i = m - 1` for every `i : Fin m`. -/
theorem fwdArcCount_one_sub_add_bwdArcCount {m : ℕ} [NeZero m] {x : Fin m → ℝ}
    (_hx : ∀ i, 0 < x i) (hsum : ∑ j : Fin m, x j = 1) (u : ℝ)
    (hgen : ∀ (j : Fin m) (r : ℕ), 1 ≤ r → r < m → arcSum x j r ≠ u) (i : Fin m) :
    fwdArcCount x (1 - u) i + bwdArcCount x u i = m - 1 := by
  classical
  unfold fwdArcCount bwdArcCount
  have hbij :
      ((Finset.Ico 1 m).filter fun r => arcSum x i r < 1 - u).card =
      ((Finset.Ico 1 m).filter fun s => ¬ (arcSum x (i - Fin.ofNat m s) s < u)).card := by
    refine Finset.card_bij (fun r _ => m - r) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hadd := arcSum_add_compl hsum i (le_of_lt hr.1.2)
      have hmr := fin_ofNat_add_sub_eq_zero (m := m) (le_of_lt hr.1.2)
      have hidx : i + Fin.ofNat m r = i - Fin.ofNat m (m - r) := by
        calc i + Fin.ofNat m r
            = i + (Fin.ofNat m r + Fin.ofNat m (m - r)) - Fin.ofNat m (m - r) := by abel
          _ = i - Fin.ofNat m (m - r) := by rw [hmr, add_zero]
      rw [← hidx]
      linarith [hr.2]
    · intro r₁ hr₁ r₂ hr₂ h
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₁).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₂).1).2
      omega
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_Ico] at hs
      refine ⟨m - s, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
        by omega⟩
      have hadd := arcSum_add_compl hsum i (show m - s ≤ m by omega)
      have hms : m - (m - s) = s := Nat.sub_sub_self hs.1.2.le
      rw [hms] at hadd
      have hmr : Fin.ofNat m (m - s) + Fin.ofNat m s = 0 := by
        rw [add_comm]; exact fin_ofNat_add_sub_eq_zero hs.1.2.le
      have hidx : i + Fin.ofNat m (m - s) = i - Fin.ofNat m s := by
        calc i + Fin.ofNat m (m - s)
            = i + (Fin.ofNat m (m - s) + Fin.ofNat m s) - Fin.ofNat m s := by abel
          _ = i - Fin.ofNat m s := by rw [hmr, add_zero]
      rw [hidx] at hadd
      have hne := hgen (i - Fin.ofNat m s) s hs.1.1 hs.1.2
      have hgt : u < arcSum x (i - Fin.ofNat m s) s :=
        lt_of_le_of_ne (not_lt.mp hs.2) hne.symm
      linarith
  rw [hbij, card_filter_not_add_card_filter]
  simp

/-- **One-Gap Circle-Count Identity (`m = 2`, all `k ≥ 1`)**:
for any positive `A : Fin k → ℝ` and `B : Fin (k + 1) → ℝ` summing to `1` and any generic `u : ℝ`,
the sum of forward-count dominance pairs at `u` and `1 - u` equals `k * (k + 1)` identically. -/
theorem card_circleCount_add_complement_eq {k : ℕ} [NeZero k]
    {A : Fin k → ℝ} (hA : ∀ i, 0 < A i) (hAsum : ∑ i : Fin k, A i = 1)
    {B : Fin (k + 1) → ℝ} (hB : ∀ j, 0 < B j) (hBsum : ∑ j : Fin (k + 1), B j = 1)
    (u : ℝ)
    (hgenA : ∀ (i : Fin k) (r : ℕ), 1 ≤ r → r < k → arcSum A i r ≠ u)
    (hgenB : ∀ (j : Fin (k + 1)) (r : ℕ), 1 ≤ r → r < k + 1 → arcSum B j r ≠ u) :
    (Finset.univ.filter fun p : Fin k × Fin (k + 1) =>
      fwdArcCount B u p.2 ≤ fwdArcCount A u p.1).card +
    (Finset.univ.filter fun p : Fin k × Fin (k + 1) =>
      fwdArcCount B (1 - u) p.2 ≤ fwdArcCount A (1 - u) p.1).card = k * (k + 1) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hcomp_eq :
      (Finset.univ.filter fun p : Fin k × Fin (k + 1) =>
        fwdArcCount B (1 - u) p.2 ≤ fwdArcCount A (1 - u) p.1).card =
      (Finset.univ.filter fun p : Fin k × Fin (k + 1) =>
        bwdArcCount A u p.1 < bwdArcCount B u p.2).card := by
    congr 1; ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := fwdArcCount_one_sub_add_bwdArcCount hA hAsum u hgenA i
    have h2 := fwdArcCount_one_sub_add_bwdArcCount hB hBsum u hgenB j
    omega
  have hsum_level : ∀ (fA : Fin k → ℕ) (fB : Fin (k + 1) → ℕ),
      (∀ i, fA i ≤ k) → (∀ j, fB j ≤ k) →
      (Finset.univ.filter fun p : Fin k × Fin (k + 1) => fA p.1 < fB p.2).card =
      ∑ a ∈ Finset.range (k + 1),
        (Finset.univ.filter fun i : Fin k => fA i = a).card *
        (Finset.univ.filter fun j : Fin (k + 1) => a + 1 ≤ fB j).card := by
    intro fA fB hfA _
    have hpart : (Finset.univ.filter fun p : Fin k × Fin (k + 1) => fA p.1 < fB p.2) =
        (Finset.range (k + 1)).biUnion fun a =>
          (Finset.univ.filter fun i : Fin k => fA i = a) ×ˢ
          (Finset.univ.filter fun j : Fin (k + 1) => a + 1 ≤ fB j) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_product]
      constructor
      · intro hlt; exact ⟨fA i, Nat.lt_succ_of_le (hfA i), rfl, by omega⟩
      · rintro ⟨a, _, rfl, hle⟩; omega
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => Finset.card_product _ _
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hlt_eq :
      (Finset.univ.filter fun p : Fin k × Fin (k + 1) =>
        bwdArcCount A u p.1 < bwdArcCount B u p.2).card =
      (Finset.univ.filter fun p : Fin k × Fin (k + 1) =>
        fwdArcCount A u p.1 < fwdArcCount B u p.2).card := by
    rw [hsum_level _ _ (fun i => le_trans (bwdArcCount_lt A u i) (Nat.sub_le k 1))
          (fun j => by simpa using bwdArcCount_lt B u j),
        hsum_level _ _ (fun i => le_trans (fwdArcCount_lt A u i) (Nat.sub_le k 1))
          (fun j => by simpa using fwdArcCount_lt B u j)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [card_fwdArcCount_eq_bwdArcCount hA u a, card_fwdArcCount_ge_eq_bwdArcCount_ge hB u (a + 1)]
  rw [hcomp_eq, hlt_eq]
  have hcompl :
      (Finset.univ.filter fun p : Fin k × Fin (k + 1) =>
        fwdArcCount A u p.1 < fwdArcCount B u p.2) =
      (Finset.univ.filter fun p : Fin k × Fin (k + 1) =>
        ¬ (fwdArcCount B u p.2 ≤ fwdArcCount A u p.1)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [hcompl, add_comm, card_filter_not_add_card_filter, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

end Rwd
