/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.GiantStep.Fiber

/-!
# Case A+ Fiber Bounds (Cyclic-Shift Uniqueness, Lemma C, and End-Spill)

Formalizes the `A ∪ C` cyclic-shift uniqueness, the Lemma C second-moment saving (for both `L ≥ 1`
and `L = 0`), and the end-spill bound (`Spill_low + Spill_high`) for Case A+ rooted simple walks of
`giantStepList m d δ`.

Main results:
1. `card_shift_caseA_pos_le_one`: For every `σ : Equiv.Perm (Fin (m + d))` and `s : ℕ`, at most
   one cyclic shift `shiftAC r σ` satisfies Case A+ with `s_post = s`.
2. `sum_H_all_lower`: Exact expectation lower bound on the shift-invariant truncated `A`-run sum
   `H_all σ L = ∑_{k : C-pos} min(a_k(σ), L)` over `Equiv.Perm (Fin (m + d))`.
3. `giantStep_caseA_pos_s0_L_ge_1_prob_le` & `giantStep_caseA_pos_s0_L_eq_0_prob_le`: Lemma C
   Paley-Zygmund upper bounds on `Pr(Case A+, s = 0)` for `L ≥ 1` and `L = 0`.
4. `giantStep_caseA_pos_spill_prob_le`: Stars-and-bars upper bound on `Pr(Case A+, s ≥ 1)`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepCaseA

open StepList GiantStepModel GiantStepCrossing GiantStepCombinatorics GiantStepFiber

/-! ### `A ∪ C` Linear Ordering Structure -/

/-- Set of `C`-positions in `σ : Equiv.Perm (Fin (m + d))` (`m ≤ (σ k).val`). -/
def acCPosSet {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) : Finset (Fin (m + d)) :=
  Finset.univ.filter fun k => m ≤ (σ k).val

lemma card_acCPosSet {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) : (acCPosSet σ).card = d := by
  trans (Finset.Ico m (m + d)).card
  · refine Finset.card_bij (fun k _ => (σ k).val)
      (fun k hk => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, (σ k).isLt⟩)
      (fun k₁ _ k₂ _ h => σ.injective (Fin.ext h))
      (fun a ha => by
        rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
        refine ⟨σ.symm ⟨a, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [Equiv.apply_symm_apply, h1]
        · simp [Equiv.apply_symm_apply])
  · rw [Nat.card_Ico]; omega

lemma acCPosSet_nonempty {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) :
    (acCPosSet σ).Nonempty := Finset.card_pos.mp (by rw [card_acCPosSet]; omega)

/-- First `C`-position in `σ`. -/
def acCFirst {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) : Fin (m + d) :=
  (acCPosSet σ).min' (acCPosSet_nonempty hd σ)

/-- Last `C`-position in `σ`. -/
def acCLast {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) : Fin (m + d) :=
  (acCPosSet σ).max' (acCPosSet_nonempty hd σ)

lemma acCFirst_lt_acCLast {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) :
    (acCFirst hd σ).val + 1 < (acCLast hd σ).val := by
  have hmem1 : acCFirst hd σ ∈ acCPosSet σ := Finset.min'_mem _ _
  have hmem2 : acCLast hd σ ∈ acCPosSet σ := Finset.max'_mem _ _
  by_contra hnot
  have hsub : acCPosSet σ ⊆ {acCFirst hd σ, acCLast hd σ} := fun j hj => by
    have h1 : (acCFirst hd σ).val ≤ j.val := Finset.min'_le _ j hj
    have h2 : j.val ≤ (acCLast hd σ).val := Finset.le_max' _ j hj
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases heq : j.val = (acCFirst hd σ).val
    · exact Or.inl (Fin.ext heq)
    · exact Or.inr (Fin.ext (by omega))
  have hc := Finset.card_le_card hsub
  rw [card_acCPosSet] at hc
  have h2 : ({acCFirst hd σ, acCLast hd σ} : Finset (Fin (m + d))).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  omega

/-- Number of `A`-steps strictly before index `k` in `σ`. -/
def acCountA {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (m + d) => i.val < k ∧ (σ i).val < m).card

/-- Number of `C`-steps strictly before index `k` in `σ`. -/
def acCountC {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (m + d) => i.val < k ∧ m ≤ (σ i).val).card

/-- `y`-height of vertex `k` (`0 ≤ k ≤ m + d`) in the `A ∪ C` walk of `σ`. -/
noncomputable def acHeight {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) (k : ℕ) : ℝ :=
  (acCountA σ k : ℝ) - (acCountC σ k : ℝ) * ((m : ℝ) / (d : ℝ))

lemma acCountA_add_acCountC {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) {k : ℕ} (hk : k ≤ m + d) :
    acCountA σ k + acCountC σ k = k := by
  unfold acCountA acCountC
  rw [← Finset.card_union_of_disjoint]
  · have hun : (Finset.univ.filter fun i : Fin (m + d) => i.val < k ∧ (σ i).val < m) ∪
        (Finset.univ.filter fun i : Fin (m + d) => i.val < k ∧ m ≤ (σ i).val) =
        Finset.univ.filter (fun i : Fin (m + d) => i.val < k) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hun]
    trans (Finset.range k).card
    · refine Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
    · exact Finset.card_range k
  · rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega

lemma acCountA_total {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) : acCountA σ (m + d) = m := by
  unfold acCountA
  trans (Finset.range m).card
  · refine Finset.card_bij (fun i _ => (σ i).val)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2)
      (fun i₁ _ i₂ _ h => σ.injective (Fin.ext h))
      (fun a ha => by
        have hlt : a < m := Finset.mem_range.mp ha
        refine ⟨σ.symm ⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (σ.symm ⟨a, by omega⟩).isLt, by simp [Equiv.apply_symm_apply, hlt]⟩,
          by simp [Equiv.apply_symm_apply]⟩)
  · exact Finset.card_range m

lemma acCountC_total {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) : acCountC σ (m + d) = d := by
  have h1 := acCountA_add_acCountC σ le_rfl
  rw [acCountA_total] at h1; omega

lemma acHeight_zero {m d : ℕ} (σ : Equiv.Perm (Fin (m + d))) : acHeight σ 0 = 0 := by
  unfold acHeight acCountA acCountC; simp

lemma acHeight_total {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) :
    acHeight σ (m + d) = 0 := by
  unfold acHeight
  rw [acCountA_total, acCountC_total]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp [hd_ne]; ring

/-- Number of `A`-steps strictly after `acCLast σ` (`s_post = (m + d - 1) - acCLast`). -/
def sPostAC {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) : ℕ :=
  (m + d - 1) - (acCLast hd σ).val

lemma acCountC_after_last {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    {k : ℕ} (hk1 : (acCLast hd σ).val + 1 ≤ k) (_hk2 : k ≤ m + d) :
    acCountC σ k = d := by
  trans acCountC σ (m + d)
  swap
  · exact acCountC_total σ
  unfold acCountC; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨_, h2⟩; exact ⟨i.isLt, h2⟩
  · intro ⟨_, h2⟩
    have hi_le : i.val ≤ (acCLast hd σ).val :=
      Finset.le_max' (acCPosSet σ) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    exact ⟨by omega, h2⟩

lemma acCountC_before_first {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    {k : ℕ} (hk : k ≤ (acCFirst hd σ).val) :
    acCountC σ k = 0 := by
  unfold acCountC
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨h1, h2⟩
  have hge : (acCFirst hd σ).val ≤ i.val :=
    Finset.min'_le (acCPosSet σ) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  omega

/-- Case A+ predicate purely on `σ : Equiv.Perm (Fin (m + d))`:
every vertex `k` in `[acCFirst + 1, acCLast]` has
strictly positive `y`-height `acHeight σ k > 0`. -/
def IsCaseAPosAC {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) : Prop :=
  ∀ k : ℕ, (acCFirst hd σ).val + 1 ≤ k → k ≤ (acCLast hd σ).val → 0 < acHeight σ k

/-- Under `IsCaseAPosAC σ`, the vertex `v_min := ((acCLast σ).val + 1) % (m + d)` is the
**strict unique global minimum** of `acHeight σ` on `Fin (m + d)`. -/
theorem acHeight_strict_unique_min_of_caseAPos {m d : ℕ} (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (m + d))) (hpos : IsCaseAPosAC hd σ) :
    let vmin : Fin (m + d) := ⟨((acCLast hd σ).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
    ∀ k : Fin (m + d), k ≠ vmin → acHeight σ vmin.val < acHeight σ k.val := by
  intro vmin k hne
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hlt_first_last := acCFirst_lt_acCLast hd σ
  -- Compute `acHeight σ j = j - (m + d)` for `j ≥ acCLast + 1`
  have hafter : ∀ j : ℕ, (acCLast hd σ).val + 1 ≤ j → j ≤ m + d →
      acHeight σ j = (j : ℝ) - ((m + d : ℕ) : ℝ) := fun j hj1 hj2 => by
    unfold acHeight
    have hC := acCountC_after_last hd σ hj1 hj2
    have hA := acCountA_add_acCountC σ hj2
    rw [hC] at hA ⊢
    have hA_R : (acCountA σ j : ℝ) = (j : ℝ) - (d : ℝ) := by
      have : (acCountA σ j : ℝ) + (d : ℝ) = (j : ℝ) := by exact_mod_cast hA
      linarith
    rw [hA_R]; field_simp [hd_ne]; push_cast; ring
  -- Compute `acHeight σ j = j` for `j ≤ acCFirst`
  have hbefore : ∀ j : ℕ, j ≤ (acCFirst hd σ).val → acHeight σ j = (j : ℝ) := fun j hj => by
    unfold acHeight
    have hC := acCountC_before_first hd σ hj
    have hA := acCountA_add_acCountC σ (k := j) (by have := (acCFirst hd σ).isLt; omega)
    rw [hC, add_zero] at hA
    rw [hC, hA]; simp
  -- Also `0 < (acCFirst hd σ).val` if `acCLast = m + d - 1`
    -- (else `acHeight (acCFirst + 1) = -m/d < 0`)
  have hfirst_pos_of_s0 : (acCLast hd σ).val + 1 = m + d → 0 < (acCFirst hd σ).val := 
      fun hlast => by
    by_contra h0
    have hcf0 : (acCFirst hd σ).val = 0 := by omega
    have hgt := hpos 1 (by omega) (by omega)
    have hA1 : acCountA σ 1 = 0 := by
      unfold acCountA; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨hi1, hi2⟩
      have hi_eq : i = acCFirst hd σ := Fin.ext (by omega)
      have hmem : acCFirst hd σ ∈ acCPosSet σ := Finset.min'_mem _ _
      have hC := (Finset.mem_filter.mp hmem).2
      rw [hi_eq] at hi2; omega
    have hC1 : acCountC σ 1 = 1 := by
      have := acCountA_add_acCountC σ (by omega : 1 ≤ m + d); omega
    unfold acHeight at hgt; rw [hA1, hC1] at hgt
    have : 0 ≤ (m : ℝ) / (d : ℝ) := by positivity
    linarith
  by_cases hs0 : (acCLast hd σ).val + 1 = m + d
  · -- `s_post = 0`, so `vmin = 0` and `acHeight σ 0 = 0`
    have hvmin0 : vmin.val = 0 := by dsimp only [vmin]; rw [hs0, Nat.mod_self]
    rw [hvmin0, acHeight_zero]
    have hk_pos : 0 < k.val := by
      by_contra h0; exact hne (Fin.ext (by omega))
    by_cases hk1 : k.val ≤ (acCFirst hd σ).val
    · rw [hbefore k.val hk1]; exact_mod_cast hk_pos
    · exact hpos k.val (by omega) (by have := k.isLt; omega)
  · -- `s_post ≥ 1`, so `vmin.val = acCLast + 1 < m + d` and `acHeight σ vmin < 0`
    have hlt_md : (acCLast hd σ).val + 1 < m + d := by have := (acCLast hd σ).isLt; omega
    have hvmin_val : vmin.val = (acCLast hd σ).val + 1 := by
      dsimp only [vmin]; exact Nat.mod_eq_of_lt hlt_md
    rw [hvmin_val, hafter ((acCLast hd σ).val + 1) le_rfl (le_of_lt hlt_md)]
    have hvmin_neg : (((acCLast hd σ).val + 1 : ℕ) : ℝ) - ((m + d : ℕ) : ℝ) < 0 := by
      have : (((acCLast hd σ).val + 1 : ℕ) : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast hlt_md
      linarith
    by_cases hk1 : k.val ≤ (acCFirst hd σ).val
    · rw [hbefore k.val hk1]
      have : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
      linarith
    · by_cases hk2 : k.val ≤ (acCLast hd σ).val
      · have := hpos k.val (by omega) hk2; linarith
      · have hk_gt : (acCLast hd σ).val + 1 < k.val := by
          have hne_val : k.val ≠ (acCLast hd σ).val + 1 := fun heq =>
            hne (Fin.ext (by rw [hvmin_val]; exact heq))
          omega
        rw [hafter k.val (by omega) (le_of_lt k.isLt)]
        have : (((acCLast hd σ).val + 1 : ℕ) : ℝ) < (k.val : ℝ) := by exact_mod_cast hk_gt
        linarith

/-- Cyclic shift of `σ : Equiv.Perm (Fin (m + d))` by `r : Fin (m + d)`:
`(shiftAC r σ) k = σ (k + r)`. -/
def shiftAC {m d : ℕ} (hd : 3 ≤ d) (r : Fin (m + d)) (σ : Equiv.Perm (Fin (m + d))) :
    Equiv.Perm (Fin (m + d)) :=
  haveI : NeZero (m + d) := ⟨by omega⟩
  (Equiv.addRight r).trans σ

/-- Exact height translation under `shiftAC`:
`acHeight (shiftAC r σ) k = acHeight σ (k + r) - acHeight σ r`. -/
lemma acHeight_shiftAC {m d : ℕ} (hd : 3 ≤ d) (r : Fin (m + d))
    (σ : Equiv.Perm (Fin (m + d))) (k : Fin (m + d)) :
    acHeight (shiftAC hd r σ) k.val = acHeight σ (k + r).val - acHeight σ r.val := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  -- Express `acHeight σ j` as `∑_{i < j} stepY (σ i)`
  let stepY : Fin (m + d) → ℝ := fun x => if x.val < m then 1 else -((m : ℝ) / (d : ℝ))
  have hsum_eq : ∀ (τ : Equiv.Perm (Fin (m + d))) (j : ℕ), j ≤ m + d →
      acHeight τ j = ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < j), stepY (τ i) := by
    intro τ j hj
    have hsplit : Finset.univ.filter (fun i : Fin (m + d) => i.val < j) =
        (Finset.univ.filter fun i : Fin (m + d) => i.val < j ∧ (τ i).val < m) ∪
        (Finset.univ.filter fun i : Fin (m + d) => i.val < j ∧ m ≤ (τ i).val) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (m + d) => i.val < j ∧ (τ i).val < m)
        (Finset.univ.filter fun i : Fin (m + d) => i.val < j ∧ m ≤ (τ i).val) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < j ∧ (τ i).val < m),
        stepY (τ i) = (acCountA τ j : ℝ) := by
      unfold acCountA
      rw [Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2.2,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < j ∧ m ≤ (τ i).val),
        stepY (τ i) = -((acCountC τ j : ℝ) * ((m : ℝ) / (d : ℝ))) := by
      unfold acCountC
      rw [Finset.sum_congr rfl fun i hi =>
          ite_eq_right (by have := (Finset.mem_filter.mp hi).2.2; omega),
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1, h2]; unfold acHeight; ring
  have htot0 : ∑ i : Fin (m + d), stepY (σ i) = 0 := by
    have h := hsum_eq σ (m + d) le_rfl
    have hall : Finset.univ.filter (fun i : Fin (m + d) => i.val < m + d) = Finset.univ := by
      ext i; simp
    rw [hall, acHeight_total hd σ] at h
    exact h.symm
  rw [hsum_eq (shiftAC hd r σ) k.val (le_of_lt k.isLt),
    hsum_eq σ (k + r).val (le_of_lt (k + r).isLt),
    hsum_eq σ r.val (le_of_lt r.isLt)]
  -- Reindex `i ↦ i + r` on the LHS
  have hlhs : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < k.val),
      stepY ((shiftAC hd r σ) i) =
      ∑ j ∈ (Finset.univ.filter fun i : Fin (m + d) => i.val < k.val).image (· + r),
        stepY (σ j) := by
    rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [hlhs]
  by_cases hwrap : k.val + r.val < m + d
  · have hkr : (k + r).val = k.val + r.val := by
      rw [Fin.val_add]; exact Nat.mod_eq_of_lt hwrap
    have hun : Finset.univ.filter (fun j : Fin (m + d) => j.val < (k + r).val) =
        Finset.univ.filter (fun j : Fin (m + d) => j.val < r.val) ∪
        (Finset.univ.filter fun i : Fin (m + d) => i.val < k.val).image (· + r) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        by_cases hjr : j.val < r.val
        · exact Or.inl hjr
        · refine Or.inr ⟨⟨j.val - r.val, by omega⟩, by dsimp only; omega, ?_⟩
          ext; rw [Fin.val_add]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rintro (hjr | ⟨i, hi, rfl⟩)
        · omega
        · rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin (m + d) => j.val < r.val)
        ((Finset.univ.filter fun i : Fin (m + d) => i.val < k.val).image (· + r)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have hjr := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      have hi' := (Finset.mem_filter.mp hi).2
      rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)] at hjr; omega
    rw [hun, Finset.sum_union hdisj]; ring
  · push Not at hwrap
    have hkr : (k + r).val = k.val + r.val - (m + d) := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt
            (by have := k.isLt; have := r.isLt; omega)]
    -- The image of `{i < k}` under `(+ r)` is `{j < (k + r)} ∪ {r ≤ j}` (disjoint!)
    have himg : (Finset.univ.filter fun i : Fin (m + d) => i.val < k.val).image (· + r) =
        Finset.univ.filter (fun j : Fin (m + d) => j.val < (k + r).val) ∪
        Finset.univ.filter (fun j : Fin (m + d) => r.val ≤ j.val) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hir : i.val + r.val < m + d
        · right; rw [Fin.val_add, Nat.mod_eq_of_lt hir]; omega
        · left; rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by have := i.isLt; have := r.isLt; omega)]; omega
      · rintro (hj1 | hj2)
        · refine ⟨⟨j.val + (m + d) - r.val, by omega⟩, by dsimp only; omega, ?_⟩
          ext; rw [Fin.val_add]; dsimp only
          rw [show j.val + (m + d) - r.val + r.val = j.val + (m + d) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · refine ⟨⟨j.val - r.val, by have := j.isLt; omega⟩, by dsimp only; omega, ?_⟩
          ext; rw [Fin.val_add]; dsimp only
          rw [show j.val - r.val + r.val = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    have hdisj1 : Disjoint
        (Finset.univ.filter fun j : Fin (m + d) => j.val < (k + r).val)
        (Finset.univ.filter fun j : Fin (m + d) => r.val ≤ j.val) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      have := k.isLt; omega
    have hcomp : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + d) => j.val < r.val), stepY (σ j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + d) => r.val ≤ j.val), stepY (σ j) = 0 := by
      rw [← Finset.sum_union, ← htot0]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [himg, Finset.sum_union hdisj1]; linarith

open Classical in
/-- **Cyclic-Shift Uniqueness of Case A+**:
For any `σ : Equiv.Perm (Fin (m + d))` and any `s : ℕ`, at most ONE cyclic shift `r : Fin (m + d)`
satisfies `IsCaseAPosAC (shiftAC r σ) ∧ sPostAC (shiftAC r σ) = s`. -/
theorem card_shift_caseA_pos_le_one {m d : ℕ} (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (m + d))) (s : ℕ) :
    (Finset.univ.filter fun r : Fin (m + d) =>
      IsCaseAPosAC hd (shiftAC hd r σ) ∧ sPostAC hd (shiftAC hd r σ) = s).card ≤ 1 := by
  have : NeZero (m + d) := ⟨by omega⟩
  rw [Finset.card_le_one]
  intro r₁ hr₁ r₂ hr₂
  rcases (Finset.mem_filter.mp hr₁).2 with ⟨hpos1, hs1⟩
  rcases (Finset.mem_filter.mp hr₂).2 with ⟨hpos2, hs2⟩
  let v1 : Fin (m + d) :=
    ⟨((acCLast hd (shiftAC hd r₁ σ)).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
  let v2 : Fin (m + d) :=
    ⟨((acCLast hd (shiftAC hd r₂ σ)).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
  -- Both `v1 + r₁` and `v2 + r₂` are strict global minima of `acHeight σ`, so `v1 + r₁ = v2 + r₂`
  have hv_eq : v1 + r₁ = v2 + r₂ := by
    by_contra hne
    have hlt1 : acHeight (shiftAC hd r₁ σ) v1.val < acHeight (shiftAC hd r₁ σ) (v2 + r₂ - r₁).val :=
      acHeight_strict_unique_min_of_caseAPos hd (shiftAC hd r₁ σ) hpos1 (v2 + r₂ - r₁)
        (fun heq => hne (by change v2 + r₂ - r₁ = v1 at heq; rw [← heq, sub_add_cancel]))
    have hlt2 : acHeight (shiftAC hd r₂ σ) v2.val < acHeight (shiftAC hd r₂ σ) (v1 + r₁ - r₂).val :=
      acHeight_strict_unique_min_of_caseAPos hd (shiftAC hd r₂ σ) hpos2 (v1 + r₁ - r₂)
        (fun heq => hne (by change v1 + r₁ - r₂ = v2 at heq; rw [← heq, sub_add_cancel]))
    rw [acHeight_shiftAC hd r₁ σ v1, acHeight_shiftAC hd r₁ σ (v2 + r₂ - r₁),
      sub_add_cancel (v2 + r₂) r₁] at hlt1
    rw [acHeight_shiftAC hd r₂ σ v2, acHeight_shiftAC hd r₂ σ (v1 + r₁ - r₂),
      sub_add_cancel (v1 + r₁) r₂] at hlt2
    linarith
  -- Also `v1 = v2` because `sPostAC = s` determines `acCLast`!
  have hv12 : v1 = v2 := by
    dsimp only [v1, v2]
    unfold sPostAC at hs1 hs2
    have h1 := (acCLast hd (shiftAC hd r₁ σ)).isLt
    have h2 := (acCLast hd (shiftAC hd r₂ σ)).isLt
    have heq : (acCLast hd (shiftAC hd r₁ σ)).val = (acCLast hd (shiftAC hd r₂ σ)).val := by omega
    exact Fin.ext (by rw [heq])
  rw [hv12] at hv_eq
  exact add_left_cancel hv_eq

open Classical in
/-- Double-counting consequence: for any `s : ℕ`, at most `(m + d - 1)!` permutations `σ` satisfy
`IsCaseAPosAC σ ∧ sPostAC σ = s`. -/
theorem card_perm_caseA_pos_le {m d : ℕ} (hd : 3 ≤ d) (s : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + d)) =>
      IsCaseAPosAC hd σ ∧ sPostAC hd σ = s).card * (m + d) ≤ Nat.factorial (m + d) := by
  have : NeZero (m + d) := ⟨by omega⟩
  let P : Equiv.Perm (Fin (m + d)) → Prop := fun σ => IsCaseAPosAC hd σ ∧ sPostAC hd σ = s
  have hdouble : (Finset.univ.filter P).card * (m + d) =
      ∑ σ : Equiv.Perm (Fin (m + d)),
        (Finset.univ.filter fun r : Fin (m + d) => P (shiftAC hd r σ)).card := by
    have hconst : ∀ r : Fin (m + d),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + d)) => P (shiftAC hd r σ)).card =
          (Finset.univ.filter P).card := fun r =>
      Finset.card_bij (fun σ _ => shiftAC hd r σ)
        (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)
        (fun σ₁ _ σ₂ _ h => by
          ext k
          have := congrFun (congrArg DFunLike.coe h) (k - r)
          simpa [shiftAC] using congrArg Fin.val this)
        (fun τ hτ => ⟨shiftAC hd (-r) τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq : shiftAC hd r (shiftAC hd (-r) τ) = τ := by ext k; simp [shiftAC]
            rw [heq]; exact (Finset.mem_filter.mp hτ).2⟩, by ext k; simp [shiftAC]⟩)
    calc (Finset.univ.filter P).card * (m + d)
        = ∑ _r : Fin (m + d), (Finset.univ.filter P).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ = ∑ r : Fin (m + d), (Finset.univ.filter fun σ => P (shiftAC hd r σ)).card :=
            Finset.sum_congr rfl fun r _ => (hconst r).symm
      _ = ∑ r : Fin (m + d), ∑ σ : Equiv.Perm (Fin (m + d)), if P (shiftAC hd r σ) then 1 else 0 :=
            Finset.sum_congr rfl fun r _ => Finset.card_filter _ _
      _ = ∑ σ : Equiv.Perm (Fin (m + d)), ∑ r : Fin (m + d), if P (shiftAC hd r σ) then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin (m + d)), (Finset.univ.filter fun r => P (shiftAC hd r σ)).card :=
            Finset.sum_congr rfl fun σ _ => (Finset.card_filter _ _).symm
  rw [hdouble]
  calc ∑ σ : Equiv.Perm (Fin (m + d)), (Finset.univ.filter fun r => P (shiftAC hd r σ)).card
      ≤ ∑ _σ : Equiv.Perm (Fin (m + d)), 1 :=
        Finset.sum_le_sum fun σ _ => card_shift_caseA_pos_le_one hd σ s
    _ = Nat.factorial (m + d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          smul_eq_mul, mul_one]

/-! ### Exact Translation Between `π = buildRootedPerm (σ, c, τ)` and `(σ, c)` -/

lemma buildRootedPerm_countA_posAC {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (c : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1))) (k : Fin (m + d)) :
    countA (buildRootedPerm hd (σ, c, τ)).val (posAC hd c k).val = acCountA σ k.val := by
  let π := (buildRootedPerm hd (σ, c, τ)).val
  unfold countA acCountA
  refine Finset.card_bij
    (fun i hi =>
      match (posEquiv hd c).symm ⟨i.val, by
        have := (Finset.mem_filter.mp hi).2.1; have := (posAC hd c k).isLt; omega⟩ with
      | Sum.inl k' => k'
      | Sum.inr _ => ⟨0, by omega⟩)
    (fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, h1, h2⟩
      have hi_lt : i.val < m + 2 * d - 1 := by have := (posAC hd c k).isLt; omega
      rcases hq : (posEquiv hd c).symm ⟨i.val, hi_lt⟩ with k' | j'
      · dsimp only
        have hi_eq : posAC hd c k' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
        have hi_fin : i = ⟨(posAC hd c k').val, by have := (posAC hd c k').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at h2
        have hAC := buildRootedPerm_posAC hd σ c τ k'
        change π ⟨(posAC hd c k').val, _⟩ = _ at hAC
        rw [hAC] at h2; dsimp only at h2
        have hk_lt : k'.val < k.val := by
          have hlt' : (posAC hd c k').val < (posAC hd c k).val := by rw [hi_eq]; exact hlt
          dsimp only [posAC] at hlt'
          by_contra hge; push Not at hge
          have := gapSum_mono c hge; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt, by omega⟩
      · have hi_eq : posB hd c j' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
        have hi_fin : i = ⟨(posB hd c j').val, by have := (posB hd c j').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at h1
        have hB := buildRootedPerm_posB hd σ c τ j'
        change π ⟨(posB hd c j').val, _⟩ = _ at hB
        rw [hB] at h1; dsimp only at h1; omega)
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have h1_lt : i₁.val < m + 2 * d - 1 := by
        have := (Finset.mem_filter.mp hi₁).2.1; have := (posAC hd c k).isLt; omega
      have h2_lt : i₂.val < m + 2 * d - 1 := by
        have := (Finset.mem_filter.mp hi₂).2.1; have := (posAC hd c k).isLt; omega
      rcases hq1 : (posEquiv hd c).symm ⟨i₁.val, h1_lt⟩ with k₁ | j₁
      · rcases hq2 : (posEquiv hd c).symm ⟨i₂.val, h2_lt⟩ with k₂ | j₂
        · simp only [hq1, hq2] at heq; subst heq
          have e1 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq1).symm
          have e2 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq2).symm
          exact Fin.ext (Fin.mk.inj (e1.symm.trans e2))
        · have h1 := (Finset.mem_filter.mp hi₂).2.2.1
          have hi_eq : posB hd c j₂ = ⟨i₂.val, h2_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq2).symm
          have : i₂ = ⟨(posB hd c j₂).val, by have := (posB hd c j₂).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hi_eq).symm
          rw [this] at h1; have hB := buildRootedPerm_posB hd σ c τ j₂
          change π ⟨(posB hd c j₂).val, _⟩ = _ at hB; rw [hB] at h1; dsimp only at h1; omega
      · have h1 := (Finset.mem_filter.mp hi₁).2.2.1
        have hi_eq : posB hd c j₁ = ⟨i₁.val, h1_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq1).symm
        have : i₁ = ⟨(posB hd c j₁).val, by have := (posB hd c j₁).isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [this] at h1; have hB := buildRootedPerm_posB hd σ c τ j₁
        change π ⟨(posB hd c j₁).val, _⟩ = _ at hB; rw [hB] at h1; dsimp only at h1; omega)
    (fun k' hk' => by
      rcases (Finset.mem_filter.mp hk').2 with ⟨hlt, hA⟩
      let i : Fin (m + 2 * d) := ⟨(posAC hd c k').val, by have := (posAC hd c k').isLt; omega⟩
      have hAC := buildRootedPerm_posAC hd σ c τ k'
      change π i = _ at hAC
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only [i, posAC]; have := gapSum_mono c (le_of_lt hlt); omega
      · rw [hAC]; dsimp only; omega
      · rw [hAC]; dsimp only; omega
      · have hsym : (posEquiv hd c).symm (posAC hd c k') = Sum.inl k' := by
          rw [Equiv.symm_apply_eq]; rfl
        change (match (posEquiv hd c).symm (posAC hd c k') with
          | Sum.inl k'' => k'' | Sum.inr _ => _) = k'
        rw [hsym])

lemma buildRootedPerm_countC_posAC {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (c : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1))) (k : Fin (m + d)) :
    countC (buildRootedPerm hd (σ, c, τ)).val (posAC hd c k).val = acCountC σ k.val := by
  let π := (buildRootedPerm hd (σ, c, τ)).val
  unfold countC acCountC
  refine Finset.card_bij
    (fun i hi =>
      match (posEquiv hd c).symm ⟨i.val, by
        have := (Finset.mem_filter.mp hi).2.1; have := (posAC hd c k).isLt; omega⟩ with
      | Sum.inl k' => k'
      | Sum.inr _ => ⟨0, by omega⟩)
    (fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, hge⟩
      have hi_lt : i.val < m + 2 * d - 1 := by have := (posAC hd c k).isLt; omega
      rcases hq : (posEquiv hd c).symm ⟨i.val, hi_lt⟩ with k' | j'
      · dsimp only
        have hi_eq : posAC hd c k' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
        have hi_fin : i = ⟨(posAC hd c k').val, by have := (posAC hd c k').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at hge
        have hAC := buildRootedPerm_posAC hd σ c τ k'
        change π ⟨(posAC hd c k').val, _⟩ = _ at hAC
        rw [hAC] at hge; dsimp only at hge
        have hk_lt : k'.val < k.val := by
          have hlt' : (posAC hd c k').val < (posAC hd c k).val := by rw [hi_eq]; exact hlt
          dsimp only [posAC] at hlt'
          by_contra hge'; push Not at hge'
          have := gapSum_mono c hge'; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt, by omega⟩
      · have hi_eq : posB hd c j' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
        have hi_fin : i = ⟨(posB hd c j').val, by have := (posB hd c j').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at hge
        have hB := buildRootedPerm_posB hd σ c τ j'
        change π ⟨(posB hd c j').val, _⟩ = _ at hB
        rw [hB] at hge; dsimp only at hge; omega)
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have h1_lt : i₁.val < m + 2 * d - 1 := by
        have := (Finset.mem_filter.mp hi₁).2.1; have := (posAC hd c k).isLt; omega
      have h2_lt : i₂.val < m + 2 * d - 1 := by
        have := (Finset.mem_filter.mp hi₂).2.1; have := (posAC hd c k).isLt; omega
      rcases hq1 : (posEquiv hd c).symm ⟨i₁.val, h1_lt⟩ with k₁ | j₁
      · rcases hq2 : (posEquiv hd c).symm ⟨i₂.val, h2_lt⟩ with k₂ | j₂
        · simp only [hq1, hq2] at heq; subst heq
          have e1 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq1).symm
          have e2 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq2).symm
          exact Fin.ext (Fin.mk.inj (e1.symm.trans e2))
        · have hge := (Finset.mem_filter.mp hi₂).2.2
          have hi_eq : posB hd c j₂ = ⟨i₂.val, h2_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq2).symm
          have : i₂ = ⟨(posB hd c j₂).val, by have := (posB hd c j₂).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hi_eq).symm
          rw [this] at hge; have hB := buildRootedPerm_posB hd σ c τ j₂
          change π ⟨(posB hd c j₂).val, _⟩ = _ at hB; rw [hB] at hge; dsimp only at hge; omega
      · have hge := (Finset.mem_filter.mp hi₁).2.2
        have hi_eq : posB hd c j₁ = ⟨i₁.val, h1_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq1).symm
        have : i₁ = ⟨(posB hd c j₁).val, by have := (posB hd c j₁).isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [this] at hge; have hB := buildRootedPerm_posB hd σ c τ j₁
        change π ⟨(posB hd c j₁).val, _⟩ = _ at hB; rw [hB] at hge; dsimp only at hge; omega)
    (fun k' hk' => by
      rcases (Finset.mem_filter.mp hk').2 with ⟨hlt, hC⟩
      let i : Fin (m + 2 * d) := ⟨(posAC hd c k').val, by have := (posAC hd c k').isLt; omega⟩
      have hAC := buildRootedPerm_posAC hd σ c τ k'
      change π i = _ at hAC
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · dsimp only [i, posAC]; have := gapSum_mono c (le_of_lt hlt); omega
      · rw [hAC]; dsimp only; omega
      · have hsym : (posEquiv hd c).symm (posAC hd c k') = Sum.inl k' := by
          rw [Equiv.symm_apply_eq]; rfl
        change (match (posEquiv hd c).symm (posAC hd c k') with
          | Sum.inl k'' => k'' | Sum.inr _ => _) = k'
        rw [hsym])

lemma buildRootedPerm_cFirst_cLast {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (c : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1))) :
    let π := (buildRootedPerm hd (σ, c, τ)).val
    (cFirst hd π).val = (posAC hd c (acCFirst hd σ)).val ∧
    (cLast hd π).val = (posAC hd c (acCLast hd σ)).val := by
  intro π
  have hmem_iff : ∀ i : Fin (m + 2 * d), i ∈ cPosSet π ↔
      ∃ k ∈ acCPosSet σ, i.val = (posAC hd c k).val := fun i => by
    constructor
    · intro hi
      have hge := (Finset.mem_filter.mp hi).2
      have hi_lt : i.val < m + 2 * d - 1 := by
        have := i.isLt; by_contra hnot
        have : i = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this, (buildRootedPerm hd (σ, c, τ)).property] at hge; dsimp only at hge; omega
      rcases hq : (posEquiv hd c).symm ⟨i.val, hi_lt⟩ with k | j
      · have hi_eq : posAC hd c k = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
        have hi_fin : i = ⟨(posAC hd c k).val, by have := (posAC hd c k).isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at hge
        have hAC := buildRootedPerm_posAC hd σ c τ k
        change π ⟨(posAC hd c k).val, _⟩ = _ at hAC
        rw [hAC] at hge; dsimp only at hge
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
          (congrArg Fin.val hi_eq).symm⟩
      · have hi_eq : posB hd c j = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
        have hi_fin : i = ⟨(posB hd c j).val, by have := (posB hd c j).isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at hge
        have hB := buildRootedPerm_posB hd σ c τ j
        change π ⟨(posB hd c j).val, _⟩ = _ at hB
        rw [hB] at hge; dsimp only at hge; omega
    · rintro ⟨k, hk, hval⟩
      have hC := (Finset.mem_filter.mp hk).2
      have hi_fin : i = ⟨(posAC hd c k).val, by have := (posAC hd c k).isLt; omega⟩ := Fin.ext hval
      rw [hi_fin]
      have hAC := buildRootedPerm_posAC hd σ c τ k
      change π ⟨(posAC hd c k).val, _⟩ = _ at hAC
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hAC]; dsimp only; omega
  have hmono : ∀ k₁ k₂ : Fin (m + d), k₁.val ≤ k₂.val → (posAC hd c k₁).val ≤ (posAC hd c k₂).val :=
    fun k₁ k₂ h => by dsimp only [posAC]; have := gapSum_mono c h; omega
  constructor
  · apply le_antisymm
    · have hmem : (⟨(posAC hd c (acCFirst hd σ)).val,
          by have := (posAC hd c (acCFirst hd σ)).isLt; omega⟩ : Fin (m + 2 * d)) ∈ cPosSet π :=
        (hmem_iff _).mpr ⟨acCFirst hd σ, Finset.min'_mem _ _, rfl⟩
      exact Finset.min'_le (cPosSet π) _ hmem
    · obtain ⟨k, hk, hval⟩ := (hmem_iff (cFirst hd π)).mp (Finset.min'_mem _ _)
      rw [hval]
      exact hmono _ _ (Finset.min'_le (acCPosSet σ) k hk)
  · apply le_antisymm
    · obtain ⟨k, hk, hval⟩ := (hmem_iff (cLast hd π)).mp (Finset.max'_mem _ _)
      rw [hval]
      exact hmono _ _ (Finset.le_max' (acCPosSet σ) k hk)
    · have hmem : (⟨(posAC hd c (acCLast hd σ)).val,
          by have := (posAC hd c (acCLast hd σ)).isLt; omega⟩ : Fin (m + 2 * d)) ∈ cPosSet π :=
        (hmem_iff _).mpr ⟨acCLast hd σ, Finset.max'_mem _ _, rfl⟩
      exact Finset.le_max' (cPosSet π) _ hmem

/-- If `π = buildRootedPerm hd (σ, c, τ)` satisfies Case A+ (`∀ k ∈ [cFirst + 1, cLast], y(k) > 0`),
then `σ` satisfies `IsCaseAPosAC hd σ`. -/
lemma isCaseAPosAC_of_buildRootedPerm {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (σ : Equiv.Perm (Fin (m + d)))
    (c : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1)))
    (hpos : ∀ k : ℕ, (cFirst hd (buildRootedPerm hd (σ, c, τ)).val).val + 1 ≤ k →
      k ≤ (cLast hd (buildRootedPerm hd (σ, c, τ)).val).val →
      0 < ((giantStepList m d δ hm hd hδ0 hδ1).waypoint (buildRootedPerm hd (σ, c, τ)).val k).2) :
    IsCaseAPosAC hd σ := by
  let π := (buildRootedPerm hd (σ, c, τ)).val
  have hroot := (buildRootedPerm hd (σ, c, τ)).property
  have ⟨hcf, hcl⟩ := buildRootedPerm_cFirst_cLast hd σ c τ
  intro k hk1 hk2
  have hk_lt : k < m + d := by have := (acCLast hd σ).isLt; omega
  let kf : Fin (m + d) := ⟨k, hk_lt⟩
  have hlo : (cFirst hd π).val + 1 ≤ (posAC hd c kf).val := by
    rw [hcf]; dsimp only [posAC, kf]
    have := gapSum_mono c (by omega : (acCFirst hd σ).val ≤ k)
    omega
  have hhi : (posAC hd c kf).val ≤ (cLast hd π).val := by
    rw [hcl]; dsimp only [posAC, kf]
    have := gapSum_mono c hk2; omega
  have hgt := hpos (posAC hd c kf).val hlo hhi
  have hwp := giantStep_waypoint_eq hm hd hδ0 hδ1 π hroot (le_of_lt (posAC hd c kf).isLt)
  rw [hwp] at hgt
  dsimp only [tA, tC] at hgt
  rw [buildRootedPerm_countA_posAC hd σ c τ kf, buildRootedPerm_countC_posAC hd σ c τ kf] at hgt
  exact hgt

/-- Exact equality `m - countA π ((cLast π).val + 1) = sPostAC σ` and
`(d - 1) - countB π (cLast π).val =
      ∑_{g > acCLast σ} c.val g` on `π = buildRootedPerm (σ, c, τ)`. -/
lemma buildRootedPerm_sPost_tPost {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (c : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1))) :
    let π := (buildRootedPerm hd (σ, c, τ)).val
    m - countA π ((cLast hd π).val + 1) = sPostAC hd σ ∧
    (d - 1) - countB π (cLast hd π).val =
      ∑ g ∈ Finset.univ.filter (fun 
        g : Fin (m + d + 1) => (acCLast hd σ).val < g.val), c.val g := by
  intro π
  have ⟨_, hcl⟩ := buildRootedPerm_cFirst_cLast hd σ c τ
  constructor
  · -- `countA π (cLast + 1) = countA π cLast = acCountA σ acCLast`
    have hA_eq : countA π ((cLast hd π).val + 1) = countA π (cLast hd π).val := by
      unfold countA; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        by_contra hge
        have hi_eq : i = cLast hd π := Fin.ext (by omega)
        have hC := (Finset.mem_filter.mp (Finset.max'_mem (cPosSet π) (cPosSet_nonempty hd π))).2
        have hC' : d + m ≤ (π (cLast hd π)).val := hC; rw [hi_eq] at h3; omega
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
    rw [hA_eq, hcl, buildRootedPerm_countA_posAC hd σ c τ (acCLast hd σ)]
    have hsum := acCountA_add_acCountC σ (le_of_lt (acCLast hd σ).isLt)
    have hC_last : acCountC σ (acCLast hd σ).val = d - 1 := by
      have h1 := acCountC_after_last hd σ le_rfl (by have := (acCLast hd σ).isLt; omega)
      have hinc : acCountC σ ((acCLast hd σ).val + 1) = acCountC σ (acCLast hd σ).val + 1 := by
        unfold acCountC
        have hfil : Finset.univ.filter (fun i : Fin (m + d) =>
            i.val < (acCLast hd σ).val + 1 ∧ m ≤ (σ i).val) =
            insert (acCLast hd σ) (Finset.univ.filter fun i : Fin (m + d) =>
              i.val < (acCLast hd σ).val ∧ m ≤ (σ i).val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
          constructor
          · rintro ⟨h1 | heq, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl heq
          · rintro (heq | ⟨h1, h2⟩)
            · have hC := (Finset.mem_filter.mp (Finset.max'_mem (acCPosSet σ)
                (acCPosSet_nonempty hd σ))).2
              exact ⟨Or.inr heq, by rwa [Fin.ext heq]⟩
            · exact ⟨Or.inl h1, h2⟩
        rw [hfil, Finset.card_insert_of_notMem (by simp)]
      omega
    unfold sPostAC; omega
  · -- `countB π (posAC c (acCLast σ)) = gapSum c (acCLast σ)`
    have hB_eq : countB π (cLast hd π).val = gapSum c (acCLast hd σ).val := by
      rw [hcl]
      unfold countB
      trans (Finset.univ.filter fun j : Fin (d - 1) => (gapOf c j).val ≤ (acCLast hd σ).val).card
      · refine Finset.card_bij
          (fun i hi =>
            match (posEquiv hd c).symm ⟨i.val, by
              have := (Finset.mem_filter.mp hi).2.1
              have := (posAC hd c (acCLast hd σ)).isLt; omega⟩ with
            | Sum.inl _ => ⟨0, by omega⟩
            | Sum.inr j => j)
          (fun i hi => by
            rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, h1, h2⟩
            have hi_lt : i.val < m + 2 * d - 1 := by
              have := (posAC hd c (acCLast hd σ)).isLt; omega
            rcases hq : (posEquiv hd c).symm ⟨i.val, hi_lt⟩ with k | j
            · have hi_eq : posAC hd c k = ⟨i.val, hi_lt⟩ :=
                ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
              have : i = ⟨(posAC hd c k).val, by have := (posAC hd c k).isLt; omega⟩ := by
                ext; exact (congrArg Fin.val hi_eq).symm
              rw [this] at h2; have hAC := buildRootedPerm_posAC hd σ c τ k
              change π ⟨(posAC hd c k).val, _⟩ = _ at hAC; rw [hAC] at h2; dsimp only at h2; omega
            · dsimp only
              have hi_eq : posB hd c j = ⟨i.val, hi_lt⟩ :=
                ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
              have hlt' : (posB hd c j).val < (posAC hd c (acCLast hd σ)).val := by
                rw [hi_eq]; exact hlt
              have hnot := mt (posAC_lt_posB_iff hd c (acCLast hd σ) j).mpr (by omega)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          (fun i₁ hi₁ i₂ hi₂ heq => by
            have h1_lt : i₁.val < m + 2 * d - 1 := by
              have := (Finset.mem_filter.mp hi₁).2.1
              have := (posAC hd c (acCLast hd σ)).isLt; omega
            have h2_lt : i₂.val < m + 2 * d - 1 := by
              have := (Finset.mem_filter.mp hi₂).2.1
              have := (posAC hd c (acCLast hd σ)).isLt; omega
            rcases e1 : (posEquiv hd c).symm ⟨i₁.val, h1_lt⟩ with k₁ | j₁
            · have h2 := (Finset.mem_filter.mp hi₁).2.2.2
              have hi_eq : posAC hd c k₁ = ⟨i₁.val, h1_lt⟩ :=
                ((Equiv.symm_apply_eq (posEquiv hd c)).mp e1).symm
              have : i₁ = ⟨(posAC hd c k₁).val, by have := (posAC hd c k₁).isLt; omega⟩ := by
                ext; exact (congrArg Fin.val hi_eq).symm
              rw [this] at h2; have hAC := buildRootedPerm_posAC hd σ c τ k₁
              change π ⟨(posAC hd c k₁).val, _⟩ = _ at hAC; rw [hAC] at h2; dsimp only at h2; omega
            · rcases e2 : (posEquiv hd c).symm ⟨i₂.val, h2_lt⟩ with k₂ | j₂
              · have h2 := (Finset.mem_filter.mp hi₂).2.2.2
                have hi_eq : posAC hd c k₂ = ⟨i₂.val, h2_lt⟩ :=
                  ((Equiv.symm_apply_eq (posEquiv hd c)).mp e2).symm
                have : i₂ = ⟨(posAC hd c k₂).val, by have := (posAC hd c k₂).isLt; omega⟩ := by
                  ext; exact (congrArg Fin.val hi_eq).symm
                rw [this] at h2; have hAC := buildRootedPerm_posAC hd σ c τ k₂
                
                change π ⟨(posAC hd c k₂).val, _⟩ = _ at hAC
                rw [hAC] at h2; dsimp only at h2; omega
              · simp only [e1, e2] at heq; subst heq
                have p1 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp e1).symm
                have p2 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp e2).symm
                exact Fin.ext (Fin.mk.inj (p1.symm.trans p2)))
          (fun j hj => by
            let i : Fin (m + 2 * d) := ⟨(posB hd c j).val, by have := (posB hd c j).isLt; omega⟩
            have hB := buildRootedPerm_posB hd σ c τ j
            change π i = _ at hB
            have hle := (Finset.mem_filter.mp hj).2
            have hlt : (posB hd c j).val < (posAC hd c (acCLast hd σ)).val := by
              have hne := posAC_ne_posB hd c (acCLast hd σ) j
              have hnot := mt (posAC_lt_posB_iff hd c (acCLast hd σ) j).mp (by omega)
              have hv_ne : (posAC hd c (acCLast hd σ)).val ≠ (posB hd c j).val :=
                fun h => hne (Fin.ext h)
              omega
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_, ?_⟩, ?_⟩
            · rw [hB]; dsimp only; omega
            · rw [hB]; dsimp only; omega
            · have hsym : (posEquiv hd c).symm (posB hd c j) = Sum.inr j := by
                rw [Equiv.symm_apply_eq]; rfl
              change (match (posEquiv hd c).symm (posB hd c j) with
                | Sum.inl _ => _ | Sum.inr j' => j') = j
              rw [hsym])
      · rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
            (g := gapOf c)
            (t := Finset.univ.filter (fun g : Fin (m + d + 1) => g.val ≤ (acCLast hd σ).val))
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        unfold gapSum
        refine Finset.sum_congr rfl fun g hg => ?_
        have hfil : Finset.filter (fun j : Fin (d - 1) => gapOf c j = g)
            (Finset.univ.filter fun j : Fin (d - 1) => (gapOf c j).val ≤ (acCLast hd σ).val) =
            Finset.univ.filter (fun j : Fin (d - 1) => gapOf c j = g) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact And.right
          · intro h; refine ⟨?_, h⟩; rw [h]; exact (Finset.mem_filter.mp hg).2
        rw [hfil, ← Finset.card_eq_sum_ones, card_gapOf_eq]
    rw [hB_eq]
    have hsplit : gapSum c (acCLast hd σ).val +
        ∑ g ∈ Finset.univ.filter (fun g : Fin (m + d + 1) => (acCLast hd σ).val < g.val), c.val g =
        d - 1 := by
      unfold gapSum
      rw [← Finset.sum_union]
      · have hun : Finset.univ.filter (fun g : Fin (m + d + 1) => g.val ≤ (acCLast hd σ).val) ∪
            Finset.univ.filter (fun g : Fin (m + d + 1) => (acCLast hd σ).val < g.val) =
            Finset.univ := by
          ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; omega
        rw [hun, c.sum_eq]
      · rw [Finset.disjoint_left]; intro g h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    omega

end GiantStepCaseA

end Rwd
