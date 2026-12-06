/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.ConeGapComposition

/-!
# Cyclically Non-Adjacent Gap Selection, Deterministic Markov, and Core `S_m` Avoidance Bound

Completes the deterministic combinatorial bridge between `ConeGapComposition` (Step 3, Lemma 3.2)
and `ConeGapChernoff` (Step 3, Lemma 3.4):

1. `exists_cyclicNonAdj_subset`: for any `m ≥ 2` and any subset `S ⊆ Fin m`, there exists a
   pairwise cyclically non-adjacent subset `J ⊆ S` (`∀ a ∈ J, ∀ b ∈ J, a ≠ b → a + 1 ≠ b`) with
   `S.card ≤ 2 * J.card + 1`.
2. `card_lt_of_sum_lt_half` (**Step 3, Lemma 3.3 — Deterministic Markov**): if `∑ j ∈ J, w j <
   (1 / 2) * J.card * y₀` with `0 ≤ w j` and `0 < y₀`, then strictly more than half of `J`
   satisfies `w j < y₀` (`J.card < 2 * (J.filter (fun j => w j < y₀)).card`).
3. `card_perm_avoid_goodGaps_le`: for any `m ≥ 4`, disjoint `B, C ⊆ Fin m`, and any set of
   good gap indices `S_good ⊆ Fin m` with `2 * k + 1 ≤ S_good.card`, `2 * k ≤ B.card`, and
   `2 * k ≤ C.card`, the number of core permutations `σ : Equiv.Perm (Fin m)` avoiding
   `(σ j ∈ B ∧ σ (j + 1) ∈ C) ∨ (σ j ∈ C ∧ σ (j + 1) ∈ B)` at every `j ∈ S_good` is at most
   $$m! \left(1 - \frac{2 (|B| - 2k)(|C| - 2k)}{m(m - 1)}\right)^k.$$
-/

@[expose] public section

namespace Rwd

namespace ConeGapSelection

open ConeGapChernoff

/-- **Cyclically Non-Adjacent Subset Selection**:
For any `m ≥ 2` and any `S ⊆ Fin m`, there exists `J ⊆ S` with `S.card ≤ 2 * J.card + 1` such that
no two distinct elements of `J` are cyclically adjacent (`a + 1 ≠ b`). -/
theorem exists_cyclicNonAdj_subset {m : ℕ} (hm : 2 ≤ m) [NeZero m] (S : Finset (Fin m)) :
    ∃ J ⊆ S, S.card ≤ 2 * J.card + 1 ∧
      ∀ a ∈ J, ∀ b ∈ J, a ≠ b → a + 1 ≠ b := by
  let S₀ : Finset (Fin m) := S.filter fun j => j.val % 2 = 0
  let S₁ : Finset (Fin m) := S.filter fun j => j.val % 2 = 1
  have hsum : S₀.card + S₁.card = S.card := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro j h0 h1
      have h0' := (Finset.mem_filter.mp h0).2
      have h1' := (Finset.mem_filter.mp h1).2
      omega
    have hunion : S₀ ∪ S₁ = S := by
      ext j
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · intro hj
        by_cases h : j.val % 2 = 0
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr ⟨hj, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hadd_val : ∀ a : Fin m, (a + 1).val = (a.val + 1) % m := by
    intro a
    cases m with
    | zero => omega
    | succ m' =>
      change (a.val + (1 : Fin (m' + 1)).val) % (m' + 1) = (a.val + 1) % (m' + 1)
      have h1 : (1 : Fin (m' + 1)).val = 1 % (m' + 1) := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega : 1 < m' + 1)]
  let lastFin : Fin m := ⟨m - 1, by omega⟩
  let J₀ : Finset (Fin m) := S₀.erase lastFin
  have hJ₀_card : S₀.card ≤ J₀.card + 1 := by
    dsimp only [J₀]
    by_cases hmem : lastFin ∈ S₀
    · rw [Finset.card_erase_of_mem hmem]
      have : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨lastFin, hmem⟩
      omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  by_cases hcmp : S₁.card ≤ J₀.card
  · refine ⟨J₀, (Finset.erase_subset _ _).trans (Finset.filter_subset _ _), by omega, ?_⟩
    intro a ha b hb _ hab
    have ha_ne : a ≠ lastFin := (Finset.mem_erase.mp ha).1
    have ha0 : a.val % 2 = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
    have hb0 : b.val % 2 = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
    have ha_lt : a.val + 1 < m := by
      have : a.val ≠ m - 1 := fun h => ha_ne (Fin.ext h)
      have := a.isLt
      omega
    have hval := congrArg Fin.val hab
    rw [hadd_val, Nat.mod_eq_of_lt ha_lt] at hval
    omega
  · refine ⟨S₁, Finset.filter_subset _ _, by omega, ?_⟩
    intro a ha b hb _ hab
    have ha1 : a.val % 2 = 1 := (Finset.mem_filter.mp ha).2
    have hb1 : b.val % 2 = 1 := (Finset.mem_filter.mp hb).2
    have hval := congrArg Fin.val hab
    rw [hadd_val] at hval
    by_cases hlt : a.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have ha_eq : a.val + 1 = m := by have := a.isLt; omega
      rw [ha_eq, Nat.mod_self] at hval
      omega

/-- **Step 3, Lemma 3.3 (Deterministic Markov on Small-Gap Weights)**:
If `w j ≥ 0` for all `j ∈ J`, `0 < y₀`, and `∑ j ∈ J, w j < (1 / 2) * J.card * y₀`, then strictly
more than half of `J` satisfies `w j < y₀`. -/
theorem card_lt_of_sum_lt_half {ι : Type*} (J : Finset ι) (w : ι → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j) {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hsum : ∑ j ∈ J, w j < (1 / 2 : ℝ) * (J.card : ℝ) * y₀) :
    J.card < 2 * (J.filter fun j => w j < y₀).card := by
  classical
  let Bad := J.filter fun j => ¬ (w j < y₀)
  have hpart : (J.filter fun j => w j < y₀).card + Bad.card = J.card :=
    Finset.card_filter_add_card_filter_not (s := J) (p := fun j => w j < y₀)
  have hbad_sum : (Bad.card : ℝ) * y₀ ≤ ∑ j ∈ J, w j := by
    calc (Bad.card : ℝ) * y₀
        = ∑ _j ∈ Bad, y₀ := by simp
      _ ≤ ∑ j ∈ Bad, w j := Finset.sum_le_sum fun j hj =>
            not_lt.mp (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ J, w j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => hw j hj
  have hbad_lt : (Bad.card : ℝ) < (1 / 2 : ℝ) * (J.card : ℝ) := by
    nlinarith
  have hbad_nat : 2 * Bad.card < J.card := by
    have : (2 * Bad.card : ℝ) < (J.card : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- **Core `S_m` Avoidance Bound on Arbitrary Good-Gap Set `S_good` (Step 3, Lemma 3.4)**:
For `m ≥ 4`, disjoint `B, C ⊆ Fin m`, and `S_good ⊆ Fin m` with `2 * k + 1 ≤ S_good.card`,
`2 * k ≤ B.card`, and `2 * k ≤ C.card`, the number of permutations `σ : Equiv.Perm (Fin m)`
avoiding `(σ j ∈ B ∧ σ (j + 1) ∈ C) ∨ (σ j ∈ C ∧ σ (j + 1) ∈ B)` at every `j ∈ S_good` is at most
`m! * (1 - 2 * ((B.card - 2 * k) * (C.card - 2 * k)) / (m * (m - 1))) ^ k`. -/
theorem card_perm_avoid_goodGaps_le {m k : ℕ} (hm : 4 ≤ m) [NeZero m]
    (B C S_good : Finset (Fin m)) (hBC : Disjoint B C)
    (hBk : 2 * k ≤ B.card) (hCk : 2 * k ≤ C.card) (hSk : 2 * k + 1 ≤ S_good.card) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        ∀ j ∈ S_good,
          ¬ ((σ j ∈ B ∧ σ (j + 1) ∈ C) ∨ (σ j ∈ C ∧ σ (j + 1) ∈ B))).card : ℝ) ≤
      (m.factorial : ℝ) *
        (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ^ k := by
  obtain ⟨J, hJS, hJcard_ge, hJnonadj⟩ := exists_cyclicNonAdj_subset (by omega : 2 ≤ m) S_good
  have hkJ : k ≤ J.card := by omega
  obtain ⟨K, hKJ, hKcard⟩ := Finset.exists_subset_card_eq hkJ
  have hKS : K ⊆ S_good := hKJ.trans hJS
  let eK : Fin k ≃ K := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hKcard])).symm
  let U : Finset (Fin m) := Finset.univ
  have hUcard : U.card = m := by simp [U]
  let eFin : Fin m ≃ Fin U.card := finCongr hUcard.symm
  let pairs : Fin k → Fin U.card × Fin U.card := fun t =>
    (eFin (eK t).val, eFin ((eK t).val + 1))
  have hsucc_ne : ∀ a : Fin m, a ≠ a + 1 := by
    intro a h
    have h0 : (1 : Fin m) = 0 := by
      have := congrArg (fun x => x - a) h
      abel_nf at this
      exact this.symm
    have hval := congrArg Fin.val h0
    cases m with
    | zero => omega
    | succ m' =>
      have h1 : (1 : Fin (m' + 1)).val = 1 % (m' + 1) := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega : 1 < m' + 1)] at hval
      simp at hval
  have hne : ∀ t : Fin k, (pairs t).1 ≠ (pairs t).2 := fun t h =>
    hsucc_ne (eK t).val (eFin.injective h)
  have hdisj : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ →
      (pairs t₁).1 ≠ (pairs t₂).1 ∧ (pairs t₁).1 ≠ (pairs t₂).2 ∧
      (pairs t₁).2 ≠ (pairs t₂).1 ∧ (pairs t₁).2 ≠ (pairs t₂).2 := by
    intro t₁ t₂ ht
    have hne_val : (eK t₁).val ≠ (eK t₂).val := fun h =>
      ht (eK.injective (Subtype.ext h))
    have h1J : (eK t₁).val ∈ J := hKJ (eK t₁).property
    have h2J : (eK t₂).val ∈ J := hKJ (eK t₂).property
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact hne_val (eFin.injective h)
    · intro h; exact hJnonadj _ h2J _ h1J hne_val.symm (eFin.injective h).symm
    · intro h; exact hJnonadj _ h1J _ h2J hne_val (eFin.injective h)
    · intro h
      have h' : (eK t₁).val + 1 = (eK t₂).val + 1 := eFin.injective h
      exact hne_val (add_right_cancel h')
  let toBiject : Equiv.Perm (Fin m) ≃ (Fin U.card ≃ U) :=
    Equiv.equivCongr eFin (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  have hcard_le :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        ∀ j ∈ S_good,
          ¬ ((σ j ∈ B ∧ σ (j + 1) ∈ C) ∨ (σ j ∈ C ∧ σ (j + 1) ∈ B))).card ≤
      (Finset.univ.filter fun τ : Fin U.card ≃ U =>
        ∀ t : Fin k,
          ¬ (((τ (pairs t).1).val ∈ B ∧ (τ (pairs t).2).val ∈ C) ∨
             ((τ (pairs t).1).val ∈ C ∧ (τ (pairs t).2).val ∈ B))).card := by
    refine Finset.card_le_card_of_injOn toBiject ?_ ?_
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩)
      have hmem : (eK t).val ∈ S_good := hKS (eK t).property
      simpa [toBiject, pairs] using hσ' (eK t).val hmem
    · intro σ₁ _ σ₂ _ hEq; exact toBiject.injective hEq
  have hchain := card_avoid_disjointPairs_le k U B C
    (Finset.subset_univ B) (Finset.subset_univ C) hBC hBk hCk pairs hne hdisj
  exact (Nat.cast_le.mpr hcard_le).trans (hchain.trans_eq (by rw [hUcard]))

end ConeGapSelection

end Rwd
