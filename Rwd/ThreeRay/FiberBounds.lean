/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ThreeRay.Fiber

/-!
# Fiberwise Simple-Walk Bounds for Three-Ray Step Lists

Building on `Rwd.ThreeRayFiber`, this file proves:
1. `rooted_perm_eq_of_data`: a rooted permutation `π : Equiv.Perm (Fin (m + 3))` (`(π 0).val < m`)
   is uniquely determined by its residual permutation `residualPerm π`, its gap assignment
   `gapOfA hm π`, and the relative linear order of the three `A`-steps.
2. `card_fiberR1_le`: at most `12` simple `1`-run walks per fiber `σ`.
3. `card_fiberR2_le`: at most `12 * (m - 2 * runCount nB nC σ)` simple `2`-run walks per fiber `σ`
   (from Theorem A + collinear merging + Theorem B).
4. `card_fiberR3_le`: at most `3 * ((m - 2k)(m - 2k - 1) + (2k - 2)(2k - 3))` simple `3`-run
   walks per fiber `σ` (from Theorem A + Theorem C).
5. `sum_card_fiberR3_unimodal_le`: the sharpened Theorem D sum over all `runCount = 1` fibers.
-/

@[expose] public section

namespace Rwd

open Finset

/-! ### Section 1: Fiber Definitions and Rooted Permutation Uniqueness -/

/-- Rooted simple permutations on fiber `σ` with `r` distinct used gaps (`r ∈ {1, 2, 3}`). -/
noncomputable def fiberR {m : ℕ} (hm : 0 < m) (s : StepList (m + 3))
    (σ : Equiv.Perm (Fin m)) (r : ℕ) : Finset (Equiv.Perm (Fin (m + 3))) :=
  open Classical in
  Finset.univ.filter fun π : Equiv.Perm (Fin (m + 3)) ↦
    (π ⟨0, by omega⟩).val < m ∧ residualPerm π = σ ∧
      (usedGaps hm π).card = r ∧ s.IsSimpleWalk π

lemma mem_fiberR {m : ℕ} (hm : 0 < m) (s : StepList (m + 3))
    (σ : Equiv.Perm (Fin m)) (r : ℕ) (π : Equiv.Perm (Fin (m + 3))) :
    π ∈ fiberR hm s σ r ↔
      (π ⟨0, by omega⟩).val < m ∧ residualPerm π = σ ∧
        (usedGaps hm π).card = r ∧ s.IsSimpleWalk π := by
  unfold fiberR
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- Partition of all rooted simple permutations into fibers `(σ, r)` with `r ∈ {1, 2, 3}`. -/
lemma card_rooted_eq_sum_fibers {m : ℕ} (hm : 0 < m) (s : StepList (m + 3)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 3)) ↦
      (π ⟨0, by omega⟩).val < m ∧ s.IsSimpleWalk π).card =
    ∑ σ : Equiv.Perm (Fin m),
      ((fiberR hm s σ 1).card + (fiberR hm s σ 2).card + (fiberR hm s σ 3).card) := by
  let R := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 3)) ↦
    (π ⟨0, by omega⟩).val < m ∧ s.IsSimpleWalk π
  have hpart : R = Finset.univ.biUnion (fun σ : Equiv.Perm (Fin m) ↦
      fiberR hm s σ 1 ∪ fiberR hm s σ 2 ∪ fiberR hm s σ 3) := by
    ext π
    simp only [R, mem_fiberR, mem_filter, mem_univ, true_and, mem_biUnion, mem_union]
    constructor
    · rintro ⟨h0, hsimp⟩
      refine ⟨residualPerm π, ?_⟩
      have hpos : 0 < (usedGaps hm π).card :=
        Finset.card_pos.mpr ⟨gapOfA hm π 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      have hle : (usedGaps hm π).card ≤ 3 :=
        (Finset.card_image_le).trans (by simp)
      have hc : (usedGaps hm π).card = 1 ∨ (usedGaps hm π).card = 2 ∨ (usedGaps hm π).card = 3 := by
        omega
      rcases hc with h1 | h2 | h3
      · left; left; exact ⟨h0, rfl, h1, hsimp⟩
      · left; right; exact ⟨h0, rfl, h2, hsimp⟩
      · right; exact ⟨h0, rfl, h3, hsimp⟩
    · rintro ⟨_, (⟨h0, _, _, hsimp⟩ | ⟨h0, _, _, hsimp⟩) | ⟨h0, _, _, hsimp⟩⟩ <;>
        exact ⟨h0, hsimp⟩
  change R.card = _
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hd12 : Disjoint (fiberR hm s σ 1) (fiberR hm s σ 2) := by
      rw [Finset.disjoint_left]; intro π h1 h2
      simp only [mem_fiberR] at h1 h2; omega
    have hd123 : Disjoint (fiberR hm s σ 1 ∪ fiberR hm s σ 2) (fiberR hm s σ 3) := by
      rw [Finset.disjoint_left]; intro π h1 h2
      simp only [mem_union, mem_fiberR] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  · intro σ₁ _ σ₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro π h1 h2
    simp only [mem_union, mem_fiberR] at h1 h2
    have e1 : residualPerm π = σ₁ := by rcases h1 with (h | h) | h <;> exact h.2.1
    have e2 : residualPerm π = σ₂ := by rcases h2 with (h | h) | h <;> exact h.2.1
    exact hne (e1.symm.trans e2)

/-- Helper: the position of `A`-step `i` in a rooted permutation `π` equals
`bcCountBefore π (π.symm (m + i))` plus the number of `A`-steps appearing strictly before it. -/
lemma symm_A_val_eq {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) (i : Fin 3) :
    (π.symm ⟨m + i.val, by omega⟩).val =
      bcCountBefore π (π.symm ⟨m + i.val, by omega⟩) +
      (Finset.univ.filter fun j : Fin 3 ↦
        (π.symm ⟨m + j.val, by omega⟩).val < (π.symm ⟨m + i.val, by omega⟩).val).card := by
  set p := π.symm ⟨m + i.val, by omega⟩
  have htot : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val).card = p.val := by
    have hcard : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val).card =
        (Finset.univ : Finset (Fin p.val)).card := by
      refine Finset.card_bij (fun q hq ↦ ⟨q.val, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ _ q₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _
        exact ⟨⟨k.val, lt_trans k.isLt p.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hsplit : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val) =
      (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) ∪
      (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ m ≤ (π q).val) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases h : (π q).val < m
    · simp [h]
    · have h' : m ≤ (π q).val := Nat.le_of_not_lt h; simp [h, h']
  have hdisj : Disjoint
      (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m)
      (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ m ≤ (π q).val) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
  have hAcard : (Finset.univ.filter fun q : Fin (m + 3) ↦
      q.val < p.val ∧ m ≤ (π q).val).card =
      (Finset.univ.filter fun j : Fin 3 ↦
        (π.symm ⟨m + j.val, by omega⟩).val < p.val).card := by
    refine Finset.card_bij
      (fun q hq ↦ ⟨(π q).val - m, by
        have := (π q).isLt; have := (Finset.mem_filter.mp hq).2.2; omega⟩)
      ?_ ?_ ?_
    · intro q hq
      have ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hval : (⟨m + ((π q).val - m), by omega⟩ : Fin (m + 3)) = π q :=
        Fin.ext (by dsimp; omega)
      rw [hval, π.symm_apply_apply]; exact hq1
    · intro q₁ h1 q₂ h2 h
      have hge1 := (Finset.mem_filter.mp h1).2.2
      have hge2 := (Finset.mem_filter.mp h2).2.2
      have hv : (π q₁).val - m = (π q₂).val - m := congrArg Fin.val h
      exact π.injective (Fin.ext (by omega))
    · intro j hj
      have hjlt : (π.symm ⟨m + j.val, by omega⟩).val < p.val := (Finset.mem_filter.mp hj).2
      refine ⟨π.symm ⟨m + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, by simp⟩,
        Fin.ext (by simp)⟩
  calc p.val = (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val).card := htot.symm
    _ = bcCountBefore π p +
          (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ m ≤ (π q).val).card := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj]; rfl
    _ = bcCountBefore π p +
          (Finset.univ.filter fun j : Fin 3 ↦
            (π.symm ⟨m + j.val, by omega⟩).val < p.val).card := by
        rw [hAcard]

/-- Helper: `bcPos π k` equals `k.val` plus the number of `A`-steps strictly before it. -/
lemma bcPos_val_eq {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m + 3)))
    (h0 : (π ⟨0, by omega⟩).val < m) (k : Fin m) :
    (bcPos π k).val = k.val +
      (Finset.univ.filter fun j : Fin 3 ↦
        let g := gapOfA hm π j
        g.val ≠ 0 ∧ g.val ≤ k.val).card := by
  set p := bcPos π k
  have htot : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val).card = p.val := by
    have hcard : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val).card =
        (Finset.univ : Finset (Fin p.val)).card := by
      refine Finset.card_bij (fun q hq ↦ ⟨q.val, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ _ q₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _
        exact ⟨⟨i.val, lt_trans i.isLt p.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hsplit : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val) =
      (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) ∪
      (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ m ≤ (π q).val) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases h : (π q).val < m
    · simp [h]
    · have h' : m ≤ (π q).val := Nat.le_of_not_lt h; simp [h, h']
  have hdisj : Disjoint
      (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m)
      (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ m ≤ (π q).val) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
  have hbc : (Finset.univ.filter fun q : Fin (m + 3) ↦
      q.val < p.val ∧ (π q).val < m).card =
      k.val := bcCountBefore_bcPos π k
  have hAcard : (Finset.univ.filter fun q : Fin (m + 3) ↦
      q.val < p.val ∧ m ≤ (π q).val).card =
      (Finset.univ.filter fun j : Fin 3 ↦
        (gapOfA hm π j).val ≠ 0 ∧ (gapOfA hm π j).val ≤ k.val).card := by
    have hiff : ∀ j : Fin 3,
        (π.symm ⟨m + j.val, by omega⟩).val < p.val ↔
          (gapOfA hm π j).val ≠ 0 ∧ (gapOfA hm π j).val ≤ k.val := by
      intro j
      set pj := π.symm ⟨m + j.val, by omega⟩
      have hgap : bcCountBefore π pj =
          if (gapOfA hm π j).val = 0 then m else (gapOfA hm π j).val :=
        (gapOfA_eq_iff hm π h0 j (gapOfA hm π j)).mp rfl
      have hpj_ne_p : pj ≠ p := fun h ↦ by
        have h1 : (π pj).val < m := h ▸ bcPos_lt_m π k
        simp [pj] at h1
      constructor
      · intro hlt
        have hsub : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < pj.val ∧ (π q).val < m) ⊆
            (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) := by
          intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢
          exact ⟨lt_trans hq.1 hlt, hq.2⟩
        have hle : bcCountBefore π pj ≤ k.val := by
          have := Finset.card_le_card hsub
          change bcCountBefore π pj ≤ bcCountBefore π p at this
          rwa [bcCountBefore_bcPos] at this
        have hkm : k.val < m := k.isLt
        by_cases hg0 : (gapOfA hm π j).val = 0
        · rw [ite_eq_left hg0] at hgap; omega
        · rw [ite_eq_right hg0] at hgap; exact ⟨hg0, by omega⟩
      · rintro ⟨hg0, hle⟩
        rw [ite_eq_right hg0] at hgap
        by_contra hge
        have hgt : p.val < pj.val := by
          have hne : p.val ≠ pj.val := fun hv ↦ hpj_ne_p (Fin.ext hv.symm)
          omega
        have hsub : (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < p.val ∧ (π q).val < m) ⊂
            (Finset.univ.filter fun q : Fin (m + 3) ↦ q.val < pj.val ∧ (π q).val < m) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, bcPos_lt_m π k⟩, by simp⟩
          · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢
            exact ⟨lt_trans hq.1 hgt, hq.2⟩
        have hcard := Finset.card_lt_card hsub
        change bcCountBefore π p < bcCountBefore π pj at hcard
        rw [bcCountBefore_bcPos] at hcard
        omega
    refine Finset.card_bij
      (fun q hq ↦ ⟨(π q).val - m, by
        have := (π q).isLt; have := (Finset.mem_filter.mp hq).2.2; omega⟩)
      ?_ ?_ ?_
    · intro q hq
      have ⟨hq1, hq2⟩ := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mp ?_⟩
      have hval : (⟨m + ((π q).val - m), by omega⟩ : Fin (m + 3)) = π q :=
        Fin.ext (by dsimp; omega)
      rw [hval, π.symm_apply_apply]; exact hq1
    · intro q₁ h1 q₂ h2 h
      have hge1 := (Finset.mem_filter.mp h1).2.2
      have hge2 := (Finset.mem_filter.mp h2).2.2
      have hv : (π q₁).val - m = (π q₂).val - m := congrArg Fin.val h
      exact π.injective (Fin.ext (by omega))
    · intro j hj
      have hjlt := (hiff j).mpr (Finset.mem_filter.mp hj).2
      refine ⟨π.symm ⟨m + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, by simp⟩,
        Fin.ext (by simp)⟩
  rw [← htot, hsplit, Finset.card_union_of_disjoint hdisj, hbc, hAcard]

/-- **Rooted Permutation Uniqueness**: two rooted permutations `π₁, π₂` with the same
`residualPerm`, the same `gapOfA`, and the same relative order among the three `A`-steps
are equal. -/
theorem rooted_perm_eq_of_data {m : ℕ} (hm : 0 < m)
    {π₁ π₂ : Equiv.Perm (Fin (m + 3))}
    (h01 : (π₁ ⟨0, by omega⟩).val < m) (h02 : (π₂ ⟨0, by omega⟩).val < m)
    (hres : residualPerm π₁ = residualPerm π₂)
    (hgap : gapOfA hm π₁ = gapOfA hm π₂)
    (hord : ∀ i j : Fin 3,
      (π₁.symm ⟨m + i.val, by omega⟩).val < (π₁.symm ⟨m + j.val, by omega⟩).val ↔
      (π₂.symm ⟨m + i.val, by omega⟩).val < (π₂.symm ⟨m + j.val, by omega⟩).val) :
    π₁ = π₂ := by
  have hbc : ∀ k : Fin m, bcPos π₁ k = bcPos π₂ k := fun k ↦ by
    apply Fin.ext
    rw [bcPos_val_eq hm π₁ h01 k, bcPos_val_eq hm π₂ h02 k, hgap]
  have hA : ∀ i : Fin 3, π₁.symm ⟨m + i.val, by omega⟩ = π₂.symm ⟨m + i.val, by omega⟩ := by
    intro i
    apply Fin.ext
    rw [symm_A_val_eq π₁ i, symm_A_val_eq π₂ i]
    have hcnt1 := (gapOfA_eq_iff hm π₁ h01 i (gapOfA hm π₁ i)).mp rfl
    have hcnt2 := (gapOfA_eq_iff hm π₂ h02 i (gapOfA hm π₂ i)).mp rfl
    dsimp only at hcnt1 hcnt2
    rw [hcnt1, hcnt2, hgap]
    congr 1
    refine congrArg Finset.card ?_
    ext j; simp only [mem_filter, mem_univ, true_and]; exact hord j i
  apply Equiv.symm_bijective.injective
  ext x
  by_cases hx : x.val < m
  · let i : Fin m := (residualPerm π₁).symm ⟨x.val, hx⟩
    have h1 : π₁ (bcPos π₁ i) = x := by
      apply Fin.ext
      rw [← residualPerm_apply_val π₁ i]
      simp [i]
    have h2 : π₂ (bcPos π₂ i) = x := by
      apply Fin.ext
      rw [← residualPerm_apply_val π₂ i, ← hres]
      simp [i]
    have hs1 : π₁.symm x = bcPos π₁ i := by rw [← h1, π₁.symm_apply_apply]
    have hs2 : π₂.symm x = bcPos π₂ i := by rw [← h2, π₂.symm_apply_apply]
    rw [hs1, hs2, hbc i]
  · let iA : Fin 3 := ⟨x.val - m, by have := x.isLt; omega⟩
    have hx_eq : x = ⟨m + iA.val, by omega⟩ := Fin.ext (by dsimp [iA]; omega)
    rw [hx_eq, hA iA]

/-- The unique permutation `τ : Equiv.Perm (Fin 3)` sorting the positions of the three `A`-steps
in `π` in strictly increasing order (`π.symm (m + τ 0) < π.symm (m + τ 1) < π.symm (m + τ 2)`). -/
lemma exists_unique_A_order {m : ℕ} (π : Equiv.Perm (Fin (m + 3))) :
    ∃ τ : Equiv.Perm (Fin 3),
      (π.symm ⟨m + (τ 0).val, by omega⟩).val < (π.symm ⟨m + (τ 1).val, by omega⟩).val ∧
      (π.symm ⟨m + (τ 1).val, by omega⟩).val < (π.symm ⟨m + (τ 2).val, by omega⟩).val := by
  let p : Fin 3 → ℕ := fun i ↦ (π.symm ⟨m + i.val, by omega⟩).val
  have hinj : Function.Injective p := fun i j h ↦ by
    have heq := π.symm.injective (Fin.ext h)
    have hv := congrArg Fin.val heq
    exact Fin.ext (by dsimp at hv; omega)
  have h01 : p 0 ≠ p 1 := fun h ↦ absurd (hinj h) (by decide)
  have h02 : p 0 ≠ p 2 := fun h ↦ absurd (hinj h) (by decide)
  have h12 : p 1 ≠ p 2 := fun h ↦ absurd (hinj h) (by decide)
  have hsw : ∀ (τ : Equiv.Perm (Fin 3)),
      p (τ 0) < p (τ 1) ∧ p (τ 1) < p (τ 2) →
      (π.symm ⟨m + (τ 0).val, by omega⟩).val < (π.symm ⟨m + (τ 1).val, by omega⟩).val ∧
      (π.symm ⟨m + (τ 1).val, by omega⟩).val < (π.symm ⟨m + (τ 2).val, by omega⟩).val :=
    fun _ h ↦ h
  let t021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let t201 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  let t102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t120 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  let t210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  by_cases a01 : p 0 < p 1 <;> by_cases a12 : p 1 < p 2 <;> by_cases a02 : p 0 < p 2
  · exact ⟨1, hsw _ ⟨a01, a12⟩⟩
  · omega
  · exact ⟨t021, hsw _ ⟨by change p 0 < p 2; omega, by change p 2 < p 1; omega⟩⟩
  · exact ⟨t201, hsw _ ⟨by change p 2 < p 0; omega, by change p 0 < p 1; omega⟩⟩
  · exact ⟨t102, hsw _ ⟨by change p 1 < p 0; omega, by change p 0 < p 2; omega⟩⟩
  · exact ⟨t120, hsw _ ⟨by change p 1 < p 2; omega, by change p 2 < p 0; omega⟩⟩
  · omega
  · exact ⟨t210, hsw _ ⟨by change p 2 < p 1; omega, by change p 1 < p 0; omega⟩⟩

/-! ### Section 2: 1-Run Fiber Bound (`card_fiberR1_le`) -/

/-- **1-Run Fiber Bound**: for generic weights, every residual fiber `σ` has at most `12`
simple `1`-run walks (`2` extremal gaps `× 6` internal `A`-orders). -/
theorem card_fiberR1_le {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC) [NeZero (nB + nC)]
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) (σ : Equiv.Perm (Fin (nB + nC))) :
    (fiberR (by omega : 0 < nB + nC)
      (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) σ 1).card ≤ 12 := by
  classical
  let hm : 0 < nB + nC := by omega
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let r := residualSteps b c σ
  obtain ⟨g_max, _, hmax⟩ := Finset.exists_max_image Finset.univ (gapHeight r)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨g_min, _, hmin⟩ := Finset.exists_min_image Finset.univ (gapHeight r)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hcard12 : (Finset.univ : Finset (Bool × Equiv.Perm (Fin 3))).card = 12 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [← hcard12]
  refine Finset.card_le_card_of_injOn
    (fun π ↦ (decide (g_max ∈ usedGaps hm π), Classical.choose (exists_unique_A_order π)))
    (fun _ _ ↦ Finset.mem_univ _) ?_
  intro π₁ h1 π₂ h2 hEq
  simp only [Finset.mem_coe, mem_fiberR] at h1 h2
  obtain ⟨h01, hres1, hcard1, hsimp1⟩ := h1
  obtain ⟨h02, hres2, hcard2, hsimp2⟩ := h2
  simp only [Prod.mk.injEq, decide_eq_decide] at hEq
  obtain ⟨hbool, hτ⟩ := hEq
  have hA1 := usedGaps_theoremA hB hC a b c ha hb hc ha_sum hb_sum hc_sum hgen π₁ h01 hsimp1
    g_max g_min (by rw [hres1]; exact fun g ↦ hmax g (Finset.mem_univ g))
    (by rw [hres1]; exact fun g ↦ hmin g (Finset.mem_univ g))
  have hA2 := usedGaps_theoremA hB hC a b c ha hb hc ha_sum hb_sum hc_sum hgen π₂ h02 hsimp2
    g_max g_min (by rw [hres2]; exact fun g ↦ hmax g (Finset.mem_univ g))
    (by rw [hres2]; exact fun g ↦ hmin g (Finset.mem_univ g))
  have hU_eq : usedGaps hm π₁ = usedGaps hm π₂ := by
    obtain ⟨g₁, hg₁⟩ := Finset.card_eq_one.mp hcard1
    obtain ⟨g₂, hg₂⟩ := Finset.card_eq_one.mp hcard2
    rw [hg₁, hg₂]
    rcases hA1 with ⟨hm1, _, _⟩ | ⟨hn1, hnm1, _⟩
    · have hm2 : g_max ∈ usedGaps hm π₂ := hbool.mp hm1
      rw [hg₁, Finset.mem_singleton] at hm1
      rw [hg₂, Finset.mem_singleton] at hm2
      rw [← hm1, ← hm2]
    · have hnm2 : g_max ∉ usedGaps hm π₂ := fun h ↦ hnm1 (hbool.mpr h)
      have hn2 : g_min ∈ usedGaps hm π₂ := by
        rcases hA2 with ⟨hm2, _, _⟩ | ⟨hn2, _, _⟩
        · exact False.elim (hnm2 hm2)
        · exact hn2
      rw [hg₁, Finset.mem_singleton] at hn1
      rw [hg₂, Finset.mem_singleton] at hn2
      rw [← hn1, ← hn2]
  have hgap : gapOfA hm π₁ = gapOfA hm π₂ := by
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
    ext i
    have h1i : gapOfA hm π₁ i = g := by
      have hmem : gapOfA hm π₁ i ∈ usedGaps hm π₁ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [hg, Finset.mem_singleton] at hmem; exact hmem
    have h2i : gapOfA hm π₂ i = g := by
      have hmem : gapOfA hm π₂ i ∈ usedGaps hm π₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [← hU_eq, hg, Finset.mem_singleton] at hmem; exact hmem
    rw [h1i, h2i]
  have hord : ∀ i j : Fin 3,
      (π₁.symm ⟨nB + nC + i.val, by omega⟩).val < (π₁.symm ⟨nB + nC + j.val, by omega⟩).val ↔
      (π₂.symm ⟨nB + nC + i.val, by omega⟩).val < (π₂.symm ⟨nB + nC + j.val, by omega⟩).val := by
    set τ₁ := Classical.choose (exists_unique_A_order π₁)
    set τ₂ := Classical.choose (exists_unique_A_order π₂)
    have h1ord := Classical.choose_spec (exists_unique_A_order π₁)
    have h2ord := Classical.choose_spec (exists_unique_A_order π₂)
    have hlt_iff : ∀ (π : Equiv.Perm (Fin (nB + nC + 3))) (τ : Equiv.Perm (Fin 3)),
        (π.symm ⟨nB + nC + (τ 0).val, by omega⟩).val <
          (π.symm ⟨nB + nC + (τ 1).val, by omega⟩).val →
        (π.symm ⟨nB + nC + (τ 1).val, by omega⟩).val <
          (π.symm ⟨nB + nC + (τ 2).val, by omega⟩).val →
        ∀ i j : Fin 3,
          (π.symm ⟨nB + nC + i.val, by omega⟩).val < (π.symm ⟨nB + nC + j.val, by omega⟩).val ↔
          (τ.symm i).val < (τ.symm j).val := by
      intro π τ h01 h12 i j
      have hmono : ∀ a b : Fin 3, a.val < b.val →
          (π.symm ⟨nB + nC + (τ a).val, by omega⟩).val <
            (π.symm ⟨nB + nC + (τ b).val, by omega⟩).val := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · simp at hab
        · exact h01
        · exact lt_trans h01 h12
        · simp at hab
        · simp at hab
        · exact h12
        · simp at hab
        · simp at hab
        · simp at hab
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · have hij : i = j := τ.symm.injective (Fin.ext heq.symm)
          rw [hij] at hlt; exact lt_irrefl _ hlt
        · have hrev := hmono (τ.symm j) (τ.symm i) hgt
          simp only [Equiv.apply_symm_apply] at hrev
          omega
      · intro hlt
        have h := hmono (τ.symm i) (τ.symm j) hlt
        simpa only [Equiv.apply_symm_apply] using h
    intro i j
    rw [hlt_iff π₁ τ₁ h1ord.1 h1ord.2 i j, hlt_iff π₂ τ₂ h2ord.1 h2ord.2 i j, hτ]
  exact rooted_perm_eq_of_data hm h01 h02 (hres1.trans hres2.symm) hgap hord


/-! ### Section 3: Collinear Step Merging and 2-Run Fiber Bound (Theorem B) -/

/-- Piecewise-linear reparametrization `[0, N] → [0, N + 1]` expanding `[p, p + 1]` to
`[p, p + 2]` with breakpoint `p + α` (`0 < α < 1`). -/
noncomputable def mergeReparam (p : ℕ) (α : ℝ) (u : ℝ) : ℝ :=
  if u ≤ p then u
  else if u ≤ p + α then (p : ℝ) + (u - p) / α
  else if u ≤ p + 1 then (p : ℝ) + 1 + (u - (p + α)) / (1 - α)
  else u + 1

/-- Explicit inverse `[0, N + 1] → [0, N]` of `mergeReparam p α`. -/
noncomputable def mergeReparamInv (p : ℕ) (α : ℝ) (t : ℝ) : ℝ :=
  if t ≤ p then t
  else if t ≤ p + 1 then (p : ℝ) + α * (t - p)
  else if t ≤ p + 2 then (p : ℝ) + α + (1 - α) * (t - (p + 1))
  else t - 1

lemma bijOn_mergeReparam {N p : ℕ} (hp : p < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Set.BijOn (mergeReparam p α) (Set.Icc (0 : ℝ) N) (Set.Icc (0 : ℝ) (N + 1 : ℕ)) := by
  have h1α : 0 < 1 - α := by linarith
  have hpN : (p : ℝ) + 1 ≤ N := by exact_mod_cast hp
  have hleft : ∀ u, mergeReparamInv p α (mergeReparam p α u) = u := by
    intro u
    unfold mergeReparam mergeReparamInv
    by_cases h1 : u ≤ p
    · simp only [ite_eq_left h1]
    · by_cases h2 : u ≤ p + α
      · have hm1 : ¬ ((p : ℝ) + (u - p) / α ≤ p) := by
          have : 0 < (u - p) / α := div_pos (by linarith) hα0; linarith
        have hm2 : (p : ℝ) + (u - p) / α ≤ p + 1 := by
          have : (u - p) / α ≤ 1 := (div_le_one hα0).mpr (by linarith); linarith
        simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right hm1, ite_eq_left hm2]
        field_simp [hα0.ne']; ring
      · by_cases h3 : u ≤ p + 1
        · have hm1 : ¬ ((p : ℝ) + 1 + (u - (p + α)) / (1 - α) ≤ p) := by
            have : 0 < (u - (p + α)) / (1 - α) := div_pos (by linarith) h1α; linarith
          have hm2 : ¬ ((p : ℝ) + 1 + (u - (p + α)) / (1 - α) ≤ p + 1) := by
            have : 0 < (u - (p + α)) / (1 - α) := div_pos (by linarith) h1α; linarith
          have hm3 : (p : ℝ) + 1 + (u - (p + α)) / (1 - α) ≤ p + 2 := by
            have : (u - (p + α)) / (1 - α) ≤ 1 := (div_le_one h1α).mpr (by linarith); linarith
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
            ite_eq_right hm1, ite_eq_right hm2, ite_eq_left hm3]
          field_simp [h1α.ne']; ring
        · have hm1 : ¬ (u + 1 ≤ p) := by linarith
          have hm2 : ¬ (u + 1 ≤ p + 1) := by linarith
          have hm3 : ¬ (u + 1 ≤ p + 2) := by linarith
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
            ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3]
          ring
  have hright : ∀ t, mergeReparam p α (mergeReparamInv p α t) = t := by
    intro t
    unfold mergeReparam mergeReparamInv
    by_cases h1 : t ≤ p
    · simp only [ite_eq_left h1]
    · by_cases h2 : t ≤ p + 1
      · have hm1 : ¬ ((p : ℝ) + α * (t - p) ≤ p) := by
          have : 0 < α * (t - p) := mul_pos hα0 (by linarith); linarith
        have hm2 : (p : ℝ) + α * (t - p) ≤ p + α := by nlinarith
        simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right hm1, ite_eq_left hm2]
        field_simp [hα0.ne']; ring
      · by_cases h3 : t ≤ p + 2
        · have hm1 : ¬ ((p : ℝ) + α + (1 - α) * (t - (p + 1)) ≤ p) := by
            have : 0 < (1 - α) * (t - (p + 1)) := mul_pos h1α (by linarith); linarith
          have hm2 : ¬ ((p : ℝ) + α + (1 - α) * (t - (p + 1)) ≤ p + α) := by
            have : 0 < (1 - α) * (t - (p + 1)) := mul_pos h1α (by linarith); linarith
          have hm3 : (p : ℝ) + α + (1 - α) * (t - (p + 1)) ≤ p + 1 := by nlinarith
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
            ite_eq_right hm1, ite_eq_right hm2, ite_eq_left hm3]
          field_simp [h1α.ne']; ring
        · have hm1 : ¬ (t - 1 ≤ p) := by linarith
          have hm2 : ¬ (t - 1 ≤ p + α) := by linarith
          have hm3 : ¬ (t - 1 ≤ p + 1) := by linarith
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
            ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3]
          ring
  refine ⟨?_, ?_, ?_⟩
  · intro u ⟨hu0, huN⟩
    unfold mergeReparam
    push_cast
    by_cases h1 : u ≤ p
    · simp only [ite_eq_left h1]; exact ⟨hu0, by linarith⟩
    · by_cases h2 : u ≤ p + α
      · simp only [ite_eq_right h1, ite_eq_left h2]
        have hd0 : 0 < (u - p) / α := div_pos (by linarith) hα0
        have hd1 : (u - p) / α ≤ 1 := (div_le_one hα0).mpr (by linarith)
        exact ⟨by linarith, by linarith⟩
      · by_cases h3 : u ≤ p + 1
        · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          have hd0 : 0 < (u - (p + α)) / (1 - α) := div_pos (by linarith) h1α
          have hd1 : (u - (p + α)) / (1 - α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
          exact ⟨by linarith, by linarith⟩
        · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          exact ⟨by linarith, by linarith⟩
  · intro u₁ _ u₂ _ h
    have := congrArg (mergeReparamInv p α) h
    rwa [hleft, hleft] at this
  · intro t ⟨ht0, htN⟩
    refine ⟨mergeReparamInv p α t, ⟨?_, ?_⟩, hright t⟩
    · unfold mergeReparamInv
      by_cases h1 : t ≤ p
      · simp only [ite_eq_left h1]; exact ht0
      · by_cases h2 : t ≤ p + 1
        · simp only [ite_eq_right h1, ite_eq_left h2]; nlinarith
        · by_cases h3 : t ≤ p + 2
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; nlinarith
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; linarith
    · unfold mergeReparamInv
      push_cast at htN
      by_cases h1 : t ≤ p
      · simp only [ite_eq_left h1]; linarith
      · by_cases h2 : t ≤ p + 1
        · simp only [ite_eq_right h1, ite_eq_left h2]; nlinarith
        · by_cases h3 : t ≤ p + 2
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; nlinarith
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; linarith

/-- **Collinear Step Merging**: if a simple walk `(s, π)` of length `N + 1` has two consecutive
steps at `p` and `p + 1` (`p < N`) equal to `c₁ • w` and `c₂ • w` (`c₁, c₂ > 0`), and
`(s', π')` of length `N` is obtained by replacing those two steps with `(c₁ + c₂) • w`, then
`s'.IsSimpleWalk π'`. -/
theorem isSimpleWalk_merge_adj {N p : ℕ} (hp : p < N)
    (s : StepList (N + 1)) (π : Equiv.Perm (Fin (N + 1)))
    (s' : StepList N) (π' : Equiv.Perm (Fin N))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (w : Plane)
    (hstep_lt : ∀ k : ℕ, (hk : k < p) →
      s'.steps (π' ⟨k, lt_trans hk hp⟩) = s.steps (π ⟨k, by omega⟩))
    (hstep_p1 : s.steps (π ⟨p, by omega⟩) = c₁ • w)
    (hstep_p2 : s.steps (π ⟨p + 1, by omega⟩) = c₂ • w)
    (hstep_p' : s'.steps (π' ⟨p, hp⟩) = (c₁ + c₂) • w)
    (hstep_gt : ∀ k : ℕ, p < k → (hk : k < N) →
      s'.steps (π' ⟨k, hk⟩) = s.steps (π ⟨k + 1, by omega⟩))
    (hsimp : s.IsSimpleWalk π) :
    s'.IsSimpleWalk π' := by
  let α := c₁ / (c₁ + c₂)
  have hc12 : 0 < c₁ + c₂ := by linarith
  have hα0 : 0 < α := div_pos hc₁ hc12
  have hα1 : α < 1 := (div_lt_one hc12).mpr (by linarith)
  have h1α : 1 - α = c₂ / (c₁ + c₂) := by dsimp [α]; field_simp [hc12.ne']; ring
  -- Matching waypoints
  have hwp_le : ∀ k : ℕ, k ≤ p → s'.waypoint π' k = s.waypoint π k := by
    intro k hk
    induction k with
    | zero => simp [StepList.waypoint_zero]
    | succ k ih =>
      have hk' : k < p := by omega
      rw [s'.waypoint_succ π' ⟨k, lt_trans hk' hp⟩, s.waypoint_succ π ⟨k, by omega⟩,
        ih (by omega), hstep_lt k hk']
  have hwp_gt : ∀ k : ℕ, p < k → k ≤ N → s'.waypoint π' k = s.waypoint π (k + 1) := by
    intro k hpk hkN
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hkp : k = p
      · subst hkp
        rw [s'.waypoint_succ π' ⟨k, hp⟩, s.waypoint_succ π ⟨k + 1, by omega⟩,
          s.waypoint_succ π ⟨k, by omega⟩, hwp_le k (le_refl _), hstep_p', hstep_p1, hstep_p2,
          add_smul, add_assoc]
      · have hpk' : p < k := by omega
        rw [s'.waypoint_succ π' ⟨k, by omega⟩, s.waypoint_succ π ⟨k + 1, by omega⟩,
          ih hpk' (by omega), hstep_gt k hpk' (by omega)]
  -- Walk equality: `s.walk π (mergeReparam p α u) = s'.walk π' u` on `[0, N]`
  have hwalk : ∀ u ∈ Set.Icc (0 : ℝ) N, s.walk π (mergeReparam p α u) = s'.walk π' u := by
    intro u ⟨hu0, huN⟩
    by_cases hu_end : u = (N : ℝ)
    · subst hu_end
      have hpN : ¬ ((N : ℝ) ≤ p) := by
        have h1 : (p : ℝ) < N := by exact_mod_cast hp
        linarith
      have hpNα : ¬ ((N : ℝ) ≤ p + α) := by
        have h1 : (p : ℝ) + 1 ≤ N := by exact_mod_cast hp
        linarith
      have hpN1 : ¬ ((N : ℝ) ≤ p + 1) ∨ (N : ℝ) = p + 1 := by
        have : (p : ℝ) + 1 ≤ N := by exact_mod_cast hp
        rcases eq_or_lt_of_le this with h | h
        · right; exact h.symm
        · left; linarith
      rcases hpN1 with hgt | heq
      · have hre : mergeReparam p α N = (N + 1 : ℕ) := by
          unfold mergeReparam
          simp only [ite_eq_right hpN, ite_eq_right hpNα, ite_eq_right hgt]; push_cast; ring
        rw [hre, s.walk_n π, s'.walk_n π']
      · have hre : mergeReparam p α N = (N + 1 : ℕ) := by
          unfold mergeReparam
          have hle : (N : ℝ) ≤ p + 1 := by linarith
          simp only [ite_eq_right hpN, ite_eq_right hpNα, ite_eq_left hle]
          have h1α_pos : 0 < 1 - α := by linarith
          have hdiv : ((N : ℝ) - ((p : ℝ) + α)) / (1 - α) = 1 := by
            rw [div_eq_one_iff_eq h1α_pos.ne']; linarith
          rw [hdiv]; push_cast; linarith
        rw [hre, s.walk_n π, s'.walk_n π']
    · have hu_lt : u < N := lt_of_le_of_ne huN hu_end
      set k : ℕ := Nat.floor u
      have hk_lt : k < N := (Nat.floor_lt hu0).mpr hu_lt
      have hku1 : (k : ℝ) ≤ u := Nat.floor_le hu0
      have hku2 : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
      have hwalk' : s'.walk π' u =
          s'.waypoint π' k + (u - k) • s'.steps (π' ⟨k, hk_lt⟩) :=
        s'.walk_eq_on_Icc π' ⟨k, hk_lt⟩ ⟨hku1, le_of_lt hku2⟩
      by_cases hkp : k < p
      · have hup : u ≤ p := by
          have : (k : ℝ) + 1 ≤ p := by exact_mod_cast hkp
          linarith
        have hre : mergeReparam p α u = u := by unfold mergeReparam; simp only [ite_eq_left hup]
        rw [hre, hwalk', s.walk_eq_on_Icc π ⟨k, by omega⟩ ⟨hku1, le_of_lt hku2⟩,
          hwp_le k (le_of_lt hkp), hstep_lt k hkp]
      · by_cases hkpeq : k = p
        · subst hkpeq
          by_cases hup0 : u = k
          · rw [hup0]
            have hre : mergeReparam k α k = k := by unfold mergeReparam; simp
            rw [hre, s.walk_nat π (by omega), s'.walk_nat π' (by omega), hwp_le k (le_refl _)]
          · have hgt : ¬ (u ≤ k) := fun h ↦ hup0 (le_antisymm h hku1)
            by_cases hαle : u ≤ k + α
            · have hre : mergeReparam k α u = (k : ℝ) + (u - k) / α := by
                unfold mergeReparam; simp only [ite_eq_right hgt, ite_eq_left hαle]
              have hmem : (k : ℝ) + (u - k) / α ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
                ⟨by have := div_nonneg (by linarith : 0 ≤ u - k) hα0.le; linarith,
                 by have := (div_le_one hα0).mpr (by linarith : u - k ≤ α); linarith⟩
              rw [hre, hwalk', s.walk_eq_on_Icc π ⟨k, by omega⟩ hmem, hwp_le k (le_refl _),
                hstep_p1, hstep_p']
              simp only [add_sub_cancel_left, smul_smul]
              congr 2
              dsimp [α]; field_simp [hc12.ne', hc₁.ne']
            · have hle1 : u ≤ k + 1 := le_of_lt hku2
              have hre : mergeReparam k α u = (k : ℝ) + 1 + (u - (k + α)) / (1 - α) := by
                unfold mergeReparam
                simp only [ite_eq_right hgt, ite_eq_right hαle, ite_eq_left hle1]
              have h1α_pos : 0 < 1 - α := by linarith
              have hmem : (k : ℝ) + 1 + (u - (k + α)) / (1 - α) ∈
                  Set.Icc ((⟨k + 1, by omega⟩ : Fin (N + 1)).val : ℝ)
                    (((⟨k + 1, by omega⟩ : Fin (N + 1)).val : ℝ) + 1) := by
                dsimp only; push_cast
                exact ⟨by have := div_nonneg (by linarith : 0 ≤ u - (k + α)) h1α_pos.le; linarith,
                  by have := (div_le_one h1α_pos).mpr (by linarith : u - (k + α) ≤ 1 - α); linarith⟩
              rw [hre, hwalk', s.walk_eq_on_Icc π ⟨k + 1, by omega⟩ hmem,
                s.waypoint_succ π ⟨k, by omega⟩, hwp_le k (le_refl _),
                hstep_p1, hstep_p2, hstep_p']
              dsimp only; push_cast
              have hsub : (k : ℝ) + 1 + (u - ((k : ℝ) + α)) / (1 - α) - ((k : ℝ) + 1) =
                  (u - ((k : ℝ) + α)) / (1 - α) := by ring
              rw [hsub, add_assoc, smul_smul, smul_smul, ← add_smul]
              congr 2
              rw [h1α]; dsimp [α]; field_simp [hc12.ne', hc₂.ne']; ring
        · have hpk : p < k := by omega
          have h1 : ¬ (u ≤ p) := by
            have : (p : ℝ) + 1 ≤ k := by exact_mod_cast hpk
            linarith
          have h2 : ¬ (u ≤ p + α) := by
            have : (p : ℝ) + 1 ≤ k := by exact_mod_cast hpk
            linarith
          have hre : mergeReparam p α u = u + 1 := by
            unfold mergeReparam
            by_cases h3 : u ≤ p + 1
            · have hu_eq : u = (p : ℝ) + 1 := by
                have : (p : ℝ) + 1 ≤ k := by exact_mod_cast hpk
                linarith
              simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
              have h1α_pos : 0 < 1 - α := by linarith
              have hdiv : (u - ((p : ℝ) + α)) / (1 - α) = 1 := by
                rw [div_eq_one_iff_eq h1α_pos.ne']; linarith
              rw [hdiv]; linarith
            · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          have hmem : u + 1 ∈ Set.Icc ((⟨k + 1, by omega⟩ : Fin (N + 1)).val : ℝ)
              (((⟨k + 1, by omega⟩ : Fin (N + 1)).val : ℝ) + 1) := by
            dsimp only; push_cast; exact ⟨by linarith, by linarith⟩
          rw [hre, hwalk', s.walk_eq_on_Icc π ⟨k + 1, by omega⟩ hmem, hwp_gt k hpk (le_of_lt hk_lt),
            hstep_gt k hpk hk_lt]
          dsimp only; push_cast
          have hsub : u + 1 - ((k : ℝ) + 1) = u - k := by ring
          rw [hsub]
  -- Conclude via `isSimpleWalk_iff_reparam`
  have hbij := bijOn_mergeReparam hp hα0 hα1
  have hiff := (s.isSimpleWalk_iff_reparam π hbij).mp hsimp
  have himg : (s.walk π ∘ mergeReparam p α) '' Set.Icc (0 : ℝ) N =
      s'.walk π' '' Set.Icc (0 : ℝ) N := by
    ext x; simp only [Set.mem_image, Function.comp_apply]
    exact ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, by rw [← hwalk u hu, hx]⟩,
      fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, by rw [hwalk u hu, hx]⟩⟩
  have hpre : ∀ x : Plane,
      {u ∈ Set.Icc (0 : ℝ) N | s.walk π (mergeReparam p α u) = x} =
      s'.preimageInWalk π' x := by
    intro x; ext u; simp only [Set.mem_ofPred_eq, StepList.preimageInWalk]
    exact ⟨fun ⟨hu, hx⟩ ↦ ⟨hu, by rw [← hwalk u hu, hx]⟩,
      fun ⟨hu, hx⟩ ↦ ⟨hu, by rw [hwalk u hu, hx]⟩⟩
  refine ⟨?_, ?_⟩
  · rw [← hpre 0]; exact hiff.1
  · intro x hx hx0
    rw [← hpre x]
    exact hiff.2 x (by rwa [himg]) hx0


/-- Two walks with identical step sequences have identical simplicity. -/
lemma isSimpleWalk_of_steps_eq {N : ℕ} (s₁ s₂ : StepList N)
    (π₁ π₂ : Equiv.Perm (Fin N))
    (hsteps : ∀ k : Fin N, s₁.steps (π₁ k) = s₂.steps (π₂ k)) :
    s₁.IsSimpleWalk π₁ ↔ s₂.IsSimpleWalk π₂ := by
  have hwp : ∀ k : ℕ, s₁.waypoint π₁ k = s₂.waypoint π₂ k := by
    intro k
    unfold StepList.waypoint
    refine Finset.sum_congr rfl fun i _ ↦ hsteps i
  have hwalk : s₁.walk π₁ = s₂.walk π₂ := by
    funext t
    by_cases ht0 : t < 0
    · rw [s₁.walk_of_lt_zero π₁ ht0, s₂.walk_of_lt_zero π₂ ht0]
    · by_cases htN : (N : ℝ) ≤ t
      · rw [s₁.walk_of_ge_n π₁ htN, s₂.walk_of_ge_n π₂ htN]
      · push Not at ht0 htN
        set k : ℕ := Nat.floor t
        have hk : k < N := (Nat.floor_lt ht0).mpr htN
        have hmem : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
          ⟨Nat.floor_le ht0, le_of_lt (Nat.lt_floor_add_one t)⟩
        rw [s₁.walk_eq_on_Icc π₁ ⟨k, hk⟩ hmem, s₂.walk_eq_on_Icc π₂ ⟨k, hk⟩ hmem,
          hwp k, hsteps ⟨k, hk⟩]
  simp only [StepList.IsSimpleWalk, StepList.preimageInWalk, hwalk]

/-- Step difference of `gapHeight`: advancing by `1` in `Fin (nB + nC)` adds `(r g).2`. -/
lemma gapHeight_add_one_sub {nB nC : ℕ} [NeZero (nB + nC)]
    {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (σ : Equiv.Perm (Fin (nB + nC))) (g : Fin (nB + nC)) :
    gapHeight (residualSteps b c σ) (g + 1) - gapHeight (residualSteps b c σ) g =
      (residualSteps b c σ g).2 := by
  have hgh : ∀ x : Fin (nB + nC), gapHeight (residualSteps b c σ) x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) ↦ i.val < x.val),
        (residualSteps b c σ i).2 := fun x ↦ by simp [gapHeight]
  by_cases hlast : g.val + 1 = nB + nC
  · have hadd : (g + 1 : Fin (nB + nC)).val = 0 := by
      have h1val : (1 : Fin (nB + nC)).val = 1 % (nB + nC) := Fin.val_one' (nB + nC)
      rw [Fin.val_add, h1val, Nat.add_mod_mod, hlast, Nat.mod_self]
    have hgh0 : gapHeight (residualSteps b c σ) (g + 1) = 0 := by
      rw [hgh, hadd]; simp
    have htot := residualSteps_sum_v hb_sum hc_sum σ
    have hsplit : (Finset.univ : Finset (Fin (nB + nC))) =
        (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g.val) ∪ {g} := by
      ext i
      simp only [mem_univ, mem_union, mem_filter, true_and, mem_singleton, Fin.ext_iff, true_iff]
      have := i.isLt; have := g.isLt; omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g.val) {g} := by
      rw [Finset.disjoint_singleton_right]; simp
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton] at htot
    rw [hgh0, hgh g]; linarith
  · have hlt : g.val + 1 < nB + nC := by have := g.isLt; omega
    have hadd : (g + 1 : Fin (nB + nC)).val = g.val + 1 := by
      have h1val : (1 : Fin (nB + nC)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
    have hsplit : (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g.val + 1) =
        (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g.val) ∪ {g} := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, Fin.ext_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g.val) {g} := by
      rw [Finset.disjoint_singleton_right]; simp
    rw [hgh (g + 1), hgh g, hadd, hsplit, Finset.sum_union hdisj, Finset.sum_singleton,
      add_sub_cancel_left]

/-- The global maximum gap of `residualSteps b c σ` is always a `B → C` transition gap. -/
lemma isBCGap_of_max_gapHeight {nB nC : ℕ} [NeZero (nB + nC)]
    {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (σ : Equiv.Perm (Fin (nB + nC))) (g_max : Fin (nB + nC))
    (hmax : ∀ g, gapHeight (residualSteps b c σ) g ≤ gapHeight (residualSteps b c σ) g_max) :
    isBCGap σ g_max := by
  refine ⟨?_, ?_⟩
  · have hle := hmax (g_max - 1)
    have hdiff := gapHeight_add_one_sub hb_sum hc_sum σ (g_max - 1)
    rw [sub_add_cancel] at hdiff
    have hnn : 0 ≤ (residualSteps b c σ (g_max - 1)).2 := by linarith
    by_contra hge
    have hneg : (residualSteps b c σ (g_max - 1)).2 < 0 := by
      unfold residualSteps bcSteps
      rw [dite_eq_right hge]
      linarith [hc ⟨(σ (g_max - 1)).val - nB, by have := (σ (g_max - 1)).isLt; omega⟩]
    linarith
  · have hle := hmax (g_max + 1)
    have hdiff := gapHeight_add_one_sub hb_sum hc_sum σ g_max
    have hnp : (residualSteps b c σ g_max).2 ≤ 0 := by linarith
    by_contra hlt
    have hlt' : (σ g_max).val < nB := Nat.lt_of_not_le hlt
    have hpos : 0 < (residualSteps b c σ g_max).2 := by
      unfold residualSteps bcSteps
      rw [dite_eq_left hlt']
      exact hb ⟨(σ g_max).val, hlt'⟩
    linarith

/-- The global minimum gap of `residualSteps b c σ` is always a `C → B` transition gap. -/
lemma isCBGap_of_min_gapHeight {nB nC : ℕ} [NeZero (nB + nC)]
    {b : Fin nB → ℝ} {c : Fin nC → ℝ}
    (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (σ : Equiv.Perm (Fin (nB + nC))) (g_min : Fin (nB + nC))
    (hmin : ∀ g, gapHeight (residualSteps b c σ) g_min ≤ gapHeight (residualSteps b c σ) g) :
    isCBGap σ g_min := by
  refine ⟨?_, ?_⟩
  · have hle := hmin (g_min - 1)
    have hdiff := gapHeight_add_one_sub hb_sum hc_sum σ (g_min - 1)
    rw [sub_add_cancel] at hdiff
    have hnp : (residualSteps b c σ (g_min - 1)).2 ≤ 0 := by linarith
    by_contra hlt
    have hlt' : (σ (g_min - 1)).val < nB := Nat.lt_of_not_le hlt
    have hpos : 0 < (residualSteps b c σ (g_min - 1)).2 := by
      unfold residualSteps bcSteps
      rw [dite_eq_left hlt']
      exact hb ⟨(σ (g_min - 1)).val, hlt'⟩
    linarith
  · have hle := hmin (g_min + 1)
    have hdiff := gapHeight_add_one_sub hb_sum hc_sum σ g_min
    have hnn : 0 ≤ (residualSteps b c σ g_min).2 := by linarith
    by_contra hge
    have hneg : (residualSteps b c σ g_min).2 < 0 := by
      unfold residualSteps bcSteps
      rw [dite_eq_right hge]
      linarith [hc ⟨(σ g_min).val - nB, by have := (σ g_min).isLt; omega⟩]
    linarith

private lemma nat_add_mod_eq {M a b : ℕ} (ha : a < M) (hb : b < M) :
    (a + b) % M = if a + b < M then a + b else a + b - M := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · calc (a + b) % M = ((a + b - M) + M) % M := by congr 1; omega
      _ = (a + b - M) % M := Nat.add_mod_right _ _
      _ = a + b - M := Nat.mod_eq_of_lt (by omega)

private lemma twoInsert_shift_idx_step {M iv gs gp : ℕ}
    (hi : iv < M) (_hgs : gs < M) (hgp : gp < M) (hne : gs ≠ gp) :
    let k2 := iv + (if gs < iv + 1 then 1 else 0) + (if gp < iv + 1 then 1 else 0)
    let pm := gp + (if gs < gp then 1 else 0)
    let sh := if gs = 0 then M + 2 else if gp = 0 then M + 1 else 0
    ((if k2 < pm then k2 else k2 + 1) + sh) % (M + 3) =
      iv + (if gs ≠ 0 ∧ gs ≤ iv then 1 else 0) + (if gp ≠ 0 ∧ gp ≤ iv then 2 else 0) := by
  dsimp only
  set a1 := if gs < iv + 1 then 1 else 0
  set a2 := if gp < iv + 1 then 1 else 0
  set b1 := if gs < gp then 1 else 0
  set k2 := iv + a1 + a2
  set pm := gp + b1
  set c1 := if k2 < pm then k2 else k2 + 1
  set sh := if gs = 0 then M + 2 else if gp = 0 then M + 1 else 0
  set r1 := if gs ≠ 0 ∧ gs ≤ iv then 1 else 0
  set r2 := if gp ≠ 0 ∧ gp ≤ iv then 2 else 0
  have ha1 : (gs ≤ iv → a1 = 1) ∧ (iv < gs → a1 = 0) :=
    ⟨fun h ↦ ite_eq_left (by omega), fun h ↦ ite_eq_right (by omega)⟩
  have ha2 : (gp ≤ iv → a2 = 1) ∧ (iv < gp → a2 = 0) :=
    ⟨fun h ↦ ite_eq_left (by omega), fun h ↦ ite_eq_right (by omega)⟩
  have hb1 : (gs < gp → b1 = 1) ∧ (gp < gs → b1 = 0) :=
    ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right (by omega)⟩
  have hc1_lt : c1 < M + 3 := by dsimp [c1, k2, a1, a2]; split_ifs <;> omega
  have hsh_lt : sh < M + 3 := by dsimp [sh]; split_ifs <;> omega
  rw [nat_add_mod_eq hc1_lt hsh_lt]
  have hc1 : (k2 < pm → c1 = k2) ∧ (pm ≤ k2 → c1 = k2 + 1) :=
    ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right (by omega)⟩
  have hr1 : (gs ≠ 0 ∧ gs ≤ iv → r1 = 1) ∧ (¬ (gs ≠ 0 ∧ gs ≤ iv) → r1 = 0) :=
    ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩
  have hr2 : (gp ≠ 0 ∧ gp ≤ iv → r2 = 2) ∧ (¬ (gp ≠ 0 ∧ gp ≤ iv) → r2 = 0) :=
    ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩
  have hsh : (gs = 0 → sh = M + 2) ∧ (gs ≠ 0 → gp = 0 → sh = M + 1) ∧
      (gs ≠ 0 → gp ≠ 0 → sh = 0) :=
    ⟨fun h ↦ by simp [sh, h], fun h1 h2 ↦ by simp [sh, h1, h2], fun h1 h2 ↦ by simp [sh, h1, h2]⟩
  by_cases hs0 : gs = 0
  · have hp0 : gp ≠ 0 := by omega
    have := hsh.1 hs0; have := ha1.1 (by omega); have := hb1.1 (by omega)
    have := hr1.2 (by omega)
    by_cases hpiv : gp ≤ iv
    · have := ha2.1 hpiv; have := hr2.1 ⟨hp0, hpiv⟩; have := hc1.2 (by omega)
      rw [ite_eq_right (by omega)]; omega
    · have := ha2.2 (by omega); have := hr2.2 (by omega); have := hc1.1 (by omega)
      rw [ite_eq_right (by omega)]; omega
  · by_cases hp0 : gp = 0
    · have := hsh.2.1 hs0 hp0; have := ha2.1 (by omega); have := hb1.2 (by omega)
      have := hr2.2 (by omega); have := hc1.2 (by omega)
      by_cases hsiv : gs ≤ iv
      · have := ha1.1 hsiv; have := hr1.1 ⟨hs0, hsiv⟩
        rw [ite_eq_right (by omega)]; omega
      · have := ha1.2 (by omega); have := hr1.2 (by omega)
        rw [ite_eq_right (by omega)]; omega
    · have := hsh.2.2 hs0 hp0
      rw [ite_eq_left (by omega)]
      by_cases hsiv : gs ≤ iv <;> by_cases hpiv : gp ≤ iv <;> by_cases hsp : gs < gp
      · have := ha1.1 hsiv; have := ha2.1 hpiv; have := hb1.1 hsp
        have := hr1.1 ⟨hs0, hsiv⟩; have := hr2.1 ⟨hp0, hpiv⟩; have := hc1.2 (by omega); omega
      · have := ha1.1 hsiv; have := ha2.1 hpiv; have := hb1.2 (by omega)
        have := hr1.1 ⟨hs0, hsiv⟩; have := hr2.1 ⟨hp0, hpiv⟩; have := hc1.2 (by omega); omega
      · have := ha1.1 hsiv; have := ha2.2 (by omega); have := hb1.1 hsp
        have := hr1.1 ⟨hs0, hsiv⟩; have := hr2.2 (by omega); have := hc1.1 (by omega); omega
      · omega
      · omega
      · have := ha1.2 (by omega); have := ha2.1 hpiv; have := hb1.2 (by omega)
        have := hr1.2 (by omega); have := hr2.1 ⟨hp0, hpiv⟩; have := hc1.2 (by omega); omega
      · have := ha1.2 (by omega); have := ha2.2 (by omega); have := hb1.1 hsp
        have := hr1.2 (by omega); have := hr2.2 (by omega); have := hc1.1 (by omega); omega
      · have := ha1.2 (by omega); have := ha2.2 (by omega); have := hb1.2 (by omega)
        have := hr1.2 (by omega); have := hr2.2 (by omega); have := hc1.1 (by omega); omega

set_option maxHeartbeats 400000 in
-- Many index-matching cases for the merged two-run step list.
/-- **2-Run Fiber Bridge**: merging the two adjacent `A`-steps in a rooted `2`-run walk yields
`IsSimpleTwoInsert` at `(g_s, g_p)` with weights `(a i_s, 1 - a i_s)`. -/
lemma isSimpleTwoInsert_of_rooted_twoRun {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (π : Equiv.Perm (Fin (nB + nC + 3)))
    (h0 : (π ⟨0, by omega⟩).val < nB + nC)
    (hsimp : (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum).IsSimpleWalk π)
    (g_s g_p : Fin (nB + nC)) (hne : g_s ≠ g_p)
    (i_s j₁ j₂ : Fin 3) (hdisj : i_s ≠ j₁ ∧ i_s ≠ j₂ ∧ j₁ ≠ j₂)
    (hgs : gapOfA (by omega : 0 < nB + nC) π i_s = g_s)
    (hg1 : gapOfA (by omega : 0 < nB + nC) π j₁ = g_p)
    (hg2 : gapOfA (by omega : 0 < nB + nC) π j₂ = g_p)
    (hord12 : (π.symm ⟨nB + nC + j₁.val, by omega⟩).val <
      (π.symm ⟨nB + nC + j₂.val, by omega⟩).val)
    (hβ : 0 < 1 - a i_s) :
    IsSimpleTwoInsert (residualSteps b c (residualPerm π))
      (residualSteps_u_pos hb hc _) (residualSteps_sum_u hb_sum hc_sum _)
      (residualSteps_sum_v hb_sum hc_sum _) (ha i_s) hβ (by ring) g_s g_p := by
  have hm : 0 < nB + nC := by omega
  let _ : NeZero (nB + nC + 3) := ⟨by omega⟩
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let σ := residualPerm π
  let r := residualSteps b c σ
  have hsum_j : a j₁ + a j₂ = 1 - a i_s := by
    have h3 : a 0 + a 1 + a 2 = 1 := by simpa [Fin.sum_univ_three] using ha_sum
    have hA3 : (Finset.univ : Finset (Fin 3)) = {i_s, j₁, j₂} := by
      ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      fin_cases i_s <;> fin_cases j₁ <;> fin_cases j₂ <;> simp at hdisj <;> fin_cases x <;> decide
    have hsum' : a i_s + a j₁ + a j₂ = 1 := by
      rw [← ha_sum, hA3, Finset.sum_insert (by simp [hdisj.1, hdisj.2.1]),
        Finset.sum_insert (by simp [hdisj.2.2]), Finset.sum_singleton]; ring
    linarith
  set ps := π.symm ⟨nB + nC + i_s.val, by omega⟩
  set p1 := π.symm ⟨nB + nC + j₁.val, by omega⟩
  set p2 := π.symm ⟨nB + nC + j₂.val, by omega⟩
  have hcnt_s : bcCountBefore π ps = if g_s.val = 0 then nB + nC else g_s.val :=
    (gapOfA_eq_iff hm π h0 i_s g_s).mp hgs
  have hcnt_1 : bcCountBefore π p1 = if g_p.val = 0 then nB + nC else g_p.val :=
    (gapOfA_eq_iff hm π h0 j₁ g_p).mp hg1
  have hcnt_2 : bcCountBefore π p2 = if g_p.val = 0 then nB + nC else g_p.val :=
    (gapOfA_eq_iff hm π h0 j₂ g_p).mp hg2
  have hbc_mono : ∀ x y : Fin (nB + nC + 3), x.val < y.val →
      bcCountBefore π x ≤ bcCountBefore π y := fun x y hxy ↦
    Finset.card_le_card fun q hq ↦ by
      simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact ⟨lt_trans hq.1 hxy, hq.2⟩
  have hne_c : (if g_s.val = 0 then nB + nC else g_s.val) ≠
      (if g_p.val = 0 then nB + nC else g_p.val) := by
    split_ifs with hs0 hp0
    · exact absurd (Fin.ext (hs0.trans hp0.symm)) hne
    · have := g_p.isLt; omega
    · have := g_s.isLt; omega
    · exact fun h ↦ hne (Fin.ext h)
  have hps_ne1 : ps.val ≠ p1.val := fun hv ↦ by
    have := congrArg π (Fin.ext hv : ps = p1)
    simp only [ps, p1, Equiv.apply_symm_apply] at this
    have hv' := congrArg Fin.val this; dsimp at hv'
    exact hdisj.1 (Fin.ext (by omega))
  have hps_ne2 : ps.val ≠ p2.val := fun hv ↦ by
    have := congrArg π (Fin.ext hv : ps = p2)
    simp only [ps, p2, Equiv.apply_symm_apply] at this
    have hv' := congrArg Fin.val this; dsimp at hv'
    exact hdisj.2.1 (Fin.ext (by omega))
  have hps_cmp : (if g_s.val = 0 then nB + nC else g_s.val) <
      (if g_p.val = 0 then nB + nC else g_p.val) ↔ ps.val < p1.val := by
    constructor
    · intro hlt; by_contra hge
      have hle := hbc_mono p1 ps (by omega); omega
    · intro hlt; have hle := hbc_mono ps p1 hlt; omega
  have hps_cmp2 : (if g_s.val = 0 then nB + nC else g_s.val) <
      (if g_p.val = 0 then nB + nC else g_p.val) ↔ ps.val < p2.val := by
    constructor
    · intro hlt; exact lt_trans (hps_cmp.mp hlt) hord12
    · intro hlt; have hle := hbc_mono ps p2 hlt; omega
  have hA3 : ∀ x : Fin 3, x = i_s ∨ x = j₁ ∨ x = j₂ := by
    intro x; fin_cases i_s <;> fin_cases j₁ <;> fin_cases j₂ <;> simp at hdisj <;>
      fin_cases x <;> decide
  have hcard_lt : ∀ (x : Fin 3),
      (Finset.univ.filter fun j : Fin 3 ↦
        (π.symm ⟨nB + nC + j.val, by omega⟩).val <
          (π.symm ⟨nB + nC + x.val, by omega⟩).val).card =
      (if ps.val < (π.symm ⟨nB + nC + x.val, by omega⟩).val then 1 else 0) +
      (if p1.val < (π.symm ⟨nB + nC + x.val, by omega⟩).val then 1 else 0) +
      (if p2.val < (π.symm ⟨nB + nC + x.val, by omega⟩).val then 1 else 0) := by
    intro x
    have huniv : (Finset.univ : Finset (Fin 3)) = {i_s, j₁, j₂} := by
      ext y; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact hA3 y
    rw [Finset.card_filter, huniv, Finset.sum_insert (by simp [hdisj.1, hdisj.2.1]),
      Finset.sum_insert (by simp [hdisj.2.2]), Finset.sum_singleton]
    ring
  have hps_val : ps.val = (if g_s.val = 0 then nB + nC else g_s.val) +
      (if (if g_s.val = 0 then nB + nC else g_s.val) <
          (if g_p.val = 0 then nB + nC else g_p.val) then 0 else 2) := by
    have h := symm_A_val_eq π i_s
    change ps.val = bcCountBefore π ps + _ at h
    rw [hcnt_s, hcard_lt i_s] at h
    change ps.val = _ + ((if ps.val < ps.val then 1 else 0) +
      (if p1.val < ps.val then 1 else 0) + (if p2.val < ps.val then 1 else 0)) at h
    have h12 : p1.val < p2.val := hord12
    by_cases hc_lt : (if g_s.val = 0 then nB + nC else g_s.val) <
        (if g_p.val = 0 then nB + nC else g_p.val)
    · have hp1 : ps.val < p1.val := hps_cmp.mp hc_lt
      have hp2 : ps.val < p2.val := hps_cmp2.mp hc_lt
      rw [ite_eq_left hc_lt]
      have : (if ps.val < ps.val then 1 else 0) + (if p1.val < ps.val then 1 else 0) +
          (if p2.val < ps.val then 1 else 0) = 0 := by split_ifs <;> omega
      omega
    · have hp1 : ¬ ps.val < p1.val := hps_cmp.not.mp hc_lt
      have hp2 : ¬ ps.val < p2.val := hps_cmp2.not.mp hc_lt
      rw [ite_eq_right hc_lt]
      have : (if ps.val < ps.val then 1 else 0) + (if p1.val < ps.val then 1 else 0) +
          (if p2.val < ps.val then 1 else 0) = 2 := by split_ifs <;> omega
      omega
  have hp1_val : p1.val = (if g_p.val = 0 then nB + nC else g_p.val) +
      (if (if g_s.val = 0 then nB + nC else g_s.val) <
          (if g_p.val = 0 then nB + nC else g_p.val) then 1 else 0) := by
    have h := symm_A_val_eq π j₁
    change p1.val = bcCountBefore π p1 + _ at h
    rw [hcnt_1, hcard_lt j₁] at h
    change p1.val = _ + ((if ps.val < p1.val then 1 else 0) +
      (if p1.val < p1.val then 1 else 0) + (if p2.val < p1.val then 1 else 0)) at h
    have h12 : p1.val < p2.val := hord12
    by_cases hc_lt : (if g_s.val = 0 then nB + nC else g_s.val) <
        (if g_p.val = 0 then nB + nC else g_p.val)
    · have hp1 : ps.val < p1.val := hps_cmp.mp hc_lt
      rw [ite_eq_left hc_lt]
      have : (if ps.val < p1.val then 1 else 0) + (if p1.val < p1.val then 1 else 0) +
          (if p2.val < p1.val then 1 else 0) = 1 := by split_ifs <;> omega
      omega
    · have hp1 : ¬ ps.val < p1.val := hps_cmp.not.mp hc_lt
      rw [ite_eq_right hc_lt]
      have : (if ps.val < p1.val then 1 else 0) + (if p1.val < p1.val then 1 else 0) +
          (if p2.val < p1.val then 1 else 0) = 0 := by split_ifs <;> omega
      omega
  have hp2_val : p2.val = p1.val + 1 := by
    have h := symm_A_val_eq π j₂
    change p2.val = bcCountBefore π p2 + _ at h
    rw [hcnt_2, hcard_lt j₂] at h
    change p2.val = _ + ((if ps.val < p2.val then 1 else 0) +
      (if p1.val < p2.val then 1 else 0) + (if p2.val < p2.val then 1 else 0)) at h
    have h12 : p1.val < p2.val := hord12
    by_cases hc_lt : (if g_s.val = 0 then nB + nC else g_s.val) <
        (if g_p.val = 0 then nB + nC else g_p.val)
    · have hp2 : ps.val < p2.val := hps_cmp2.mp hc_lt
      rw [hp1_val, ite_eq_left hc_lt]
      have : (if ps.val < p2.val then 1 else 0) + (if p1.val < p2.val then 1 else 0) +
          (if p2.val < p2.val then 1 else 0) = 2 := by split_ifs <;> omega
      omega
    · have hp2 : ¬ ps.val < p2.val := hps_cmp2.not.mp hc_lt
      rw [hp1_val, ite_eq_right hc_lt]
      have : (if ps.val < p2.val then 1 else 0) + (if p1.val < p2.val then 1 else 0) +
          (if p2.val < p2.val then 1 else 0) = 1 := by split_ifs <;> omega
      omega
  -- Choose cyclic shift `sh` moving `g = 0` to the front
  let sh_nat : ℕ := if g_s.val = 0 then nB + nC + 2 else if g_p.val = 0 then nB + nC + 1 else 0
  let sh : Fin (nB + nC + 3) := ⟨sh_nat, by dsimp [sh_nat]; split_ifs <;> omega⟩
  let π_sh : Equiv.Perm (Fin (nB + nC + 3)) := π * addShiftPerm sh
  have hsimp_sh : s.IsSimpleWalk π_sh := (isSimpleWalk_comp_addShift s π sh).mpr hsimp
  let p_merge : ℕ := g_p.val + insCount2 g_s g_p g_p.val
  have hp_merge_val : p_merge = g_p.val + (if g_s.val < g_p.val then 1 else 0) := by
    dsimp [p_merge, insCount2]; split_ifs <;> omega
  have hp_merge_lt : p_merge < nB + nC + 2 := by
    rw [hp_merge_val]; have := g_p.isLt; split_ifs <;> omega
  let s2 := twoInsertStepList r (residualSteps_u_pos hb hc _) (residualSteps_sum_u hb_sum hc_sum _)
    (residualSteps_sum_v hb_sum hc_sum _) (ha i_s) hβ (by ring)
  let π2 := twoInsertPerm g_s g_p
  have hadd_sh : ∀ k : Fin (nB + nC + 3),
      π_sh k = π ⟨(k.val + sh_nat) % (nB + nC + 3), Nat.mod_lt _ (by omega)⟩ := fun _ ↦ rfl
  have hbc_pos : ∀ i : Fin (nB + nC),
      (bcPos π i).val = i.val + (if g_s.val ≠ 0 ∧ g_s.val ≤ i.val then 1 else 0) +
        (if g_p.val ≠ 0 ∧ g_p.val ≤ i.val then 2 else 0) := by
    intro i
    rw [bcPos_val_eq hm π h0 i]
    have huniv : (Finset.univ : Finset (Fin 3)) = {i_s, j₁, j₂} := by
      ext y; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact hA3 y
    rw [Finset.card_filter, huniv, Finset.sum_insert (by simp [hdisj.1, hdisj.2.1]),
      Finset.sum_insert (by simp [hdisj.2.2]), Finset.sum_singleton, hgs, hg1, hg2]
    split_ifs <;> omega
  have hidx_step : ∀ i : Fin (nB + nC),
      let k2 := i.val + insCount2 g_s g_p (i.val + 1)
      ((if k2 < p_merge then k2 else k2 + 1) + sh_nat) % (nB + nC + 3) = (bcPos π i).val := by
    intro i
    dsimp only
    rw [hp_merge_val, hbc_pos i]
    have h := twoInsert_shift_idx_step i.isLt g_s.isLt g_p.isLt (fun h ↦ hne (Fin.ext h))
    simpa only [insCount2, sh_nat, add_assoc] using h
  have hidx_ins0 :
      let k2 := g_s.val + insCount2 g_s g_p g_s.val
      ((if k2 < p_merge then k2 else k2 + 1) + sh_nat) % (nB + nC + 3) = ps.val := by
    dsimp only
    rw [hp_merge_val, hps_val]
    dsimp only [insCount2, sh_nat]
    have hgs_lt := g_s.isLt; have hgp_lt := g_p.isLt
    have hne_val : g_s.val ≠ g_p.val := fun h ↦ hne (Fin.ext h)
    rw [nat_add_mod_eq (by split_ifs <;> omega) (by split_ifs <;> omega)]
    by_cases hs0 : g_s.val = 0
    · have hp0 : g_p.val ≠ 0 := by omega
      simp only [ite_eq_left hs0, ite_eq_right hp0]; split_ifs <;> omega
    · by_cases hp0 : g_p.val = 0
      · simp only [ite_eq_right hs0, ite_eq_left hp0]; split_ifs <;> omega
      · simp only [ite_eq_right hs0, ite_eq_right hp0]; split_ifs <;> omega
  have hidx_p1 : (p_merge + sh_nat) % (nB + nC + 3) = p1.val := by
    rw [hp_merge_val, hp1_val]
    dsimp only [sh_nat]
    have hgs_lt := g_s.isLt; have hgp_lt := g_p.isLt
    have hne_val : g_s.val ≠ g_p.val := fun h ↦ hne (Fin.ext h)
    rw [nat_add_mod_eq (by split_ifs <;> omega) (by split_ifs <;> omega)]
    by_cases hs0 : g_s.val = 0
    · have hp0 : g_p.val ≠ 0 := by omega
      simp only [ite_eq_left hs0, ite_eq_right hp0]; split_ifs <;> omega
    · by_cases hp0 : g_p.val = 0
      · simp only [ite_eq_right hs0, ite_eq_left hp0]; split_ifs <;> omega
      · simp only [ite_eq_right hs0, ite_eq_right hp0]; split_ifs <;> omega
  have hidx_p2 : (p_merge + 1 + sh_nat) % (nB + nC + 3) = p2.val := by
    rw [hp2_val, hp_merge_val, hp1_val]
    dsimp only [sh_nat]
    have hgs_lt := g_s.isLt; have hgp_lt := g_p.isLt
    have hne_val : g_s.val ≠ g_p.val := fun h ↦ hne (Fin.ext h)
    rw [nat_add_mod_eq (by split_ifs <;> omega) (by split_ifs <;> omega)]
    by_cases hs0 : g_s.val = 0
    · have hp0 : g_p.val ≠ 0 := by omega
      simp only [ite_eq_left hs0, ite_eq_right hp0]; split_ifs <;> omega
    · by_cases hp0 : g_p.val = 0
      · simp only [ite_eq_right hs0, ite_eq_left hp0]; split_ifs <;> omega
      · simp only [ite_eq_right hs0, ite_eq_right hp0]; split_ifs <;> omega
  have hstep_match : ∀ k : ℕ, (hk : k < nB + nC + 2) → k ≠ p_merge →
      s2.steps (π2 ⟨k, hk⟩) =
        s.steps (π_sh ⟨if k < p_merge then k else k + 1, by split_ifs <;> omega⟩) := by
    intro k hk hne_p
    set x := π2 ⟨k, hk⟩
    by_cases hxm : x.val < nB + nC
    · let i : Fin (nB + nC) := ⟨x.val, hxm⟩
      have hπ2_i := twoInsertPerm_apply_step hne i
      have hk_eq : k = i.val + insCount2 g_s g_p (i.val + 1) := by
        have hx_eq : x = ⟨i.val, by omega⟩ := Fin.ext rfl
        exact congrArg Fin.val (π2.injective (hx_eq.trans hπ2_i.symm))
      have hidx : ((if k < p_merge then k else k + 1) + sh_nat) % (nB + nC + 3) =
          (bcPos π i).val := by rw [hk_eq]; exact hidx_step i
      rw [hadd_sh]
      have hfin : (⟨((if k < p_merge then k else k + 1) + sh_nat) % (nB + nC + 3),
          Nat.mod_lt _ (by omega)⟩ : Fin (nB + nC + 3)) = bcPos π i := Fin.ext hidx
      rw [hfin]
      have hlt_bc : (π (bcPos π i)).val < nB + nC := bcPos_lt_m π i
      have hxs : s2.steps x = r i := by simp [s2, twoInsertStepList, hxm, i]
      have hss : s.steps (π (bcPos π i)) = r i := by
        simp only [s, threeRayStepList, dite_eq_left hlt_bc, r, residualSteps, σ, residualPerm]
        rfl
      rw [hxs, hss]
    · by_cases hxm0 : x.val = nB + nC
      · have hπ2_0 := twoInsertPerm_apply_ins0 hne
        have hk_eq : k = g_s.val + insCount2 g_s g_p g_s.val := by
          have hx_eq : x = ⟨nB + nC, by omega⟩ := Fin.ext hxm0
          exact congrArg Fin.val (π2.injective (hx_eq.trans hπ2_0.symm))
        have hidx : ((if k < p_merge then k else k + 1) + sh_nat) % (nB + nC + 3) = ps.val := by
          rw [hk_eq]; exact hidx_ins0
        rw [hadd_sh]
        have hfin : (⟨((if k < p_merge then k else k + 1) + sh_nat) % (nB + nC + 3),
            Nat.mod_lt _ (by omega)⟩ : Fin (nB + nC + 3)) = ps := Fin.ext hidx
        rw [hfin]
        simp only [ps, Equiv.apply_symm_apply]
        have hnotm : ¬ (nB + nC + i_s.val < nB + nC) := by omega
        have hsub : nB + nC + i_s.val - (nB + nC) = i_s.val := by omega
        simp [s2, twoInsertStepList, hxm0, s, threeRayStepList, hnotm, hsub]
      · have hxm1 : x.val = nB + nC + 1 := by have := x.isLt; omega
        have hπ2_1 := twoInsertPerm_apply_ins1 hne
        have hk_eq : k = p_merge := by
          have hx_eq : x = ⟨nB + nC + 1, by omega⟩ := Fin.ext hxm1
          exact congrArg Fin.val (π2.injective (hx_eq.trans hπ2_1.symm))
        exact False.elim (hne_p hk_eq)
  have hp_step1 : s.steps (π_sh ⟨p_merge, by omega⟩) = a j₁ • ((-2 : ℝ), (0 : ℝ)) := by
    rw [hadd_sh]
    have hfin : (⟨(p_merge + sh_nat) % (nB + nC + 3), Nat.mod_lt _ (by omega)⟩ :
        Fin (nB + nC + 3)) = p1 := Fin.ext hidx_p1
    rw [hfin]
    simp only [p1, Equiv.apply_symm_apply]
    have hnotm : ¬ (nB + nC + j₁.val < nB + nC) := by omega
    have hsub : nB + nC + j₁.val - (nB + nC) = j₁.val := by omega
    have hval : s.steps ⟨nB + nC + j₁.val, by omega⟩ = (-2 * a j₁, 0) := by
      simp [s, threeRayStepList, hnotm, hsub]
    rw [hval]; ext <;> (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  have hp_step2 : s.steps (π_sh ⟨p_merge + 1, by omega⟩) = a j₂ • ((-2 : ℝ), (0 : ℝ)) := by
    rw [hadd_sh]
    have hfin : (⟨(p_merge + 1 + sh_nat) % (nB + nC + 3), Nat.mod_lt _ (by omega)⟩ :
        Fin (nB + nC + 3)) = p2 := Fin.ext hidx_p2
    rw [hfin]
    simp only [p2, Equiv.apply_symm_apply]
    have hnotm : ¬ (nB + nC + j₂.val < nB + nC) := by omega
    have hsub : nB + nC + j₂.val - (nB + nC) = j₂.val := by omega
    have hval : s.steps ⟨nB + nC + j₂.val, by omega⟩ = (-2 * a j₂, 0) := by
      simp [s, threeRayStepList, hnotm, hsub]
    rw [hval]; ext <;> (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  have hp_step' : s2.steps (π2 ⟨p_merge, hp_merge_lt⟩) = (a j₁ + a j₂) • ((-2 : ℝ), (0 : ℝ)) := by
    have heq : π2 ⟨p_merge, hp_merge_lt⟩ = ⟨nB + nC + 1, Nat.lt_succ_self _⟩ :=
      twoInsertPerm_apply_ins1 hne
    rw [heq]
    have hnotm : ¬ (nB + nC + 1 < nB + nC) := Nat.not_lt.mpr (Nat.le_succ _)
    have hval : s2.steps ⟨nB + nC + 1, Nat.lt_succ_self _⟩ = (-2 * (1 - a i_s), 0) := by
      simp [s2, twoInsertStepList, hnotm]
    rw [hval, hsum_j]; ext <;> (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  exact isSimpleWalk_merge_adj hp_merge_lt s π_sh s2 π2 (ha j₁) (ha j₂) ((-2 : ℝ), (0 : ℝ))
    (fun k hk ↦ by
      have h := hstep_match k (lt_trans hk hp_merge_lt) (ne_of_lt hk)
      simpa [hk] using h)
    hp_step1 hp_step2 hp_step'
    (fun k hpk hk ↦ by
      have h := hstep_match k hk (ne_of_gt hpk)
      simpa [show ¬ k < p_merge by omega] using h)
    hsimp_sh

/-- Symmetry of `IsSimpleTwoInsert`: swapping `(g₀, g₁)` and `(w₀, w₁)` preserves simplicity. -/
lemma isSimpleTwoInsert_swap {m : ℕ} (r : Fin m → Plane)
    (hr_u : ∀ i : Fin m, 0 < (r i).1)
    (hr_sum_u : ∑ i : Fin m, (r i).1 = 2)
    (hr_sum_v : ∑ i : Fin m, (r i).2 = 0)
    {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw_sum : w₀ + w₁ = 1)
    {g₀ g₁ : Fin m} (hne : g₀ ≠ g₁) :
    IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum g₀ g₁ →
    IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v hw₁ hw₀ (by linarith) g₁ g₀ := by
  intro hraw
  unfold IsSimpleTwoInsert at hraw ⊢
  have hsteps : ∀ k : Fin (m + 2),
      (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).steps (twoInsertPerm g₀ g₁ k) =
      (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₁ hw₀ (by linarith)).steps
        (twoInsertPerm g₁ g₀ k) := by
    intro k
    set x := twoInsertPerm g₀ g₁ k
    by_cases hxm : x.val < m
    · let i : Fin m := ⟨x.val, hxm⟩
      have h1 := twoInsertPerm_apply_step hne i
      have h2 := twoInsertPerm_apply_step (Ne.symm hne) i
      have hk_eq : k = ⟨i.val + insCount2 g₀ g₁ (i.val + 1), by
          have := i.isLt; have := insCount2_le_two g₀ g₁ (i.val + 1); omega⟩ :=
        (twoInsertPerm g₀ g₁).injective ((Fin.ext rfl : x = ⟨i.val, by omega⟩).trans h1.symm)
      have hins : insCount2 g₀ g₁ (i.val + 1) = insCount2 g₁ g₀ (i.val + 1) := by
        unfold insCount2; omega
      have hfin : (⟨i.val + insCount2 g₀ g₁ (i.val + 1), by
          have := i.isLt; have := insCount2_le_two g₀ g₁ (i.val + 1); omega⟩ : Fin (m + 2)) =
          ⟨i.val + insCount2 g₁ g₀ (i.val + 1), by
          have := i.isLt; have := insCount2_le_two g₁ g₀ (i.val + 1); omega⟩ :=
        Fin.ext (by simp [hins])
      have hk2 : twoInsertPerm g₁ g₀ k = ⟨i.val, by omega⟩ :=
        (congrArg (twoInsertPerm g₁ g₀) (hk_eq.trans hfin)).trans h2
      rw [hk2]
      have hl : (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).steps x = r i := by
        simp [twoInsertStepList, hxm, i]
      have hr : (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₁ hw₀ (by linarith)).steps
          ⟨i.val, by omega⟩ = r i := by simp [twoInsertStepList, i.isLt]
      rw [hl, hr]
    · by_cases hxm0 : x.val = m
      · have h1 := twoInsertPerm_apply_ins0 hne
        have h2 := twoInsertPerm_apply_ins1 (Ne.symm hne)
        have hk_eq : k = ⟨g₀.val + insCount2 g₀ g₁ g₀.val, by
            have := g₀.isLt; have := insCount2_le_two g₀ g₁ g₀.val; omega⟩ :=
          (twoInsertPerm g₀ g₁).injective ((Fin.ext hxm0 : x = ⟨m, by omega⟩).trans h1.symm)
        have hins : insCount2 g₀ g₁ g₀.val = insCount2 g₁ g₀ g₀.val := by unfold insCount2; omega
        have hfin : (⟨g₀.val + insCount2 g₀ g₁ g₀.val, by
            have := g₀.isLt; have := insCount2_le_two g₀ g₁ g₀.val; omega⟩ : Fin (m + 2)) =
            ⟨g₀.val + insCount2 g₁ g₀ g₀.val, by
            have := g₀.isLt; have := insCount2_le_two g₁ g₀ g₀.val; omega⟩ :=
          Fin.ext (by simp [hins])
        have hk2 : twoInsertPerm g₁ g₀ k = ⟨m + 1, by omega⟩ := by rw [hk_eq, hfin]; exact h2
        rw [hk2]
        have hl : (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).steps x =
            (-2 * w₀, 0) := by simp [twoInsertStepList, hxm0]
        have hr : (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₁ hw₀ (by linarith)).steps
            ⟨m + 1, by omega⟩ = (-2 * w₀, 0) := by
          simp [twoInsertStepList, show ¬ m + 1 < m by omega]
        rw [hl, hr]
      · have hxm1 : x.val = m + 1 := by have := x.isLt; omega
        have h1 := twoInsertPerm_apply_ins1 hne
        have h2 := twoInsertPerm_apply_ins0 (Ne.symm hne)
        have hk_eq : k = ⟨g₁.val + insCount2 g₀ g₁ g₁.val, by
            have := g₁.isLt; have := insCount2_le_two g₀ g₁ g₁.val; omega⟩ :=
          (twoInsertPerm g₀ g₁).injective ((Fin.ext hxm1 : x = ⟨m + 1, by omega⟩).trans h1.symm)
        have hins : insCount2 g₀ g₁ g₁.val = insCount2 g₁ g₀ g₁.val := by unfold insCount2; omega
        have hfin : (⟨g₁.val + insCount2 g₀ g₁ g₁.val, by
            have := g₁.isLt; have := insCount2_le_two g₀ g₁ g₁.val; omega⟩ : Fin (m + 2)) =
            ⟨g₁.val + insCount2 g₁ g₀ g₁.val, by
            have := g₁.isLt; have := insCount2_le_two g₁ g₀ g₁.val; omega⟩ :=
          Fin.ext (by simp [hins])
        have hk2 : twoInsertPerm g₁ g₀ k = ⟨m, by omega⟩ := by rw [hk_eq, hfin]; exact h2
        rw [hk2]
        have hl : (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₀ hw₁ hw_sum).steps x =
            (-2 * w₁, 0) := by simp [twoInsertStepList, hxm, hxm0]
        have hr : (twoInsertStepList r hr_u hr_sum_u hr_sum_v hw₁ hw₀ (by linarith)).steps
            ⟨m, by omega⟩ = (-2 * w₁, 0) := by simp [twoInsertStepList]
        rw [hl, hr]
  exact (isSimpleWalk_of_steps_eq _ _ _ _ hsteps).mp hraw

/-- **2-Run Fiber Bound (Theorem B)**: for generic weights (`nB, nC ≥ 2`), every residual fiber `σ`
has at most `12 * (nB + nC - 2 * runCount nB nC σ)` simple `2`-run walks. -/
theorem card_fiberR2_le {nB nC : ℕ} (hB : 2 ≤ nB) (hC : 2 ≤ nC) [NeZero (nB + nC)]
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) (σ : Equiv.Perm (Fin (nB + nC))) :
    (fiberR (by omega : 0 < nB + nC)
      (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) σ 2).card ≤
      12 * (nB + nC - 2 * runCount nB nC σ) := by
  classical
  have hm : 0 < nB + nC := by omega
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let r := residualSteps b c σ
  let hr_u := residualSteps_u_pos hb hc σ
  let hr_sum_u := residualSteps_sum_u hb_sum hc_sum σ
  let hr_sum_v := residualSteps_sum_v hb_sum hc_sum σ
  have hinj : Function.Injective (gapHeight r) := gapHeight_residualSteps_inj hgen σ
  obtain ⟨g_max, _, hmax_⟩ := Finset.exists_max_image Finset.univ (gapHeight r)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨g_min, _, hmin_⟩ := Finset.exists_min_image Finset.univ (gapHeight r)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmax : ∀ x, gapHeight r x ≤ gapHeight r g_max := fun x ↦ hmax_ x (Finset.mem_univ x)
  have hmin : ∀ x, gapHeight r g_min ≤ gapHeight r x := fun x ↦ hmin_ x (Finset.mem_univ x)
  have hmax_BC : isBCGap σ g_max := isBCGap_of_max_gapHeight hb hc hb_sum hc_sum σ g_max hmax
  have hmin_CB : isCBGap σ g_min := isCBGap_of_min_gapHeight hb hc hb_sum hc_sum σ g_min hmin
  let I : Finset (Fin (nB + nC)) := Finset.univ.filter fun g ↦ ¬ isTransGap σ g
  have hI_card : I.card = nB + nC - 2 * runCount nB nC σ := by
    have hcomp : (Finset.univ.filter (isTransGap σ)).card + I.card = nB + nC := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (nB + nC))))
        (p := isTransGap σ)
      simpa [I, Fintype.card_fin] using this
    rw [card_isTransGap_eq_two_mul_runCount] at hcomp
    omega
  have hI_ne : ∀ g ∈ I, g_max ≠ g ∧ g_min ≠ g := by
    intro g hg
    have hnot : ¬ isTransGap σ g := (Finset.mem_filter.mp hg).2
    exact ⟨fun h ↦ hnot (h ▸ Or.inl hmax_BC), fun h ↦ hnot (h ▸ Or.inr hmin_CB)⟩
  have hβ_pos : ∀ i : Fin 3, 0 < 1 - a i := fun i ↦ by
    have h3 : a 0 + a 1 + a 2 = 1 := by simpa [Fin.sum_univ_three] using ha_sum
    have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
    fin_cases i
    · change 0 < 1 - a 0; linarith
    · change 0 < 1 - a 1; linarith
    · change 0 < 1 - a 2; linarith
  let T : Finset (Fin (nB + nC) × Fin 3 × Bool × Bool × Bool) :=
    (I ×ˢ (Finset.univ : Finset (Fin 3)) ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter
      fun t ↦
        let g := t.1
        let i := t.2.1
        let useMax := t.2.2.1
        let singleAtExt := t.2.2.2.1
        let g_ext := if useMax then g_max else g_min
        if singleAtExt then
          IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (ha i) (hβ_pos i) (by ring) g_ext g
        else
          IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (hβ_pos i) (ha i) (by ring) g_ext g
  have hT_le : T.card ≤ 12 * I.card := by
    have hB_bound := sum_card_simple_twoInsert_le (by omega : 3 ≤ nB + nC) r hr_u hr_sum_u hr_sum_v
      hinj g_max g_min hmax hmin a ha ha_sum I hI_ne
    have hT_eq : T.card = 2 * ∑ g ∈ I, ∑ i : Fin 3,
        ((if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (ha i) (hβ_pos i) (by ring) g_max g
          then (1 : ℕ) else 0) +
         (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (hβ_pos i) (ha i) (by ring) g_max g
          then 1 else 0) +
         (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (ha i) (hβ_pos i) (by ring) g_min g
          then 1 else 0) +
         (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (hβ_pos i) (ha i) (by ring) g_min g
          then 1 else 0)) := by
      rw [Finset.card_filter, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
      ring
    rw [hT_eq]
    have hB_bound' : (∑ g ∈ I, ∑ i : Fin 3,
        ((if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (ha i) (hβ_pos i) (by ring) g_max g
          then (1 : ℕ) else 0) +
         (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (hβ_pos i) (ha i) (by ring) g_max g
          then 1 else 0) +
         (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (ha i) (hβ_pos i) (by ring) g_min g
          then 1 else 0) +
         (if IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (hβ_pos i) (ha i) (by ring) g_min g
          then 1 else 0))) ≤ 6 * I.card := hB_bound
    omega
  have hex_split : ∀ π ∈ fiberR hm s σ 2,
      ∃ (g : Fin (nB + nC)) (i_s : Fin 3) (useMax singleAtExt pairOrd : Bool),
        (g, i_s, useMax, singleAtExt, pairOrd) ∈ T ∧
        (let g_ext := if useMax then g_max else g_min
         let g_s := if singleAtExt then g_ext else g
         let g_p := if singleAtExt then g else g_ext
         gapOfA hm π i_s = g_s ∧
         (∀ j : Fin 3, j ≠ i_s → gapOfA hm π j = g_p) ∧
         (∀ j₁ j₂ : Fin 3, j₁ ≠ i_s → j₂ ≠ i_s → j₁.val < j₂.val →
           ((π.symm ⟨nB + nC + j₁.val, by omega⟩).val <
             (π.symm ⟨nB + nC + j₂.val, by omega⟩).val ↔ pairOrd = true))) := by
    intro π hπ
    rw [mem_fiberR] at hπ
    obtain ⟨h0, hres, hcard2, hsimp⟩ := hπ
    have hA := usedGaps_theoremA (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum hgen
      π h0 hsimp g_max g_min (by rw [hres]; exact hmax) (by rw [hres]; exact hmin)
    dsimp only at hA
    have hpair_eq : ∀ {x y : Fin (nB + nC)}, x ∈ usedGaps hm π → y ∈ usedGaps hm π → x ≠ y →
        usedGaps hm π = {x, y} := by
      intro x y hx hy hxy
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair hxy, hcard2]
    have huse : ∃ (useMax : Bool) (g : Fin (nB + nC)),
        let g_ext := if useMax then g_max else g_min
        g ≠ g_ext ∧ usedGaps hm π = {g_ext, g} ∧ ¬ isTransGap σ g := by
      rcases hA with ⟨hm_in, _, hd1⟩ | ⟨hn_in, _, hdm1⟩
      · obtain ⟨g, hg_in, hg_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (usedGaps hm π).card) g_max
        have hpair : usedGaps hm π = {g_max, g} := hpair_eq hm_in hg_in (Ne.symm hg_ne)
        have hnotT : ¬ isTransGap σ g := by
          rw [hres, hpair] at hd1
          have hnot_CB_max : ¬ isCBGap σ g_max := by
            intro h; have h1 := hmax_BC.1; have h2 := h.1; omega
          intro hT
          rcases hT with hBC | hCB
          · have h1 : (({g_max, g} : Finset (Fin (nB + nC))).filter (isBCGap σ)).card = 2 := by
              have : ({g_max, g} : Finset (Fin (nB + nC))).filter (isBCGap σ) = {g_max, g} := by
                ext x; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
              rw [this, Finset.card_pair (Ne.symm hg_ne)]
            have h2 : (({g_max, g} : Finset (Fin (nB + nC))).filter (isCBGap σ)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hnot_CB_max
              · intro h; have := hBC.1; have := h.1; omega
            omega
          · have h1 : (({g_max, g} : Finset (Fin (nB + nC))).filter (isBCGap σ)).card = 1 := by
              have : ({g_max, g} : Finset (Fin (nB + nC))).filter (isBCGap σ) = {g_max} := by
                ext x; simp only [mem_filter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · rfl
                  · exfalso; have := h.1; have := hCB.1; omega
                · rintro rfl; exact ⟨Or.inl rfl, hmax_BC⟩
              rw [this, Finset.card_singleton]
            have h2 : (({g_max, g} : Finset (Fin (nB + nC))).filter (isCBGap σ)).card = 1 := by
              have : ({g_max, g} : Finset (Fin (nB + nC))).filter (isCBGap σ) = {g} := by
                ext x; simp only [mem_filter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · exact False.elim (hnot_CB_max h)
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hCB⟩
              rw [this, Finset.card_singleton]
            omega
        exact ⟨true, g, hg_ne, hpair, hnotT⟩
      · obtain ⟨g, hg_in, hg_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (usedGaps hm π).card) g_min
        have hpair : usedGaps hm π = {g_min, g} := hpair_eq hn_in hg_in (Ne.symm hg_ne)
        have hnotT : ¬ isTransGap σ g := by
          rw [hres, hpair] at hdm1
          have hnot_BC_min : ¬ isBCGap σ g_min := by
            intro h; have h1 := hmin_CB.1; have h2 := h.1; omega
          intro hT
          rcases hT with hBC | hCB
          · have h1 : (({g_min, g} : Finset (Fin (nB + nC))).filter (isBCGap σ)).card = 1 := by
              have : ({g_min, g} : Finset (Fin (nB + nC))).filter (isBCGap σ) = {g} := by
                ext x; simp only [mem_filter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · exact False.elim (hnot_BC_min h)
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hBC⟩
              rw [this, Finset.card_singleton]
            have h2 : (({g_min, g} : Finset (Fin (nB + nC))).filter (isCBGap σ)).card = 1 := by
              have : ({g_min, g} : Finset (Fin (nB + nC))).filter (isCBGap σ) = {g_min} := by
                ext x; simp only [mem_filter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · rfl
                  · exfalso; have := hBC.1; have := h.1; omega
                · rintro rfl; exact ⟨Or.inl rfl, hmin_CB⟩
              rw [this, Finset.card_singleton]
            omega
          · have h1 : (({g_min, g} : Finset (Fin (nB + nC))).filter (isBCGap σ)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hnot_BC_min
              · intro h; have := h.1; have := hCB.1; omega
            have h2 : (({g_min, g} : Finset (Fin (nB + nC))).filter (isCBGap σ)).card = 2 := by
              have : ({g_min, g} : Finset (Fin (nB + nC))).filter (isCBGap σ) = {g_min, g} := by
                ext x; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
              rw [this, Finset.card_pair (Ne.symm hg_ne)]
            omega
        exact ⟨false, g, hg_ne, hpair, hnotT⟩
    obtain ⟨useMax, g, hg_ne, hpair, hnotT⟩ := huse
    set g_ext := if useMax then g_max else g_min
    have hmem : ∀ i : Fin 3, gapOfA hm π i = g_ext ∨ gapOfA hm π i = g := fun i ↦ by
      have hi : gapOfA hm π i ∈ usedGaps hm π := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
    have hboth : (∃ i : Fin 3, gapOfA hm π i = g_ext) ∧ (∃ i : Fin 3, gapOfA hm π i = g) := by
      constructor
      · have : g_ext ∈ usedGaps hm π := by rw [hpair]; simp
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this; exact ⟨i, hi⟩
      · have : g ∈ usedGaps hm π := by rw [hpair]; simp
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this; exact ⟨i, hi⟩
    have hex_i : ∃ (i_s j₁ j₂ : Fin 3) (singleAtExt : Bool),
        (i_s ≠ j₁ ∧ i_s ≠ j₂ ∧ j₁ ≠ j₂) ∧ j₁.val < j₂.val ∧
        gapOfA hm π i_s = (if singleAtExt then g_ext else g) ∧
        gapOfA hm π j₁ = (if singleAtExt then g else g_ext) ∧
        gapOfA hm π j₂ = (if singleAtExt then g else g_ext) := by
      rcases hmem 0 with h0e | h0g <;> rcases hmem 1 with h1e | h1g <;> rcases hmem 2 with h2e | h2g
      · obtain ⟨i, hi⟩ := hboth.2
        fin_cases i <;> [exact absurd (h0e.symm.trans hi) (Ne.symm hg_ne);
          exact absurd (h1e.symm.trans hi) (Ne.symm hg_ne);
          exact absurd (h2e.symm.trans hi) (Ne.symm hg_ne)]
      · exact ⟨2, 0, 1, false, by decide, by decide, h2g, h0e, h1e⟩
      · exact ⟨1, 0, 2, false, by decide, by decide, h1g, h0e, h2e⟩
      · exact ⟨0, 1, 2, true, by decide, by decide, h0e, h1g, h2g⟩
      · exact ⟨0, 1, 2, false, by decide, by decide, h0g, h1e, h2e⟩
      · exact ⟨1, 0, 2, true, by decide, by decide, h1e, h0g, h2g⟩
      · exact ⟨2, 0, 1, true, by decide, by decide, h2e, h0g, h1g⟩
      · obtain ⟨i, hi⟩ := hboth.1
        fin_cases i <;> [exact absurd (h0g.symm.trans hi) hg_ne;
          exact absurd (h1g.symm.trans hi) hg_ne;
          exact absurd (h2g.symm.trans hi) hg_ne]
    obtain ⟨i_s, j₁, j₂, singleAtExt, hdisj, hj12, hgs, hg1, hg2⟩ := hex_i
    let pairOrd : Bool :=
      decide ((π.symm ⟨nB + nC + j₁.val, by omega⟩).val <
        (π.symm ⟨nB + nC + j₂.val, by omega⟩).val)
    have hsimp2 :
        if singleAtExt then
          IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (ha i_s) (hβ_pos i_s) (by ring) g_ext g
        else
          IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (hβ_pos i_s) (ha i_s) (by ring) g_ext g := by
      have hne_sp : (if singleAtExt then g_ext else g) ≠ (if singleAtExt then g else g_ext) := by
        cases singleAtExt <;> simp [hg_ne, Ne.symm hg_ne]
      have hraw : IsSimpleTwoInsert (residualSteps b c (residualPerm π))
          (residualSteps_u_pos hb hc _) (residualSteps_sum_u hb_sum hc_sum _)
          (residualSteps_sum_v hb_sum hc_sum _) (ha i_s) (hβ_pos i_s) (by ring)
          (if singleAtExt then g_ext else g) (if singleAtExt then g else g_ext) := by
        by_cases hlt : (π.symm ⟨nB + nC + j₁.val, by omega⟩).val <
            (π.symm ⟨nB + nC + j₂.val, by omega⟩).val
        · exact isSimpleTwoInsert_of_rooted_twoRun (by omega) (by omega) a b c ha hb hc
            ha_sum hb_sum hc_sum π h0 hsimp _ _ hne_sp i_s j₁ j₂ hdisj hgs hg1 hg2 hlt (hβ_pos i_s)
        · have hgt : (π.symm ⟨nB + nC + j₂.val, by omega⟩).val <
              (π.symm ⟨nB + nC + j₁.val, by omega⟩).val := by
            have hne_p : π.symm ⟨nB + nC + j₁.val, by omega⟩ ≠
                π.symm ⟨nB + nC + j₂.val, by omega⟩ := fun h ↦ by
              have := π.symm.injective h
              have hv := congrArg Fin.val this; dsimp at hv
              exact hdisj.2.2 (Fin.ext (by omega))
            have : (π.symm ⟨nB + nC + j₁.val, by omega⟩).val ≠
                (π.symm ⟨nB + nC + j₂.val, by omega⟩).val := fun hv ↦ hne_p (Fin.ext hv)
            omega
          exact isSimpleTwoInsert_of_rooted_twoRun (by omega) (by omega) a b c ha hb hc
            ha_sum hb_sum hc_sum π h0 hsimp _ _ hne_sp i_s j₂ j₁
            ⟨hdisj.2.1, hdisj.1, Ne.symm hdisj.2.2⟩ hgs hg2 hg1 hgt (hβ_pos i_s)
      have hraw' : IsSimpleTwoInsert r hr_u hr_sum_u hr_sum_v (ha i_s) (hβ_pos i_s) (by ring)
          (if singleAtExt then g_ext else g) (if singleAtExt then g else g_ext) := by
        subst hres; exact hraw
      cases singleAtExt
      · simp only [Bool.false_eq_true, ↓reduceIte] at hraw' ⊢
        exact isSimpleTwoInsert_swap r hr_u hr_sum_u hr_sum_v (ha i_s) (hβ_pos i_s) (by ring)
          hg_ne hraw'
      · simpa using hraw'
    refine ⟨g, i_s, useMax, singleAtExt, pairOrd, ?_, hgs, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, hsimp2⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true, I, Finset.mem_filter, true_and]
      exact hnotT
    · intro j hj
      have : j = j₁ ∨ j = j₂ := by
        fin_cases i_s <;> fin_cases j₁ <;> fin_cases j₂ <;> simp at hdisj <;>
          fin_cases j <;> simp at hj ⊢
      rcases this with rfl | rfl <;> assumption
    · intro k₁ k₂ hk₁ hk₂ hk12
      have hk_eq : k₁ = j₁ ∧ k₂ = j₂ := by
        fin_cases i_s <;> fin_cases j₁ <;> fin_cases j₂ <;> simp at hdisj hj12 <;>
          fin_cases k₁ <;> fin_cases k₂ <;> simp at hk₁ hk₂ hk12 ⊢
      rw [hk_eq.1, hk_eq.2]
      simp [pairOrd]
  -- Package the existential witness into a single tuple so `Classical.choose` is clean
  have hex_tup : ∀ π ∈ fiberR hm s σ 2,
      ∃ t : Fin (nB + nC) × Fin 3 × Bool × Bool × Bool,
        t ∈ T ∧
        (let g := t.1; let i_s := t.2.1; let useMax := t.2.2.1
         let singleAtExt := t.2.2.2.1; let pairOrd := t.2.2.2.2
         let g_ext := if useMax then g_max else g_min
         let g_s := if singleAtExt then g_ext else g
         let g_p := if singleAtExt then g else g_ext
         gapOfA hm π i_s = g_s ∧
         (∀ j : Fin 3, j ≠ i_s → gapOfA hm π j = g_p) ∧
         (∀ j₁ j₂ : Fin 3, j₁ ≠ i_s → j₂ ≠ i_s → j₁.val < j₂.val →
           ((π.symm ⟨nB + nC + j₁.val, by omega⟩).val <
             (π.symm ⟨nB + nC + j₂.val, by omega⟩).val ↔ pairOrd = true))) := by
    intro π hπ
    obtain ⟨g, i_s, useMax, singleAtExt, pairOrd, h⟩ := hex_split π hπ
    exact ⟨(g, i_s, useMax, singleAtExt, pairOrd), h⟩
  let f : Equiv.Perm (Fin (nB + nC + 3)) → Fin (nB + nC) × Fin 3 × Bool × Bool × Bool := fun π ↦
    if h : π ∈ fiberR hm s σ 2 then Classical.choose (hex_tup π h)
    else (⟨0, hm⟩, 0, true, true, true)
  have hf_mem : ∀ π ∈ fiberR hm s σ 2, f π ∈ T := by
    intro π hπ
    dsimp only [f]; rw [dite_eq_left hπ]
    exact (Classical.choose_spec (hex_tup π hπ)).1
  have hf_inj : Set.InjOn f (fiberR hm s σ 2) := by
    intro π₁ h1 π₂ h2 hEq
    have h1m : π₁ ∈ fiberR hm s σ 2 := h1
    have h2m : π₂ ∈ fiberR hm s σ 2 := h2
    dsimp only [f] at hEq
    rw [dite_eq_left h1m, dite_eq_left h2m] at hEq
    have hsp1 := Classical.choose_spec (hex_tup π₁ h1m)
    have hsp2 := Classical.choose_spec (hex_tup π₂ h2m)
    generalize Classical.choose (hex_tup π₁ h1m) = t₁ at hEq hsp1
    generalize Classical.choose (hex_tup π₂ h2m) = t₂ at hEq hsp2
    have ht_eq : t₁ = t₂ := hEq
    have h1' := (mem_fiberR hm s σ 2 π₁).mp h1m
    have h2' := (mem_fiberR hm s σ 2 π₂).mp h2m
    have hgap_eq : gapOfA hm π₁ = gapOfA hm π₂ := by
      ext j
      by_cases hj : j = t₁.2.1
      · rw [hj, hsp1.2.1, ht_eq, hsp2.2.1]
      · rw [hsp1.2.2.1 j hj, ht_eq, hsp2.2.2.1 j (by rwa [← ht_eq])]
    have hdiff_gap : ∀ (π : Equiv.Perm (Fin (nB + nC + 3))), (π ⟨0, by omega⟩).val < nB + nC →
        ∀ i j : Fin 3, gapOfA hm π i ≠ gapOfA hm π j →
        ((π.symm ⟨nB + nC + i.val, by omega⟩).val < (π.symm ⟨nB + nC + j.val, by omega⟩).val ↔
          (if (gapOfA hm π i).val = 0 then nB + nC else (gapOfA hm π i).val) <
          (if (gapOfA hm π j).val = 0 then nB + nC else (gapOfA hm π j).val)) := by
      intro π h0π i j hne_g
      have hci := (gapOfA_eq_iff hm π h0π i (gapOfA hm π i)).mp rfl
      have hcj := (gapOfA_eq_iff hm π h0π j (gapOfA hm π j)).mp rfl
      dsimp only at hci hcj
      have hmono : ∀ x y : Fin (nB + nC + 3), x.val < y.val →
          bcCountBefore π x ≤ bcCountBefore π y := fun x y hxy ↦
        Finset.card_le_card fun q hq ↦ by
          simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact ⟨lt_trans hq.1 hxy, hq.2⟩
      have hne_c : (if (gapOfA hm π i).val = 0 then nB + nC else (gapOfA hm π i).val) ≠
          (if (gapOfA hm π j).val = 0 then nB + nC else (gapOfA hm π j).val) := by
        split_ifs with h1 h2
        · exact absurd (Fin.ext (h1.trans h2.symm)) hne_g
        · have := (gapOfA hm π j).isLt; omega
        · have := (gapOfA hm π i).isLt; omega
        · exact fun h ↦ hne_g (Fin.ext h)
      constructor
      · intro hlt; have := hmono _ _ hlt; omega
      · intro hlt
        by_contra hge
        have hne_p : (π.symm ⟨nB + nC + i.val, by omega⟩).val ≠
            (π.symm ⟨nB + nC + j.val, by omega⟩).val := by
          intro hv
          have heq := π.symm.injective (Fin.ext hv)
          have hv' := congrArg Fin.val heq; dsimp at hv'
          exact hne_g (congrArg (gapOfA hm π) (Fin.ext (by omega)))
        have := hmono _ _ (show (π.symm ⟨nB + nC + j.val, by omega⟩).val <
          (π.symm ⟨nB + nC + i.val, by omega⟩).val by omega)
        omega
    have hord_eq : ∀ i j : Fin 3,
        (π₁.symm ⟨nB + nC + i.val, by omega⟩).val < (π₁.symm ⟨nB + nC + j.val, by omega⟩).val ↔
        (π₂.symm ⟨nB + nC + i.val, by omega⟩).val < (π₂.symm ⟨nB + nC + j.val, by omega⟩).val := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hgi : gapOfA hm π₁ i = gapOfA hm π₁ j
        · have hne_sp :
              (if t₁.2.2.2.1 then (if t₁.2.2.1 then g_max else g_min) else t₁.1) ≠
              (if t₁.2.2.2.1 then t₁.1 else (if t₁.2.2.1 then g_max else g_min)) := by
            have hmemI : t₁.1 ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hsp1.1).1).1
            have ⟨h1ne, h2ne⟩ := hI_ne _ hmemI
            cases t₁.2.2.1 <;> cases t₁.2.2.2.1 <;> simp [h1ne, h2ne, Ne.symm h1ne, Ne.symm h2ne]
          have hne_is : i ≠ t₁.2.1 ∧ j ≠ t₁.2.1 := by
            constructor
            · intro hi_eq'
              rw [hi_eq', hsp1.2.1, hsp1.2.2.1 j (by rw [← hi_eq']; exact Ne.symm hij)] at hgi
              exact hne_sp hgi
            · intro hj_eq'
              rw [hj_eq', hsp1.2.1, hsp1.2.2.1 i (by rw [← hj_eq']; exact hij)] at hgi
              exact hne_sp hgi.symm
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · rw [hsp1.2.2.2 i j hne_is.1 hne_is.2 hlt,
              hsp2.2.2.2 i j (by rw [← ht_eq]; exact hne_is.1)
                (by rw [← ht_eq]; exact hne_is.2) hlt, ht_eq]
          · have hne1 : (π₁.symm ⟨nB + nC + i.val, by omega⟩).val ≠
                (π₁.symm ⟨nB + nC + j.val, by omega⟩).val := fun hv ↦ hij (Fin.ext (by
                have := congrArg Fin.val (π₁.symm.injective (Fin.ext hv)); dsimp at this; omega))
            have hne2 : (π₂.symm ⟨nB + nC + i.val, by omega⟩).val ≠
                (π₂.symm ⟨nB + nC + j.val, by omega⟩).val := fun hv ↦ hij (Fin.ext (by
                have := congrArg Fin.val (π₂.symm.injective (Fin.ext hv)); dsimp at this; omega))
            have hflip1 : (π₁.symm ⟨nB + nC + i.val, by omega⟩).val <
                (π₁.symm ⟨nB + nC + j.val, by omega⟩).val ↔
                ¬ ((π₁.symm ⟨nB + nC + j.val, by omega⟩).val <
                  (π₁.symm ⟨nB + nC + i.val, by omega⟩).val) := by omega
            have hflip2 : (π₂.symm ⟨nB + nC + i.val, by omega⟩).val <
                (π₂.symm ⟨nB + nC + j.val, by omega⟩).val ↔
                ¬ ((π₂.symm ⟨nB + nC + j.val, by omega⟩).val <
                  (π₂.symm ⟨nB + nC + i.val, by omega⟩).val) := by omega
            rw [hflip1, hflip2, hsp1.2.2.2 j i hne_is.2 hne_is.1 hgt,
              hsp2.2.2.2 j i (by rw [← ht_eq]; exact hne_is.2)
                (by rw [← ht_eq]; exact hne_is.1) hgt, ht_eq]
        · rw [hdiff_gap π₁ h1'.1 i j hgi, hdiff_gap π₂ h2'.1 i j (by rwa [← hgap_eq]), hgap_eq]
    exact rooted_perm_eq_of_data hm h1'.1 h2'.1 (h1'.2.1.trans h2'.2.1.symm) hgap_eq hord_eq
  calc (fiberR hm s σ 2).card
      ≤ T.card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ 12 * I.card := hT_le
    _ = 12 * (nB + nC - 2 * runCount nB nC σ) := by rw [hI_card]

end Rwd
