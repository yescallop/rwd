/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.ThreeRay.FiberThreeRun
public import Rwd.ThreeRay.Unimodal

/-!
# Unimodal Fiber Sum Bound (Theorem D on `k = 1` Fibers)

This file lifts the unimodal per-pair bound `card_simple_threeInsert_pair_le_unimodal`
and the same-ray 3-rotation identity `sum_unimodalPairBound_sameRay` from
`Rwd.ThreeRayUnimodal` onto the actual `k = 1` fibers `fiberR hm s σ 3`.

## Main result

- `Rwd.sum_card_fiberR3_unimodal_le`: summing `(fiberR hm s σ 3).card` over all
  unimodal residual permutations (`runCount nB nC σ = 1`) yields at most
  `(nB + nC) * nB! * nC! * (2 * (nB - 1) * (nB - 2) + 2 * (nC - 1) * (nC - 2) +
    6 * (nB - 1) * (nC - 1))`.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators
open Finset

/-! ### Helpers and unimodal permutation parameterization -/

private lemma fin_val_sub_ite {n : ℕ} [NeZero n] (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + n - b.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · rw [show (n - b.val + a.val) = n + (a.val - b.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma unimodalPairBound_one_sub (a : Fin 3 → ℝ) (h₁ h₂ : ℝ) :
    unimodalPairBound a (1 - h₂) (1 - h₁) = unimodalPairBound a h₁ h₂ := by
  classical
  unfold unimodalPairBound
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_sub_cancel, add_comm]

/-- Canonical unimodal permutation placing `σB` on `{0, ..., nB - 1}` and `σC` on
`{nB, ..., nB + nC - 1}`. -/
def unimodalBasePerm {nB nC : ℕ}
    (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC)) :
    Equiv.Perm (Fin (nB + nC)) where
  toFun i :=
    if h : i.val < nB then ⟨(σB ⟨i.val, h⟩).val, by omega⟩
    else ⟨nB + (σC ⟨i.val - nB, by omega⟩).val, by omega⟩
  invFun i :=
    if h : i.val < nB then ⟨(σB.symm ⟨i.val, h⟩).val, by omega⟩
    else ⟨nB + (σC.symm ⟨i.val - nB, by omega⟩).val, by omega⟩
  left_inv i := by
    by_cases h : i.val < nB
    · have hlt : (σB ⟨i.val, h⟩).val < nB := (σB ⟨i.val, h⟩).isLt
      simp only [h, ↓reduceDIte, hlt, Equiv.symm_apply_apply, Fin.eta]
    · have hge : ¬ (nB + (σC ⟨i.val - nB, by omega⟩).val < nB) := by omega
      simp only [h, ↓reduceDIte, hge]
      apply Fin.ext
      have hsub : nB + (σC ⟨i.val - nB, by omega⟩).val - nB =
          (σC ⟨i.val - nB, by omega⟩).val := by omega
      simp only [hsub, Fin.eta, Equiv.symm_apply_apply]; omega
  right_inv i := by
    by_cases h : i.val < nB
    · have hlt : (σB.symm ⟨i.val, h⟩).val < nB := (σB.symm ⟨i.val, h⟩).isLt
      simp only [h, ↓reduceDIte, hlt, Equiv.apply_symm_apply, Fin.eta]
    · have hge : ¬ (nB + (σC.symm ⟨i.val - nB, by omega⟩).val < nB) := by omega
      simp only [h, ↓reduceDIte, hge]
      apply Fin.ext
      have hsub : nB + (σC.symm ⟨i.val - nB, by omega⟩).val - nB =
          (σC.symm ⟨i.val - nB, by omega⟩).val := by omega
      simp only [hsub, Fin.eta, Equiv.apply_symm_apply]; omega

/-- Cyclically shifted unimodal permutation starting the `B`-block at `start`. -/
def mkUnimodalPerm {nB nC : ℕ} [NeZero (nB + nC)]
    (start : Fin (nB + nC)) (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC)) :
    Equiv.Perm (Fin (nB + nC)) :=
  unimodalBasePerm σB σC * addShiftPerm (-start)

private lemma unimodalBasePerm_lt_iff {nB nC : ℕ}
    (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC)) (i : Fin (nB + nC)) :
    (unimodalBasePerm σB σC i).val < nB ↔ i.val < nB := by
  unfold unimodalBasePerm
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (σB ⟨i.val, h⟩).isLt⟩
  · exact ⟨fun hlt ↦ by dsimp at hlt; omega, fun hi ↦ absurd hi h⟩

private lemma mkUnimodalPerm_lt_iff {nB nC : ℕ} [NeZero (nB + nC)]
    (start : Fin (nB + nC)) (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC))
    (i : Fin (nB + nC)) :
    (mkUnimodalPerm start σB σC i).val < nB ↔ (i - start).val < nB := by
  simp only [mkUnimodalPerm, Equiv.Perm.coe_mul, Function.comp_apply, addShiftPerm,
    Equiv.coe_addRight, ← sub_eq_add_neg]
  exact unimodalBasePerm_lt_iff σB σC (i - start)

private lemma runCount_mkUnimodalPerm {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    [NeZero (nB + nC)]
    (start : Fin (nB + nC)) (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC)) :
    runCount nB nC (mkUnimodalPerm start σB σC) = 1 := by
  classical
  unfold runCount
  have h1val : (1 : Fin (nB + nC)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  let peak : Fin (nB + nC) := start + ⟨nB - 1, by omega⟩
  have hEq : (Finset.univ.filter fun i : Fin (nB + nC) ↦
      (mkUnimodalPerm start σB σC i).val < nB ∧
      nB ≤ (mkUnimodalPerm start σB σC (i + 1)).val) = {peak} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ← not_lt, mkUnimodalPerm_lt_iff]
    have h1 : (i + 1 - start).val = ((i - start).val + 1) % (nB + nC) := by
      have : i + 1 - start = (i - start) + 1 := by abel
      rw [this, Fin.val_add, h1val]
    rw [h1]
    constructor
    · rintro ⟨hlt, hge⟩
      have hmod : ((i - start).val + 1) % (nB + nC) = (i - start).val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hge
      have hv : (i - start).val = nB - 1 := by omega
      have hsub : i - start = ⟨nB - 1, by omega⟩ := Fin.ext hv
      calc i = start + (i - start) := by abel
        _ = peak := by rw [hsub]
    · rintro rfl
      have hsub : peak - start = ⟨nB - 1, by omega⟩ := by simp [peak]
      rw [hsub]
      simp only [Nat.mod_eq_of_lt (by omega : nB - 1 + 1 < nB + nC)]
      omega
  rw [hEq, Finset.card_singleton]

private lemma mkUnimodalPerm_injective {nB nC : ℕ} (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    [NeZero (nB + nC)] :
    Function.Injective (fun t : Fin (nB + nC) × Equiv.Perm (Fin nB) × Equiv.Perm (Fin nC) ↦
      mkUnimodalPerm t.1 t.2.1 t.2.2) := by
  rintro ⟨s₁, σB₁, σC₁⟩ ⟨s₂, σB₂, σC₂⟩ heq
  dsimp only at heq
  have h1val : (1 : Fin (nB + nC)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hs : s₁ = s₂ := by
    let p₁ : Fin (nB + nC) := s₁ + ⟨nB - 1, by omega⟩
    have hlt1 : (mkUnimodalPerm s₁ σB₁ σC₁ p₁).val < nB := by
      rw [mkUnimodalPerm_lt_iff]; simp [p₁]; omega
    have hge1 : nB ≤ (mkUnimodalPerm s₁ σB₁ σC₁ (p₁ + 1)).val := by
      rw [← not_lt, mkUnimodalPerm_lt_iff]
      have : p₁ + 1 - s₁ = ⟨nB - 1, by omega⟩ + 1 := by simp [p₁]; abel
      rw [this, Fin.val_add, h1val, Nat.mod_eq_of_lt (by dsimp; omega)]; dsimp; omega
    rw [heq, mkUnimodalPerm_lt_iff] at hlt1
    rw [heq, ← not_lt, mkUnimodalPerm_lt_iff] at hge1
    have h1 : (p₁ + 1 - s₂).val = ((p₁ - s₂).val + 1) % (nB + nC) := by
      have : p₁ + 1 - s₂ = (p₁ - s₂) + 1 := by abel
      rw [this, Fin.val_add, h1val]
    rw [h1, Nat.mod_eq_of_lt (by omega)] at hge1
    have hv : (p₁ - s₂).val = nB - 1 := by omega
    have hp : p₁ - s₂ = ⟨nB - 1, by omega⟩ := Fin.ext hv
    have hp' : p₁ - s₁ = ⟨nB - 1, by omega⟩ := by simp [p₁]
    have : p₁ - s₁ = p₁ - s₂ := hp'.trans hp.symm
    exact sub_right_inj.mp this
  subst hs
  have hbase : unimodalBasePerm σB₁ σC₁ = unimodalBasePerm σB₂ σC₂ :=
    mul_right_cancel heq
  have hσB : σB₁ = σB₂ := by
    ext i
    have h := congrArg (fun f : Equiv.Perm (Fin (nB + nC)) ↦ (f ⟨i.val, by omega⟩).val) hbase
    simpa [unimodalBasePerm, i.isLt] using h
  have hσC : σC₁ = σC₂ := by
    ext j
    have h := congrArg (fun f : Equiv.Perm (Fin (nB + nC)) ↦ (f ⟨nB + j.val, by omega⟩).val) hbase
    have hnot : ¬ (nB + j.val < nB) := by omega
    have hsub : nB + j.val - nB = j.val := by omega
    simp only [unimodalBasePerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte, hsub, Fin.eta] at h
    omega
  exact Prod.ext rfl (Prod.ext hσB hσC)

/-! ### Cyclic-shift invariance of `fiberR` cardinality -/

/-- Shifting a rooted permutation `π` by `bcPos π start` maps
`fiberR hm s (σ₀ * addShiftPerm (-start)) 3` injectively into `fiberR hm s σ₀ 3`. -/
private lemma card_fiberR3_shift_le {nB nC : ℕ} (hm : 0 < nB + nC) [NeZero (nB + nC)]
    (s : StepList (nB + nC + 3))
    (σ₀ : Equiv.Perm (Fin (nB + nC))) (start : Fin (nB + nC)) :
    (fiberR hm s (σ₀ * addShiftPerm (-start)) 3).card ≤ (fiberR hm s σ₀ 3).card := by
  classical
  let _ : NeZero (nB + nC + 3) := ⟨by omega⟩
  set σ := σ₀ * addShiftPerm (-start)
  let Φ : Equiv.Perm (Fin (nB + nC + 3)) → Equiv.Perm (Fin (nB + nC + 3)) :=
    fun π ↦ π * addShiftPerm (bcPos π start)
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro π hπ
    rw [Finset.mem_coe, mem_fiberR] at hπ ⊢
    rcases hπ with ⟨h0, hres, hcard, hsimp⟩
    let sh : Fin (nB + nC + 3) := bcPos π start
    let π' : Equiv.Perm (Fin (nB + nC + 3)) := π * addShiftPerm sh
    have hsimp' : s.IsSimpleWalk π' := (isSimpleWalk_comp_addShift s π sh).mpr hsimp
    have h0' : (π' ⟨0, by omega⟩).val < nB + nC := by
      have hval : π' ⟨0, by omega⟩ = π sh := by simp [π', addShiftPerm]
      rw [hval]
      exact bcPos_lt_m π start
    have hbc_sh : bcCountBefore π sh = start.val := bcCountBefore_bcPos π start
    have hbc_tot : (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦
        (π q).val < nB + nC).card = nB + nC := by
      have hEq : (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦ (π q).val < nB + nC) =
          Finset.univ.image (bcPos π) := by
        ext q; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact (mem_range_bcPos_iff π q).symm
      rw [hEq, Finset.card_image_of_injective _ (bcPos_strictMono π).injective,
        Finset.card_univ, Fintype.card_fin]
    have hbc_shift : ∀ x : Fin (nB + nC + 3),
        bcCountBefore π' x =
          if x.val + sh.val < nB + nC + 3 then
            bcCountBefore π (x + sh) - start.val
          else
            (nB + nC - start.val) + bcCountBefore π (x + sh) := by
      intro x
      unfold bcCountBefore
      have hreindex : (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦
          q.val < x.val ∧ (π' q).val < nB + nC).card =
          (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
            (p - sh).val < x.val ∧ (π p).val < nB + nC).card := by
        refine Finset.card_bij (fun q _ ↦ q + sh) ?_ ?_ ?_
        · intro q hq
          simp only [mem_filter, mem_univ, true_and] at hq ⊢
          refine ⟨by simpa using hq.1, ?_⟩
          simpa [π', addShiftPerm] using hq.2
        · intro q₁ _ q₂ _ h; exact add_right_cancel h
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp
          refine ⟨p - sh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, ?_⟩, sub_add_cancel p sh⟩
          simpa [π', addShiftPerm, sub_add_cancel] using hp.2
      rw [hreindex]
      split_ifs with hlt
      · have hxs : (x + sh).val = x.val + sh.val := by
          rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
        have hEq : (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
            (p - sh).val < x.val ∧ (π p).val < nB + nC) =
            (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              p.val < (x + sh).val ∧ (π p).val < nB + nC) \
            (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              p.val < sh.val ∧ (π p).val < nB + nC) := by
          ext p
          simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_and, not_lt]
          rw [fin_val_sub_ite p sh, hxs]
          constructor
          · rintro ⟨h1, h2⟩
            split_ifs at h1 with hle
            · exact ⟨⟨by omega, h2⟩, fun hlt_p ↦ absurd hlt_p (by omega)⟩
            · omega
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have hle : sh.val ≤ p.val := by
              by_contra hlt_p; exact absurd h2 (not_lt.mpr (h3 (by omega)))
            rw [ite_eq_left hle]; exact ⟨by omega, h2⟩
        have hsub : (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
            p.val < sh.val ∧ (π p).val < nB + nC) ⊆
            (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              p.val < (x + sh).val ∧ (π p).val < nB + nC) := by
          intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨by omega, hp.2⟩
        rw [hEq, Finset.card_sdiff_of_subset hsub]
        exact congrArg (_ - ·) hbc_sh
      · have hxs : (x + sh).val = x.val + sh.val - (nB + nC + 3) := by
          rw [Fin.val_add]
          have h1 : x.val < nB + nC + 3 := x.isLt
          have h2 : sh.val < nB + nC + 3 := sh.isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hEq : (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
            (p - sh).val < x.val ∧ (π p).val < nB + nC) =
            (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              sh.val ≤ p.val ∧ (π p).val < nB + nC) ∪
            (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              p.val < (x + sh).val ∧ (π p).val < nB + nC) := by
          ext p
          simp only [mem_filter, mem_univ, true_and, mem_union]
          rw [fin_val_sub_ite p sh, hxs]
          constructor
          · rintro ⟨h1, h2⟩
            split_ifs at h1 with hle
            · exact Or.inl ⟨hle, h2⟩
            · exact Or.inr ⟨by omega, h2⟩
          · rintro (⟨hle, h2⟩ | ⟨h1, h2⟩)
            · rw [ite_eq_left hle]; exact ⟨by omega, h2⟩
            · have hlt_sh : ¬ (sh.val ≤ p.val) := by omega
              rw [ite_eq_right hlt_sh]; exact ⟨by omega, h2⟩
        have hdisj : Disjoint
            (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              sh.val ≤ p.val ∧ (π p).val < nB + nC)
            (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              p.val < (x + sh).val ∧ (π p).val < nB + nC) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
        have hhi_card : (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
            sh.val ≤ p.val ∧ (π p).val < nB + nC).card = nB + nC - start.val := by
          have hpart : (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              sh.val ≤ p.val ∧ (π p).val < nB + nC) =
              (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦ (π p).val < nB + nC) \
              (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
                p.val < sh.val ∧ (π p).val < nB + nC) := by
            ext p; simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_and, not_lt]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h2, fun hlt_p ↦ absurd hlt_p (by omega)⟩
            · rintro ⟨h2, h1⟩
              refine ⟨?_, h2⟩
              by_contra hlt_p; exact absurd h2 (not_lt.mpr (h1 (by omega)))
          have hsub : (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦
              p.val < sh.val ∧ (π p).val < nB + nC) ⊆
              (Finset.univ.filter fun p : Fin (nB + nC + 3) ↦ (π p).val < nB + nC) :=
            fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
          rw [hpart, Finset.card_sdiff_of_subset hsub, hbc_tot]
          exact congrArg ((nB + nC) - ·) hbc_sh
        rw [hEq, Finset.card_union_of_disjoint hdisj, hhi_card]
    have hbcPos_shift : ∀ j : Fin (nB + nC), bcPos π' j = bcPos π (j + start) - sh := by
      intro j
      set x : Fin (nB + nC + 3) := bcPos π (j + start) - sh
      have hx_bc : (π' x).val < nB + nC := by
        have : π' x = π (bcPos π (j + start)) := by
          simp [π', addShiftPerm, x, sub_add_cancel]
        rw [this]; exact bcPos_lt_m π (j + start)
      obtain ⟨j', hj'⟩ := (mem_range_bcPos_iff π' x).mpr hx_bc
      have hcnt_j' : bcCountBefore π' x = j'.val := by
        rw [← hj']; exact bcCountBefore_bcPos π' j'
      have hcnt_x : bcCountBefore π' x = j.val := by
        rw [hbc_shift x]
        have hxsh : x + sh = bcPos π (j + start) := sub_add_cancel _ _
        rw [hxsh, bcCountBefore_bcPos π (j + start)]
        have hxval := fin_val_sub_ite (bcPos π (j + start)) sh
        change x.val = _ at hxval
        by_cases hwrap : j.val + start.val < nB + nC
        · have hjs : (j + start).val = j.val + start.val := by
            rw [Fin.val_add, Nat.mod_eq_of_lt hwrap]
          have hge : sh.val ≤ (bcPos π (j + start)).val :=
            (bcPos_strictMono π).monotone (Fin.le_def.mpr (by omega))
          rw [ite_eq_left hge] at hxval
          rw [ite_eq_left (by have := (bcPos π (j + start)).isLt; omega), hjs]; omega
        · have hjs : (j + start).val = j.val + start.val - (nB + nC) := by
            rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by have := j.isLt; have := start.isLt; omega)]
          have hlt_sh : (bcPos π (j + start)).val < sh.val :=
            (bcPos_strictMono π) (Fin.lt_def.mpr (by have := j.isLt; omega))
          rw [ite_eq_right (by omega)] at hxval
          rw [ite_eq_right (by omega), hjs]; omega
      have hjj : j' = j := Fin.ext (by omega)
      rw [← hjj, hj']
    have hres' : residualPerm π' = σ₀ := by
      ext j
      have hval : (residualPerm π' j).val = (π' (bcPos π' j)).val := rfl
      rw [hval, hbcPos_shift j]
      have hsub : π' (bcPos π (j + start) - sh) = π (bcPos π (j + start)) := by
        simp [π', addShiftPerm, sub_add_cancel]
      rw [hsub]
      have h1 : (π (bcPos π (j + start))).val = (residualPerm π (j + start)).val := rfl
      rw [h1, hres]
      simp [σ, addShiftPerm]
    have hgap_shift : ∀ i : Fin 3, gapOfA hm π' i = gapOfA hm π i - start := by
      intro i
      let p : Fin (nB + nC + 3) := π.symm ⟨nB + nC + i.val, by omega⟩
      have hp' : π'.symm ⟨nB + nC + i.val, by omega⟩ = p - sh := by
        apply π'.injective
        simp only [Equiv.apply_symm_apply, π', Equiv.Perm.coe_mul, Function.comp_apply,
          addShiftPerm, Equiv.coe_addRight, sub_add_cancel, p]
      have hp_ne_sh : p ≠ sh := by
        intro h
        have h1 : (π p).val = nB + nC + i.val := by simp [p]
        have h2 : (π sh).val < nB + nC := bcPos_lt_m π start
        rw [h] at h1; omega
      have hcnt_p' := hbc_shift (p - sh)
      rw [sub_add_cancel] at hcnt_p'
      have hsub_val := fin_val_sub_ite p sh
      have hbc_p_eq : bcCountBefore π p =
          if (gapOfA hm π i).val = 0 then nB + nC else (gapOfA hm π i).val :=
        (gapOfA_eq_iff hm π h0 i (gapOfA hm π i)).mp rfl
      have hbc_p'_eq : bcCountBefore π' (p - sh) =
          if (gapOfA hm π' i).val = 0 then nB + nC else (gapOfA hm π' i).val := by
        rw [← hp']; exact (gapOfA_eq_iff hm π' h0' i (gapOfA hm π' i)).mp rfl
      have hmod_p' : bcCountBefore π' (p - sh) % (nB + nC) = (gapOfA hm π' i).val := by
        rw [hbc_p'_eq]; split_ifs with hz
        · rw [Nat.mod_self, hz]
        · exact Nat.mod_eq_of_lt (gapOfA hm π' i).isLt
      apply Fin.ext
      rw [← hmod_p', hcnt_p']
      by_cases hle : sh.val ≤ p.val
      · rw [ite_eq_left hle] at hsub_val
        rw [ite_eq_left (by have := p.isLt; omega)]
        have hlt_sh_p : sh.val < p.val := lt_of_le_of_ne hle (fun h ↦ hp_ne_sh (Fin.ext h.symm))
        have hbc_ge : start.val < bcCountBefore π p := by
          have hsub_s : (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦
              q.val < sh.val ∧ (π q).val < nB + nC) ⊂
              (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦
                q.val < p.val ∧ (π q).val < nB + nC) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨sh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_sh_p,
                bcPos_lt_m π start⟩, by simp⟩
            · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢
              exact ⟨lt_trans hq.1 hlt_sh_p, hq.2⟩
          have := Finset.card_lt_card hsub_s
          change bcCountBefore π sh < bcCountBefore π p at this
          omega
        rw [fin_val_sub_ite]
        by_cases hg0 : (gapOfA hm π i).val = 0
        · rw [hg0] at hbc_p_eq; simp only [↓reduceIte] at hbc_p_eq
          rw [hbc_p_eq, hg0]
          split_ifs with hs0
          · have : start.val = 0 := by omega
            rw [this, Nat.sub_zero, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [ite_eq_right hg0] at hbc_p_eq
          rw [hbc_p_eq] at hbc_ge ⊢
          have hge_s : start.val ≤ (gapOfA hm π i).val := by omega
          rw [ite_eq_left hge_s, Nat.mod_eq_of_lt (by have := (gapOfA hm π i).isLt; omega)]
      · rw [ite_eq_right hle] at hsub_val
        rw [ite_eq_right (by omega)]
        have hlt_p_sh : p.val < sh.val := by omega
        have hbc_le : bcCountBefore π p ≤ start.val := by
          have hsub_s : (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦
              q.val < p.val ∧ (π q).val < nB + nC) ⊆
              (Finset.univ.filter fun q : Fin (nB + nC + 3) ↦
                q.val < sh.val ∧ (π q).val < nB + nC) := by
            intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢
            exact ⟨lt_trans hq.1 hlt_p_sh, hq.2⟩
          have := Finset.card_le_card hsub_s
          change bcCountBefore π p ≤ bcCountBefore π sh at this
          omega
        have hp_pos : 0 < p.val := by
          by_contra h0p
          have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by change p.val = 0; omega)
          have h1 : (π p).val = nB + nC + i.val := by simp [p]
          rw [hp0] at h1; omega
        have hbc_pos : 1 ≤ bcCountBefore π p := by
          have : (⟨0, by omega⟩ : Fin (nB + nC + 3)) ∈
              Finset.univ.filter (fun q : Fin (nB + nC + 3) ↦
                q.val < p.val ∧ (π q).val < nB + nC) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_pos, h0⟩
          exact Finset.card_pos.mpr ⟨_, this⟩
        have hg_ne0 : (gapOfA hm π i).val ≠ 0 := by
          intro hz
          rw [ite_eq_left hz] at hbc_p_eq
          have := start.isLt; omega
        rw [ite_eq_right hg_ne0] at hbc_p_eq
        rw [hbc_p_eq] at hbc_le hbc_pos ⊢
        rw [fin_val_sub_ite]
        by_cases heq : start.val = (gapOfA hm π i).val
        · rw [ite_eq_left (by omega), heq]
          have : nB + nC - (gapOfA hm π i).val + (gapOfA hm π i).val = nB + nC := by
            have := (gapOfA hm π i).isLt; omega
          rw [this, Nat.mod_self]; omega
        · rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hcard' : (usedGaps hm π').card = 3 := by
      have hEq : usedGaps hm π' = (usedGaps hm π).image (fun g ↦ g - start) := by
        unfold usedGaps; rw [Finset.image_image]
        exact Finset.image_congr fun i _ ↦ hgap_shift i
      rw [hEq, Finset.card_image_of_injective _ (fun x y h ↦ sub_left_inj.mp h), hcard]
    exact ⟨h0', hres', hcard', hsimp'⟩
  · intro π₁ hπ₁ π₂ hπ₂ hΦ
    rw [Finset.mem_coe, mem_fiberR] at hπ₁ hπ₂
    dsimp only [Φ] at hΦ
    have h0_eq : ∀ π : Equiv.Perm (Fin (nB + nC + 3)), (π ⟨0, by omega⟩).val < nB + nC →
        residualPerm π = σ → π ⟨0, by omega⟩ = ⟨(σ ⟨0, hm⟩).val, by omega⟩ := by
      intro π h0π hresπ
      have hbc0 : bcPos π ⟨0, hm⟩ = ⟨0, by omega⟩ := bcPos_zero hm π h0π
      apply Fin.ext
      have h1 : (residualPerm π ⟨0, hm⟩).val = (π (bcPos π ⟨0, hm⟩)).val := rfl
      rw [hbc0, hresπ] at h1
      exact h1.symm
    have h10 : π₁ ⟨0, by omega⟩ = π₂ ⟨0, by omega⟩ :=
      (h0_eq π₁ hπ₁.1 hπ₁.2.1).trans (h0_eq π₂ hπ₂.1 hπ₂.2.1).symm
    have hval1 : (π₁ * addShiftPerm (bcPos π₁ start)) (-bcPos π₁ start) = π₁ ⟨0, by omega⟩ := by
      simp [addShiftPerm, show -bcPos π₁ start + bcPos π₁ start = ⟨0, by omega⟩ from
        neg_add_cancel _]
    have hval2 : (π₂ * addShiftPerm (bcPos π₂ start)) (-bcPos π₂ start) = π₂ ⟨0, by omega⟩ := by
      simp [addShiftPerm, show -bcPos π₂ start + bcPos π₂ start = ⟨0, by omega⟩ from
        neg_add_cancel _]
    have hneg : -bcPos π₁ start = -bcPos π₂ start := by
      apply (π₁ * addShiftPerm (bcPos π₁ start)).injective
      rw [hval1, hΦ, hval2, h10]
    have hsh : bcPos π₁ start = bcPos π₂ start := neg_inj.mp hneg
    rw [hsh] at hΦ
    exact mul_right_cancel hΦ

/-! ### Per-base-fiber unimodal bound -/

private lemma isUnimodalResidual_base {nB nC : ℕ}
    (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC)) :
    IsUnimodalResidual nB nC (residualSteps b c (unimodalBasePerm σB σC)) := by
  constructor
  · intro i hi
    simp only [residualSteps, bcSteps, unimodalBasePerm, Equiv.coe_fn_mk, hi, ↓reduceDIte,
      Fin.isLt]
    exact ⟨trivial, hb (σB ⟨i.val, hi⟩)⟩
  · intro i hi
    have hnot : ¬ (i.val < nB) := by omega
    have hnot2 : ¬ (nB + (σC ⟨i.val - nB, by omega⟩).val < nB) := by omega
    simp only [residualSteps, bcSteps, unimodalBasePerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte, hnot2]
    have hsub : nB + (σC ⟨i.val - nB, by omega⟩).val - nB =
        (σC ⟨i.val - nB, by omega⟩).val := by omega
    simp only [hsub, Fin.eta]
    exact ⟨by ring, hc (σC ⟨i.val - nB, by omega⟩)⟩

private lemma gapHeight_base_rise {nB nC : ℕ}
    (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC))
    (g : Fin (nB + nC)) (hg : g.val ≤ nB) :
    gapHeight (residualSteps b c (unimodalBasePerm σB σC)) g = rayPrefixSum b σB g.val := by
  unfold gapHeight rayPrefixSum
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, by
      have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext rfl⟩
  · intro i hi
    have hlt : i.val < nB := by have := (Finset.mem_filter.mp hi).2; omega
    simp [residualSteps, bcSteps, unimodalBasePerm, hlt]

private lemma gapHeight_base_fall {nB nC : ℕ}
    (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (hb_sum : ∑ j, b j = 1)
    (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC))
    (g : Fin (nB + nC)) (hg : nB ≤ g.val) :
    gapHeight (residualSteps b c (unimodalBasePerm σB σC)) g =
      1 - rayPrefixSum c σC (g.val - nB) := by
  unfold gapHeight rayPrefixSum
  have hpart : (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < g.val) =
      (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < nB) ∪
      (Finset.univ.filter fun i : Fin (nB + nC) ↦ nB ≤ i.val ∧ i.val < g.val) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < nB)
      (Finset.univ.filter fun i : Fin (nB + nC) ↦ nB ≤ i.val ∧ i.val < g.val) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hB_part : (∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) ↦ i.val < nB),
      (residualSteps b c (unimodalBasePerm σB σC) i).2) = 1 := by
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) ↦ i.val < nB),
        (residualSteps b c (unimodalBasePerm σB σC) i).2) = ∑ j : Fin nB, b (σB j) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩
      · intro i hi
        have hlt : i.val < nB := (Finset.mem_filter.mp hi).2
        simp [residualSteps, bcSteps, unimodalBasePerm, hlt]
    rw [h1, Equiv.sum_comp σB b, hb_sum]
  have hC_part : (∑ i ∈ Finset.univ.filter (fun i : Fin (nB + nC) ↦ nB ≤ i.val ∧ i.val < g.val),
      (residualSteps b c (unimodalBasePerm σB σC) i).2) =
      -(∑ k ∈ Finset.univ.filter (fun k : Fin nC ↦ k.val < g.val - nB), c (σC k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val - nB, by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      refine ⟨⟨nB + k.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2.1
      have hnot : ¬ (i.val < nB) := by omega
      have hnot2 : ¬ (nB + (σC ⟨i.val - nB, by omega⟩).val < nB) := by omega
      simp only [residualSteps, bcSteps, unimodalBasePerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte,
        hnot2]
      have hsub : nB + (σC ⟨i.val - nB, by omega⟩).val - nB =
          (σC ⟨i.val - nB, by omega⟩).val := by omega
      simp [hsub]
  rw [hB_part, hC_part]; ring

/-- Per-base-fiber unimodal bound: for `σ₀ = unimodalBasePerm σB σC`, `(fiberR hm s σ₀ 3).card`
is bounded by the sum of `unimodalPairBound` on `BB`-pairs and `CC`-pairs plus `6` per `BC`-pair. -/
private lemma card_fiberR3_base_le {nB nC : ℕ} (hnB : 2 ≤ nB) (hnC : 2 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c)
    (σB : Equiv.Perm (Fin nB)) (σC : Equiv.Perm (Fin nC)) :
    (fiberR (by omega : 0 < nB + nC)
      (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum)
      (unimodalBasePerm σB σC) 3).card ≤
    (∑ pq ∈ interiorCutPairs nB,
      unimodalPairBound a (rayPrefixSum b σB pq.1) (rayPrefixSum b σB pq.2)) +
    (∑ pq ∈ interiorCutPairs nC,
      unimodalPairBound a (rayPrefixSum c σC pq.1) (rayPrefixSum c σC pq.2)) +
    6 * (nB - 1) * (nC - 1) := by
  classical
  have hm : 0 < nB + nC := by omega
  let _ : NeZero (nB + nC) := ⟨by omega⟩
  let _ : NeZero (nB + nC + 3) := ⟨by omega⟩
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let σ₀ := unimodalBasePerm σB σC
  let r := residualSteps b c σ₀
  have hu : IsUnimodalResidual nB nC r := isUnimodalResidual_base b c hb hc σB σC
  have hr_u : ∀ i, 0 < (r i).1 := residualSteps_u_pos hb hc σ₀
  have hr_sum_u : ∑ i, (r i).1 = 2 := residualSteps_sum_u hb_sum hc_sum σ₀
  have hr_sum_v : ∑ i, (r i).2 = 0 := residualSteps_sum_v hb_sum hc_sum σ₀
  have hinj : Function.Injective (gapHeight r) := gapHeight_residualSteps_inj hgen σ₀
  let g_max : Fin (nB + nC) := ⟨nB, by omega⟩
  let g_min : Fin (nB + nC) := ⟨0, by omega⟩
  have hpeak : gapHeight r g_max = 1 := by
    rw [← residualVert_snd_eq_gapHeight r g_max]; exact hu.v_peak hr_sum_u hr_sum_v
  have hgmax : ∀ g : Fin (nB + nC), gapHeight r g ≤ gapHeight r g_max := by
    intro g
    rw [hpeak]
    by_cases hB : g.val = nB
    · have : g = g_max := Fin.ext hB
      rw [this, hpeak]
    · rw [← residualVert_snd_eq_gapHeight r g]
      exact le_of_lt (hu.v_lt_one_of_ne_peak hr_sum_u hr_sum_v hB)
  have hgmin : ∀ g : Fin (nB + nC), gapHeight r g_min ≤ gapHeight r g := by
    intro g
    have h0 : gapHeight r g_min = 0 := by simp [gapHeight, g_min]
    rw [h0]
    by_cases hg0 : g.val = 0
    · simp [gapHeight, hg0]
    · rw [← residualVert_snd_eq_gapHeight r g]
      exact le_of_lt (hu.v_pos_of_interior hr_sum_u hr_sum_v hg0)
  let I : Finset (Fin (nB + nC)) := Finset.univ.filter fun g ↦ g.val ≠ 0 ∧ g.val ≠ nB
  let P : Finset (Fin (nB + nC) × Fin (nB + nC)) :=
    (I ×ˢ I).filter fun p ↦ gapHeight r p.1 < gapHeight r p.2
  let T : Finset ((Fin (nB + nC) × Fin (nB + nC)) × Bool × Equiv.Perm (Fin 3)) :=
    (P ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
      IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
        t.1.1 t.1.2 ha ha_sum t.2.1 t.2.2
  have hcard_le_T : (fiberR hm s σ₀ 3).card ≤ T.card := by
    have hspec : ∀ π ∈ fiberR hm s σ₀ 3,
        ∃ t ∈ T,
          gapOfA hm π (t.2.2 0) = (if t.2.1 then g_max else g_min) ∧
          gapOfA hm π (t.2.2 1) = t.1.1 ∧
          gapOfA hm π (t.2.2 2) = t.1.2 := by
      intro π hπ
      rw [mem_fiberR] at hπ
      rcases hπ with ⟨h0, hres, hcard, hsimp⟩
      have hA := usedGaps_theoremA (by omega : 1 ≤ nB) (by omega : 1 ≤ nC)
        a b c ha hb hc ha_sum hb_sum hc_sum hgen π h0 hsimp g_max g_min
        (by rw [hres]; exact hgmax) (by rw [hres]; exact hgmin)
      have hfrom_ext : ∀ (useMax : Bool),
          (if useMax then g_max else g_min) ∈ usedGaps hm π →
          (if useMax then g_min else g_max) ∉ usedGaps hm π →
          ∃ g₁ g₂ : Fin (nB + nC), (g₁, g₂) ∈ P ∧
            usedGaps hm π = {if useMax then g_max else g_min, g₁, g₂} := by
        intro useMax hmem hoth
        set g_ext := if useMax then g_max else g_min
        set g_oth := if useMax then g_min else g_max
        let R := (usedGaps hm π).erase g_ext
        have hR_card : R.card = 2 := by
          rw [Finset.card_erase_of_mem hmem, hcard]
        obtain ⟨u, v, huv, hR_eq⟩ := Finset.card_eq_two.mp hR_card
        have hU_eq : usedGaps hm π = {g_ext, u, v} := by
          rw [← hR_eq, Finset.insert_erase hmem]
        have hu_I : u ∈ I := by
          have hu_ne : u ≠ g_ext := fun h ↦
            (Finset.mem_erase.mp (by rw [hR_eq, h]; simp : g_ext ∈ R)).1 rfl
          have hu_oth : u ≠ g_oth := fun h ↦ hoth (by rw [hU_eq, h]; simp)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro h0u
            have : u = g_min := Fin.ext h0u
            cases useMax <;> simp [g_ext, g_oth] at hu_ne hu_oth <;> contradiction
          · intro hBu
            have : u = g_max := Fin.ext hBu
            cases useMax <;> simp [g_ext, g_oth] at hu_ne hu_oth <;> contradiction
        have hv_I : v ∈ I := by
          have hv_ne : v ≠ g_ext := fun h ↦
            (Finset.mem_erase.mp (by rw [hR_eq, h]; simp : g_ext ∈ R)).1 rfl
          have hv_oth : v ≠ g_oth := fun h ↦ hoth (by rw [hU_eq, h]; simp)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro h0v
            have : v = g_min := Fin.ext h0v
            cases useMax <;> simp [g_ext, g_oth] at hv_ne hv_oth <;> contradiction
          · intro hBv
            have : v = g_max := Fin.ext hBv
            cases useMax <;> simp [g_ext, g_oth] at hv_ne hv_oth <;> contradiction
        rcases lt_or_gt_of_ne (fun h ↦ huv (hinj h)) with hlt | hgt
        · exact ⟨u, v, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_I, hv_I⟩, hlt⟩, hU_eq⟩
        · refine ⟨v, u, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv_I, hu_I⟩, hgt⟩, ?_⟩
          rw [hU_eq, Finset.pair_comm u v]
      have huse : ∃ (useMax : Bool) (g₁ g₂ : Fin (nB + nC)), (g₁, g₂) ∈ P ∧
          usedGaps hm π = {if useMax then g_max else g_min, g₁, g₂} := by
        rcases hA with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · obtain ⟨g₁, g₂, hP, hU⟩ := hfrom_ext true h1 h2; exact ⟨true, g₁, g₂, hP, hU⟩
        · obtain ⟨g₁, g₂, hP, hU⟩ := hfrom_ext false h1 h2; exact ⟨false, g₁, g₂, hP, hU⟩
      obtain ⟨useMax, g₁, g₂, hP_mem, hU_eq⟩ := huse
      set g_ext := if useMax then g_max else g_min
      have hg1_I : g₁ ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hP_mem).1).1
      have hg2_I : g₂ ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hP_mem).1).2
      have hlt12 : gapHeight r g₁ < gapHeight r g₂ := (Finset.mem_filter.mp hP_mem).2
      have hg1_ne : g₁.val ≠ 0 ∧ g₁.val ≠ nB := (Finset.mem_filter.mp hg1_I).2
      have hg2_ne : g₂.val ≠ 0 ∧ g₂.val ≠ nB := (Finset.mem_filter.mp hg2_I).2
      have h01 : g_ext ≠ g₁ := by
        cases useMax <;> intro h <;> have hv := congrArg Fin.val h <;>
          simp [g_ext, g_max, g_min] at hv <;> omega
      have h02 : g_ext ≠ g₂ := by
        cases useMax <;> intro h <;> have hv := congrArg Fin.val h <;>
          simp [g_ext, g_max, g_min] at hv <;> omega
      have h12 : g₁ ≠ g₂ := fun h ↦ by rw [h] at hlt12; exact lt_irrefl _ hlt12
      obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (by rw [hU_eq]; simp : g_ext ∈ usedGaps hm π)
      obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp (by rw [hU_eq]; simp : g₁ ∈ usedGaps hm π)
      obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp (by rw [hU_eq]; simp : g₂ ∈ usedGaps hm π)
      have hi01 : i0 ≠ i1 := fun h ↦ h01 (by rw [← hi0, h, hi1])
      have hi02 : i0 ≠ i2 := fun h ↦ h02 (by rw [← hi0, h, hi2])
      have hi12 : i1 ≠ i2 := fun h ↦ h12 (by rw [← hi1, h, hi2])
      let τ_fn : Fin 3 → Fin 3 := fun x ↦ if x = 0 then i0 else if x = 1 then i1 else i2
      have hτ_inj : Function.Injective τ_fn := by
        intro x y hxy
        have h3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by fin_cases z <;> simp
        rcases h3 x with rfl | rfl | rfl <;> rcases h3 y with rfl | rfl | rfl
        · rfl
        · exact absurd (by simpa [τ_fn] using hxy) hi01
        · exact absurd (by simpa [τ_fn] using hxy) hi02
        · exact absurd (by simpa [τ_fn] using hxy) (Ne.symm hi01)
        · rfl
        · exact absurd (by simpa [τ_fn] using hxy) hi12
        · exact absurd (by simpa [τ_fn] using hxy) (Ne.symm hi02)
        · exact absurd (by simpa [τ_fn] using hxy) (Ne.symm hi12)
        · rfl
      let τ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective τ_fn (Finite.injective_iff_bijective.mp hτ_inj)
      have hτ0 : τ 0 = i0 := by simp [τ, τ_fn]
      have hτ1 : τ 1 = i1 := by simp [τ, τ_fn]
      have hτ2 : τ 2 = i2 := by simp [τ, τ_fn]
      have h3simp := isSimpleThreeInsert_of_rooted_threeRun (by omega) (by omega) a b c ha hb hc
        ha_sum hb_sum hc_sum π h0 hsimp g_max g_min g₁ g₂ useMax τ
        h01 h02 h12 (by rw [hτ0, hi0]) (by rw [hτ1, hi1]) (by rw [hτ2, hi2])
      have h3simp' : IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          g₁ g₂ ha ha_sum useMax τ := by
        convert h3simp using 1; rw [hres]
      refine ⟨((g₁, g₂), useMax, τ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hP_mem, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, h3simp'⟩,
        by rw [hτ0, hi0], by rw [hτ1, hi1], by rw [hτ2, hi2]⟩
    let f : Equiv.Perm (Fin (nB + nC + 3)) →
        (Fin (nB + nC) × Fin (nB + nC)) × Bool × Equiv.Perm (Fin 3) :=
      fun π ↦ if h : π ∈ fiberR hm s σ₀ 3 then (hspec π h).choose
        else ((⟨0, hm⟩, ⟨0, hm⟩), true, 1)
    refine Finset.card_le_card_of_injOn f (fun π hπ ↦ ?_) ?_
    · rw [Finset.mem_coe] at hπ ⊢
      simp only [f, dite_eq_left hπ]
      exact (hspec π hπ).choose_spec.1
    intro π₁ hπ₁ π₂ hπ₂ hf
    rw [Finset.mem_coe] at hπ₁ hπ₂
    have hsp1 := (hspec π₁ hπ₁).choose_spec
    have hsp2 := (hspec π₂ hπ₂).choose_spec
    have heq_t : (hspec π₁ hπ₁).choose = (hspec π₂ hπ₂).choose := by
      simpa only [f, dite_eq_left hπ₁, dite_eq_left hπ₂] using hf
    set t₁ := (hspec π₁ hπ₁).choose
    rw [← heq_t] at hsp2
    have h1' := (mem_fiberR hm s σ₀ 3 π₁).mp hπ₁
    have h2' := (mem_fiberR hm s σ₀ 3 π₂).mp hπ₂
    have h3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by fin_cases z <;> simp
    have hgap_eq : ∀ i : Fin 3, gapOfA hm π₁ i = gapOfA hm π₂ i := by
      intro i
      have hi : i = t₁.2.2 (t₁.2.2.symm i) := (Equiv.apply_symm_apply _ _).symm
      rw [hi]
      rcases h3 (t₁.2.2.symm i) with hx | hx | hx <;> rw [hx]
      · rw [hsp1.2.1, hsp2.2.1]
      · rw [hsp1.2.2.1, hsp2.2.2.1]
      · rw [hsp1.2.2.2, hsp2.2.2.2]
    have hgap_inj : Function.Injective (gapOfA hm π₁) := by
      have hP1 : t₁.1 ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hsp1.1).1).1
      have hg1_ne := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP1).1).1).2
      have hg2_ne := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP1).1).2).2
      have hlt12 : gapHeight r t₁.1.1 < gapHeight r t₁.1.2 := (Finset.mem_filter.mp hP1).2
      have h01 : (if t₁.2.1 then g_max else g_min) ≠ t₁.1.1 := by
        cases t₁.2.1 <;> intro h <;> have hv := congrArg Fin.val h <;>
          simp [g_max, g_min] at hv <;> omega
      have h02 : (if t₁.2.1 then g_max else g_min) ≠ t₁.1.2 := by
        cases t₁.2.1 <;> intro h <;> have hv := congrArg Fin.val h <;>
          simp [g_max, g_min] at hv <;> omega
      have h12 : t₁.1.1 ≠ t₁.1.2 := fun h ↦ by rw [h] at hlt12; exact lt_irrefl _ hlt12
      intro i j hij
      apply t₁.2.2.symm.injective
      set x := t₁.2.2.symm i; set y := t₁.2.2.symm j
      have hi : i = t₁.2.2 x := (Equiv.apply_symm_apply _ _).symm
      have hj : j = t₁.2.2 y := (Equiv.apply_symm_apply _ _).symm
      rw [hi, hj] at hij
      rcases h3 x with hx | hx | hx <;> rcases h3 y with hy | hy | hy <;>
        rw [hx, hy] at hij ⊢
      · rw [hsp1.2.1, hsp1.2.2.1] at hij; exact absurd hij h01
      · rw [hsp1.2.1, hsp1.2.2.2] at hij; exact absurd hij h02
      · rw [hsp1.2.2.1, hsp1.2.1] at hij; exact absurd hij (Ne.symm h01)
      · rw [hsp1.2.2.1, hsp1.2.2.2] at hij; exact absurd hij h12
      · rw [hsp1.2.2.2, hsp1.2.1] at hij; exact absurd hij (Ne.symm h02)
      · rw [hsp1.2.2.2, hsp1.2.2.1] at hij; exact absurd hij (Ne.symm h12)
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
            (π.symm ⟨nB + nC + j.val, by omega⟩).val := fun hv ↦ by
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
      · have hne_g : gapOfA hm π₁ i ≠ gapOfA hm π₁ j := fun h ↦ hij (hgap_inj h)
        rw [hdiff_gap π₁ h1'.1 i j hne_g,
          hdiff_gap π₂ h2'.1 i j (by rw [← hgap_eq i, ← hgap_eq j]; exact hne_g),
          hgap_eq i, hgap_eq j]
    exact rooted_perm_eq_of_data hm h1'.1 h2'.1 (h1'.2.1.trans h2'.2.1.symm)
      (funext hgap_eq) hord_eq
  have hT_eq : T.card = ∑ p ∈ P, ∑ τ : Equiv.Perm (Fin 3),
      ((if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          p.1 p.2 ha ha_sum true τ then 1 else 0) +
       (if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          p.1 p.2 ha ha_sum false τ then 1 else 0)) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_product, Fintype.sum_bool, ← Finset.sum_add_distrib]
  let P_BB := P.filter fun p ↦ p.1.val < nB ∧ p.2.val < nB
  let P_CC := P.filter fun p ↦ nB < p.1.val ∧ nB < p.2.val
  let P_BC := P.filter fun p ↦ (p.1.val < nB ∧ nB < p.2.val) ∨ (nB < p.1.val ∧ p.2.val < nB)
  have hP_union : P = P_BB ∪ (P_CC ∪ P_BC) := by
    ext p
    simp only [P_BB, P_CC, P_BC, mem_union, mem_filter]
    constructor
    · intro hp
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
      by_cases h1B : p.1.val < nB <;> by_cases h2B : p.2.val < nB
      · left; exact ⟨hp, h1B, h2B⟩
      · right; right; exact ⟨hp, Or.inl ⟨h1B, by omega⟩⟩
      · right; right; exact ⟨hp, Or.inr ⟨by omega, h2B⟩⟩
      · right; left; exact ⟨hp, by omega, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint P_BB (P_CC ∪ P_BC) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P_BB, P_CC, P_BC, mem_union, mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint P_CC P_BC := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P_CC, P_BC, mem_filter] at h1 h2; omega
  have hBB_le : ∑ p ∈ P_BB, ∑ τ : Equiv.Perm (Fin 3),
      ((if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          p.1 p.2 ha ha_sum true τ then 1 else 0) +
       (if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          p.1 p.2 ha ha_sum false τ then 1 else 0)) ≤
      ∑ pq ∈ interiorCutPairs nB,
        unimodalPairBound a (rayPrefixSum b σB pq.1) (rayPrefixSum b σB pq.2) := by
    have hstep1 : ∑ p ∈ P_BB, ∑ τ : Equiv.Perm (Fin 3),
        ((if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
            p.1 p.2 ha ha_sum true τ then 1 else 0) +
         (if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
            p.1 p.2 ha ha_sum false τ then 1 else 0)) ≤
        ∑ p ∈ P_BB, unimodalPairBound a (gapHeight r p.1) (gapHeight r p.2) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).2).2
      have hlt : (residualVert r p.1.val).2 < (residualVert r p.2.val).2 := by
        rw [residualVert_snd_eq_gapHeight, residualVert_snd_eq_gapHeight]
        exact (Finset.mem_filter.mp hpP).2
      have hne : p.1 ≠ p.2 := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hbnd := card_simple_threeInsert_pair_le_unimodal r hu hr_sum_u hr_sum_v
        (by omega) (by omega) a ha ha_sum h1.1 h1.2 h2.1 h2.2 hne hlt
      rwa [residualVert_snd_eq_gapHeight, residualVert_snd_eq_gapHeight] at hbnd
    refine hstep1.trans (le_of_eq ?_)
    refine Finset.sum_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_ ?_
    · intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hB := (Finset.mem_filter.mp hp).2
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).2).2
      have hlt := (Finset.mem_filter.mp hpP).2
      have hlt_val : p.1.val < p.2.val := by
        by_contra hge
        by_cases heq : p.1.val = p.2.val
        · exact lt_irrefl _ (by rwa [Fin.ext heq] at hlt)
        · have hv := hu.v_strictMono_rise (by omega : p.2.val < p.1.val) (le_of_lt hB.1)
          rw [residualVert_snd_eq_gapHeight, residualVert_snd_eq_gapHeight] at hv
          linarith
      simp only [interiorCutPairs, mem_filter, mem_product, Finset.mem_Ioo]
      exact ⟨⟨⟨by omega, hB.1⟩, ⟨by omega, hB.2⟩⟩, hlt_val⟩
    · intro p₁ _ p₂ _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro pq hpq
      simp only [interiorCutPairs, mem_filter, mem_product, Finset.mem_Ioo] at hpq
      rcases hpq with ⟨⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩, hlt12⟩
      let g₁ : Fin (nB + nC) := ⟨pq.1, by omega⟩
      let g₂ : Fin (nB + nC) := ⟨pq.2, by omega⟩
      have hlt : gapHeight r g₁ < gapHeight r g₂ := by
        rw [← residualVert_snd_eq_gapHeight, ← residualVert_snd_eq_gapHeight]
        exact hu.v_strictMono_rise hlt12 (le_of_lt h2r)
      refine ⟨(g₁, g₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g₁]; omega, by dsimp [g₁]; omega⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g₂]; omega, by dsimp [g₂]; omega⟩⟩,
        hlt⟩, h1r, h2r⟩, rfl⟩
    · intro p hp
      have hB := (Finset.mem_filter.mp hp).2
      rw [gapHeight_base_rise b c σB σC p.1 (le_of_lt hB.1),
        gapHeight_base_rise b c σB σC p.2 (le_of_lt hB.2)]
  have hCC_le : ∑ p ∈ P_CC, ∑ τ : Equiv.Perm (Fin 3),
      ((if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          p.1 p.2 ha ha_sum true τ then 1 else 0) +
       (if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          p.1 p.2 ha ha_sum false τ then 1 else 0)) ≤
      ∑ pq ∈ interiorCutPairs nC,
        unimodalPairBound a (rayPrefixSum c σC pq.1) (rayPrefixSum c σC pq.2) := by
    have hstep1 : ∑ p ∈ P_CC, ∑ τ : Equiv.Perm (Fin 3),
        ((if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
            p.1 p.2 ha ha_sum true τ then 1 else 0) +
         (if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
            p.1 p.2 ha ha_sum false τ then 1 else 0)) ≤
        ∑ p ∈ P_CC, unimodalPairBound a (gapHeight r p.1) (gapHeight r p.2) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).2).2
      have hlt : (residualVert r p.1.val).2 < (residualVert r p.2.val).2 := by
        rw [residualVert_snd_eq_gapHeight, residualVert_snd_eq_gapHeight]
        exact (Finset.mem_filter.mp hpP).2
      have hne : p.1 ≠ p.2 := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hbnd := card_simple_threeInsert_pair_le_unimodal r hu hr_sum_u hr_sum_v
        (by omega) (by omega) a ha ha_sum h1.1 h1.2 h2.1 h2.2 hne hlt
      rwa [residualVert_snd_eq_gapHeight, residualVert_snd_eq_gapHeight] at hbnd
    refine hstep1.trans (le_of_eq ?_)
    refine Finset.sum_bij (fun p _ ↦ (p.2.val - nB, p.1.val - nB)) ?_ ?_ ?_ ?_
    · intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hC := (Finset.mem_filter.mp hp).2
      have hlt := (Finset.mem_filter.mp hpP).2
      have hgt_val : p.2.val < p.1.val := by
        by_contra hge
        by_cases heq : p.1.val = p.2.val
        · exact lt_irrefl _ (by rwa [Fin.ext heq] at hlt)
        · have hv := hu.v_strictAnti_fall (le_of_lt hC.1) (by omega : p.1.val < p.2.val)
            (le_of_lt p.2.isLt)
          rw [residualVert_snd_eq_gapHeight, residualVert_snd_eq_gapHeight] at hv
          linarith
      simp only [interiorCutPairs, mem_filter, mem_product, Finset.mem_Ioo]
      exact ⟨⟨⟨by omega, by have := p.2.isLt; omega⟩, ⟨by omega, by have := p.1.isLt; omega⟩⟩,
        by omega⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have hC1 := (Finset.mem_filter.mp hp₁).2
      have hC2 := (Finset.mem_filter.mp hp₂).2
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro pq hpq
      simp only [interiorCutPairs, mem_filter, mem_product, Finset.mem_Ioo] at hpq
      rcases hpq with ⟨⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩, hlt12⟩
      let g₁ : Fin (nB + nC) := ⟨nB + pq.2, by omega⟩
      let g₂ : Fin (nB + nC) := ⟨nB + pq.1, by omega⟩
      have hlt : gapHeight r g₁ < gapHeight r g₂ := by
        rw [← residualVert_snd_eq_gapHeight, ← residualVert_snd_eq_gapHeight]
        exact hu.v_strictAnti_fall (by dsimp [g₂]; omega) (by dsimp [g₁, g₂]; omega)
          (le_of_lt g₁.isLt)
      refine ⟨(g₁, g₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g₁]; omega, by dsimp [g₁]; omega⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g₂]; omega, by dsimp [g₂]; omega⟩⟩,
        hlt⟩, by dsimp [g₁]; omega, by dsimp [g₂]; omega⟩,
        Prod.ext (by dsimp [g₂]; omega) (by dsimp [g₁]; omega)⟩
    · intro p hp
      have hC := (Finset.mem_filter.mp hp).2
      rw [gapHeight_base_fall b c hb_sum σB σC p.1 (le_of_lt hC.1),
        gapHeight_base_fall b c hb_sum σB σC p.2 (le_of_lt hC.2),
        unimodalPairBound_one_sub]
  have hBC_le : ∑ p ∈ P_BC, ∑ τ : Equiv.Perm (Fin 3),
      ((if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          p.1 p.2 ha ha_sum true τ then 1 else 0) +
       (if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
          p.1 p.2 ha ha_sum false τ then 1 else 0)) ≤
      6 * (nB - 1) * (nC - 1) := by
    have hstep1 : ∑ p ∈ P_BC, ∑ τ : Equiv.Perm (Fin 3),
        ((if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
            p.1 p.2 ha ha_sum true τ then 1 else 0) +
         (if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
            p.1 p.2 ha ha_sum false τ then 1 else 0)) ≤
        ∑ _p ∈ P_BC, 6 := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).2).2
      have hlt : gapHeight r p.1 < gapHeight r p.2 := (Finset.mem_filter.mp hpP).2
      have hmax_min : g_max ≠ g_min := fun h ↦ by
        have := congrArg Fin.val h; dsimp [g_max, g_min] at this; omega
      have h1max : g_max ≠ p.1 := fun h ↦ h1.2 (congrArg Fin.val h).symm
      have h2max : g_max ≠ p.2 := fun h ↦ h2.2 (congrArg Fin.val h).symm
      have h1min : g_min ≠ p.1 := fun h ↦ h1.1 (congrArg Fin.val h).symm
      have h2min : g_min ≠ p.2 := fun h ↦ h2.1 (congrArg Fin.val h).symm
      have h12 : p.1 ≠ p.2 := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have h6 := card_simple_threeInsert_pair_le_six (by omega) r hr_u hr_sum_u hr_sum_v hinj
        g_max g_min p.1 p.2 hmax_min h1max h2max h1min h2min h12 hgmax hgmin hlt ha ha_sum
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product,
        Fintype.sum_bool, ← Finset.sum_add_distrib] at h6
      exact h6
    rw [Finset.sum_const, smul_eq_mul] at hstep1
    have hP_BC_card : P_BC.card = (nB - 1) * (nC - 1) := by
      let I_B := Finset.univ.filter fun g : Fin (nB + nC) ↦ 0 < g.val ∧ g.val < nB
      let I_C := Finset.univ.filter fun g : Fin (nB + nC) ↦ nB < g.val
      have hcard_IB : I_B.card = nB - 1 := by
        let e : Fin (nB - 1) ↪ Fin (nB + nC) :=
          ⟨fun k ↦ ⟨k.val + 1, by omega⟩, fun x y h ↦
            Fin.ext (by have hv := congrArg Fin.val h; change x.val + 1 = y.val + 1 at hv; omega)⟩
        have hE : I_B = Finset.univ.map e := by
          ext g; simp only [I_B, mem_filter, mem_univ, true_and, mem_map, e]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨g.val - 1, by omega⟩,
              Fin.ext (by change g.val - 1 + 1 = g.val; omega)⟩,
            fun ⟨k, hk⟩ ↦ by rw [← hk]; exact ⟨by change 0 < k.val + 1; omega,
              by change k.val + 1 < nB; omega⟩⟩
        rw [hE, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hcard_IC : I_C.card = nC - 1 := by
        let e : Fin (nC - 1) ↪ Fin (nB + nC) :=
          ⟨fun k ↦ ⟨nB + 1 + k.val, by omega⟩, fun x y h ↦
            Fin.ext (by
              have hv := congrArg Fin.val h; change nB + 1 + x.val = nB + 1 + y.val at hv; omega)⟩
        have hE : I_C = Finset.univ.map e := by
          ext g; simp only [I_C, mem_filter, mem_univ, true_and, mem_map, e]
          exact ⟨fun h1 ↦ ⟨⟨g.val - nB - 1, by have := g.isLt; omega⟩,
              Fin.ext (by change nB + 1 + (g.val - nB - 1) = g.val; omega)⟩,
            fun ⟨k, hk⟩ ↦ by rw [← hk]; change nB < nB + 1 + k.val; omega⟩
        rw [hE, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hbij : P_BC.card = (I_B ×ˢ I_C).card := by
        refine Finset.card_bij (fun p _ ↦ if p.1.val < nB then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          have hpP := (Finset.mem_filter.mp hp).1
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).2).2
          rcases (Finset.mem_filter.mp hp).2 with ⟨h1B, h2C⟩ | ⟨h1C, h2B⟩
          · rw [ite_eq_left h1B]
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h1.1, h1B⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2C⟩⟩
          · rw [ite_eq_right (by omega)]
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h2.1, h2B⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1C⟩⟩
        · intro p₁ hp₁ p₂ hp₂ h
          have hlt1 : gapHeight r p₁.1 < gapHeight r p₁.2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
          have hlt2 : gapHeight r p₂.1 < gapHeight r p₂.2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
          split_ifs at h with h1 h2 h2
          · exact h
          · have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
            dsimp at ha hb; rw [ha, hb] at hlt1; linarith
          · have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
            dsimp at ha hb; rw [← ha, ← hb] at hlt2; linarith
          · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq
          have hq1 : 0 < q.1.val ∧ q.1.val < nB :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
          have hq2 : nB < q.2.val :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          have hq1_I : q.1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
          have hq2_I : q.2 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
          have hne : q.1 ≠ q.2 := fun h ↦ by have := congrArg Fin.val h; omega
          rcases lt_or_gt_of_ne (fun h ↦ hne (hinj h)) with hlt | hgt
          · refine ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hq1_I, hq2_I⟩, hlt⟩, Or.inl ⟨hq1.2, hq2⟩⟩, by rw [ite_eq_left hq1.2]⟩
          · refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hq2_I, hq1_I⟩, hgt⟩, Or.inr ⟨hq2, hq1.2⟩⟩,
            by dsimp only; rw [ite_eq_right (by omega)]⟩
      rw [hbij, Finset.card_product, hcard_IB, hcard_IC]
    rw [hP_BC_card] at hstep1; linarith
  calc (fiberR hm s σ₀ 3).card
      ≤ T.card := hcard_le_T
    _ = ∑ p ∈ P_BB ∪ (P_CC ∪ P_BC), ∑ τ : Equiv.Perm (Fin 3),
          ((if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
              p.1 p.2 ha ha_sum true τ then 1 else 0) +
           (if IsSimpleThreeInsertAssignment r hr_u hr_sum_u hr_sum_v g_max g_min
              p.1 p.2 ha ha_sum false τ then 1 else 0)) := by rw [hT_eq, ← hP_union]
    _ = _ := by rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    _ ≤ _ := by omega

/-! ### Sum of three-run fibers over all `k = 1` unimodal permutations -/

/-- **Unimodal Fiber Sum Bound (Theorem D on `k = 1` fibers)**:
For a generic normalized three-ray list with `nB, nC ≥ 3`, summing the 3-run fiber size
over all `k = 1` (unimodal) residual permutations yields at most
`(nB + nC) * nB! * nC! * (2*(nB-1)*(nB-2) + 2*(nC-1)*(nC-2) + 6*(nB-1)*(nC-1))`,
saving `(nB + nC) * nB! * nC! * ((nB-1)*(nB-2) + (nC-1)*(nC-2))` relative to the
general `6`-per-pair bound. -/
theorem sum_card_fiberR3_unimodal_le {nB nC : ℕ} (hnB : 3 ≤ nB) (hnC : 3 ≤ nC)
    (a : Fin 3 → ℝ) (b : Fin nB → ℝ) (c : Fin nC → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k)
    (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1) (hc_sum : ∑ k, c k = 1)
    (hgen : IsGenericThreeRay a b c) [NeZero (nB + nC)] :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (nB + nC)) ↦ runCount nB nC σ = 1),
      (fiberR (by omega : 0 < nB + nC)
        (threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum) σ 3).card ≤
    (nB + nC) * nB.factorial * nC.factorial *
      (2 * (nB - 1) * (nB - 2) + 2 * (nC - 1) * (nC - 2) + 6 * (nB - 1) * (nC - 1)) := by
  classical
  have hm : 0 < nB + nC := by omega
  let s := threeRayStepList a b c ha hb hc ha_sum hb_sum hc_sum
  let U := Finset.univ.filter (fun σ : Equiv.Perm (Fin (nB + nC)) ↦ runCount nB nC σ = 1)
  let dom : Finset (Fin (nB + nC) × Equiv.Perm (Fin nB) × Equiv.Perm (Fin nC)) := Finset.univ
  let enc : Fin (nB + nC) × Equiv.Perm (Fin nB) × Equiv.Perm (Fin nC) →
      Equiv.Perm (Fin (nB + nC)) := fun t ↦ mkUnimodalPerm t.1 t.2.1 t.2.2
  have himg_sub : dom.image enc ⊆ U := by
    intro σ hσ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hσ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, runCount_mkUnimodalPerm (by omega) (by omega) _ _ _⟩
  have hU_eq : dom.image enc = U := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective _ (mkUnimodalPerm_injective (by omega) (by omega)),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
      card_runCount_eq_one (by omega) (by omega)]
    exact le_of_eq (by ring)
  have hsum_eq : ∑ σ ∈ U, (fiberR hm s σ 3).card =
      ∑ start : Fin (nB + nC), ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
        (fiberR hm s (mkUnimodalPerm start σB σC) 3).card := by
    rw [← hU_eq,
      Finset.sum_image (fun x _ y _ h ↦ mkUnimodalPerm_injective (by omega) (by omega) h)]
    simp only [dom, ← Finset.univ_product_univ, Finset.sum_product]
  change ∑ σ ∈ U, (fiberR hm s σ 3).card ≤ _
  rw [hsum_eq]
  have hdrop : ∑ start : Fin (nB + nC), ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
      (fiberR hm s (mkUnimodalPerm start σB σC) 3).card ≤
      (nB + nC) * ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
        (fiberR hm s (unimodalBasePerm σB σC) 3).card := by
    calc ∑ start : Fin (nB + nC), ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
          (fiberR hm s (mkUnimodalPerm start σB σC) 3).card
        ≤ ∑ _start : Fin (nB + nC), ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
            (fiberR hm s (unimodalBasePerm σB σC) 3).card := by
          refine Finset.sum_le_sum fun start _ ↦ Finset.sum_le_sum fun σB _ ↦
            Finset.sum_le_sum fun σC _ ↦ card_fiberR3_shift_le hm s (unimodalBasePerm σB σC) start
      _ = (nB + nC) * ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
            (fiberR hm s (unimodalBasePerm σB σC) 3).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have := hgen.a_ne {i} {j} (by intro h; exact hne (Finset.singleton_injective h))
    simp [hij] at this
  have hab_single : ∀ (i : Fin 3) (S : Finset (Fin nB)),
      S.Nonempty → S ≠ Finset.univ → a i ≠ ∑ j ∈ S, b j := by
    intro i S hSne hSu
    have hRne : ({i} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty i
    have hRu : ({i} : Finset (Fin 3)) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; simp at this
    simpa using hgen.ab_ne {i} S hRne hRu hSne hSu
  have hac_single : ∀ (i : Fin 3) (T : Finset (Fin nC)),
      T.Nonempty → T ≠ Finset.univ → a i ≠ ∑ k ∈ T, c k := by
    intro i T hTne hTu
    have hRne : ({i} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty i
    have hRu : ({i} : Finset (Fin 3)) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; simp at this
    simpa using hgen.ac_ne {i} T hRne hRu hTne hTu
  have hB_sum := sum_unimodalPairBound_sameRay hnB a ha_sum ha_inj b hb_sum hgen.b_ne hab_single
  have hC_sum := sum_unimodalPairBound_sameRay hnC a ha_sum ha_inj c hc_sum hgen.c_ne hac_single
  have hinner : ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
      (fiberR hm s (unimodalBasePerm σB σC) 3).card ≤
      nB.factorial * nC.factorial *
        (2 * (nB - 1) * (nB - 2) + 2 * (nC - 1) * (nC - 2) + 6 * (nB - 1) * (nC - 1)) := by
    calc ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
          (fiberR hm s (unimodalBasePerm σB σC) 3).card
        ≤ ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
            ((∑ pq ∈ interiorCutPairs nB,
                unimodalPairBound a (rayPrefixSum b σB pq.1) (rayPrefixSum b σB pq.2)) +
             (∑ pq ∈ interiorCutPairs nC,
                unimodalPairBound a (rayPrefixSum c σC pq.1) (rayPrefixSum c σC pq.2)) +
             6 * (nB - 1) * (nC - 1)) := by
          refine Finset.sum_le_sum fun σB _ ↦ Finset.sum_le_sum fun σC _ ↦
            card_fiberR3_base_le (by omega) (by omega) a b c ha hb hc ha_sum hb_sum hc_sum
              hgen σB σC
      _ = nC.factorial * (2 * nB.factorial * (nB - 1) * (nB - 2)) +
          nB.factorial * (2 * nC.factorial * (nC - 1) * (nC - 2)) +
          nB.factorial * nC.factorial * (6 * (nB - 1) * (nC - 1)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
          rw [← Finset.mul_sum, hB_sum, hC_sum]; ring
      _ = nB.factorial * nC.factorial *
            (2 * (nB - 1) * (nB - 2) + 2 * (nC - 1) * (nC - 2) + 6 * (nB - 1) * (nC - 1)) := by
          ring
  calc ∑ start : Fin (nB + nC), ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
        (fiberR hm s (mkUnimodalPerm start σB σC) 3).card
      ≤ (nB + nC) * ∑ σB : Equiv.Perm (Fin nB), ∑ σC : Equiv.Perm (Fin nC),
          (fiberR hm s (unimodalBasePerm σB σC) 3).card := hdrop
    _ ≤ (nB + nC) * (nB.factorial * nC.factorial *
          (2 * (nB - 1) * (nB - 2) + 2 * (nC - 1) * (nC - 2) + 6 * (nB - 1) * (nC - 1))) :=
        Nat.mul_le_mul_left _ hinner
    _ = _ := by ring

end Rwd
