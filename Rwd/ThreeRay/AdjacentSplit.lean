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
# Exact Adjacent-Split Bijection for Same-Ray Step Merging

For any admissible planar step list `s : StepList (m + 1)` (`m ≥ 2`) and any ordered pair
`(i, j)` of distinct steps pointing along the same positive ray (`∃ c > 0, s_j = c • s_i`),
merging `s_i` and `s_j` into a single step `s_i + s_j` yields an admissible `m`-step list
`mergeStepList s i j hij hsame`.

Because two consecutive same-ray half-open segments `[p, p + u)` and `[p + u, p + u + v)`
partition `[p, p + u + v)` disjointly, expanding the merged step in any `m`-permutation `σ`
into the adjacent pair `(i, j)` gives an exact simplicity-preserving bijection onto the
non-wrapping `(i, j)`-adjacent permutations of `s`. Combining this with cyclic-shift
invariance (`isSimpleWalk_comp_cyclicShift`) yields the universal exact identity
$$m \sum_{\pi \in S(s)} A(\pi) = (m + 1) \sum_{(i, j)\text{ same-ray}} |S(s_{ij})|,$$
where `A(π)` counts cyclic positions `k` with `s_{π(k)}` and `s_{π(k+1)}` on the same positive
ray. In particular, if every same-ray merge satisfies `treatProb ≤ 2 / (m - 1)` and
`∑_{π ∈ S(s)} A(π) ≥ (2 P / (m - 1)) * |S(s)|`, then `s.treatProb ≤ 2 / m`.
-/

@[expose] public section

namespace Rwd

namespace ThreeRay

/-! ### Positive same-ray relation and half-open segment splitting -/

/-- Two planar vectors lie on the same open positive ray. -/
def SamePosRay (u v : Plane) : Prop :=
  ∃ c : ℝ, 0 < c ∧ v = c • u

lemma SamePosRay.refl (u : Plane) : SamePosRay u u :=
  ⟨1, zero_lt_one, by simp⟩

lemma SamePosRay.symm {u v : Plane} (h : SamePosRay u v) : SamePosRay v u := by
  rcases h with ⟨c, hc, rfl⟩
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  rw [inv_smul_smul₀ hc.ne']

lemma SamePosRay.add_ne_zero {u v : Plane} (hu : u ≠ 0) (h : SamePosRay u v) : u + v ≠ 0 := by
  rcases h with ⟨c, hc, rfl⟩
  have h1c : (1 : ℝ) + c ≠ 0 := by linarith
  have hsum : u + c • u = (1 + c) • u := by rw [add_smul, one_smul]
  rw [hsum]
  exact smul_ne_zero h1c hu

lemma halfOpenSeg_disjoint_samePosRay (p : Plane) {u v : Plane} (hu : u ≠ 0)
    (h : SamePosRay u v) :
    Disjoint (halfOpenSeg p (p + u)) (halfOpenSeg (p + u) (p + (u + v))) := by
  rcases h with ⟨c, hc, rfl⟩
  rw [Set.disjoint_left]
  rintro x ⟨t₁, ⟨_, ht₁⟩, rfl⟩ ⟨t₂, ⟨ht₂, _⟩, hx⟩
  simp only [add_sub_cancel_left] at hx
  have hsub : p + (u + c • u) - (p + u) = c • u := by abel
  rw [hsub, add_assoc, add_left_cancel_iff] at hx
  have hlin : (t₁ - (1 + t₂ * c)) • u = 0 := by
    rw [sub_smul, add_smul, one_smul, mul_smul]
    exact sub_eq_zero.mpr hx.symm
  rcases smul_eq_zero.mp hlin with h0 | hu0
  · nlinarith
  · exact hu hu0

lemma halfOpenSeg_union_samePosRay (p : Plane) {u v : Plane} (h : SamePosRay u v) :
    halfOpenSeg p (p + u) ∪ halfOpenSeg (p + u) (p + (u + v)) = halfOpenSeg p (p + (u + v)) := by
  rcases h with ⟨c, hc, rfl⟩
  have h1c : 0 < 1 + c := by linarith
  have hsum : u + c • u = (1 + c) • u := by rw [add_smul, one_smul]
  ext x
  constructor
  · rintro (⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · refine ⟨t / (1 + c), ⟨div_nonneg ht0 h1c.le, ?_⟩, ?_⟩
      · rw [div_lt_one h1c]; linarith
      · simp only [add_sub_cancel_left, hsum, smul_smul]
        rw [div_mul_cancel₀ _ h1c.ne']
    · refine ⟨(1 + t * c) / (1 + c), ⟨div_nonneg (by nlinarith) h1c.le, ?_⟩, ?_⟩
      · rw [div_lt_one h1c]; nlinarith
      · have hsub : p + (u + c • u) - (p + u) = c • u := by abel
        dsimp only
        rw [hsub, add_sub_cancel_left, hsum, smul_smul, div_mul_cancel₀ _ h1c.ne',
          add_assoc, smul_smul, add_smul, one_smul]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [add_sub_cancel_left, hsum, smul_smul]
    by_cases hcut : t * (1 + c) < 1
    · left
      refine ⟨t * (1 + c), ⟨mul_nonneg ht0 h1c.le, hcut⟩, ?_⟩
      simp only [add_sub_cancel_left]
    · right
      push Not at hcut
      refine ⟨(t * (1 + c) - 1) / c, ⟨div_nonneg (by linarith) hc.le, ?_⟩, ?_⟩
      · rw [div_lt_one hc]; nlinarith
      · have hsub : p + (1 + c) • u - (p + u) = c • u := by rw [← hsum]; abel
        simp only [hsub]
        rw [add_assoc, smul_smul, div_mul_cancel₀ _ hc.ne']
        have : u + (t * (1 + c) - 1) • u = (t * (1 + c)) • u := by
          rw [sub_smul, one_smul]; abel
        rw [this]

/-! ### Merging two same-ray steps into a length-`m` admissible step list -/

/-- Index of `i` inside `Fin m` after skipping `j ≠ i`. -/
noncomputable def skipIdx {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) : Fin m :=
  (Fin.exists_succAbove_eq hij).choose

@[simp]
lemma succAbove_skipIdx {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) :
    j.succAbove (skipIdx hij) = i :=
  (Fin.exists_succAbove_eq hij).choose_spec

/-- Merge two distinct same-ray steps `i` and `j` of `s : StepList (m + 1)` into a single
step `s_i + s_j` at index `skipIdx hij : Fin m`. -/
noncomputable def mergeStepList {m : ℕ} (s : StepList (m + 1)) (i j : Fin (m + 1))
    (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j)) : StepList m where
  steps k := if k = skipIdx hij then s.steps i + s.steps j else s.steps (j.succAbove k)
  nonzero k := by
    split_ifs with hk
    · exact hsame.add_ne_zero (s.nonzero i)
    · exact s.nonzero (j.succAbove k)
  sum_eq_zero := by
    have hsplit :
        ∑ k : Fin m,
          (if k = skipIdx hij then s.steps i + s.steps j else s.steps (j.succAbove k)) =
        (∑ k : Fin m, s.steps (j.succAbove k)) + s.steps j := by
      have h1 :
          ∑ k : Fin m,
            (if k = skipIdx hij then s.steps i + s.steps j else s.steps (j.succAbove k)) =
          ∑ k : Fin m,
            (s.steps (j.succAbove k) + if k = skipIdx hij then s.steps j else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rw [hk, succAbove_skipIdx]
        · simp
      rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (skipIdx hij)]
      simp
    rw [hsplit, add_comm, ← Fin.sum_univ_succAbove s.steps j, s.sum_eq_zero]

lemma mergeStepList_steps {m : ℕ} (s : StepList (m + 1)) (i j : Fin (m + 1))
    (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j)) (k : Fin m) :
    (mergeStepList s i j hij hsame).steps k =
      if k = skipIdx hij then s.steps i + s.steps j else s.steps (j.succAbove k) := rfl

/-! ### Exact bijection between `Perm (Fin m)` and non-wrapping `(i, j)`-adjacent permutations -/

/-- Left inverse of `k.succ.succAbove` on `Fin (m + 1) \ {k.succ}`. -/
def unSuccAbove {m : ℕ} (k : Fin m) (r : Fin (m + 1)) : Fin m :=
  if h : r.val < k.val + 1 then ⟨r.val, by omega⟩
  else ⟨r.val - 1, by omega⟩

lemma unSuccAbove_succAbove {m : ℕ} (k a : Fin m) :
    unSuccAbove k (k.succ.succAbove a) = a := by
  unfold unSuccAbove
  by_cases ha : a.val ≤ k.val
  · have hlt : a.castSucc < k.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    split_ifs with h
    · ext; rfl
    · simp only [Fin.val_castSucc] at h; omega
  · have hle : k.succ ≤ a.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    split_ifs with h
    · simp only [Fin.val_succ] at h; omega
    · ext; simp

/-- Expand `σ : Equiv.Perm (Fin m)` into a permutation of `Fin (m + 1)` by inserting `j`
immediately after `i = j.succAbove (skipIdx hij)`. -/
noncomputable def expandPerm {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  let k : Fin m := σ.symm (skipIdx hij)
  Equiv.ofBijective
    (fun r : Fin (m + 1) =>
      if r = k.succ then j
      else j.succAbove (σ (unSuccAbove k r)))
    (by
      have h_inj : Function.Injective (fun r : Fin (m + 1) =>
          if r = k.succ then j else j.succAbove (σ (unSuccAbove k r))) := by
        intro r₁ r₂ heq
        by_cases h1 : r₁ = k.succ <;> by_cases h2 : r₂ = k.succ
        · rw [h1, h2]
        · simp only [h1, h2, ↓reduceIte] at heq
          exact (Fin.succAbove_ne j _ heq.symm).elim
        · simp only [h1, h2, ↓reduceIte] at heq
          exact (Fin.succAbove_ne j _ heq).elim
        · simp only [h1, h2, ↓reduceIte] at heq
          have hσ := σ.injective (Fin.succAbove_right_injective heq)
          obtain ⟨a₁, rfl⟩ := Fin.exists_succAbove_eq h1
          obtain ⟨a₂, rfl⟩ := Fin.exists_succAbove_eq h2
          rw [unSuccAbove_succAbove, unSuccAbove_succAbove] at hσ
          rw [hσ]
      exact ⟨h_inj, Finite.injective_iff_surjective.mp h_inj⟩)

lemma expandPerm_apply_succ {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (σ : Equiv.Perm (Fin m)) :
    expandPerm hij σ (σ.symm (skipIdx hij)).succ = j := by
  simp [expandPerm]

lemma expandPerm_apply_succAbove {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (σ : Equiv.Perm (Fin m)) (a : Fin m) :
    expandPerm hij σ ((σ.symm (skipIdx hij)).succ.succAbove a) = j.succAbove (σ a) := by
  set k : Fin m := σ.symm (skipIdx hij)
  have hne : k.succ.succAbove a ≠ k.succ := Fin.succAbove_ne k.succ a
  change (if k.succ.succAbove a = k.succ then j
    else j.succAbove (σ (unSuccAbove k (k.succ.succAbove a)))) = j.succAbove (σ a)
  rw [ite_eq_right_iff.mpr (fun h => (hne h).elim), unSuccAbove_succAbove]

lemma expandPerm_apply_castSucc {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (σ : Equiv.Perm (Fin m)) :
    expandPerm hij σ (σ.symm (skipIdx hij)).castSucc = i := by
  set k : Fin m := σ.symm (skipIdx hij)
  have hlt : k.castSucc < k.succ := by simp [Fin.lt_def]
  have hEq : k.succ.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt k.succ k hlt
  rw [← hEq, expandPerm_apply_succAbove]
  simp [k]

lemma expandPerm_injective {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) :
    Function.Injective (expandPerm (m := m) hij) := by
  intro σ₁ σ₂ h
  have hk : σ₁.symm (skipIdx hij) = σ₂.symm (skipIdx hij) := by
    have h1 := expandPerm_apply_succ hij σ₁
    have h2 := expandPerm_apply_succ hij σ₂
    rw [h] at h1
    have hsucc := (expandPerm hij σ₂).injective (h1.trans h2.symm)
    exact Fin.succ_inj.mp hsucc
  ext a
  have h1 := expandPerm_apply_succAbove hij σ₁ a
  have h2 := expandPerm_apply_succAbove hij σ₂ a
  rw [h, hk] at h1
  have hval := Fin.succAbove_right_injective (h1.symm.trans h2)
  exact congrArg Fin.val hval

/-- Any permutation `π` with `π k.castSucc = i` and `π k.succ = j` lies in the range of
`expandPerm hij`. -/
lemma exists_expandPerm_of_adj {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (π : Equiv.Perm (Fin (m + 1))) (k : Fin m)
    (h1 : π k.castSucc = i) (h2 : π k.succ = j) :
    ∃ σ : Equiv.Perm (Fin m), expandPerm hij σ = π := by
  have hne : ∀ a : Fin m, π (k.succ.succAbove a) ≠ j := fun a heq =>
    Fin.succAbove_ne k.succ a (π.injective (heq.trans h2.symm))
  let f : Fin m → Fin m := fun a => (Fin.exists_succAbove_eq (hne a)).choose
  have hf_spec : ∀ a : Fin m, j.succAbove (f a) = π (k.succ.succAbove a) := fun a =>
    (Fin.exists_succAbove_eq (hne a)).choose_spec
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    have h' : π (k.succ.succAbove a₁) = π (k.succ.succAbove a₂) := by
      rw [← hf_spec, ← hf_spec, heq]
    exact Fin.succAbove_right_injective (π.injective h')
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  have hσk : σ k = skipIdx hij := by
    apply Fin.succAbove_right_injective (p := j)
    rw [succAbove_skipIdx]
    change j.succAbove (f k) = i
    rw [hf_spec]
    have hlt : k.castSucc < k.succ := by simp [Fin.lt_def]
    rw [Fin.succAbove_of_castSucc_lt k.succ k hlt, h1]
  have hsymm : σ.symm (skipIdx hij) = k := by
    rw [← hσk, Equiv.symm_apply_apply]
  refine ⟨σ, ?_⟩
  ext r
  by_cases hr : r = k.succ
  · rw [hr, ← hsymm, expandPerm_apply_succ, hsymm, h2]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hr
    rw [← hsymm, expandPerm_apply_succAbove, hsymm]
    change (j.succAbove (f a)).val = (π (k.succ.succAbove a)).val
    rw [hf_spec]

/-! ### Waypoint and half-open segment correspondence under `expandPerm` -/

lemma waypoint_expandPerm_le {m : ℕ} (s : StepList (m + 1)) {i j : Fin (m + 1)}
    (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j))
    (σ : Equiv.Perm (Fin m)) (r : ℕ) (hr : r ≤ (σ.symm (skipIdx hij)).val) :
    s.waypoint (expandPerm hij σ) r = (mergeStepList s i j hij hsame).waypoint σ r := by
  set k : Fin m := σ.symm (skipIdx hij)
  induction r with
  | zero => simp
  | succ r ih =>
    have hrk : r < k.val := hr
    have hrm : r < m := lt_trans hrk k.isLt
    have hr1 : r < m + 1 := Nat.lt_succ_of_lt hrm
    rw [s.waypoint_succ (expandPerm hij σ) ⟨r, hr1⟩,
      (mergeStepList s i j hij hsame).waypoint_succ σ ⟨r, hrm⟩, ih hrk.le]
    congr 1
    have hlt : (⟨r, hrm⟩ : Fin m).castSucc < k.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
    have hEq : k.succ.succAbove ⟨r, hrm⟩ = ⟨r, hr1⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    rw [← hEq, expandPerm_apply_succAbove, mergeStepList_steps]
    have hne : σ ⟨r, hrm⟩ ≠ skipIdx hij := by
      intro heq
      have h' : (⟨r, hrm⟩ : Fin m) = k := by
        simpa [k] using congrArg σ.symm heq
      have : r = k.val := congrArg Fin.val h'
      omega
    rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]

lemma waypoint_expandPerm_gt {m : ℕ} (s : StepList (m + 1)) {i j : Fin (m + 1)}
    (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j))
    (σ : Equiv.Perm (Fin m)) :
    ∀ r, (σ.symm (skipIdx hij)).val < r → r ≤ m →
      s.waypoint (expandPerm hij σ) (r + 1) = (mergeStepList s i j hij hsame).waypoint σ r := by
  set k : Fin m := σ.symm (skipIdx hij)
  intro r
  induction r with
  | zero => intro h1 _; omega
  | succ r ih =>
    intro hr1 hr2
    by_cases hbase : r = k.val
    · subst hbase
      have hk1 : k.val < m + 1 := Nat.lt_succ_of_lt k.isLt
      have hk2 : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
      rw [s.waypoint_succ (expandPerm hij σ) ⟨k.val + 1, hk2⟩,
        s.waypoint_succ (expandPerm hij σ) ⟨k.val, hk1⟩,
        (mergeStepList s i j hij hsame).waypoint_succ σ k,
        waypoint_expandPerm_le s hij hsame σ k.val le_rfl]
      have hstep1 : expandPerm hij σ ⟨k.val, hk1⟩ = i :=
        expandPerm_apply_castSucc hij σ
      have hstep2 : expandPerm hij σ ⟨k.val + 1, hk2⟩ = j :=
        expandPerm_apply_succ hij σ
      rw [hstep1, hstep2, add_assoc, mergeStepList_steps]
      have hσk : σ k = skipIdx hij := by simp [k]
      rw [ite_eq_left_iff.mpr (fun h => (h hσk).elim)]
    · have hrk : k.val < r := by omega
      have hrm : r < m := by omega
      have hr_succ : r + 1 < m + 1 := Nat.succ_lt_succ hrm
      rw [s.waypoint_succ (expandPerm hij σ) ⟨r + 1, hr_succ⟩,
        (mergeStepList s i j hij hsame).waypoint_succ σ ⟨r, hrm⟩, ih hrk hrm.le]
      congr 1
      have hle : k.succ ≤ (⟨r, hrm⟩ : Fin m).castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
      have hEq : k.succ.succAbove ⟨r, hrm⟩ = ⟨r + 1, hr_succ⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
      rw [← hEq, expandPerm_apply_succAbove, mergeStepList_steps]
      have hne : σ ⟨r, hrm⟩ ≠ skipIdx hij := by
        intro heq
        have h' : (⟨r, hrm⟩ : Fin m) = k := by
          simpa [k] using congrArg σ.symm heq
        have : r = k.val := congrArg Fin.val h'
        omega
      rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]

lemma halfOpenStepSeg_expandPerm_lt {m : ℕ} (s : StepList (m + 1)) {i j : Fin (m + 1)}
    (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j))
    (σ : Equiv.Perm (Fin m)) (a : Fin m) (ha : a.val < (σ.symm (skipIdx hij)).val) :
    s.halfOpenStepSeg (expandPerm hij σ) a.castSucc =
      (mergeStepList s i j hij hsame).halfOpenStepSeg σ a := by
  simp only [StepList.halfOpenStepSeg, Fin.val_castSucc]
  rw [waypoint_expandPerm_le s hij hsame σ a.val ha.le,
    waypoint_expandPerm_le s hij hsame σ (a.val + 1) ha]

lemma halfOpenStepSeg_expandPerm_gt {m : ℕ} (s : StepList (m + 1)) {i j : Fin (m + 1)}
    (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j))
    (σ : Equiv.Perm (Fin m)) (a : Fin m) (ha : (σ.symm (skipIdx hij)).val < a.val) :
    s.halfOpenStepSeg (expandPerm hij σ) a.succ =
      (mergeStepList s i j hij hsame).halfOpenStepSeg σ a := by
  simp only [StepList.halfOpenStepSeg, Fin.val_succ]
  rw [waypoint_expandPerm_gt s hij hsame σ a.val ha a.isLt.le,
    waypoint_expandPerm_gt s hij hsame σ (a.val + 1) (by omega) a.isLt]

lemma halfOpenStepSeg_expandPerm_split {m : ℕ} (s : StepList (m + 1)) {i j : Fin (m + 1)}
    (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j))
    (σ : Equiv.Perm (Fin m)) :
    let k := σ.symm (skipIdx hij)
    s.halfOpenStepSeg (expandPerm hij σ) k.castSucc ∪
        s.halfOpenStepSeg (expandPerm hij σ) k.succ =
      (mergeStepList s i j hij hsame).halfOpenStepSeg σ k ∧
    Disjoint (s.halfOpenStepSeg (expandPerm hij σ) k.castSucc)
      (s.halfOpenStepSeg (expandPerm hij σ) k.succ) := by
  set k : Fin m := σ.symm (skipIdx hij)
  set p : Plane := (mergeStepList s i j hij hsame).waypoint σ k.val
  have hw0 : s.waypoint (expandPerm hij σ) k.val = p :=
    waypoint_expandPerm_le s hij hsame σ k.val le_rfl
  have hw1 : s.waypoint (expandPerm hij σ) (k.val + 1) = p + s.steps i := by
    have hws := s.waypoint_succ (expandPerm hij σ) k.castSucc
    simp only [Fin.val_castSucc] at hws
    rw [hws, hw0, expandPerm_apply_castSucc]
  have hw2 : s.waypoint (expandPerm hij σ) (k.val + 2) = p + (s.steps i + s.steps j) := by
    have hws := s.waypoint_succ (expandPerm hij σ) k.succ
    simp only [Fin.val_succ] at hws
    rw [show k.val + 2 = k.val + 1 + 1 by omega, hws, hw1, expandPerm_apply_succ, add_assoc]
  have hwm : (mergeStepList s i j hij hsame).waypoint σ (k.val + 1) =
      p + (s.steps i + s.steps j) := by
    rw [(mergeStepList s i j hij hsame).waypoint_succ σ k, mergeStepList_steps]
    have hσk : σ k = skipIdx hij := by simp [k]
    rw [ite_eq_left_iff.mpr (fun h => (h hσk).elim)]
  simp only [StepList.halfOpenStepSeg, Fin.val_castSucc, Fin.val_succ, hw0, hw1, hw2, hwm]
  exact ⟨halfOpenSeg_union_samePosRay p hsame,
    halfOpenSeg_disjoint_samePosRay p (s.nonzero i) hsame⟩

/-- **Key Geometric Equivalence**: expanding a merged same-ray step preserves walk simplicity
identically. -/
theorem isSimpleWalk_expandPerm_iff {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    {i j : Fin (m + 1)} (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j))
    (σ : Equiv.Perm (Fin m)) :
    s.IsSimpleWalk (expandPerm hij σ) ↔
      (mergeStepList s i j hij hsame).IsSimpleWalk σ := by
  set k : Fin m := σ.symm (skipIdx hij)
  set s' : StepList m := mergeStepList s i j hij hsame
  set π : Equiv.Perm (Fin (m + 1)) := expandPerm hij σ
  have hsplit := halfOpenStepSeg_expandPerm_split s hij hsame σ
  dsimp only at hsplit
  rw [s.isSimpleWalk_iff_pairwise_disjoint_halfOpen (Nat.succ_pos m) π,
    s'.isSimpleWalk_iff_pairwise_disjoint_halfOpen hm σ]
  constructor
  · intro hdisj a b hab
    change Disjoint (s'.halfOpenStepSeg σ a) (s'.halfOpenStepSeg σ b)
    have hseg : ∀ c : Fin m,
        (c = k → s'.halfOpenStepSeg σ c =
          s.halfOpenStepSeg π k.castSucc ∪ s.halfOpenStepSeg π k.succ) ∧
        (c.val < k.val → s'.halfOpenStepSeg σ c = s.halfOpenStepSeg π c.castSucc) ∧
        (k.val < c.val → s'.halfOpenStepSeg σ c = s.halfOpenStepSeg π c.succ) := fun c =>
      ⟨fun hc => by subst hc; exact hsplit.1.symm,
       fun hc => (halfOpenStepSeg_expandPerm_lt s hij hsame σ c hc).symm,
       fun hc => (halfOpenStepSeg_expandPerm_gt s hij hsame σ c hc).symm⟩
    rcases lt_trichotomy a.val k.val with ha | ha | ha <;>
    rcases lt_trichotomy b.val k.val with hb | hb | hb
    · rw [(hseg a).2.1 ha, (hseg b).2.1 hb]
      exact hdisj (fun h => hab (Fin.castSucc_inj.mp h))
    · have hbk : b = k := Fin.ext hb
      rw [(hseg a).2.1 ha, (hseg b).1 hbk, Set.disjoint_union_right]
      exact ⟨hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega),
             hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega)⟩
    · rw [(hseg a).2.1 ha, (hseg b).2.2 hb]
      exact hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega)
    · have hak : a = k := Fin.ext ha
      rw [(hseg a).1 hak, (hseg b).2.1 hb, Set.disjoint_union_left]
      exact ⟨hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega),
             hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega)⟩
    · exact (hab (Fin.ext (ha.trans hb.symm))).elim
    · have hak : a = k := Fin.ext ha
      rw [(hseg a).1 hak, (hseg b).2.2 hb, Set.disjoint_union_left]
      exact ⟨hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega),
             hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega)⟩
    · rw [(hseg a).2.2 ha, (hseg b).2.1 hb]
      exact hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega)
    · have hbk : b = k := Fin.ext hb
      rw [(hseg a).2.2 ha, (hseg b).1 hbk, Set.disjoint_union_right]
      exact ⟨hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega),
             hdisj (by intro h; have := congrArg Fin.val h; simp at this; omega)⟩
    · rw [(hseg a).2.2 ha, (hseg b).2.2 hb]
      exact hdisj (fun h => hab (Fin.succ_inj.mp h))
  · intro hdisj r₁ r₂ hr
    change Disjoint (s.halfOpenStepSeg π r₁) (s.halfOpenStepSeg π r₂)
    let parent : Fin (m + 1) → Fin m := fun r =>
      if h1 : r.val < k.val then ⟨r.val, lt_trans h1 k.isLt⟩
      else if h2 : r.val ≤ k.val + 1 then k
      else ⟨r.val - 1, by omega⟩
    have hsub : ∀ r : Fin (m + 1), s.halfOpenStepSeg π r ⊆ s'.halfOpenStepSeg σ (parent r) := by
      intro r
      dsimp only [parent]
      split_ifs with h1 h2
      · have hEq : (⟨r.val, lt_trans h1 k.isLt⟩ : Fin m).castSucc = r := Fin.ext rfl
        have hseg := halfOpenStepSeg_expandPerm_lt s hij hsame σ ⟨r.val, lt_trans h1 k.isLt⟩ h1
        rw [hEq] at hseg
        exact hseg.le
      · by_cases heq : r.val = k.val
        · have hrk : r = k.castSucc := Fin.ext heq
          rw [hrk, ← hsplit.1]; exact Set.subset_union_left
        · have hrk : r = k.succ := Fin.ext (by simp; omega)
          rw [hrk, ← hsplit.1]; exact Set.subset_union_right
      · have hgt : k.val < r.val - 1 := by omega
        have hEq : (⟨r.val - 1, by omega⟩ : Fin m).succ = r := by ext; simp; omega
        have hseg := halfOpenStepSeg_expandPerm_gt s hij hsame σ ⟨r.val - 1, by omega⟩ hgt
        rw [hEq] at hseg
        exact hseg.le
    by_cases hp : parent r₁ = parent r₂
    · have hpair : (r₁ = k.castSucc ∧ r₂ = k.succ) ∨ (r₁ = k.succ ∧ r₂ = k.castSucc) := by
        have hpval : ∀ r : Fin (m + 1), (parent r).val =
            if r.val < k.val then r.val else if r.val ≤ k.val + 1 then k.val else r.val - 1 :=
          fun r => by dsimp only [parent]; split_ifs <;> rfl
        have hval : (parent r₁).val = (parent r₂).val := congrArg Fin.val hp
        rw [hpval, hpval] at hval
        split_ifs at hval with h1 h2 h3 h4
        · exact (hr (Fin.ext hval)).elim
        · omega
        · omega
        · omega
        · have hne : r₁.val ≠ r₂.val := fun h => hr (Fin.ext h)
          by_cases heq1 : r₁.val = k.val
          · left; exact ⟨Fin.ext heq1, Fin.ext (by simp; omega)⟩
          · right; exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
        · omega
        · omega
        · omega
        · exact (hr (Fin.ext (by omega))).elim
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsplit.2
      · exact hsplit.2.symm
    · exact Disjoint.mono (hsub r₁) (hsub r₂) (hdisj hp)

/-! ### Exact counting identity and `treatProb` inductive reduction -/


open Classical in
/-- Number of cyclic positions `k : Fin n` where `π k` and `π (k + 1)` lie on the same
positive ray. -/
noncomputable def adjSameRayCount {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun k : Fin n =>
    SamePosRay (s.steps (π k)) (s.steps (π (cyclicShift n k)))).card

open Classical in
/-- Ordered pairs `(i, j)` of distinct indices pointing along the same positive ray. -/
noncomputable def orderedSameRayPairs {n : ℕ} (s : StepList n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ SamePosRay (s.steps p.1) (s.steps p.2)

open Classical in
/-- Number of simple permutations of `s`. -/
noncomputable def simpleCount {n : ℕ} (s : StepList n) : ℕ :=
  (Finset.univ.filter s.IsSimpleWalk).card

open Classical in
lemma simpleCount_eq_natCard {n : ℕ} (s : StepList n) :
    simpleCount s = Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} := by
  unfold simpleCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
lemma card_simple_adjAt_eq {m : ℕ} (s : StepList (m + 1)) (i j : Fin (m + 1))
    (k₁ k₂ : Fin (m + 1)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      s.IsSimpleWalk π ∧ π k₁ = i ∧ π (cyclicShift (m + 1) k₁) = j).card =
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      s.IsSimpleWalk π ∧ π k₂ = i ∧ π (cyclicShift (m + 1) k₂) = j).card := by
  have hstep : ∀ k : Fin (m + 1),
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s.IsSimpleWalk π ∧ π k = i ∧ π (cyclicShift (m + 1) k) = j).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s.IsSimpleWalk π ∧ π (cyclicShift (m + 1) k) = i ∧
          π (cyclicShift (m + 1) (cyclicShift (m + 1) k)) = j).card := by
    intro k
    refine Finset.card_bij (fun π _ => π * (cyclicShift (m + 1))⁻¹) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hsimp : s.IsSimpleWalk (π * (cyclicShift (m + 1))⁻¹) :=
        (s.isSimpleWalk_comp_cyclicShift (π * (cyclicShift (m + 1))⁻¹)).mp
          (by simpa [mul_assoc] using hπ.1)
      refine ⟨hsimp, ?_, ?_⟩
      · change π ((cyclicShift (m + 1)).symm (cyclicShift (m + 1) k)) = i
        rw [Equiv.symm_apply_apply]; exact hπ.2.1
      · change π ((cyclicShift (m + 1)).symm (cyclicShift (m + 1) (cyclicShift (m + 1) k))) = j
        rw [Equiv.symm_apply_apply]; exact hπ.2.2
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro π hπ
      refine ⟨π * cyclicShift (m + 1), ?_, by simp [mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact ⟨(s.isSimpleWalk_comp_cyclicShift π).mpr hπ.1, hπ.2.1, hπ.2.2⟩
  have hiter : ∀ (d : ℕ) (k : Fin (m + 1)),
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s.IsSimpleWalk π ∧ π k = i ∧ π (cyclicShift (m + 1) k) = j).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s.IsSimpleWalk π ∧ π ((cyclicShift (m + 1) ^ d) k) = i ∧
          π (cyclicShift (m + 1) ((cyclicShift (m + 1) ^ d) k)) = j).card := by
    intro d
    induction d with
    | zero => intro k; simp
    | succ d ih =>
      intro k
      rw [ih k, hstep ((cyclicShift (m + 1) ^ d) k)]
      simp only [pow_succ', Equiv.Perm.mul_apply]
  have hpow : ∀ (d : ℕ) (k : Fin (m + 1)),
      (cyclicShift (m + 1) ^ d) k = k + Fin.ofNat (m + 1) d := by
    intro d
    induction d with
    | zero => intro k; simp
    | succ d ih =>
      intro k
      rw [pow_succ', Equiv.Perm.mul_apply, ih k, cyclicShift_apply]
      ext
      simp [Fin.val_add, Nat.add_assoc]
  have hd : ((cyclicShift (m + 1) ^ (k₂ - k₁).val) k₁) = k₂ := by
    rw [hpow]
    ext
    simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (k₂ - k₁).isLt]
    have h := Fin.val_add k₁ (k₂ - k₁)
    rw [add_sub_cancel] at h
    exact h.symm
  simpa [hd] using hiter (k₂ - k₁).val k₁

open Classical in
/-- **Per-Pair Exact Adjacent-Split Identity**: for any ordered same-ray pair `(i, j)` in
`s : StepList (m + 1)` (`m ≥ 1`),
`m * #{(π, k) | π simple, π k = i, π (k + 1) = j} = (m + 1) * |S(s_{ij})|`. -/
theorem mul_card_simple_adjPair_eq {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    {i j : Fin (m + 1)} (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j)) :
    m * (Finset.univ.filter fun p : Equiv.Perm (Fin (m + 1)) × Fin (m + 1) =>
      s.IsSimpleWalk p.1 ∧ p.1 p.2 = i ∧ p.1 (cyclicShift (m + 1) p.2) = j).card =
    (m + 1) * simpleCount (mergeStepList s i j hij hsame) := by
  let fiberCard (k : Fin (m + 1)) : ℕ :=
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      s.IsSimpleWalk π ∧ π k = i ∧ π (cyclicShift (m + 1) k) = j).card
  set c : ℕ := fiberCard 0
  have hfiber : ∀ k : Fin (m + 1), fiberCard k = c := fun k =>
    card_simple_adjAt_eq s i j k 0
  have htotal : (Finset.univ.filter fun p : Equiv.Perm (Fin (m + 1)) × Fin (m + 1) =>
      s.IsSimpleWalk p.1 ∧ p.1 p.2 = i ∧ p.1 (cyclicShift (m + 1) p.2) = j).card = (m + 1) * c := by
    have hsum : (Finset.univ.filter fun p : Equiv.Perm (Fin (m + 1)) × Fin (m + 1) =>
        s.IsSimpleWalk p.1 ∧ p.1 p.2 = i ∧ p.1 (cyclicShift (m + 1) p.2) = j).card =
      ∑ k : Fin (m + 1), fiberCard k := by
      dsimp only [fiberCard]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨k, π⟩ h
        refine ⟨(π, k), ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h ⊢
        exact h
    rw [hsum]
    simp_rw [hfiber]
    simp
  have hnonwrap : simpleCount (mergeStepList s i j hij hsame) = m * c := by
    unfold simpleCount
    have hcast : ∀ k : Fin m, cyclicShift (m + 1) k.castSucc = k.succ := fun k => by
      ext
      rw [cyclicShift_apply, Fin.val_add_one_of_lt (show k.castSucc < Fin.last m from k.isLt)]
      rfl
    have hsum : m * c = ∑ k : Fin m, (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s.IsSimpleWalk π ∧ π k.castSucc = i ∧ π k.succ = j).card := by
      have h' : ∀ k : Fin m, (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
          s.IsSimpleWalk π ∧ π k.castSucc = i ∧ π k.succ = j).card = c := fun k => by
        rw [← hcast k]
        exact hfiber k.castSucc
      simp_rw [h']
      simp
    rw [hsum, ← Finset.card_sigma]
    refine Finset.card_bij (fun σ _ => ⟨σ.symm (skipIdx hij), expandPerm hij σ⟩) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨(isSimpleWalk_expandPerm_iff hm s hij hsame σ).mpr hσ,
        expandPerm_apply_castSucc hij σ, expandPerm_apply_succ hij σ⟩
    · intro σ₁ _ σ₂ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact expandPerm_injective hij h.2
    · intro ⟨k, π⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h
      obtain ⟨σ, rfl⟩ := exists_expandPerm_of_adj hij π k h.2.1 h.2.2
      have hk : σ.symm (skipIdx hij) = k := by
        have h1 := expandPerm_apply_succ hij σ
        exact Fin.succ_inj.mp ((expandPerm hij σ).injective (h1.trans h.2.2.symm))
      refine ⟨σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isSimpleWalk_expandPerm_iff hm s hij hsame σ).mp h.1
      · simp [hk]
  rw [htotal, hnonwrap]
  ring

open Classical in
/-- **Universal Exact Adjacent-Split Identity**: for every admissible `s : StepList (m + 1)`
with `m ≥ 1`,
$$m \sum_{\pi \in S(s)} A(\pi) = (m + 1) \sum_{(i, j)\text{ same-ray}} |S(s_{ij})|.$$ -/
theorem mul_sum_adjSameRayCount_eq {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) :
    m * ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjSameRayCount s π =
    (m + 1) * ∑ p ∈ (orderedSameRayPairs s).attach,
      simpleCount (mergeStepList s p.val.1 p.val.2 (by
        have hp := p.property
        simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.1) (by
        have hp := p.property
        simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.2)) := by
  have hLHS : ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjSameRayCount s π =
      ∑ p ∈ orderedSameRayPairs s,
        (Finset.univ.filter fun q : Equiv.Perm (Fin (m + 1)) × Fin (m + 1) =>
          s.IsSimpleWalk q.1 ∧ q.1 q.2 = p.1 ∧ q.1 (cyclicShift (m + 1) q.2) = p.2).card := by
    have h1 : ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjSameRayCount s π =
        (Finset.univ.filter fun q : Equiv.Perm (Fin (m + 1)) × Fin (m + 1) =>
          s.IsSimpleWalk q.1 ∧
            SamePosRay (s.steps (q.1 q.2)) (s.steps (q.1 (cyclicShift (m + 1) q.2)))).card := by
      unfold adjSameRayCount
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun ⟨π, k⟩ _ => (π, k)) ?_ ?_ ?_
      · intro ⟨π, k⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact h
      · intro ⟨π₁, k₁⟩ _ ⟨π₂, k₂⟩ _ h
        cases h; rfl
      · intro ⟨π, k⟩ h
        refine ⟨⟨π, k⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact h
    rw [h1, ← Finset.card_sigma]
    refine Finset.card_bij (fun q _ => ⟨(q.1 q.2, q.1 (cyclicShift (m + 1) q.2)), q⟩) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [Finset.mem_sigma, Finset.mem_filter]
      have hne : q.2 ≠ cyclicShift (m + 1) q.2 := by
        intro heq
        have hval := congrArg Fin.val heq
        rw [cyclicShift_apply] at hval
        by_cases hlast : q.2 = Fin.last m
        · rw [hlast] at hval
          have h0 : (Fin.last m + (1 : Fin (m + 1))).val = 0 := by
            rw [Fin.val_add]; simp [Nat.mod_self]
          rw [h0, Fin.val_last] at hval; omega
        · have hlt : q.2 < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hlast
          rw [Fin.val_add_one_of_lt hlt] at hval; omega
      refine ⟨?_, Finset.mem_univ _, hq.1, rfl, rfl⟩
      simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun heq => hne (q.1.injective heq), hq.2⟩
    · intro q₁ _ q₂ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact h.2
    · intro ⟨p, q⟩ h
      simp only [Finset.mem_sigma, orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ,
        true_and] at h
      refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h.2.1, h.2.2.1 ▸ h.2.2.2 ▸ h.1.2⟩
      · refine Sigma.ext ?_ (heq_of_eq rfl)
        exact Prod.ext h.2.2.1 h.2.2.2
  rw [hLHS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach (s := orderedSameRayPairs s)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := p.property
  simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact mul_card_simple_adjPair_eq hm s hp.1 hp.2

open Classical in
open Classical in
/-- **Inductive `treatProb` Reduction**: if `m ≥ 2`, `s` has at least one same-ray pair,
every same-ray merge `s_{ij}` satisfies `treatProb ≤ 2 / (m - 1)`, and the average number
of adjacent same-ray steps over simple walks is at least `|orderedSameRayPairs s| / (m - 1)`
(i.e. `2P / (n - 2)`), then `s.treatProb ≤ 2 / m` (i.e. `2 / (n - 1)`). -/
theorem treatProb_le_of_sum_adjSameRay {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 1))
    (hP : 0 < (orderedSameRayPairs s).card)
    (hIH : ∀ (i j : Fin (m + 1)) (hij : i ≠ j) (hsame : SamePosRay (s.steps i) (s.steps j)),
      (mergeStepList s i j hij hsame).treatProb ≤ 2 / ((m : ℝ) - 1))
    (hExp :
      ((orderedSameRayPairs s).card : ℝ) * (simpleCount s : ℝ) ≤
        ((m : ℝ) - 1) *
          ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjSameRayCount s π : ℕ) : ℝ)) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_fac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  have hm1_fac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  have hid := mul_sum_adjSameRayCount_eq (by omega : 0 < m) s
  have hidR :
      (m : ℝ) * ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjSameRayCount s π : ℕ) : ℝ) =
      ((m : ℝ) + 1) * ∑ p ∈ (orderedSameRayPairs s).attach,
        (simpleCount (mergeStepList s p.val.1 p.val.2 (by
          have hp := p.property
          simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.1) (by
          have hp := p.property
          simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.2)) : ℝ) := by
    exact_mod_cast hid
  have hIH_sum :
      ∑ p ∈ (orderedSameRayPairs s).attach,
        (simpleCount (mergeStepList s p.val.1 p.val.2 (by
          have hp := p.property
          simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.1) (by
          have hp := p.property
          simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.2)) : ℝ) ≤
      ((orderedSameRayPairs s).card : ℝ) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)) := by
    calc
      _ ≤ ∑ _p ∈ (orderedSameRayPairs s).attach,
          (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hp := p.property
        simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have htp := hIH p.val.1 p.val.2 hp.1 hp.2
        unfold StepList.treatProb at htp
        rw [div_le_iff₀ hm_fac_pos] at htp
        rwa [simpleCount_eq_natCard]
      _ = ((orderedSameRayPairs s).card : ℝ) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)) := by
        simp
  have hfac : ((m : ℝ) + 1) * (Nat.factorial m : ℝ) = (Nat.factorial (m + 1) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hbound :
      (m : ℝ) * ((orderedSameRayPairs s).card : ℝ) * (simpleCount s : ℝ) ≤
        ((orderedSameRayPairs s).card : ℝ) * (2 * (Nat.factorial (m + 1) : ℝ)) := by
    have h1 : (m : ℝ) * (((orderedSameRayPairs s).card : ℝ) * (simpleCount s : ℝ)) ≤
        (m : ℝ) * (((m : ℝ) - 1) *
          ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjSameRayCount s π : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hExp hm_pos.le
    have h2 : (m : ℝ) * (((m : ℝ) - 1) *
        ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjSameRayCount s π : ℕ) : ℝ)) =
        ((m : ℝ) - 1) *
          ((m : ℝ) * ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjSameRayCount s π : ℕ) : ℝ)) := by
      ring
    rw [h2, hidR] at h1
    have h3 : ((m : ℝ) - 1) * (((m : ℝ) + 1) * ∑ p ∈ (orderedSameRayPairs s).attach,
        (simpleCount (mergeStepList s p.val.1 p.val.2 _ _) : ℝ)) ≤
        ((m : ℝ) - 1) * (((m : ℝ) + 1) *
          (((orderedSameRayPairs s).card : ℝ) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIH_sum (by linarith)) hm1_pos.le
    have h4 : ((m : ℝ) - 1) * (((m : ℝ) + 1) *
        (((orderedSameRayPairs s).card : ℝ) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)))) =
        ((orderedSameRayPairs s).card : ℝ) * (2 * (Nat.factorial (m + 1) : ℝ)) := by
      rw [← hfac]
      field_simp [hm1_pos.ne']
    linarith
  have hP_pos : (0 : ℝ) < ((orderedSameRayPairs s).card : ℝ) := Nat.cast_pos.mpr hP
  have hsimple : (m : ℝ) * (simpleCount s : ℝ) ≤ 2 * (Nat.factorial (m + 1) : ℝ) := by
    nlinarith
  unfold StepList.treatProb
  rw [div_le_div_iff₀ hm1_fac_pos hm_pos, ← simpleCount_eq_natCard]
  linarith


/-! ### Subset-of-Pairs Exact Adjacent-Split Identity (Single-Ray & Single-Step Reductions) -/

open Classical in
/-- Number of cyclic positions `k : Fin n` where `(π k, π (k + 1)) ∈ E`. -/
noncomputable def adjPairSubsetCount {n : ℕ} (E : Finset (Fin n × Fin n))
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun k : Fin n => (π k, π (cyclicShift n k)) ∈ E).card

open Classical in
/-- **Subset Exact Adjacent-Split Identity**: for any subset `E ⊆ orderedSameRayPairs s`
(such as all ordered pairs on a single ray, or all ordered same-ray pairs incident to a
single smallest step `x_min`),
$$m \sum_{\pi \in S(s)} |\{k \mid (\pi k, \pi(k+1)) \in E\}|
  = (m + 1) \sum_{(i, j) \in E} |S(s_{ij})|.$$ -/
theorem mul_sum_adjPairSubsetCount_eq {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (E : Finset (Fin (m + 1) × Fin (m + 1))) (hE : E ⊆ orderedSameRayPairs s) :
    m * ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjPairSubsetCount E π =
    (m + 1) * ∑ p ∈ E.attach,
      simpleCount (mergeStepList s p.val.1 p.val.2 (by
        have hp := hE p.property
        simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.1) (by
        have hp := hE p.property
        simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.2)) := by
  have hLHS : ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjPairSubsetCount E π =
      ∑ p ∈ E,
        (Finset.univ.filter fun q : Equiv.Perm (Fin (m + 1)) × Fin (m + 1) =>
          s.IsSimpleWalk q.1 ∧ q.1 q.2 = p.1 ∧ q.1 (cyclicShift (m + 1) q.2) = p.2).card := by
    have h1 : ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjPairSubsetCount E π =
        (Finset.univ.filter fun q : Equiv.Perm (Fin (m + 1)) × Fin (m + 1) =>
          s.IsSimpleWalk q.1 ∧ (q.1 q.2, q.1 (cyclicShift (m + 1) q.2)) ∈ E).card := by
      simp_rw [adjPairSubsetCount]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun ⟨π, k⟩ _ => (π, k)) ?_ ?_ ?_
      · intro ⟨π, k⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact h
      · intro ⟨π₁, k₁⟩ _ ⟨π₂, k₂⟩ _ h
        cases h; rfl
      · intro ⟨π, k⟩ h
        refine ⟨⟨π, k⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact h
    rw [h1, ← Finset.card_sigma]
    refine Finset.card_bij (fun q _ => ⟨(q.1 q.2, q.1 (cyclicShift (m + 1) q.2)), q⟩) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq.2, hq.1, trivial⟩
    · intro q₁ _ q₂ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact h.2
    · intro ⟨p, q⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
      refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h.2.1, h.2.2.1 ▸ h.2.2.2 ▸ h.1⟩
      · refine Sigma.ext ?_ (heq_of_eq rfl)
        exact Prod.ext h.2.2.1 h.2.2.2
  rw [hLHS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach (s := E)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := hE p.property
  simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact mul_card_simple_adjPair_eq hm s hp.1 hp.2

open Classical in
/-- **Subset Inductive `treatProb` Reduction** (specializing immediately to a single ray `k*`
or a single step `x_min` paired with its same-ray siblings): if `m ≥ 2`, `E` is a nonempty
subset of `orderedSameRayPairs s`, every `(i, j) ∈ E` satisfies
`(mergeStepList s i j ...).treatProb ≤ 2 / (m - 1)`, and
`E.card * simpleCount s ≤ (m - 1) * ∑_{π simple} adjPairSubsetCount E π`, then
`s.treatProb ≤ 2 / m`. -/
theorem treatProb_le_of_sum_adjPairSubset {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 1))
    (E : Finset (Fin (m + 1) × Fin (m + 1))) (hE : E ⊆ orderedSameRayPairs s)
    (hE_pos : 0 < E.card)
    (hIH : ∀ p ∈ E, ∀ (hij : p.1 ≠ p.2) (hsame : SamePosRay (s.steps p.1) (s.steps p.2)),
      (mergeStepList s p.1 p.2 hij hsame).treatProb ≤ 2 / ((m : ℝ) - 1))
    (hExp :
      (E.card : ℝ) * (simpleCount s : ℝ) ≤
        ((m : ℝ) - 1) *
          ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjPairSubsetCount E π : ℕ) : ℝ)) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_fac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  have hm1_fac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  have hid := mul_sum_adjPairSubsetCount_eq (by omega : 0 < m) s E hE
  have hidR :
      (m : ℝ) * ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjPairSubsetCount E π : ℕ) : ℝ) =
      ((m : ℝ) + 1) * ∑ p ∈ E.attach,
        (simpleCount (mergeStepList s p.val.1 p.val.2 (by
          have hp := hE p.property
          simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.1) (by
          have hp := hE p.property
          simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.2)) : ℝ) := by
    exact_mod_cast hid
  have hIH_sum :
      ∑ p ∈ E.attach,
        (simpleCount (mergeStepList s p.val.1 p.val.2 (by
          have hp := hE p.property
          simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.1) (by
          have hp := hE p.property
          simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.2)) : ℝ) ≤
      (E.card : ℝ) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)) := by
    calc
      _ ≤ ∑ _p ∈ E.attach, (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hp := hE p.property
        simp only [orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have htp := hIH p.val p.property hp.1 hp.2
        unfold StepList.treatProb at htp
        rw [div_le_iff₀ hm_fac_pos] at htp
        rwa [simpleCount_eq_natCard]
      _ = (E.card : ℝ) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)) := by simp
  have hfac : ((m : ℝ) + 1) * (Nat.factorial m : ℝ) = (Nat.factorial (m + 1) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hbound :
      (m : ℝ) * (E.card : ℝ) * (simpleCount s : ℝ) ≤
        (E.card : ℝ) * (2 * (Nat.factorial (m + 1) : ℝ)) := by
    have h1 : (m : ℝ) * ((E.card : ℝ) * (simpleCount s : ℝ)) ≤
        (m : ℝ) * (((m : ℝ) - 1) *
          ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjPairSubsetCount E π : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hExp hm_pos.le
    have h2 : (m : ℝ) * (((m : ℝ) - 1) *
        ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk, adjPairSubsetCount E π : ℕ) : ℝ)) =
        ((m : ℝ) - 1) *
          ((m : ℝ) * ((∑ π ∈ Finset.univ.filter s.IsSimpleWalk,
            adjPairSubsetCount E π : ℕ) : ℝ)) := by
      ring
    rw [h2, hidR] at h1
    have h3 : ((m : ℝ) - 1) * (((m : ℝ) + 1) * ∑ p ∈ E.attach,
        (simpleCount (mergeStepList s p.val.1 p.val.2 _ _) : ℝ)) ≤
        ((m : ℝ) - 1) * (((m : ℝ) + 1) *
          ((E.card : ℝ) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIH_sum (by linarith)) hm1_pos.le
    have h4 : ((m : ℝ) - 1) * (((m : ℝ) + 1) *
        ((E.card : ℝ) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)))) =
        (E.card : ℝ) * (2 * (Nat.factorial (m + 1) : ℝ)) := by
      rw [← hfac]
      field_simp [ne_of_gt hm1_pos]
    linarith
  have hE_posR : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_pos
  have hsimple : (m : ℝ) * (simpleCount s : ℝ) ≤ 2 * (Nat.factorial (m + 1) : ℝ) := by
    nlinarith
  unfold StepList.treatProb
  rw [div_le_div_iff₀ hm1_fac_pos hm_pos, ← simpleCount_eq_natCard]
  linarith

end ThreeRay

end Rwd
