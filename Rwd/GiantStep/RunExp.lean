/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.GiantStep.CaseA

/-!
# Cyclic `A`-Run Lengths and Truncated-Run Expectation `H_all`

Defines the cyclic `A`-run length `acRunAfterC hd σ k` immediately following a `C`-step at `k` in
`σ : Equiv.Perm (Fin (m + d))`, proves shift-invariance of `H_all hd σ L`, and establishes the
exact expectation lower bound `sum_H_all_lower` via bijection with `WeakComp d m`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepRunExp

open GiantStepCombinatorics GiantStepCaseA

/-- Existence of a next `C`-step cyclically after `k` in `σ`. -/
lemma exists_nextC {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) (k : Fin (m + d)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∃ t : ℕ, m ≤ (σ (k + 1 + Fin.ofNat (m + d) t)).val := by
  have : NeZero (m + d) := ⟨by omega⟩
  obtain ⟨k', hk'⟩ := acCPosSet_nonempty hd σ
  refine ⟨(k' - (k + 1)).val, ?_⟩
  have hof : Fin.ofNat (m + d) (k' - (k + 1)).val = k' - (k + 1) := by ext; simp
  rw [hof, add_sub_cancel]
  exact (Finset.mem_filter.mp hk').2

/-- Number of consecutive `A`-steps cyclically immediately after position `k` in `σ` before the
next `C`-step. -/
noncomputable def acRunAfterC {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (k : Fin (m + d)) : ℕ :=
  letI : NeZero (m + d) := ⟨by omega⟩
  Nat.find (exists_nextC hd σ k)

/-- Shift-invariance of `acRunAfterC`: `acRunAfterC (shiftAC r σ) k = acRunAfterC σ (k + r)`. -/
lemma acRunAfterC_shiftAC {m d : ℕ} (hd : 3 ≤ d) (r : Fin (m + d))
    (σ : Equiv.Perm (Fin (m + d))) (k : Fin (m + d)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    acRunAfterC hd (shiftAC hd r σ) k = acRunAfterC hd σ (k + r) := by
  have : NeZero (m + d) := ⟨by omega⟩
  unfold acRunAfterC
  have heq : ∀ t : ℕ,
      (shiftAC hd r σ (k + 1 + Fin.ofNat (m + d) t)).val =
        (σ (k + r + 1 + Fin.ofNat (m + d) t)).val := fun t => by
    simp only [shiftAC, Equiv.trans_apply, Equiv.coe_addRight]
    congr 2; abel
  simp_rw [heq]

/-- Bound on `acRunAfterC` when `σ` ends in a `C`-step. -/
lemma acRunAfterC_le_of_lastC {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (hlastC : m ≤ (σ ⟨m + d - 1, by omega⟩).val)
    (k : Fin (m + d)) (hk : k.val < m + d - 1) :
    k.val + 1 + acRunAfterC hd σ k ≤ m + d - 1 := by
  have : NeZero (m + d) := ⟨by omega⟩
  have h1val : (1 : Fin (m + d)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hle : acRunAfterC hd σ k ≤ m + d - 1 - (k.val + 1) := by
    unfold acRunAfterC
    refine Nat.find_min' (exists_nextC hd σ k) ?_
    have harg : k + 1 + Fin.ofNat (m + d) (m + d - 1 - (k.val + 1)) =
        ⟨m + d - 1, by omega⟩ := by
      ext
      simp only [Fin.val_add, h1val, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < m + d),
        Nat.mod_eq_of_lt (by omega : m + d - 1 - (k.val + 1) < m + d),
        show k.val + 1 + (m + d - 1 - (k.val + 1)) = m + d - 1 by omega,
        Nat.mod_eq_of_lt (by omega : m + d - 1 < m + d)]
    rwa [harg]
  omega

/-- For an internal `C`-step `k` (`k.val < m + d - 1`) in a `C`-ending permutation `σ`,
the run `acRunAfterC hd σ k` consists entirely of `A`-steps and ends at a `C`-step. -/
lemma acRunAfterC_internal_spec {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (hlastC : m ≤ (σ ⟨m + d - 1, by omega⟩).val)
    (k : Fin (m + d)) (hk : k.val < m + d - 1) :
    (∀ (r : ℕ) (_ : r < acRunAfterC hd σ k),
      (σ ⟨k.val + 1 + r, by have := acRunAfterC_le_of_lastC hd σ hlastC k hk; omega⟩).val < m) ∧
    m ≤ (σ ⟨k.val + 1 + acRunAfterC hd σ k,
      by have := acRunAfterC_le_of_lastC hd σ hlastC k hk; omega⟩).val := by
  have : NeZero (m + d) := ⟨by omega⟩
  have h1val : (1 : Fin (m + d)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hle := acRunAfterC_le_of_lastC hd σ hlastC k hk
  refine ⟨?_, ?_⟩
  · intro r hr
    have hnot := Nat.find_min (exists_nextC hd σ k) hr
    have harg : k + 1 + Fin.ofNat (m + d) r = ⟨k.val + 1 + r, by omega⟩ := by
      ext
      simp only [Fin.val_add, h1val, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < m + d),
        Nat.mod_eq_of_lt (by omega : r < m + d),
        Nat.mod_eq_of_lt (by omega : k.val + 1 + r < m + d)]
    rw [harg] at hnot; omega
  · have hspec := Nat.find_spec (exists_nextC hd σ k)
    have harg : k + 1 + Fin.ofNat (m + d) (acRunAfterC hd σ k) =
        ⟨k.val + 1 + acRunAfterC hd σ k, by omega⟩ := by
      ext
      simp only [Fin.val_add, h1val, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < m + d),
        Nat.mod_eq_of_lt (by omega : acRunAfterC hd σ k < m + d),
        Nat.mod_eq_of_lt (by omega : k.val + 1 + acRunAfterC hd σ k < m + d)]
    change m ≤ (σ (k + 1 + Fin.ofNat (m + d) (acRunAfterC hd σ k))).val at hspec
    rwa [harg] at hspec
/-- Total truncated cyclic `A`-run sum `H_all σ L :=
   ∑_{k ∈ acCPosSet σ} min(acRunAfterC σ k, L)`. -/
noncomputable def H_all {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d))) (L : ℕ) : ℕ :=
  ∑ k ∈ acCPosSet σ, min (acRunAfterC hd σ k) L

/-- Shift-invariance of `H_all`: `H_all (shiftAC r σ) L = H_all σ L`. -/
lemma H_all_shiftAC {m d : ℕ} (hd : 3 ≤ d) (r : Fin (m + d))
    (σ : Equiv.Perm (Fin (m + d))) (L : ℕ) :
    H_all hd (shiftAC hd r σ) L = H_all hd σ L := by
  have : NeZero (m + d) := ⟨by omega⟩
  unfold H_all
  refine Finset.sum_bij (fun k _ => k + r)
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun k hk => ⟨k - r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := (Finset.mem_filter.mp hk).2
      simpa [shiftAC] using h⟩, sub_add_cancel k r⟩)
    (fun k _ => by rw [acRunAfterC_shiftAC hd r σ k])

/-! ### Bijection Between `C`-Ending Permutations and `WeakComp d m` -/

/-- Inclusive prefix sum `∑_{j ≤ i} a j` for `a : WeakComp d m`. -/
private def acGapSum {d m : ℕ} (a : WeakComp d m) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val ≤ i), a.val j

private lemma acGapSum_mono {d m : ℕ} (a : WeakComp d m) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    acGapSum a i₁ ≤ acGapSum a i₂ :=
  Finset.sum_le_sum_of_subset fun _ hj => by
    have := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

private lemma acGapSum_le {d m : ℕ} (a : WeakComp d m) (i : ℕ) : acGapSum a i ≤ m := by
  calc acGapSum a i ≤ ∑ j : Fin d, a.val j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = m := a.sum_eq

private lemma acGapSum_last {d m : ℕ} (hd : 1 ≤ d) (a : WeakComp d m) :
    acGapSum a (d - 1) = m := by
  unfold acGapSum
  have hall : Finset.univ.filter (fun j : Fin d => j.val ≤ d - 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [hall, a.sum_eq]

private lemma acGapSum_succ {d m : ℕ} (a : WeakComp d m) (j : Fin d) :
    acGapSum a j.val =
      (∑ j' ∈ Finset.univ.filter (fun j' : Fin d => j'.val < j.val), a.val j') + a.val j := by
  unfold acGapSum
  have hfil : Finset.univ.filter (fun j' : Fin d => j'.val ≤ j.val) =
      insert j (Finset.univ.filter (fun j' : Fin d => j'.val < j.val)) := by
    ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_lt_or_eq, Fin.ext_iff]; tauto
  rw [hfil, Finset.sum_insert (by simp), add_comm]

/-- Which `C`-block `j : Fin d` contains the `i`-th `A`-step (`i : Fin m`). -/
private def acBlockOf {d m : ℕ} (hd : 1 ≤ d) (a : WeakComp d m) (i : Fin m) : Fin d :=
  (Finset.univ.filter fun j : Fin d => i.val < acGapSum a j.val).min'
    ⟨⟨d - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [acGapSum_last hd a]; exact i.isLt⟩⟩

private lemma lt_acGapSum_blockOf {d m : ℕ} (hd : 1 ≤ d) (a : WeakComp d m) (i : Fin m) :
    i.val < acGapSum a (acBlockOf hd a i).val := by
  unfold acBlockOf
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun j : Fin d => i.val < acGapSum a j.val) _)).2

private lemma acGapSum_lt_blockOf_le {d m : ℕ} (hd : 1 ≤ d) (a : WeakComp d m) (i : Fin m)
    {k : ℕ} (hk : k < (acBlockOf hd a i).val) : acGapSum a k ≤ i.val := by
  by_contra hlt; push Not at hlt
  have hmem : (⟨k, by omega⟩ : Fin d) ∈
      Finset.univ.filter (fun j : Fin d => i.val < acGapSum a j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  have hle := Finset.min'_le
    (Finset.univ.filter fun j : Fin d => i.val < acGapSum a j.val)
    (⟨k, by omega⟩ : Fin d) hmem
  change (acBlockOf hd a i).val ≤ k at hle
  omega

/-- Position in `Fin (m + d)` of the `j`-th `C`-step (`j : Fin d`): `j + acGapSum a j`.
Notice the last `C`-step (`j = d - 1`) sits at `(d - 1) + m = m + d - 1`! -/
private def posC {d m : ℕ} (a : WeakComp d m) (j : Fin d) : Fin (m + d) :=
  ⟨j.val + acGapSum a j.val, by have := acGapSum_le a j.val; have := j.isLt; omega⟩

/-- Position in `Fin (m + d)` of the `i`-th `A`-step (`i : Fin m`): `acBlockOf a i + i`. -/
private def posA {d m : ℕ} (hd : 1 ≤ d) (a : WeakComp d m) (i : Fin m) : Fin (m + d) :=
  ⟨(acBlockOf hd a i).val + i.val, by have := (acBlockOf hd a i).isLt; have := i.isLt; omega⟩

private lemma posC_ne_posA {d m : ℕ} (hd : 1 ≤ d) (a : WeakComp d m) (j : Fin d) (i : Fin m) :
    posC a j ≠ posA hd a i := by
  intro h
  have hv := congrArg Fin.val h; dsimp only [posC, posA] at hv
  by_cases hlt : j.val < (acBlockOf hd a i).val
  · have := acGapSum_lt_blockOf_le hd a i hlt; omega
  · push Not at hlt
    have := lt_acGapSum_blockOf hd a i
    have := acGapSum_mono a hlt
    omega

private noncomputable def acPosEquiv {d m : ℕ} (hd : 1 ≤ d) (a : WeakComp d m) :
    Fin d ⊕ Fin m ≃ Fin (m + d) :=
  Equiv.ofBijective (Sum.elim (posC a) (posA hd a))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x₁ x₂ h
      cases x₁ with
      | inl j₁ =>
        cases x₂ with
        | inl j₂ =>
          have hv := congrArg Fin.val h; dsimp only [Sum.elim, posC] at hv
          by_cases hlt : j₁.val < j₂.val
          · have := acGapSum_mono a (le_of_lt hlt); omega
          · by_cases hgt : j₂.val < j₁.val
            · have := acGapSum_mono a (le_of_lt hgt); omega
            · exact congrArg Sum.inl (Fin.ext (by omega))
        | inr i₂ => exact False.elim (posC_ne_posA hd a j₁ i₂ h)
      | inr i₁ =>
        cases x₂ with
        | inl j₂ => exact False.elim (posC_ne_posA hd a j₂ i₁ h.symm)
        | inr i₂ =>
          have hv := congrArg Fin.val h; dsimp only [Sum.elim, posA] at hv
          have hmono : ∀ u v : Fin m, u.val ≤ v.val →
              (acBlockOf hd a u).val ≤ (acBlockOf hd a v).val := fun u v huv =>
            Finset.min'_le _ (acBlockOf hd a v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := lt_acGapSum_blockOf hd a v; omega⟩)
          by_cases hlt : i₁.val < i₂.val
          · have := hmono i₁ i₂ (le_of_lt hlt); omega
          · by_cases hgt : i₂.val < i₁.val
            · have := hmono i₂ i₁ (le_of_lt hgt); omega
            · exact congrArg Sum.inr (Fin.ext (by omega)),
      by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩)

/-- Build a `C`-ending permutation `σ : Equiv.Perm (Fin (m + d))` from `(a, τC, τA)`. -/
private noncomputable def buildCEndPerm {m d : ℕ} (hd : 3 ≤ d)
    (x : WeakComp d m × Equiv.Perm (Fin d) × Equiv.Perm (Fin m)) :
    { σ : Equiv.Perm (Fin (m + d)) // m ≤ (σ ⟨m + d - 1, by omega⟩).val } :=
  let a := x.1
  let τC := x.2.1
  let τA := x.2.2
  let valFn : Fin d ⊕ Fin m → Fin (m + d) :=
    Sum.elim (fun j => ⟨m + (τC j).val, by omega⟩) (fun i => ⟨(τA i).val, by omega⟩)
  have hval_inj : Function.Injective valFn := by
    intro u v huv
    cases u <;> cases v
    · simp only [valFn, Sum.elim_inl] at huv
      exact congrArg Sum.inl (τC.injective (Fin.ext (by have := Fin.mk.inj huv; omega)))
    · simp only [valFn, Sum.elim_inl, Sum.elim_inr] at huv
      have := Fin.mk.inj huv; omega
    · simp only [valFn, Sum.elim_inl, Sum.elim_inr] at huv
      have := Fin.mk.inj huv; omega
    · simp only [valFn, Sum.elim_inr] at huv
      exact congrArg Sum.inr (τA.injective (Fin.ext (Fin.mk.inj huv)))
  let σ : Equiv.Perm (Fin (m + d)) :=
    (acPosEquiv (by omega) a).symm.trans
      (Equiv.ofBijective valFn ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hval_inj, by
        simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩))
  ⟨σ, by
    have hlast_pos : posC a ⟨d - 1, by omega⟩ = ⟨m + d - 1, by omega⟩ := by
      ext; dsimp only [posC]; rw [acGapSum_last (by omega) a]; omega
    have hsym : (acPosEquiv (by omega) a).symm ⟨m + d - 1, by omega⟩ =
        Sum.inl ⟨d - 1, by omega⟩ := by
      rw [Equiv.symm_apply_eq]; exact hlast_pos.symm
    dsimp only [σ, Equiv.trans_apply]
    rw [hsym]; dsimp only [Equiv.ofBijective_apply, valFn, Sum.elim_inl]; omega⟩

private lemma buildCEndPerm_posC {m d : ℕ} (hd : 3 ≤ d)
    (a : WeakComp d m) (τC : Equiv.Perm (Fin d)) (τA : Equiv.Perm (Fin m)) (j : Fin d) :
    (buildCEndPerm hd (a, τC, τA)).val (posC a j) = ⟨m + (τC j).val, by omega⟩ := by
  dsimp only [buildCEndPerm, Equiv.trans_apply]
  have hsym : (acPosEquiv (by omega) a).symm (posC a j) = Sum.inl j := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [hsym]; rfl

private lemma buildCEndPerm_posA {m d : ℕ} (hd : 3 ≤ d)
    (a : WeakComp d m) (τC : Equiv.Perm (Fin d)) (τA : Equiv.Perm (Fin m)) (i : Fin m) :
    (buildCEndPerm hd (a, τC, τA)).val (posA (by omega) a i) = ⟨(τA i).val, by omega⟩ := by
  dsimp only [buildCEndPerm, Equiv.trans_apply]
  have hsym : (acPosEquiv (by omega) a).symm (posA (by omega) a i) = Sum.inr i := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [hsym]; rfl

/-- On `σ = buildCEndPerm hd (a, τC, τA)`, the cyclic `A`-run after `posC a j` has length
`a.val ((j + 1) mod d)` — hence `H_all hd σ L = ∑ j : Fin d, min (a.val j) L`! -/
private lemma H_all_buildCEndPerm {m d : ℕ} (hd : 3 ≤ d)
    (a : WeakComp d m) (τC : Equiv.Perm (Fin d)) (τA : Equiv.Perm (Fin m)) (L : ℕ) :
    H_all hd (buildCEndPerm hd (a, τC, τA)).val L = ∑ j : Fin d, min (a.val j) L := by
  let σ := (buildCEndPerm hd (a, τC, τA)).val
  have : NeZero (m + d) := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have h1val : (1 : Fin (m + d)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  -- `acCPosSet σ` is the image of `posC a`
  have hC_iff : ∀ k : Fin (m + d), k ∈ acCPosSet σ ↔ ∃ j : Fin d, posC a j = k := fun k => by
    constructor
    · intro hk
      have hge := (Finset.mem_filter.mp hk).2
      rcases hq : (acPosEquiv (by omega) a).symm k with j | i
      · exact ⟨j, ((Equiv.symm_apply_eq (acPosEquiv (by omega) a)).mp hq).symm⟩
      · have hk_eq : posA (by omega) a i = k :=
          ((Equiv.symm_apply_eq (acPosEquiv (by omega) a)).mp hq).symm
        rw [← hk_eq, buildCEndPerm_posA] at hge; dsimp only at hge; omega
    · rintro ⟨j, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [buildCEndPerm_posC]; dsimp only; omega
  -- For `j : Fin d`, compute `acRunAfterC hd σ (posC a j) = a.val (j + 1)`
  have hrun : ∀ j : Fin d, acRunAfterC hd σ (posC a j) = a.val (j + 1) := by
    intro j
    have hnext_eq : posC a j + 1 + Fin.ofNat (m + d) (a.val (j + 1)) = posC a (j + 1) := by
      by_cases hj_last : j.val = d - 1
      · have hj1 : (j + 1 : Fin d) = ⟨0, by omega⟩ := by
          ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d), hj_last,
            show d - 1 + 1 = d by omega, Nat.mod_self]
        rw [hj1]
        have hpos_last : (posC a j).val = m + d - 1 := by
          dsimp only [posC]; rw [hj_last, acGapSum_last (by omega) a]; omega
        have hpos0 : (posC a ⟨0, by omega⟩).val = a.val ⟨0, by omega⟩ := by
          dsimp only [posC, acGapSum]
          have hfil : Finset.univ.filter (fun j' : Fin d => j'.val ≤ 0) = {⟨0, by omega⟩} := by
            ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hfil, Finset.sum_singleton, zero_add]
        have hle0 : a.val ⟨0, by omega⟩ ≤ m := by
          calc a.val ⟨0, by omega⟩ ≤ ∑ j : Fin d, a.val j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            _ = m := a.sum_eq
        ext
        simp only [Fin.val_add, h1val, Fin.val_ofNat, hpos_last, hpos0]
        rw [show m + d - 1 + 1 = m + d by omega, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (by omega : a.val ⟨0, by omega⟩ < m + d),
          Nat.mod_eq_of_lt (by omega : a.val ⟨0, by omega⟩ < m + d)]
      · have hj_lt : j.val + 1 < d := by have := j.isLt; omega
        have hj1 : (j + 1 : Fin d) = ⟨j.val + 1, hj_lt⟩ := by
          ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d),
            Nat.mod_eq_of_lt hj_lt]
        have hgs_succ : acGapSum a (j.val + 1) = acGapSum a j.val + a.val (j + 1) := by
          have h1 := acGapSum_succ a (j + 1)
          rw [hj1] at h1 ⊢
          have hfil : Finset.univ.filter (fun j' : Fin d => j'.val < j.val + 1) =
              Finset.univ.filter (fun j' : Fin d => j'.val ≤ j.val) := by
            ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfil] at h1; exact h1
        have hpos_j1 : (posC a (j + 1)).val = (posC a j).val + 1 + a.val (j + 1) := by
          dsimp only [posC]; rw [hj1]; dsimp only; rw [hgs_succ, hj1]; omega
        have hlt_tot : (posC a j).val + 1 + a.val (j + 1) < m + d := by
          rw [← hpos_j1]; exact (posC a (j + 1)).isLt
        ext
        simp only [Fin.val_add, h1val, Fin.val_ofNat, hpos_j1]
        rw [Nat.mod_eq_of_lt (by omega : (posC a j).val + 1 < m + d),
          Nat.mod_eq_of_lt (by omega : a.val (j + 1) < m + d),
          Nat.mod_eq_of_lt hlt_tot]
    have hle : acRunAfterC hd σ (posC a j) ≤ a.val (j + 1) := by
      unfold acRunAfterC
      refine Nat.find_min' (exists_nextC hd σ (posC a j)) ?_
      rw [hnext_eq, buildCEndPerm_posC]; dsimp only; omega
    have hge : a.val (j + 1) ≤ acRunAfterC hd σ (posC a j) := by
      by_contra hlt; push Not at hlt
      let t := acRunAfterC hd σ (posC a j)
      have hspec : m ≤ (σ (posC a j + 1 + Fin.ofNat (m + d) t)).val :=
        Nat.find_spec (exists_nextC hd σ (posC a j))
      obtain ⟨j', hj'⟩ := (hC_iff _).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec⟩)
      -- Show `posC a j' = posC a j + 1 + t` is impossible for `t < a.val (j + 1)`
      have hj'_val := congrArg Fin.val hj'
      by_cases hj_last : j.val = d - 1
      · have hj1 : (j + 1 : Fin d) = ⟨0, by omega⟩ := by
          ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d), hj_last,
            show d - 1 + 1 = d by omega, Nat.mod_self]
        have hpos_last : (posC a j).val = m + d - 1 := by
          dsimp only [posC]; rw [hj_last, acGapSum_last (by omega) a]; omega
        have ht_lt : t < a.val ⟨0, by omega⟩ := by rwa [hj1] at hlt
        have hle_m : a.val ⟨0, by omega⟩ ≤ m := by
          calc a.val ⟨0, by omega⟩ ≤ ∑ j : Fin d, a.val j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            _ = m := a.sum_eq
        simp only [Fin.val_add, h1val, Fin.val_ofNat, hpos_last] at hj'_val
        rw [show m + d - 1 + 1 = m + d by omega, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (by omega : t < m + d),
          Nat.mod_eq_of_lt (by omega : t < m + d)] at hj'_val
        have hgs_ge : a.val ⟨0, by omega⟩ ≤ acGapSum a j'.val := by
          have h0 : acGapSum a 0 = a.val ⟨0, by omega⟩ := by
            unfold acGapSum
            have hfil : Finset.univ.filter (fun x : Fin d => x.val ≤ 0) = {⟨0, by omega⟩} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]; omega
            rw [hfil, Finset.sum_singleton]
          rw [← h0]; exact acGapSum_mono a (Nat.zero_le _)
        dsimp only [posC] at hj'_val; omega
      · have hj_lt : j.val + 1 < d := by have := j.isLt; omega
        have hj1 : (j + 1 : Fin d) = ⟨j.val + 1, hj_lt⟩ := by
          ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d),
            Nat.mod_eq_of_lt hj_lt]
        have hgs_succ : acGapSum a (j.val + 1) = acGapSum a j.val + a.val (j + 1) := by
          have h1 := acGapSum_succ a (j + 1)
          rw [hj1] at h1 ⊢
          have hfil : Finset.univ.filter (fun j' : Fin d => j'.val < j.val + 1) =
              Finset.univ.filter (fun j' : Fin d => j'.val ≤ j.val) := by
            ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfil] at h1; exact h1
        have hpos_j1 : (posC a (j + 1)).val = (posC a j).val + 1 + a.val (j + 1) := by
          dsimp only [posC]; rw [hj1]; dsimp only; rw [hgs_succ, hj1]; omega
        have hlt_tot : (posC a j).val + 1 + t < m + d := by
          have := (posC a (j + 1)).isLt; omega
        simp only [Fin.val_add, h1val, Fin.val_ofNat] at hj'_val
        rw [Nat.mod_eq_of_lt (by omega : (posC a j).val + 1 < m + d),
          Nat.mod_eq_of_lt (by omega : t < m + d),
          Nat.mod_eq_of_lt hlt_tot] at hj'_val
        dsimp only [posC] at hj'_val
        by_cases hj'le : j'.val ≤ j.val
        · have := acGapSum_mono a hj'le; omega
        · have hj'ge : j.val + 1 ≤ j'.val := by omega
          have := acGapSum_mono a hj'ge; omega
    omega
  unfold H_all
  symm
  refine Finset.sum_bij (fun j _ => posC a (j - 1))
    (fun j _ => (hC_iff _).mpr ⟨j - 1, rfl⟩)
    (fun j₁ _ j₂ _ heq => by
      have h1 : j₁ - 1 = j₂ - 1 :=
        Sum.inl.inj ((acPosEquiv (by omega) a).injective
          (show acPosEquiv (by omega) a (Sum.inl (j₁ - 1)) =
            acPosEquiv (by omega) a (Sum.inl (j₂ - 1)) from heq))
      exact sub_left_inj.mp h1)
    (fun k hk => by
      obtain ⟨j, rfl⟩ := (hC_iff k).mp hk
      exact ⟨j + 1, Finset.mem_univ _, by simp⟩)
    (fun j _ => by
      change min (a.val j) L = min (acRunAfterC hd σ (posC a (j - 1))) L
      rw [hrun (j - 1), sub_add_cancel])

/-- **Truncated-Run Expectation Lower Bound over `Equiv.Perm (Fin (m + d))` (Lemma C, Step 4)**:
For `1 ≤ m`, `3 ≤ d`, `1 ≤ L ≤ m`,
`∑ σ : Perm (Fin (m + d)), H_all σ L ≥ (m + d)! * d * L * (1 - (d - 1)(L + 1) / (2(m + d - L)))`. -/
theorem sum_H_all_lower {m d L : ℕ} (hm : 1 ≤ m) (hd : 3 ≤ d) (hL1 : 1 ≤ L) (hLm : L ≤ m) :
    (Nat.factorial (m + d) : ℝ) * (d : ℝ) * (L : ℝ) *
      (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) ≤
      ∑ σ : Equiv.Perm (Fin (m + d)), (H_all hd σ L : ℝ) := by
  have : NeZero (m + d) := ⟨by omega⟩
  -- Step 1: Double-count cyclic shifts ending in a `C`-step:
  -- `d * ∑_σ H_all σ L = (m + d) * ∑_{σ : last is C} H_all σ L`
  let CEnd : Finset (Equiv.Perm (Fin (m + d))) :=
    Finset.univ.filter fun σ => m ≤ (σ ⟨m + d - 1, by omega⟩).val
  have hshift_eq : (d : ℝ) * ∑ σ : Equiv.Perm (Fin (m + d)), (H_all hd σ L : ℝ) =
      ((m + d : ℕ) : ℝ) * ∑ σ ∈ CEnd, (H_all hd σ L : ℝ) := by
    have hnat : d * ∑ σ : Equiv.Perm (Fin (m + d)), H_all hd σ L =
        (m + d) * ∑ σ ∈ CEnd, H_all hd σ L := by
      have hl : d * ∑ σ : Equiv.Perm (Fin (m + d)), H_all hd σ L =
          ∑ σ : Equiv.Perm (Fin (m + d)),
            ∑ r : Fin (m + d), if shiftAC hd r σ ∈ CEnd then
              H_all hd (shiftAC hd r σ) L else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp_rw [H_all_shiftAC]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        symm; trans (acCPosSet σ).card
        swap
        · exact card_acCPosSet σ
        refine Finset.card_bij (fun r _ => ⟨m + d - 1, by omega⟩ + r)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2⟩)
          (fun _ _ _ _ h => add_left_cancel h)
          (fun k hk => ⟨k - ⟨m + d - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h := (Finset.mem_filter.mp hk).2
              simpa [shiftAC] using h⟩⟩, add_sub_cancel _ _⟩)
      have hr : (m + d) * ∑ σ ∈ CEnd, H_all hd σ L =
          ∑ r : Fin (m + d),
            ∑ σ : Equiv.Perm (Fin (m + d)),
              if shiftAC hd r σ ∈ CEnd then H_all hd (shiftAC hd r σ) L else 0 := by
        have hconst : ∀ r : Fin (m + d),
            (∑ σ : Equiv.Perm (Fin (m + d)),
              if shiftAC hd r σ ∈ CEnd then H_all hd (shiftAC hd r σ) L else 0) =
              ∑ σ ∈ CEnd, H_all hd σ L := fun r => by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun σ _ => shiftAC hd r σ)
            (fun σ hσ => (Finset.mem_filter.mp hσ).2)
            (fun σ₁ _ σ₂ _ h => by
              ext k; have := congrFun (congrArg DFunLike.coe h) (k - r)
              simpa [shiftAC] using congrArg Fin.val this)
            (fun τ hτ => ⟨shiftAC hd (-r) τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have heq : shiftAC hd r (shiftAC hd (-r) τ) = τ := by ext k; simp [shiftAC]
                rwa [heq]⟩, by ext k; simp [shiftAC]⟩)
            (fun _ _ => rfl)
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hl, hr, Finset.sum_comm]
    exact_mod_cast hnat
  -- Step 2: Bijection `WeakComp d m × Perm (Fin d) × Perm (Fin m) ≃ CEnd`
  have hbij_sum : ∑ σ ∈ CEnd, (H_all hd σ L : ℝ) =
      (Nat.factorial d : ℝ) * (Nat.factorial m : ℝ) *
        ∑ a : WeakComp d m, ∑ j : Fin d, ((min (a.val j) L : ℕ) : ℝ) := by
    have hinj : Function.Injective (buildCEndPerm hd (m := m)) := by
      rintro ⟨a₁, τC₁, τA₁⟩ ⟨a₂, τC₂, τA₂⟩ h
      have hσ : (buildCEndPerm hd (a₁, τC₁, τA₁)).val = (buildCEndPerm hd (a₂, τC₂, τA₂)).val :=
        congrArg Subtype.val h
      have hC_iff : ∀ (a : WeakComp d m) (τC : Equiv.Perm (Fin d)) (τA : Equiv.Perm (Fin m))
          (p : Fin (m + d)), m ≤ ((buildCEndPerm hd (a, τC, τA)).val p).val ↔
            ∃ j : Fin d, posC a j = p := fun a τC τA p => by
        constructor
        · intro hge
          rcases hq : (acPosEquiv (by omega) a).symm p with j | i
          · exact ⟨j, ((Equiv.symm_apply_eq (acPosEquiv (by omega) a)).mp hq).symm⟩
          · have hp : posA (by omega) a i = p :=
              ((Equiv.symm_apply_eq (acPosEquiv (by omega) a)).mp hq).symm
            rw [← hp, buildCEndPerm_posA] at hge; dsimp only at hge; omega
        · rintro ⟨j, rfl⟩; rw [buildCEndPerm_posC]; dsimp only; omega
      have hposC_eq : ∀ j : Fin d, posC a₁ j = posC a₂ j := by
        have hcard_lt : ∀ p : Fin (m + d),
            (Finset.univ.filter fun j : Fin d => (posC a₁ j).val < p.val).card =
            (Finset.univ.filter fun j : Fin d => (posC a₂ j).val < p.val).card := fun p => by
          have hS : ∀ (a : WeakComp d m) (τC : Equiv.Perm (Fin d)) (τA : Equiv.Perm (Fin m)),
              (Finset.univ.filter fun j : Fin d => (posC a j).val < p.val).card =
              (Finset.univ.filter fun q : Fin (m + d) =>
                q.val < p.val ∧ m ≤ ((buildCEndPerm hd (a, τC, τA)).val q).val).card :=
            fun a τC τA => Finset.card_bij (fun j _ => posC a j)
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2,
                (hC_iff a τC τA (posC a j)).mpr ⟨j, rfl⟩⟩)
              (fun j₁ _ j₂ _ heq => Sum.inl.inj ((acPosEquiv (by omega) a).injective
                (show acPosEquiv (by omega) a (Sum.inl j₁) =
                  acPosEquiv (by omega) a (Sum.inl j₂) from heq)))
              (fun q hq => by
                rcases (Finset.mem_filter.mp hq).2 with ⟨hlt, hge⟩
                obtain ⟨j, rfl⟩ := (hC_iff a τC τA q).mp hge
                exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
          rw [hS a₁ τC₁ τA₁, hS a₂ τC₂ τA₂, hσ]
        have hrank : ∀ (a : WeakComp d m) (j : Fin d),
            (Finset.univ.filter fun j' : Fin d => (posC a j').val < (posC a j).val).card = j.val :=
          fun a j => by
            have hfil : Finset.univ.filter (fun j' : Fin d => (posC a j').val < (posC a j).val) =
                Finset.univ.filter (fun j' : Fin d => j'.val < j.val) := by
              ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hlt; dsimp only [posC] at hlt; by_contra hge; push Not at hge
                have := acGapSum_mono a hge; omega
              · intro hlt; dsimp only [posC]; have := acGapSum_mono a (le_of_lt hlt); omega
            rw [hfil]
            trans (Finset.range j.val).card
            · refine Finset.card_bij (fun j' _ => j'.val)
                (fun j' hj' => Finset.mem_range.mpr (Finset.mem_filter.mp hj').2)
                (fun _ _ _ _ heq => Fin.ext heq)
                (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
            · exact Finset.card_range j.val
        intro j
        obtain ⟨j', hj'⟩ := (hC_iff a₂ τC₂ τA₂ (posC a₁ j)).mp
          (by rw [← hσ]; exact (hC_iff a₁ τC₁ τA₁ (posC a₁ j)).mpr ⟨j, rfl⟩)
        have heq_val : j'.val = j.val := by
          rw [← hrank a₂ j', hj', ← hcard_lt (posC a₁ j), hrank a₁ j]
        have : j' = j := Fin.ext heq_val
        subst this; exact hj'.symm
      have ha : a₁ = a₂ := by
        have hgs : ∀ j : Fin d, acGapSum a₁ j.val = acGapSum a₂ j.val := fun j => by
          have := congrArg Fin.val (hposC_eq j); dsimp only [posC] at this; omega
        ext j
        have h1 := acGapSum_succ a₁ j
        have h2 := acGapSum_succ a₂ j
        have hgs_j := hgs j
        by_cases hj0 : j.val = 0
        · have hemp : Finset.univ.filter (fun j' : Fin d => j'.val < j.val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro j' _; omega
          rw [hemp, Finset.sum_empty, zero_add] at h1 h2; omega
        · have hfil : Finset.univ.filter (fun j' : Fin d => j'.val < j.val) =
              Finset.univ.filter (fun j' : Fin d => j'.val ≤ j.val - 1) := by
            ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfil] at h1 h2
          have hprev := hgs ⟨j.val - 1, by omega⟩
          change acGapSum a₁ j.val = acGapSum a₁ (j.val - 1) + a₁.val j at h1
          change acGapSum a₂ j.val = acGapSum a₂ (j.val - 1) + a₂.val j at h2
          dsimp only at hprev; omega
      subst ha
      have hτC : τC₁ = τC₂ := by
        ext j
        have h1 := buildCEndPerm_posC hd a₁ τC₁ τA₁ j
        have h2 := buildCEndPerm_posC hd a₁ τC₂ τA₂ j
        rw [hσ] at h1
        have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
      have hτA : τA₁ = τA₂ := by
        ext i
        have h1 := buildCEndPerm_posA hd a₁ τC₁ τA₁ i
        have h2 := buildCEndPerm_posA hd a₁ τC₂ τA₂ i
        rw [hσ] at h1
        have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
      subst hτC; subst hτA; rfl
    have hcard_CEnd : CEnd.card = Nat.factorial (m + d - 1) * d := by
      -- Double-count shifts: `d * (m + d)! = (m + d) * CEnd.card`
      have hmul : d * Nat.factorial (m + d) = (m + d) * CEnd.card := by
        have hl : d * Nat.factorial (m + d) =
            ∑ σ : Equiv.Perm (Fin (m + d)),
              (Finset.univ.filter fun r : Fin (m + d) => shiftAC hd r σ ∈ CEnd).card := by
          have hper : ∀ σ : Equiv.Perm (Fin (m + d)),
              (Finset.univ.filter fun r : Fin (m + d) => shiftAC hd r σ ∈ CEnd).card = d :=
              fun σ => by
            trans (acCPosSet σ).card
            swap
            · exact card_acCPosSet σ
            refine Finset.card_bij (fun r _ => ⟨m + d - 1, by omega⟩ + r)
              (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2⟩)
              (fun _ _ _ _ h => add_left_cancel h)
              (fun k hk => ⟨k - ⟨m + d - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have h := (Finset.mem_filter.mp hk).2; simpa [shiftAC] using h⟩⟩,
                by rw [add_comm (⟨m + d - 1, by omega⟩ : Fin (m + d)), sub_add_cancel]⟩)
          simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul, mul_comm]
        have hr : (m + d) * CEnd.card =
            ∑ r : Fin (m + d),
              (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + d)) =>
                shiftAC hd r σ ∈ CEnd).card := by
          have hconst : ∀ r : Fin (m + d),
              (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + d)) => shiftAC hd r σ ∈ CEnd).card =
                CEnd.card := fun r =>
            Finset.card_bij (fun σ _ => shiftAC hd r σ)
              (fun σ hσ => (Finset.mem_filter.mp hσ).2)
              (fun σ₁ _ σ₂ _ h => by
                ext k; have := congrFun (congrArg DFunLike.coe h) (k - r)
                simpa [shiftAC] using congrArg Fin.val this)
              (fun τ hτ => ⟨shiftAC hd (-r) τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have heq : shiftAC hd r (shiftAC hd (-r) τ) = τ := by ext k; simp [shiftAC]
                  rwa [heq]⟩, by ext k; simp [shiftAC]⟩)
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hl, hr]
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have hfac : Nat.factorial (m + d) = (m + d) * Nat.factorial (m + d - 1) := by
        cases h : m + d with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      rw [hfac] at hmul
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + d) (by linarith)
    have hbij : Function.Bijective (buildCEndPerm hd (m := m)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
        rw [Fintype.card_prod, Fintype.card_prod, card_weakComp d m (by omega),
          Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
        have hcoe : Fintype.card { σ : Equiv.Perm (Fin (m + d)) //
            m ≤ (σ ⟨m + d - 1, by omega⟩).val } =
            CEnd.card := Fintype.card_subtype _
        rw [hcoe, hcard_CEnd]
        have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m + d - 1)
        rw [show m + d - 1 - m = d - 1 by omega] at hch
        have hfd : Nat.factorial d = d * Nat.factorial (d - 1) := by
          cases h : d with
          | zero => omega
          | succ k => simp [Nat.factorial_succ]
        rw [hfd]; rw [← hch]; ring⟩
    have hsum_e : ∑ σ ∈ CEnd, (H_all hd σ L : ℝ) =
        ∑ x : WeakComp d m × Equiv.Perm (Fin d) × Equiv.Perm (Fin m),
          (H_all hd (buildCEndPerm hd x).val L : ℝ) := by
      symm
      refine Finset.sum_bij (fun x _ => (buildCEndPerm hd x).val)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (buildCEndPerm hd x).property⟩)
        (fun x₁ _ x₂ _ h => hinj (Subtype.ext h))
        (fun σ hσ => by
          obtain ⟨x, hx⟩ := hbij.2 ⟨σ, (Finset.mem_filter.mp hσ).2⟩
          exact ⟨x, Finset.mem_univ _, congrArg Subtype.val hx⟩)
        (fun _ _ => rfl)
    rw [hsum_e]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, H_all_buildCEndPerm, Nat.cast_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  -- Step 3: Apply `weakComp_sum_min_lower`
  have hlow := weakComp_sum_min_lower (d := d) (m := m) (L := L) (by omega) hm hL1 hLm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hfac_id : ((m + d : ℕ) : ℝ) * (Nat.factorial d : ℝ) * (Nat.factorial m : ℝ) *
      (Fintype.card (WeakComp d m) : ℝ) = (d : ℝ) * (Nat.factorial (m + d) : ℝ) := by
    have hnat : (m + d) * Nat.factorial d * Nat.factorial m * Fintype.card (WeakComp d m) =
        d * Nat.factorial (m + d) := by
      rw [card_weakComp d m (by omega)]
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m + d - 1)
      rw [show m + d - 1 - m = d - 1 by omega] at hch
      have hfd : Nat.factorial d = d * Nat.factorial (d - 1) := by
        cases h : d with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      have hfmd : Nat.factorial (m + d) = (m + d) * Nat.factorial (m + d - 1) := by
        cases h : m + d with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      rw [hfd, hfmd]; rw [← hch]; ring
    exact_mod_cast hnat
  have hmul_le : (d : ℝ) * ((Nat.factorial (m + d) : ℝ) * (d : ℝ) * (L : ℝ) *
      (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) ≤
      (d : ℝ) * ∑ σ : Equiv.Perm (Fin (m + d)), (H_all hd σ L : ℝ) := by
    rw [hshift_eq, hbij_sum]
    have h1 : ((m + d : ℕ) : ℝ) * ((Nat.factorial d : ℝ) * (Nat.factorial m : ℝ) *
        ((Fintype.card (WeakComp d m) : ℝ) * (d : ℝ) * (L : ℝ) *
          (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))))) ≤
        ((m + d : ℕ) : ℝ) * ((Nat.factorial d : ℝ) * (Nat.factorial m : ℝ) *
          ∑ a : WeakComp d m, ∑ j : Fin d, ((min (a.val j) L : ℕ) : ℝ)) := by
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlow (by positivity)) (by positivity)
    have h2 : ((m + d : ℕ) : ℝ) * ((Nat.factorial d : ℝ) * (Nat.factorial m : ℝ) *
        ((Fintype.card (WeakComp d m) : ℝ) * (d : ℝ) * (L : ℝ) *
          (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))))) =
        (d : ℝ) * ((Nat.factorial (m + d) : ℝ) * (d : ℝ) * (L : ℝ) *
          (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ))))) := by
      have := hfac_id; linear_combination
        (d : ℝ) * (L : ℝ)
        * (1 - ((d : ℝ) - 1) * ((L : ℝ) + 1) / (2 * ((m : ℝ) + (d : ℝ) - (L : ℝ)))) * this
    linarith
  exact le_of_mul_le_mul_left hmul_le hd_pos

end GiantStepRunExp

end Rwd
