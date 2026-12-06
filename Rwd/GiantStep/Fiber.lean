/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.GiantStep.Crossing
public import Rwd.GiantStep.Combinatorics
public import Rwd.Symmetries

/-!
# Rooted Fiber Bijection, Reversal Symmetry, and Lemma B for the Giant-Step Family

Bridges the geometric crossing dichotomy (`Rwd.GiantStepCrossing`) with the weak-composition
combinatorics (`Rwd.GiantStepCombinatorics`):

1. `RootedPerm m d`: permutations `π : Equiv.Perm (Fin (m + 2 * d))` with `π (n - 1) = 0`,
   with `card_rootedPerm` (`= (n - 1)!`) and `treatProb_eq_rooted_ratio`.
2. `revRooted`: exact involution on `RootedPerm m d` preserving `IsSimpleWalk` and negating
   all waypoint `y`-coordinates (`giantStep_waypoint_revRooted_snd`)
   giving `|Case A-| = |Case A+|`.
3. `rootedFiberEquiv`: exact bijection
   `Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) × Perm (Fin (d - 1)) ≃ RootedPerm m d`
   via the explicit disjoint position maps `posAC` and `posB`.
4. `giantStep_caseB_prob_le` (**Lemma B**): exact stars-and-bars tail bound on the Case B event.
-/

@[expose] public section

namespace Rwd

namespace GiantStepFiber

open StepList GiantStepModel GiantStepCrossing GiantStepCombinatorics

/-- Rooted permutations of `Fin (m + 2 * d)` fixing position `n - 1` to the giant step `0`. -/
def RootedPerm (m d : ℕ) (hd : 3 ≤ d) : Type :=
  { π : Equiv.Perm (Fin (m + 2 * d)) // π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩ }

instance instFintypeRootedPerm (m d : ℕ) (hd : 3 ≤ d) : Fintype (RootedPerm m d hd) :=
  Subtype.fintype _

instance instDecidableEqRootedPerm (m d : ℕ) (hd : 3 ≤ d) : DecidableEq (RootedPerm m d hd) :=
  Subtype.instDecidableEq

/-- Cardinality of `RootedPerm m d`: `(m + 2 * d - 1)!`. -/
theorem card_rootedPerm (m d : ℕ) (hd : 3 ≤ d) :
    Fintype.card (RootedPerm m d hd) = Nat.factorial (m + 2 * d - 1) := by
  let n := m + 2 * d
  let last : Fin n := ⟨n - 1, by omega⟩
  let zero : Fin n := ⟨0, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap zero last
  have h1 : Fintype.card (RootedPerm m d hd) =
      Fintype.card { π : Equiv.Perm (Fin n) // π last = last } := by
    refine Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ => ⟨π.trans sw, by
          change sw (π last) = last; change π last = zero at hπ; rw [hπ]; simp [sw]⟩
        invFun := fun ⟨π, hπ⟩ => ⟨π.trans sw, by
          change sw (π last) = zero; rw [hπ]; simp [sw]⟩
        left_inv := fun ⟨π, _⟩ => by apply Subtype.ext; ext i; simp [sw]
        right_inv := fun ⟨π, _⟩ => by apply Subtype.ext; ext i; simp [sw] }
  rw [h1]
  have h2 : Fintype.card { π : Equiv.Perm (Fin n) // π last = last } =
      Fintype.card (Equiv.Perm (Fin (n - 1))) := by
    refine Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ =>
          Equiv.ofBijective
            (fun i : Fin (n - 1) => ⟨(π ⟨i.val, by omega⟩).val, by
              have hlt := (π ⟨i.val, by omega⟩).isLt
              by_contra hge
              have heq : π ⟨i.val, by omega⟩ = π last := by
                rw [hπ]; exact Fin.ext (by dsimp only [last]; omega)
              have := congrArg Fin.val (π.injective heq); dsimp only [last] at this; omega⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h => by
              have hv : (π ⟨i₁.val, by omega⟩).val = (π ⟨i₂.val, by omega⟩).val :=
                Fin.mk.inj h
              have := congrArg Fin.val (π.injective (Fin.ext hv))
              exact Fin.ext this, rfl⟩)
        invFun := fun σ =>
          ⟨Equiv.ofBijective
            (fun i : Fin n =>
              if hi : i.val < n - 1 then ⟨(σ ⟨i.val, hi⟩).val, by omega⟩ else last)
            ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h => by
              by_cases h1 : i₁.val < n - 1 <;> by_cases h2 : i₂.val < n - 1
              · simp only [h1, h2, ↓reduceDIte] at h
                have hv : (σ ⟨i₁.val, h1⟩).val = (σ ⟨i₂.val, h2⟩).val := Fin.mk.inj h
                have := congrArg Fin.val (σ.injective (Fin.ext hv))
                exact Fin.ext this
              · simp only [h1, h2, ↓reduceDIte] at h
                have hv := congrArg Fin.val h; dsimp only [last] at hv; omega
              · simp only [h1, h2, ↓reduceDIte] at h
                have hv := congrArg Fin.val h; dsimp only [last] at hv; omega
              · have := i₁.isLt; have := i₂.isLt; exact Fin.ext (by omega), rfl⟩),
            by simp [last]⟩
        left_inv := fun ⟨π, hπ⟩ => by
          apply Subtype.ext; ext i
          by_cases hi : i.val < n - 1
          · simp [hi]
          · have heq : i = last := Fin.ext (by have := i.isLt; dsimp only [last]; omega)
            subst heq; simp [last, hπ]
        right_inv := fun σ => by ext i; simp }
  rw [h2, Fintype.card_perm, Fintype.card_fin]

/-- Exact rooted formula for `treatProb` of any `StepList (m + 2 * d)`. -/
theorem treatProb_eq_rooted_ratio {m d : ℕ} (hd : 3 ≤ d) (s : StepList (m + 2 * d)) :
    letI := Classical.propDecidable
    s.treatProb =
      ((Finset.univ.filter fun π : RootedPerm m d hd => s.IsSimpleWalk π.val).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ) := by
  classical
  let n := m + 2 * d
  have : NeZero n := ⟨by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let zero : Fin n := ⟨0, by omega⟩
  have hshift : ∀ (k : ℕ) (i : Fin n), ((cyclicShift n) ^ k) i = i + Fin.ofNat n k := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ, Equiv.Perm.mul_apply, ih, cyclicShift_apply]
      ext; simp [Fin.val_add]; congr 1; omega
  have hpow : ∀ (π : Equiv.Perm (Fin n)) (k : ℕ),
      s.IsSimpleWalk (π * (cyclicShift n) ^ k) ↔ s.IsSimpleWalk π := by
    intro π k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, s.isSimpleWalk_comp_cyclicShift, ih]
  have hbij : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => s.IsSimpleWalk π).card =
      n * (Finset.univ.filter fun π : RootedPerm m d hd => s.IsSimpleWalk π.val).card := by
    trans ((Finset.univ.filter fun π : RootedPerm m d hd => s.IsSimpleWalk π.val) ×ˢ
      (Finset.univ : Finset (Fin n))).card
    swap
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    symm
    refine Finset.card_bij
      (fun p _ => p.1.val * (cyclicShift n) ^ p.2.val)
      (fun p hp => by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsimp : s.IsSimpleWalk p.1.val := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        exact (hpow p.1.val p.2.val).mpr hsimp)
      (fun p₁ _ p₂ _ h => by
        have hinv_eq : ∀ (π : RootedPerm m d hd) (k : Fin n),
            (π.val * (cyclicShift n) ^ k.val)⁻¹ zero = last - k := by
          intro π k
          rw [mul_inv_rev, Equiv.Perm.mul_apply]
          have h0 : π.val⁻¹ zero = last := by
            change π.val.symm zero = last; rw [Equiv.symm_apply_eq]; exact π.property.symm
          rw [h0]
          change ((cyclicShift n) ^ k.val).symm last = last - k
          rw [Equiv.symm_apply_eq, hshift]
          have hk : Fin.ofNat n k.val = k := by ext; simp
          rw [hk]; simp
        have h1 := hinv_eq p₁.1 p₁.2
        have h2 := hinv_eq p₂.1 p₂.2
        rw [h] at h1
        have hk : p₁.2 = p₂.2 := sub_right_inj.mp (h1.symm.trans h2)
        have hπ : p₁.1 = p₂.1 := by
          apply Subtype.ext
          rw [hk] at h
          exact mul_right_cancel h
        exact Prod.ext hπ hk)
      (fun π hπ => by
        let idx : Fin n := π⁻¹ zero
        let k : Fin n := last - idx
        let π₀ : Equiv.Perm (Fin n) := π * ((cyclicShift n) ^ k.val)⁻¹
        have hk_of : Fin.ofNat n k.val = k := by ext; simp
        have hroot₀ : π₀ last = zero := by
          dsimp only [π₀]
          rw [Equiv.Perm.mul_apply]
          have harg : ((cyclicShift n) ^ k.val)⁻¹ last = idx := by
            change ((cyclicShift n) ^ k.val).symm last = idx
            rw [Equiv.symm_apply_eq, hshift, hk_of]; simp [k]
          rw [harg]
          exact Equiv.apply_symm_apply π zero
        have hsimp : s.IsSimpleWalk π := (Finset.mem_filter.mp hπ).2
        have hsimp₀ : s.IsSimpleWalk π₀ := by
          rw [← hpow π₀ k.val]
          simpa [π₀] using hsimp
        refine ⟨(⟨π₀, hroot₀⟩, k), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp₀⟩, Finset.mem_univ _⟩, ?_⟩
        simp [π₀])
  unfold StepList.treatProb
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hbij]
  have hfac : Nat.factorial n = n * Nat.factorial (n - 1) := by
    cases h : n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [show Nat.factorial (m + 2 * d) = n * Nat.factorial (n - 1) from hfac]
  push_cast
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [mul_div_mul_left _ _ hn_ne]

/-- Exact reversal involution on `RootedPerm m d`:
reverses the open walk `0, ..., n - 2` while keeping `π (n - 1) = 0`. -/
def revRooted {m d : ℕ} (hd : 3 ≤ d) (π : RootedPerm m d hd) : RootedPerm m d hd :=
  let n := m + 2 * d
  haveI : NeZero n := ⟨by omega⟩
  ⟨((cyclicShift n).trans (reversePerm n)).trans π.val, by
    rw [Equiv.trans_apply, Equiv.trans_apply, cyclicShift_apply, reversePerm_apply]
    have h1 : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have harg : Fin.rev (⟨n - 1, by omega⟩ + 1 : Fin n) = ⟨n - 1, by omega⟩ := by
      ext
      simp only [Fin.val_rev, Fin.val_add, h1]
      have hmod : (n - 1 + 1) % n = 0 := by
        rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [hmod]
    rw [harg]
    exact π.property⟩

lemma revRooted_involutive {m d : ℕ} (hd : 3 ≤ d) (π : RootedPerm m d hd) :
    revRooted hd (revRooted hd π) = π := by
  let n := m + 2 * d
  have : NeZero n := ⟨by omega⟩
  have h1val : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  apply Subtype.ext
  ext i
  dsimp only [revRooted]
  simp only [Equiv.trans_apply, cyclicShift_apply, reversePerm_apply]
  refine congrArg (fun x => (π.val x).val) ?_
  ext
  simp only [Fin.val_rev, Fin.val_add, h1val]
  by_cases hi : i.val = n - 1
  · have h1 : (i.val + 1) % n = 0 := by rw [hi, show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [h1]
    have h2 : (n - (0 + 1) + 1) % n = 0 := by rw [show n - (0 + 1) + 1 = n by omega, Nat.mod_self]
    rw [h2]; omega
  · have hlt : i.val + 1 < n := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    have hlt2 : n - (i.val + 1 + 1) + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt2]; omega

/-- `revRooted` preserves `IsSimpleWalk`. -/
theorem isSimpleWalk_revRooted {m d : ℕ} (hd : 3 ≤ d) (s : StepList (m + 2 * d))
    (π : RootedPerm m d hd) :
    s.IsSimpleWalk (revRooted hd π).val ↔ s.IsSimpleWalk π.val := by
  have heq : (revRooted hd π).val =
      (π.val * reversePerm (m + 2 * d)) * cyclicShift (m + 2 * d) := by
    ext i; rfl
  rw [heq, s.isSimpleWalk_comp_cyclicShift, s.isSimpleWalk_comp_reversePerm]

/-- Waypoint `y`-coordinate under `revRooted`: `y(rev(π), k) = -y(π, n - 1 - k)` for `k ≤ n - 1`. -/
theorem giantStep_waypoint_revRooted_snd {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (π : RootedPerm m d hd) {k : ℕ} (hk : k ≤ m + 2 * d - 1) :
    ((giantStepList m d δ hm hd hδ0 hδ1).waypoint (revRooted hd π).val k).2 =
      -((giantStepList m d δ hm hd hδ0 hδ1).waypoint π.val (m + 2 * d - 1 - k)).2 := by
  let s := giantStepList m d δ hm hd hδ0 hδ1
  let n := m + 2 * d
  have : NeZero n := ⟨by omega⟩
  have h1val : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hrev_idx : ∀ i : Fin n, i.val < n - 1 →
      ((cyclicShift n).trans (reversePerm n)) i = ⟨n - 2 - i.val, by omega⟩ := fun i hi => by
    ext
    simp only [Equiv.trans_apply, cyclicShift_apply, reversePerm_apply, Fin.val_rev, Fin.val_add,
      h1val]
    rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]
    omega
  have hsum_eq : s.waypoint (revRooted hd π).val k + s.waypoint π.val (n - 1 - k) =
      s.waypoint π.val (n - 1) := by
    unfold StepList.waypoint
    have hrev_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
        s.steps ((revRooted hd π).val i) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 1 - k ≤ j.val ∧ j.val < n - 1),
          s.steps (π.val j) := by
      refine Finset.sum_bij (fun i hi => ⟨n - 2 - i.val, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
            by dsimp only; omega⟩)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext (by omega))
        (fun j hj => by
          rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
          refine ⟨⟨n - 2 - j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          ext; dsimp only; omega)
        (fun i hi => by
          have hi' := (Finset.mem_filter.mp hi).2
          dsimp only [revRooted]
          rw [Equiv.trans_apply, hrev_idx i (by omega)])
    rw [hrev_sum, ← Finset.sum_union]
    · congr 1; ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hlast := giantStep_waypoint_last hm hd hδ0 hδ1 π.val π.property
  have hy := congrArg Prod.snd hsum_eq
  rw [Prod.snd_add, hlast] at hy
  dsimp only at hy
  linarith

/-! ### Explicit Rooted Fiber Bijection -/

/-- Inclusive prefix sum `∑_{g ≤ k} c g` of `c : WeakComp (m + d + 1) (d - 1)`. -/
def gapSum {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) (k : ℕ) : ℕ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin (m + d + 1) => g.val ≤ k), c.val g

lemma gapSum_mono {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    gapSum c k₁ ≤ gapSum c k₂ :=
  Finset.sum_le_sum_of_subset fun _ hg => by
    have := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

lemma gapSum_le_total {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) (k : ℕ) :
    gapSum c k ≤ d - 1 := by
  calc gapSum c k ≤ ∑ g : Fin (m + d + 1), c.val g :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = d - 1 := c.sum_eq

lemma gapSum_last {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) :
    gapSum c (m + d) = d - 1 := by
  unfold gapSum
  have hall : Finset.univ.filter (fun g : Fin (m + d + 1) => g.val ≤ m + d) = Finset.univ := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [hall, c.sum_eq]

lemma gapSum_succ {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) (g : Fin (m + d + 1)) :
    gapSum c g.val = (∑ g' ∈ Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < g.val),
      c.val g') + c.val g := by
  unfold gapSum
  have hfil : Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val ≤ g.val) =
      insert g (Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < g.val)) := by
    ext g'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_lt_or_eq, Fin.ext_iff]; tauto
  rw [hfil, Finset.sum_insert (by simp), add_comm]

/-- Gap index `g ∈ Fin (m + d + 1)` containing the `j`-th small `B`-step (`j : Fin (d - 1)`). -/
def gapOf {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) (j : Fin (d - 1)) : Fin (m + d + 1) :=
  (Finset.univ.filter fun g : Fin (m + d + 1) => j.val < gapSum c g.val).min'
    ⟨⟨m + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [gapSum_last]; exact j.isLt⟩⟩

lemma lt_gapSum_gapOf {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) (j : Fin (d - 1)) :
    j.val < gapSum c (gapOf c j).val := by
  unfold gapOf
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter 
      fun g : Fin (m + d + 1) => j.val < gapSum c g.val) _)).2

lemma gapSum_lt_gapOf_le {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) (j : Fin (d - 1))
    {k : ℕ} (hk : k < (gapOf c j).val) : gapSum c k ≤ j.val := by
  by_contra hlt
  push Not at hlt
  have hmem : (⟨k, by omega⟩ : Fin (m + d + 1)) ∈
      Finset.univ.filter (fun g : Fin (m + d + 1) => j.val < gapSum c g.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  have hle := Finset.min'_le
    (Finset.univ.filter fun g : Fin (m + d + 1) => j.val < gapSum c g.val)
    ⟨k, by omega⟩ hmem
  change (gapOf c j).val ≤ k at hle
  omega

lemma gapOf_eq_iff {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) (j : Fin (d - 1))
    (g : Fin (m + d + 1)) :
    gapOf c j = g ↔
      (∑ g' ∈ Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < g.val), c.val g') ≤ j.val ∧
      j.val < gapSum c g.val := by
  constructor
  · rintro rfl
    refine ⟨?_, lt_gapSum_gapOf c j⟩
    by_cases hg0 : (gapOf c j).val = 0
    · have hemp :
          Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < (gapOf c j).val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro g' _; omega
      rw [hemp, Finset.sum_empty]; exact Nat.zero_le _
    · have hle := gapSum_lt_gapOf_le c j (k := (gapOf c j).val - 1) (by omega)
      have heq : Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < (gapOf c j).val) =
          Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val ≤ (gapOf c j).val - 1) := by
        ext g'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq]; exact hle
  · rintro ⟨h1, h2⟩
    have hmem : g ∈ Finset.univ.filter (fun g' : Fin (m + d + 1) => j.val < gapSum c g'.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hle : (gapOf c j).val ≤ g.val := Finset.min'_le _ g hmem
    have hge : g.val ≤ (gapOf c j).val := by
      by_contra hlt
      push Not at hlt
      have hlt_j := lt_gapSum_gapOf c j
      have hsub : gapSum c (gapOf c j).val ≤
          ∑ g' ∈ Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < g.val), c.val g' :=
        Finset.sum_le_sum_of_subset fun g' hg' => by
          have := (Finset.mem_filter.mp hg').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      omega
    exact Fin.ext (by omega)

/-- Exactly `c.val g` small `B`-steps fall into gap `g`. -/
lemma card_gapOf_eq {m d : ℕ} (c : WeakComp (m + d + 1) (d - 1)) (g : Fin (m + d + 1)) :
    (Finset.univ.filter fun j : Fin (d - 1) => gapOf c j = g).card = c.val g := by
  let lo := ∑ g' ∈ Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < g.val), c.val g'
  let hi := gapSum c g.val
  have hhi_eq : hi = lo + c.val g := gapSum_succ c g
  have hhi_le : hi ≤ d - 1 := gapSum_le_total c g.val
  trans (Finset.Ico lo hi).card
  · refine Finset.card_bij (fun j _ => j.val)
      (fun j hj => by
        have := (gapOf_eq_iff c j g).mp (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr this)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => by
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (gapOf_eq_iff c ⟨k, by omega⟩ g).mpr ⟨h1, h2⟩)
  · rw [Nat.card_Ico]; omega

/-- Position in `Fin (m + 2 * d - 1)` of the `k`-th `(A ∪ C)`-step under weak composition `c`. -/
def posAC {m d : ℕ} (hd : 3 ≤ d) (c : WeakComp (m + d + 1) (d - 1)) (k : Fin (m + d)) :
    Fin (m + 2 * d - 1) :=
  ⟨k.val + gapSum c k.val, by have := gapSum_le_total c k.val; have := k.isLt; omega⟩

/-- Position in `Fin (m + 2 * d - 1)` of the `j`-th small `B`-step under weak composition `c`. -/
def posB {m d : ℕ} (hd : 3 ≤ d) (c : WeakComp (m + d + 1) (d - 1)) (j : Fin (d - 1)) :
    Fin (m + 2 * d - 1) :=
  ⟨(gapOf c j).val + j.val, by have := (gapOf c j).isLt; have := j.isLt; omega⟩

lemma posAC_lt_posB_iff {m d : ℕ} (hd : 3 ≤ d) (c : WeakComp (m + d + 1) (d - 1))
    (k : Fin (m + d)) (j : Fin (d - 1)) :
    (posAC hd c k).val < (posB hd c j).val ↔ k.val < (gapOf c j).val := by
  dsimp only [posAC, posB]
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    have h1 := lt_gapSum_gapOf c j
    have h2 := gapSum_mono c hge
    omega
  · intro hlt
    have h1 := gapSum_lt_gapOf_le c j hlt
    omega

lemma posAC_ne_posB {m d : ℕ} (hd : 3 ≤ d) (c : WeakComp (m + d + 1) (d - 1))
    (k : Fin (m + d)) (j : Fin (d - 1)) :
    posAC hd c k ≠ posB hd c j := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [posAC, posB] at hv
  by_cases h : k.val < (gapOf c j).val
  · have := gapSum_lt_gapOf_le c j h; omega
  · push Not at h
    have := lt_gapSum_gapOf c j
    have := gapSum_mono c h
    omega

/-- Bijection `Fin (m + d) ⊕ Fin (d - 1) ≃ Fin (m + 2 * d - 1)` induced by `c`. -/
noncomputable def posEquiv {m d : ℕ} (hd : 3 ≤ d) (c : WeakComp (m + d + 1) (d - 1)) :
    Fin (m + d) ⊕ Fin (d - 1) ≃ Fin (m + 2 * d - 1) :=
  Equiv.ofBijective
    (Sum.elim (posAC hd c) (posB hd c))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x₁ x₂ h
      cases x₁ with
      | inl k₁ =>
        cases x₂ with
        | inl k₂ =>
          have hv := congrArg Fin.val h; dsimp only [Sum.elim, posAC] at hv
          by_cases hlt : k₁.val < k₂.val
          · have := gapSum_mono c (le_of_lt hlt); omega
          · by_cases hgt : k₂.val < k₁.val
            · have := gapSum_mono c (le_of_lt hgt); omega
            · exact congrArg Sum.inl (Fin.ext (by omega))
        | inr j₂ => exact False.elim (posAC_ne_posB hd c k₁ j₂ h)
      | inr j₁ =>
        cases x₂ with
        | inl k₂ => exact False.elim (posAC_ne_posB hd c k₂ j₁ h.symm)
        | inr j₂ =>
          have hv := congrArg Fin.val h; dsimp only [Sum.elim, posB] at hv
          have hmono : ∀ a b : Fin (d - 1), a.val ≤ b.val → (gapOf c a).val ≤ (gapOf c b).val := by
            intro a b hab
            refine Finset.min'_le _ (gapOf c b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            have := lt_gapSum_gapOf c b; omega
          by_cases hlt : j₁.val < j₂.val
          · have := hmono j₁ j₂ (le_of_lt hlt); omega
          · by_cases hgt : j₂.val < j₁.val
            · have := hmono j₂ j₁ (le_of_lt hgt); omega
            · exact congrArg Sum.inr (Fin.ext (by omega)),
      by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩)

/-- Build a rooted permutation from `(σ, c, τ)`. -/
noncomputable def buildRootedPerm {m d : ℕ} (hd : 3 ≤ d)
    (x : Equiv.Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) × Equiv.Perm (Fin (d - 1))) :
    RootedPerm m d hd :=
  let σ := x.1
  let c := x.2.1
  let τ := x.2.2
  let valFn : Fin (m + d) ⊕ Fin (d - 1) → Fin (m + 2 * d) :=
    Sum.elim (fun k => ⟨d + (σ k).val, by omega⟩) (fun j => ⟨1 + (τ j).val, by omega⟩)
  let fn : Fin (m + 2 * d) → Fin (m + 2 * d) := fun i =>
    if hi : i.val < m + 2 * d - 1 then
      valFn ((posEquiv hd c).symm ⟨i.val, hi⟩)
    else
      ⟨0, by omega⟩
  have hinj : Function.Injective fn := by
    intro i₁ i₂ h
    by_cases h1 : i₁.val < m + 2 * d - 1 <;> by_cases h2 : i₂.val < m + 2 * d - 1
    · simp only [fn, h1, h2, ↓reduceDIte] at h
      have hval_inj : Function.Injective valFn := by
        intro a b hab
        cases a <;> cases b
        · simp only [valFn, Sum.elim_inl] at hab
          have := congrArg Fin.val hab; dsimp only at this
          exact congrArg Sum.inl (σ.injective (Fin.ext (by omega)))
        · simp only [valFn, Sum.elim_inl, Sum.elim_inr] at hab
          have := congrArg Fin.val hab; dsimp only at this; omega
        · simp only [valFn, Sum.elim_inl, Sum.elim_inr] at hab
          have := congrArg Fin.val hab; dsimp only at this; omega
        · simp only [valFn, Sum.elim_inr] at hab
          have := congrArg Fin.val hab; dsimp only at this
          exact congrArg Sum.inr (τ.injective (Fin.ext (by omega)))
      have heq := (posEquiv hd c).symm.injective (hval_inj h)
      have hv : i₁.val = i₂.val := Fin.mk.inj heq
      exact Fin.ext hv
    · simp only [fn, h1, h2, ↓reduceDIte] at h
      cases hq : (posEquiv hd c).symm ⟨i₁.val, h1⟩ with
      | inl k =>
        rw [hq] at h; have := congrArg Fin.val h
        dsimp only [valFn, Sum.elim_inl] at this; omega
      | inr j =>
        rw [hq] at h; have := congrArg Fin.val h
        dsimp only [valFn, Sum.elim_inr] at this; omega
    · simp only [fn, h1, h2, ↓reduceDIte] at h
      cases hq : (posEquiv hd c).symm ⟨i₂.val, h2⟩ with
      | inl k =>
        rw [hq] at h; have := congrArg Fin.val h
        dsimp only [valFn, Sum.elim_inl] at this; omega
      | inr j =>
        rw [hq] at h; have := congrArg Fin.val h
        dsimp only [valFn, Sum.elim_inr] at this; omega
    · have := i₁.isLt; have := i₂.isLt; exact Fin.ext (by omega)
  ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩), by
    change fn ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩
    simp [fn]⟩

lemma buildRootedPerm_posAC {m d : ℕ} (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (m + d))) (c : WeakComp (m + d + 1) (d - 1))
    (τ : Equiv.Perm (Fin (d - 1))) (k : Fin (m + d)) :
    (buildRootedPerm hd (σ, c, τ)).val ⟨(posAC hd c k).val, by have := (posAC hd c k).isLt; omega⟩ =
      ⟨d + (σ k).val, by omega⟩ := by
  dsimp only [buildRootedPerm]
  have hlt : (posAC hd c k).val < m + 2 * d - 1 := (posAC hd c k).isLt
  simp only [Equiv.ofBijective_apply, hlt, ↓reduceDIte]
  have heq : (posEquiv hd c).symm (posAC hd c k) = Sum.inl k := by
    rw [Equiv.symm_apply_eq]; rfl
  change Sum.elim _ _ ((posEquiv hd c).symm (posAC hd c k)) = _
  rw [heq]; rfl

lemma buildRootedPerm_posB {m d : ℕ} (hd : 3 ≤ d)
    (σ : Equiv.Perm (Fin (m + d))) (c : WeakComp (m + d + 1) (d - 1))
    (τ : Equiv.Perm (Fin (d - 1))) (j : Fin (d - 1)) :
    (buildRootedPerm hd (σ, c, τ)).val ⟨(posB hd c j).val, by have := (posB hd c j).isLt; omega⟩ =
      ⟨1 + (τ j).val, by omega⟩ := by
  dsimp only [buildRootedPerm]
  have hlt : (posB hd c j).val < m + 2 * d - 1 := (posB hd c j).isLt
  simp only [Equiv.ofBijective_apply, hlt, ↓reduceDIte]
  have heq : (posEquiv hd c).symm (posB hd c j) = Sum.inr j := by
    rw [Equiv.symm_apply_eq]; rfl
  change Sum.elim _ _ ((posEquiv hd c).symm (posB hd c j)) = _
  rw [heq]; rfl

/-- Exact rooted fiber bijection:
`Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) × Perm (Fin (d - 1)) ≃ RootedPerm m d hd`. -/
noncomputable def rootedFiberEquiv {m d : ℕ} (hd : 3 ≤ d) :
    Equiv.Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) × Equiv.Perm (Fin (d - 1)) ≃
      RootedPerm m d hd := by
  refine Equiv.ofBijective (buildRootedPerm hd)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · rintro ⟨σ₁, c₁, τ₁⟩ ⟨σ₂, c₂, τ₂⟩ h
    have hAC_set : ∀ (σ : Equiv.Perm (Fin (m + d))) (c : WeakComp (m + d + 1) (d - 1))
        (τ : Equiv.Perm (Fin (d - 1))) (p : Fin (m + 2 * d - 1)),
        d ≤ ((buildRootedPerm hd (σ, c, τ)).val ⟨p.val, by omega⟩).val ↔
          ∃ k : Fin (m + d), posAC hd c k = p := by
      intro σ c τ p
      constructor
      · intro hge
        rcases hq : (posEquiv hd c).symm p with k | j
        · refine ⟨k, ?_⟩
          have := (Equiv.symm_apply_eq (posEquiv hd c)).mp hq
          exact this.symm
        · have hp : posB hd c j = p := ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
          rw [← hp] at hge
          rw [buildRootedPerm_posB] at hge
          dsimp only at hge; omega
      · rintro ⟨k, rfl⟩
        rw [buildRootedPerm_posAC]; dsimp only; omega
    have hposAC_eq : ∀ k : Fin (m + d), posAC hd c₁ k = posAC hd c₂ k := by
      have hcard_lt : ∀ p : Fin (m + 2 * d - 1),
          (Finset.univ.filter fun k : Fin (m + d) => (posAC hd c₁ k).val < p.val).card =
          (Finset.univ.filter fun k : Fin (m + d) => (posAC hd c₂ k).val < p.val).card :=
        fun p => by
        have hS : ∀ (σ : Equiv.Perm (Fin (m + d))) (c : WeakComp (m + d + 1) (d - 1))
            (τ : Equiv.Perm (Fin (d - 1))),
            (Finset.univ.filter fun k : Fin (m + d) => (posAC hd c k).val < p.val).card =
            (Finset.univ.filter fun q : Fin (m + 2 * d - 1) =>
              q.val < p.val ∧
              d ≤ ((buildRootedPerm hd (σ, c, τ)).val ⟨q.val, by omega⟩).val).card :=
          fun σ c τ => Finset.card_bij (fun k _ => posAC hd c k)
            (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2,
              (hAC_set σ c τ (posAC hd c k)).mpr ⟨k, rfl⟩⟩)
            (fun k₁ _ k₂ _ heq => by
              have := (posEquiv hd c).injective (show posEquiv hd c (Sum.inl k₁) =
                posEquiv hd c (Sum.inl k₂) from heq)
              exact Sum.inl.inj this)
            (fun q hq => by
              rcases (Finset.mem_filter.mp hq).2 with ⟨hlt, hge⟩
              obtain ⟨k, rfl⟩ := (hAC_set σ c τ q).mp hge
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
        rw [hS σ₁ c₁ τ₁, hS σ₂ c₂ τ₂, h]
      have hrank : ∀ (c : WeakComp (m + d + 1) (d - 1)) (k : Fin (m + d)),
          (Finset.univ.filter fun k' : Fin (m + d) => 
            (posAC hd c k').val < (posAC hd c k).val).card =
            k.val := fun c k => by
        have hfil : Finset.univ.filter (fun k' : Fin (m + d) =>
            (posAC hd c k').val < (posAC hd c k).val) =
            Finset.univ.filter (fun k' : Fin (m + d) => k'.val < k.val) := by
          ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt; dsimp only [posAC] at hlt
            by_contra hge; push Not at hge
            have := gapSum_mono c hge; omega
          · intro hlt; dsimp only [posAC]
            have := gapSum_mono c (le_of_lt hlt); omega
        rw [hfil]
        trans (Finset.range k.val).card
        · refine Finset.card_bij (fun k' _ => k'.val)
            (fun k' hk' => Finset.mem_range.mpr (Finset.mem_filter.mp hk').2)
            (fun _ _ _ _ heq => Fin.ext heq)
            (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
        · exact Finset.card_range k.val
      intro k
      have hk_mem : ∃ k' : Fin (m + d), posAC hd c₂ k' = posAC hd c₁ k := by
        rw [← hAC_set σ₂ c₂ τ₂, ← h, hAC_set σ₁ c₁ τ₁]; exact ⟨k, rfl⟩
      obtain ⟨k', hk'⟩ := hk_mem
      have heq_val : k'.val = k.val := by
        rw [← hrank c₂ k', hk', ← hcard_lt (posAC hd c₁ k), hrank c₁ k]
      have : k' = k := Fin.ext heq_val
      subst this; exact hk'.symm
    have hc : c₁ = c₂ := by
      have hgs : ∀ k : Fin (m + d), gapSum c₁ k.val = gapSum c₂ k.val := fun k => by
        have := congrArg Fin.val (hposAC_eq k); dsimp only [posAC] at this; omega
      ext g
      by_cases hg_last : g.val = m + d
      · have hsum_last := gapSum_succ c₁ g
        have hsum_last2 := gapSum_succ c₂ g
        rw [hg_last, gapSum_last] at hsum_last hsum_last2
        have heq_prev :
            (∑ g' ∈ Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < m + d), c₁.val g') =
            (∑ g' ∈ Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < m + d),
              c₂.val g') := by
          have hfil : Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < m + d) =
              Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val ≤ m + d - 1) := by
            ext g'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfil]
          exact hgs ⟨m + d - 1, by omega⟩
        omega
      · have hlt : g.val < m + d := by have := g.isLt; omega
        have h1 := gapSum_succ c₁ g
        have h2 := gapSum_succ c₂ g
        have hgs_g : gapSum c₁ g.val = gapSum c₂ g.val := hgs ⟨g.val, hlt⟩
        by_cases hg0 : g.val = 0
        · have hemp : Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < g.val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro g' _; omega
          rw [hemp, Finset.sum_empty, zero_add] at h1 h2; omega
        · have hfil : Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val < g.val) =
              Finset.univ.filter (fun g' : Fin (m + d + 1) => g'.val ≤ g.val - 1) := by
            ext g'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfil] at h1 h2
          have hprev : gapSum c₁ (g.val - 1) = gapSum c₂ (g.val - 1) := hgs ⟨g.val - 1, by omega⟩
          change gapSum c₁ g.val = gapSum c₁ (g.val - 1) + c₁.val g at h1
          change gapSum c₂ g.val = gapSum c₂ (g.val - 1) + c₂.val g at h2
          omega
    subst hc
    have hσ : σ₁ = σ₂ := by
      ext k
      have h1 := buildRootedPerm_posAC hd σ₁ c₁ τ₁ k
      have h2 := buildRootedPerm_posAC hd σ₂ c₁ τ₂ k
      rw [h] at h1
      have hv := congrArg Fin.val (h1.symm.trans h2); dsimp only at hv; omega
    have hτ : τ₁ = τ₂ := by
      ext j
      have h1 := buildRootedPerm_posB hd σ₁ c₁ τ₁ j
      have h2 := buildRootedPerm_posB hd σ₂ c₁ τ₂ j
      rw [h] at h1
      have hv := congrArg Fin.val (h1.symm.trans h2); dsimp only at hv; omega
    subst hσ; subst hτ; rfl
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, card_weakComp (m + d + 1) (d - 1) (by omega),
      card_rootedPerm m d hd, show (d - 1) + (m + d + 1) - 1 = m + 2 * d - 1 by omega]
    have hchoose := Nat.choose_mul_factorial_mul_factorial
      (by omega : d - 1 ≤ m + 2 * d - 1)
    rw [show m + 2 * d - 1 - (d - 1) = m + d by omega] at hchoose
    linarith

/-! ### Exact Translation on Fibers and Lemma B -/

/-- For `π = buildRootedPerm hd (σ, c, τ)`, the number of `(A ∪ C)`-steps before `posB c j`
is exactly `(gapOf c j).val`. -/
lemma countAC_at_posB {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (c : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1))) (j : Fin (d - 1)) :
    let π := (buildRootedPerm hd (σ, c, τ)).val
    countA π (posB hd c j).val + countC π (posB hd c j).val = (gapOf c j).val := by
  intro π
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin (m + 2 * d) =>
        i.val < (posB hd c j).val ∧ d ≤ (π i).val ∧ (π i).val < d + m)
      (Finset.univ.filter fun i : Fin (m + 2 * d) =>
        i.val < (posB hd c j).val ∧ d + m ≤ (π i).val) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2.2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  change (Finset.univ.filter fun i : Fin (m + 2 * d) =>
      i.val < (posB hd c j).val ∧ d ≤ (π i).val ∧ (π i).val < d + m).card +
    (Finset.univ.filter fun i : Fin (m + 2 * d) =>
      i.val < (posB hd c j).val ∧ d + m ≤ (π i).val).card = (gapOf c j).val
  rw [← Finset.card_union_of_disjoint hdisj]
  have hun : (Finset.univ.filter fun i : Fin (m + 2 * d) =>
      i.val < (posB hd c j).val ∧ d ≤ (π i).val ∧ (π i).val < d + m) ∪
    (Finset.univ.filter fun i : Fin (m + 2 * d) =>
      i.val < (posB hd c j).val ∧ d + m ≤ (π i).val) =
    (Finset.univ.filter fun i : Fin (m + 2 * d) =>
      i.val < (posB hd c j).val ∧ d ≤ (π i).val) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hun]
  trans (Finset.range (gapOf c j).val).card
  · refine Finset.card_bij
      (fun i hi =>
        match (posEquiv hd c).symm ⟨i.val, by
          have := (Finset.mem_filter.mp hi).2.1; have := (posB hd c j).isLt; omega⟩ with
        | Sum.inl k => k.val
        | Sum.inr _ => 0)
      (fun i hi => by
        rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, hge⟩
        have hi_lt : i.val < m + 2 * d - 1 := by have := (posB hd c j).isLt; omega
        rcases hq : (posEquiv hd c).symm ⟨i.val, hi_lt⟩ with k | j'
        · dsimp only
          have hi_eq : posAC hd c k = ⟨i.val, hi_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
          have hlt' : (posAC hd c k).val < (posB hd c j).val := by rw [hi_eq]; exact hlt
          exact Finset.mem_range.mpr ((posAC_lt_posB_iff hd c k j).mp hlt')
        · have hi_eq : posB hd c j' = ⟨i.val, hi_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq).symm
          have hi_fin : i = ⟨(posB hd c j').val, by have := (posB hd c j').isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hi_eq).symm
          rw [hi_fin] at hge
          have hB := buildRootedPerm_posB hd σ c τ j'
          change (π ⟨(posB hd c j').val, _⟩) = _ at hB
          rw [hB] at hge; dsimp only at hge; omega)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1_lt : i₁.val < m + 2 * d - 1 := by
          have := (Finset.mem_filter.mp hi₁).2.1; have := (posB hd c j).isLt; omega
        have h2_lt : i₂.val < m + 2 * d - 1 := by
          have := (Finset.mem_filter.mp hi₂).2.1; have := (posB hd c j).isLt; omega
        rcases hq1 : (posEquiv hd c).symm ⟨i₁.val, h1_lt⟩ with k₁ | j₁
        · rcases hq2 : (posEquiv hd c).symm ⟨i₂.val, h2_lt⟩ with k₂ | j₂
          · simp only [hq1, hq2] at heq
            have hk : k₁ = k₂ := Fin.ext heq
            subst hk
            have e1 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq1).symm
            have e2 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq2).symm
            have hv : i₁.val = i₂.val := Fin.mk.inj (e1.symm.trans e2)
            exact Fin.ext hv
          · have hge := (Finset.mem_filter.mp hi₂).2.2
            have hi_eq : posB hd c j₂ = ⟨i₂.val, h2_lt⟩ :=
              ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq2).symm
            have hi_fin : i₂ = ⟨(posB hd c j₂).val, by have := (posB hd c j₂).isLt; omega⟩ := by
              ext; exact (congrArg Fin.val hi_eq).symm
            rw [hi_fin] at hge
            have hB := buildRootedPerm_posB hd σ c τ j₂
            change (π ⟨(posB hd c j₂).val, _⟩) = _ at hB
            rw [hB] at hge; dsimp only at hge; omega
        · have hge := (Finset.mem_filter.mp hi₁).2.2
          have hi_eq : posB hd c j₁ = ⟨i₁.val, h1_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp hq1).symm
          have hi_fin : i₁ = ⟨(posB hd c j₁).val, by have := (posB hd c j₁).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hi_eq).symm
          rw [hi_fin] at hge
          have hB := buildRootedPerm_posB hd σ c τ j₁
          change (π ⟨(posB hd c j₁).val, _⟩) = _ at hB
          rw [hB] at hge; dsimp only at hge; omega)
      (fun a ha => by
        have ha_lt : a < (gapOf c j).val := Finset.mem_range.mp ha
        have ha_md : a < m + d := by have := (gapOf c j).isLt; omega
        let k : Fin (m + d) := ⟨a, ha_md⟩
        let i : Fin (m + 2 * d) := ⟨(posAC hd c k).val, by have := (posAC hd c k).isLt; omega⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · exact (posAC_lt_posB_iff hd c k j).mpr ha_lt
        · have hAC := buildRootedPerm_posAC hd σ c τ k
          change π i = _ at hAC; rw [hAC]; dsimp only; omega
        · have hsym : (posEquiv hd c).symm (posAC hd c k) = Sum.inl k := by
            rw [Equiv.symm_apply_eq]; rfl
          change (match (posEquiv hd c).symm (posAC hd c k) with
            | Sum.inl k' => k'.val | Sum.inr _ => 0) = a
          rw [hsym])
  · exact Finset.card_range (gapOf c j).val

/-- Exact count of small `B`-steps in the first `gMax` gaps of `π = buildRootedPerm (σ, c, τ)`. -/
lemma card_smallB_prefix_lt {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (c : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1))) (gMax : ℕ) :
    let π := (buildRootedPerm hd (σ, c, τ)).val
    (Finset.univ.filter fun q : Fin (m + 2 * d) =>
      0 < (π q).val ∧ (π q).val < d ∧ countA π q.val + countC π q.val < gMax).card =
      ∑ g ∈ Finset.univ.filter (fun g : Fin (m + d + 1) => g.val < gMax), c.val g := by
  intro π
  trans (Finset.univ.filter fun j : Fin (d - 1) => (gapOf c j).val < gMax).card
  · refine Finset.card_bij
      (fun q hq =>
        match (posEquiv hd c).symm ⟨q.val, by
          have h1 := (Finset.mem_filter.mp hq).2.1
          have hlt := q.isLt
          by_contra hge
          have hq_eq : q = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hq_eq, (buildRootedPerm hd (σ, c, τ)).property] at h1; dsimp only at h1; omega⟩ with
        | Sum.inl _ => ⟨0, by omega⟩
        | Sum.inr j => j)
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, hlt⟩
        have hq_lt : q.val < m + 2 * d - 1 := by
          have := q.isLt; by_contra hge
          have hq_eq : q = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hq_eq, (buildRootedPerm hd (σ, c, τ)).property] at h1; dsimp only at h1; omega
        rcases heq : (posEquiv hd c).symm ⟨q.val, hq_lt⟩ with k | j
        · have hpos : posAC hd c k = ⟨q.val, hq_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp heq).symm
          have hq_fin : q = ⟨(posAC hd c k).val, by have := (posAC hd c k).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hpos).symm
          rw [hq_fin] at h2
          have hAC := buildRootedPerm_posAC hd σ c τ k
          change π ⟨(posAC hd c k).val, _⟩ = _ at hAC
          rw [hAC] at h2; dsimp only at h2; omega
        · have hpos : posB hd c j = ⟨q.val, hq_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp heq).symm
          have hq_val : q.val = (posB hd c j).val := (congrArg Fin.val hpos).symm
          rw [hq_val, countAC_at_posB hd σ c τ j] at hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      (fun q₁ hq₁ q₂ hq₂ heq => by
        have h1_lt : q₁.val < m + 2 * d - 1 := by
          have h1 := (Finset.mem_filter.mp hq₁).2.1; have := q₁.isLt; by_contra hge
          have : q₁ = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this, (buildRootedPerm hd (σ, c, τ)).property] at h1; dsimp only at h1; omega
        have h2_lt : q₂.val < m + 2 * d - 1 := by
          have h1 := (Finset.mem_filter.mp hq₂).2.1; have := q₂.isLt; by_contra hge
          have : q₂ = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this, (buildRootedPerm hd (σ, c, τ)).property] at h1; dsimp only at h1; omega
        rcases e1 : (posEquiv hd c).symm ⟨q₁.val, h1_lt⟩ with k₁ | j₁
        · have h2 := (Finset.mem_filter.mp hq₁).2.2.1
          have hpos : posAC hd c k₁ = ⟨q₁.val, h1_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp e1).symm
          have : q₁ = ⟨(posAC hd c k₁).val, by have := (posAC hd c k₁).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hpos).symm
          rw [this] at h2; have hAC := buildRootedPerm_posAC hd σ c τ k₁
          change π ⟨(posAC hd c k₁).val, _⟩ = _ at hAC; rw [hAC] at h2; dsimp only at h2; omega
        · rcases e2 : (posEquiv hd c).symm ⟨q₂.val, h2_lt⟩ with k₂ | j₂
          · have h2 := (Finset.mem_filter.mp hq₂).2.2.1
            have hpos : posAC hd c k₂ = ⟨q₂.val, h2_lt⟩ :=
              ((Equiv.symm_apply_eq (posEquiv hd c)).mp e2).symm
            have : q₂ = ⟨(posAC hd c k₂).val, by have := (posAC hd c k₂).isLt; omega⟩ := by
              ext; exact (congrArg Fin.val hpos).symm
            rw [this] at h2; have hAC := buildRootedPerm_posAC hd σ c τ k₂
            change π ⟨(posAC hd c k₂).val, _⟩ = _ at hAC; rw [hAC] at h2; dsimp only at h2; omega
          · simp only [e1, e2] at heq; subst heq
            have p1 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp e1).symm
            have p2 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp e2).symm
            have hv : q₁.val = q₂.val := Fin.mk.inj (p1.symm.trans p2)
            exact Fin.ext hv)
      (fun j hj => by
        let q : Fin (m + 2 * d) := ⟨(posB hd c j).val, by have := (posB hd c j).isLt; omega⟩
        have hB := buildRootedPerm_posB hd σ c τ j
        change π q = _ at hB
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · rw [hB]; dsimp only; omega
        · rw [hB]; dsimp only; omega
        · change countA π (posB hd c j).val + countC π (posB hd c j).val < gMax
          rw [countAC_at_posB hd σ c τ j]
          exact (Finset.mem_filter.mp hj).2
        · have hsym : (posEquiv hd c).symm (posB hd c j) = Sum.inr j := by
            rw [Equiv.symm_apply_eq]; rfl
          change (match (posEquiv hd c).symm (posB hd c j) with
            | Sum.inl _ => _ | Sum.inr j' => j') = j
          rw [hsym])
  · rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := gapOf c) (t := Finset.univ.filter (fun g : Fin (m + d + 1) => g.val < gMax))
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hfil : Finset.filter (fun j : Fin (d - 1) => gapOf c j = g)
        (Finset.univ.filter fun j : Fin (d - 1) => (gapOf c j).val < gMax) =
        Finset.univ.filter (fun j : Fin (d - 1) => gapOf c j = g) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro h; refine ⟨?_, h⟩; rw [h]; exact (Finset.mem_filter.mp hg).2
    rw [hfil, ← Finset.card_eq_sum_ones, card_gapOf_eq]

/-- Exact count of small `B`-steps in the last `gMax` gaps of `π = buildRootedPerm (σ, c, τ)`. -/
lemma card_smallB_suffix_lt {m d : ℕ} (hd : 3 ≤ d) (σ : Equiv.Perm (Fin (m + d)))
    (c : WeakComp (m + d + 1) (d - 1)) (τ : Equiv.Perm (Fin (d - 1))) (gMax : ℕ) :
    let π := (buildRootedPerm hd (σ, c, τ)).val
    (Finset.univ.filter fun q : Fin (m + 2 * d) =>
      0 < (π q).val ∧ (π q).val < d ∧
      (m - countA π q.val) + (d - countC π q.val) < gMax).card =
      ∑ g ∈ Finset.univ.filter (fun g : Fin (m + d + 1) => (m + d) - g.val < gMax), c.val g := by
  intro π
  have hroot := (buildRootedPerm hd (σ, c, τ)).property
  have hcard_eq :
      (Finset.univ.filter fun q : Fin (m + 2 * d) =>
        0 < (π q).val ∧ (π q).val < d ∧
        (m - countA π q.val) + (d - countC π q.val) < gMax).card =
      (Finset.univ.filter fun j : Fin (d - 1) => (m + d) - (gapOf c j).val < gMax).card := by
    refine Finset.card_bij
      (fun q hq =>
        match (posEquiv hd c).symm ⟨q.val, by
          have h1 := (Finset.mem_filter.mp hq).2.1; have := q.isLt; by_contra hge
          have : q = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this, hroot] at h1; dsimp only at h1; omega⟩ with
        | Sum.inl _ => ⟨0, by omega⟩
        | Sum.inr j => j)
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, hlt⟩
        have hq_lt : q.val < m + 2 * d - 1 := by
          have := q.isLt; by_contra hge
          have : q = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this, hroot] at h1; dsimp only at h1; omega
        have hA_le : countA π q.val ≤ m :=
          le_trans (countA_mono π (by omega)) (le_of_eq (count_at_last hd π hroot).1)
        have hC_le : countC π q.val ≤ d :=
          le_trans (countC_mono π (by omega)) (le_of_eq (count_at_last hd π hroot).2.2)
        rcases heq : (posEquiv hd c).symm ⟨q.val, hq_lt⟩ with k | j
        · have hpos : posAC hd c k = ⟨q.val, hq_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp heq).symm
          have : q = ⟨(posAC hd c k).val, by have := (posAC hd c k).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hpos).symm
          rw [this] at h2; have hAC := buildRootedPerm_posAC hd σ c τ k
          change π ⟨(posAC hd c k).val, _⟩ = _ at hAC; rw [hAC] at h2; dsimp only at h2; omega
        · dsimp only
          have hpos : posB hd c j = ⟨q.val, hq_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp heq).symm
          have hq_val : q.val = (posB hd c j).val := (congrArg Fin.val hpos).symm
          have hsum : countA π q.val + countC π q.val = (gapOf c j).val := by
            rw [hq_val]; exact countAC_at_posB hd σ c τ j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      (fun q₁ hq₁ q₂ hq₂ heq => by
        have h1_lt : q₁.val < m + 2 * d - 1 := by
          have h1 := (Finset.mem_filter.mp hq₁).2.1; have := q₁.isLt; by_contra hge
          have : q₁ = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this, hroot] at h1; dsimp only at h1; omega
        have h2_lt : q₂.val < m + 2 * d - 1 := by
          have h1 := (Finset.mem_filter.mp hq₂).2.1; have := q₂.isLt; by_contra hge
          have : q₂ = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this, hroot] at h1; dsimp only at h1; omega
        rcases e1 : (posEquiv hd c).symm ⟨q₁.val, h1_lt⟩ with k₁ | j₁
        · have h2 := (Finset.mem_filter.mp hq₁).2.2.1
          have hpos : posAC hd c k₁ = ⟨q₁.val, h1_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd c)).mp e1).symm
          have : q₁ = ⟨(posAC hd c k₁).val, by have := (posAC hd c k₁).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hpos).symm
          rw [this] at h2; have hAC := buildRootedPerm_posAC hd σ c τ k₁
          change π ⟨(posAC hd c k₁).val, _⟩ = _ at hAC; rw [hAC] at h2; dsimp only at h2; omega
        · rcases e2 : (posEquiv hd c).symm ⟨q₂.val, h2_lt⟩ with k₂ | j₂
          · have h2 := (Finset.mem_filter.mp hq₂).2.2.1
            have hpos : posAC hd c k₂ = ⟨q₂.val, h2_lt⟩ :=
              ((Equiv.symm_apply_eq (posEquiv hd c)).mp e2).symm
            have : q₂ = ⟨(posAC hd c k₂).val, by have := (posAC hd c k₂).isLt; omega⟩ := by
              ext; exact (congrArg Fin.val hpos).symm
            rw [this] at h2; have hAC := buildRootedPerm_posAC hd σ c τ k₂
            change π ⟨(posAC hd c k₂).val, _⟩ = _ at hAC; rw [hAC] at h2; dsimp only at h2; omega
          · simp only [e1, e2] at heq; subst heq
            have p1 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp e1).symm
            have p2 := ((Equiv.symm_apply_eq (posEquiv hd c)).mp e2).symm
            have hv : q₁.val = q₂.val := Fin.mk.inj (p1.symm.trans p2)
            exact Fin.ext hv)
      (fun j hj => by
        let q : Fin (m + 2 * d) := ⟨(posB hd c j).val, by have := (posB hd c j).isLt; omega⟩
        have hB := buildRootedPerm_posB hd σ c τ j
        change π q = _ at hB
        have hA_le : countA π (posB hd c j).val ≤ m :=
          le_trans (countA_mono π (by have := (posB hd c j).isLt; omega))
            (le_of_eq (count_at_last hd π hroot).1)
        have hC_le : countC π (posB hd c j).val ≤ d :=
          le_trans (countC_mono π (by have := (posB hd c j).isLt; omega))
            (le_of_eq (count_at_last hd π hroot).2.2)
        have hsum : countA π (posB hd c j).val + countC π (posB hd c j).val = (gapOf c j).val :=
          countAC_at_posB hd σ c τ j
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · rw [hB]; dsimp only; omega
        · rw [hB]; dsimp only; omega
        · change (m - countA π (posB hd c j).val) + (d - countC π (posB hd c j).val) < gMax
          omega
        · have hsym : (posEquiv hd c).symm (posB hd c j) = Sum.inr j := by
            rw [Equiv.symm_apply_eq]; rfl
          change (match (posEquiv hd c).symm (posB hd c j) with
            | Sum.inl _ => _ | Sum.inr j' => j') = j
          rw [hsym])
  rw [hcard_eq, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := gapOf c)
      (t := Finset.univ.filter (fun g : Fin (m + d + 1) => (m + d) - g.val < gMax))
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hfil : Finset.filter (fun j : Fin (d - 1) => gapOf c j = g)
      (Finset.univ.filter fun j : Fin (d - 1) => (m + d) - (gapOf c j).val < gMax) =
      Finset.univ.filter (fun j : Fin (d - 1) => gapOf c j = g) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro h; refine ⟨?_, h⟩; rw [h]; exact (Finset.mem_filter.mp hg).2
  rw [hfil, ← Finset.card_eq_sum_ones, card_gapOf_eq]

/-- **Lemma B (Case B Tail Bound, Eq. 4)**:
For all `1 ≤ m`, `3 ≤ d`, and `1 / d < δ ≤ 1 - 1 / d`, the fraction of rooted permutations
satisfying the Case B condition (B1 or B2) is at most
`2 * (e * ((d - 1 + δ² * d * n) / (n - 1))) ^ tStar`. -/
theorem giantStep_caseB_prob_le {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ_gt : 1 / (d : ℝ) < δ) (hδ_le : δ ≤ 1 - 1 / (d : ℝ)) :
    let tStar : ℕ := ⌊((d : ℝ) - 1) / (δ * (d : ℝ))⌋₊ + 1
    let gMax : ℕ := ⌈δ * (m : ℝ)⌉₊ + ⌈δ * (d : ℝ)⌉₊ - 1
    ((Finset.univ.filter fun π : RootedPerm m d hd =>
      tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
        0 < (π.val q).val ∧ (π.val q).val < d ∧
        countA π.val q.val + countC π.val q.val < gMax).card ∨
      tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
        0 < (π.val q).val ∧ (π.val q).val < d ∧
        (m - countA π.val q.val) + (d - countC π.val q.val) < gMax).card).card : ℝ) /
      (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
      2 * (Real.exp 1 *
        (((d : ℝ) - 1 + δ ^ 2 * (d : ℝ) * ((m + 2 * d : ℕ) : ℝ)) /
          ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar := by
  intro tStar gMax
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ_gt
  have hδd_gt1 : 1 < δ * (d : ℝ) := by rwa [div_lt_iff₀ hd_pos] at hδ_gt
  have hδ1 : δ < 1 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have htStar_le : tStar ≤ d - 1 := by
    have hlt : ((d : ℝ) - 1) / (δ * (d : ℝ)) < ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, div_lt_iff₀ (by positivity)]
      nlinarith
    have hfl : ⌊((d : ℝ) - 1) / (δ * (d : ℝ))⌋₊ < d - 1 :=
      (Nat.floor_lt (div_nonneg hd1_pos.le (by positivity))).mpr hlt
    omega
  have hgMax_pos : 1 ≤ gMax := by
    have h1 : 1 ≤ ⌈δ * (m : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := (Nat.ceil_eq_zero.mp h0); nlinarith)
    have h2 : 1 ≤ ⌈δ * (d : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := (Nat.ceil_eq_zero.mp h0); nlinarith)
    omega
  have hgMax_le : gMax ≤ m + d := by
    have h1 : ⌈δ * (m : ℝ)⌉₊ ≤ m := Nat.ceil_le.mpr (by nlinarith)
    have h2 : ⌈δ * (d : ℝ)⌉₊ ≤ d := Nat.ceil_le.mpr (by nlinarith)
    omega
  let G1 : Finset (Fin (m + d + 1)) := Finset.univ.filter fun g => g.val < gMax
  let G2 : Finset (Fin (m + d + 1)) := Finset.univ.filter fun g => (m + d) - g.val < gMax
  have hG1_card : G1.card = gMax := by
    trans (Finset.range gMax).card
    · refine Finset.card_bij (fun g _ => g.val)
        (fun g hg => Finset.mem_range.mpr (Finset.mem_filter.mp hg).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
    · exact Finset.card_range gMax
  have hG2_card : G2.card = gMax := by
    trans (Finset.range gMax).card
    · refine Finset.card_bij (fun g _ => (m + d) - g.val)
        (fun g hg => Finset.mem_range.mpr (Finset.mem_filter.mp hg).2)
        (fun g₁ _ g₂ _ h => Fin.ext (by have := g₁.isLt; have := g₂.isLt; omega))
        (fun a ha => ⟨⟨(m + d) - a, by have := Finset.mem_range.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := Finset.mem_range.mp ha; dsimp only; omega⟩, by
          have := Finset.mem_range.mp ha; dsimp only; omega⟩)
    · exact Finset.card_range gMax
  have htransfer :
      ((Finset.univ.filter fun π : RootedPerm m d hd =>
        tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          0 < (π.val q).val ∧ (π.val q).val < d ∧
          countA π.val q.val + countC π.val q.val < gMax).card ∨
        tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          0 < (π.val q).val ∧ (π.val q).val < d ∧
          (m - countA π.val q.val) + (d - countC π.val q.val) < gMax).card).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
      ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
          tStar ≤ ∑ g ∈ G1, c.val g).card : ℝ) /
        (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) +
      ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
          tStar ≤ ∑ g ∈ G2, c.val g).card : ℝ) /
        (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
    let P_fiber : Equiv.Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) ×
        Equiv.Perm (Fin (d - 1)) → Prop := fun x =>
      tStar ≤ ∑ g ∈ G1, x.2.1.val g ∨ tStar ≤ ∑ g ∈ G2, x.2.1.val g
    have hcard_eq :
        (Finset.univ.filter fun π : RootedPerm m d hd =>
          tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            countA π.val q.val + countC π.val q.val < gMax).card ∨
          tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            (m - countA π.val q.val) + (d - countC π.val q.val) < gMax).card).card =
        (Finset.univ.filter P_fiber).card := by
      refine Finset.card_bij (fun π _ => (rootedFiberEquiv hd).symm π)
        (fun π hπ => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          set x := (rootedFiberEquiv hd).symm π with hx
          have hπ_eq : π = buildRootedPerm hd x :=
            ((rootedFiberEquiv hd).apply_symm_apply π).symm
          have hcond := (Finset.mem_filter.mp hπ).2
          rw [hπ_eq] at hcond
          rcases hcond with h1 | h2
          · left; rwa [card_smallB_prefix_lt hd x.1 x.2.1 x.2.2 gMax] at h1
          · right; rwa [card_smallB_suffix_lt hd x.1 x.2.1 x.2.2 gMax] at h2)
        (fun _ _ _ _ heq => (rootedFiberEquiv hd).symm.injective heq)
        (fun x hx => by
          refine ⟨buildRootedPerm hd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rcases (Finset.mem_filter.mp hx).2 with h1 | h2
            · left; rwa [card_smallB_prefix_lt hd x.1 x.2.1 x.2.2 gMax]
            · right; rwa [card_smallB_suffix_lt hd x.1 x.2.1 x.2.2 gMax]
          · exact (rootedFiberEquiv hd).symm_apply_apply x)
    have hprod_le : (Finset.univ.filter P_fiber).card ≤
        Nat.factorial (m + d) * Nat.factorial (d - 1) *
          ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G1, c.val g).card +
           (Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G2, c.val g).card) := by
      let S_c := (Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
        tStar ≤ ∑ g ∈ G1, c.val g ∨ tStar ≤ ∑ g ∈ G2, c.val g)
      have hfac : (Finset.univ.filter P_fiber).card =
          Nat.factorial (m + d) * Nat.factorial (d - 1) * S_c.card := by
        trans ((Finset.univ : Finset (Equiv.Perm (Fin (m + d)))) ×ˢ
          (S_c ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (d - 1)))))).card
        · congr 1; ext ⟨σ, c, τ⟩
          simp [P_fiber, S_c]
        · rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
            Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
          ring
      rw [hfac]
      refine Nat.mul_le_mul_left _ ?_
      have hun : S_c = (Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
            tStar ≤ ∑ g ∈ G1, c.val g) ∪
          (Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
            tStar ≤ ∑ g ∈ G2, c.val g) := by
        ext c; simp [S_c]
      rw [hun]
      exact Finset.card_union_le _ _
    have hden_eq : (Nat.factorial (m + 2 * d - 1) : ℝ) =
        (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      have hnat : Nat.factorial (m + 2 * d - 1) =
          Nat.factorial (m + d) * Nat.factorial (d - 1) *
            Fintype.card (WeakComp (m + d + 1) (d - 1)) := by
        rw [card_weakComp (m + d + 1) (d - 1) (by omega),
          show (d - 1) + (m + d + 1) - 1 = m + 2 * d - 1 by omega]
        have hchoose := Nat.choose_mul_factorial_mul_factorial
          (by omega : d - 1 ≤ m + 2 * d - 1)
        rw [show m + 2 * d - 1 - (d - 1) = m + d by omega] at hchoose
        linarith
      exact_mod_cast hnat
    rw [hcard_eq, hden_eq]
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
      positivity
    have hW_pos : (0 : ℝ) < (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      rw [card_weakComp (m + d + 1) (d - 1) (by omega)]
      exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ (d - 1) + (m + d + 1) - 1)
    have hprod_R : ((Finset.univ.filter P_fiber).card : ℝ) ≤
        ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ)) *
          (((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G1, c.val g).card : ℝ) +
           ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G2, c.val g).card : ℝ)) := by exact_mod_cast hprod_le
    rw [← add_div]
    calc ((Finset.univ.filter P_fiber).card : ℝ) /
          (((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ)) *
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ))
        ≤ (((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ)) *
            (((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
                tStar ≤ ∑ g ∈ G1, c.val g).card : ℝ) +
             ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
                tStar ≤ ∑ g ∈ G2, c.val g).card : ℝ))) /
          (((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ)) *
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) :=
          div_le_div_of_nonneg_right hprod_R (mul_pos hfac_pos hW_pos).le
      _ = (((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G1, c.val g).card : ℝ) +
           ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G2, c.val g).card : ℝ)) /
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) :=
          mul_div_mul_left _ _ hfac_pos.ne'
  have htail : ∀ G : Finset (Fin (m + d + 1)), G.card = gMax →
      ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
          tStar ≤ ∑ g ∈ G, c.val g).card : ℝ) /
        (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) ≤
      (Real.exp 1 *
        (((d : ℝ) - 1 + δ ^ 2 * (d : ℝ) * ((m + 2 * d : ℕ) : ℝ)) /
          ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar := fun G hGc => by
    have h1 := weakComp_subset_ge_prob_le (M := m + d + 1) (r := d - 1) (t := tStar)
      (by omega) G (by rw [hGc]; exact hgMax_pos) htStar_le
    rw [hGc, show (d - 1) + (m + d + 1) - 1 = m + 2 * d - 1 by omega] at h1
    have h2 := choose_add_sub_one_le_exp_pow (t := tStar) (g := gMax) (by omega) hgMax_pos
    have h3 : (Nat.choose (tStar + gMax - 1) tStar : ℝ) *
        (((d - 1 : ℕ) : ℝ) / ((m + 2 * d - 1 : ℕ) : ℝ)) ^ tStar ≤
        (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
          (((d - 1 : ℕ) : ℝ) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hgMax_lt : (gMax : ℝ) < δ * ((m + 2 * d : ℕ) : ℝ) := by
      have hc1 : (⌈δ * (m : ℝ)⌉₊ : ℝ) < δ * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hc2 : (⌈δ * (d : ℝ)⌉₊ : ℝ) < δ * (d : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hcast : (gMax : ℝ) = (⌈δ * (m : ℝ)⌉₊ : ℝ) + (⌈δ * (d : ℝ)⌉₊ : ℝ) - 1 := by
        dsimp only [gMax]
        have : 1 ≤ ⌈δ * (m : ℝ)⌉₊ + ⌈δ * (d : ℝ)⌉₊ := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hcast]; push_cast; nlinarith
    have htStar_gt : ((d : ℝ) - 1) / (δ * (d : ℝ)) < (tStar : ℝ) := by
      dsimp only [tStar]; push_cast; exact Nat.lt_floor_add_one _
    have hbase_le : (1 + (gMax : ℝ) / (tStar : ℝ))
        * (((d - 1 : ℕ) : ℝ) / ((m + 2 * d - 1 : ℕ) : ℝ)) ≤
        ((d : ℝ) - 1 + δ ^ 2 * (d : ℝ) * ((m + 2 * d : ℕ) : ℝ)) / ((m + 2 * d - 1 : ℕ) : ℝ) := by
      have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
      rw [hd1_eq, ← mul_div_assoc]
      have hN_pos : (0 : ℝ) < ((m + 2 * d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m + 2 * d - 1)
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      have htStar_pos : (0 : ℝ) < (tStar : ℝ) := by exact_mod_cast (by omega : 0 < tStar)
      have hfrac : (gMax : ℝ) / (tStar : ℝ) * ((d : ℝ) - 1) ≤
          δ ^ 2 * (d : ℝ) * ((m + 2 * d : ℕ) : ℝ) := by
        have hstep1 : ((d : ℝ) - 1) / (tStar : ℝ) < δ * (d : ℝ) := by
          rw [div_lt_iff₀ htStar_pos]
          have := (div_lt_iff₀ (by positivity)).mp htStar_gt
          linarith
        have hstep2 : (gMax : ℝ) / (tStar : ℝ) * ((d : ℝ) - 1) =
            (gMax : ℝ) * (((d : ℝ) - 1) / (tStar : ℝ)) := by ring
        rw [hstep2]
        have : (gMax : ℝ) * (((d : ℝ) - 1) / (tStar : ℝ)) ≤
            (δ * ((m + 2 * d : ℕ) : ℝ)) * (δ * (d : ℝ)) :=
          mul_le_mul hgMax_lt.le hstep1.le (by positivity) (by positivity)
        linarith
      linarith
    have h4 : (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
        (((d - 1 : ℕ) : ℝ) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar ≤
        (Real.exp 1 * (((d : ℝ) - 1 + δ ^ 2 * (d : ℝ) * ((m + 2 * d : ℕ) : ℝ)) /
          ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar := by
      refine pow_le_pow_left₀ (by positivity) ?_ tStar
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbase_le (Real.exp_pos 1).le
    exact le_trans h1 (le_trans h3 h4)
  have hB1 := htail G1 hG1_card
  have hB2 := htail G2 hG2_card
  linarith

end GiantStepFiber

end Rwd
