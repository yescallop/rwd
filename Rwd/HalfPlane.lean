/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Rwd.Conjecture

/-!
# General Upper Bounds, Half-Plane Regime, and Crossing Obstructions

This file establishes general structural results valid for all `n ≥ 3`:
* Collinear degeneration (`StepList.treatProb_eq_zero_of_collinear`): if all steps are collinear
  (`n ≥ 2`), then `p(s) = 0`.
* Opposite-pair obstruction (`StepList.treatProb_le_one_sub_two_div_of_opposite`): if two distinct
  steps point in opposite directions (`n ≥ 3`), then `p(s) ≤ 1 - 2 / (n - 1)`.
* Closed Half-Plane / Cycle Lemma Bound (`StepList.treatProb_le_of_closedHalfPlane`): if some step
  `s_k` is separated from all other steps by a line through the origin (`ℓ(s_k) > 0` and
  `ℓ(s_j) ≤ 0` for all `j ≠ k`, i.e., Tukey depth `1`), then `p(s) ≤ 2 / (n - 1)`.
  In particular, `conjecturedList n hn` lies in the open half-plane cone
  (`conjecturedList_hasOpenHalfPlane`), showing it is a local maximizer for every `n ≥ 3`, and
  reducing `MainConjecture` to step lists of Tukey depth `≥ 2`
  (`mainConjecture_iff_not_hasClosedHalfPlane`).
* Full-Dimensional Open Cone of Maximizers (`StepList.treatProb_eq_of_openHalfPlane_generic`): if
  `ℓ(s_k) > 0`, `ℓ(s_j) < 0` for all `j ≠ k`, and `det2 (s_k) (∑_{j ∈ S} s_j) ≠ 0` for every
  nonempty proper subset `S ⊂ Fin n \ {k}`, then `p(s) = 2 / (n - 1)`.
* Monotone Two-Chain Crossing Lemma (`StepList.not_isSimpleWalk_of_twoChain_cross`): any walk
  decomposing into a strictly descending chain, a strictly ascending chain, and a closing edge `e`
  with an inward-crossing turnaround `det2 a_p b_1 > 0` is not simple.
-/

@[expose] public section

namespace Rwd

namespace StepList

/-! ### Collinear degeneration and opposite-pair obstruction -/

/-- If all `n ≥ 2` steps of `s` are collinear, every walk backtracks and `p(s) = 0`. -/
theorem treatProb_eq_zero_of_collinear {n : ℕ} (hn : 2 ≤ n) (s : StepList n)
    (hcol : ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0) :
    s.treatProb = 0 := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  let i0 : Fin n := ⟨0, hn0⟩
  have hcol0 : ∀ i : Fin n, ∃ r : ℝ, s.steps i = r • s.steps i0 := fun i =>
    exists_smul_of_det2_eq_zero (s.nonzero i0) (hcol i0 i)
  choose r hr using hcol0
  have hr_ne : ∀ i : Fin n, r i ≠ 0 := fun i h0 =>
    s.nonzero i (by rw [hr i, h0, zero_smul])
  have hsum_r : ∑ i : Fin n, r i = 0 := by
    have hsum : (∑ i : Fin n, r i) • s.steps i0 = 0 := by
      rw [Finset.sum_smul]
      simpa [← hr] using s.sum_eq_zero
    exact (smul_eq_zero.mp hsum).resolve_right (s.nonzero i0)
  have hnone : ∀ π : Equiv.Perm (Fin n), ¬ s.IsSimpleWalk π := by
    intro π
    have hsumπ : ∑ j : Fin n, r (π j) = 0 := by
      rw [Equiv.sum_comp π r, hsum_r]
    have hex_pos : ∃ j : Fin n, 0 < r (π j) := by
      by_contra h
      push Not at h
      have hlt : ∀ j : Fin n, r (π j) < 0 := fun j => lt_of_le_of_ne (h j) (hr_ne (π j))
      have hneg : ∑ j : Fin n, r (π j) < 0 :=
        Finset.sum_neg (fun j _ => hlt j) ⟨i0, Finset.mem_univ _⟩
      linarith
    have hex_neg : ∃ j : Fin n, r (π j) < 0 := by
      by_contra h
      push Not at h
      have hgt : ∀ j : Fin n, 0 < r (π j) := fun j => lt_of_le_of_ne (h j) (hr_ne (π j)).symm
      have hpos : 0 < ∑ j : Fin n, r (π j) :=
        Finset.sum_pos (fun j _ => hgt j) ⟨i0, Finset.mem_univ _⟩
      linarith
    have hflip : ∃ j : Fin n, 0 < r (π j) ∧ r (π (finRotate n j)) < 0 := by
      by_contra h
      push Not at h
      have hstep : ∀ j : Fin n, 0 < r (π j) → 0 < r (π (j + 1)) := fun j hj => by
        have hle := h j hj
        rw [finRotate_apply] at hle
        exact lt_of_le_of_ne hle (hr_ne (π (j + 1))).symm
      obtain ⟨j0, hj0⟩ := hex_pos
      have hall_add : ∀ (k : ℕ) (hk : k < n), 0 < r (π (j0 + ⟨k, hk⟩)) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h0 : (⟨0, hk⟩ : Fin n) = 0 := Fin.ext rfl
          simpa [h0] using hj0
        | succ k ih =>
          intro hk
          have hk' : k < n := Nat.lt_of_succ_lt hk
          have h1 : (⟨k + 1, hk⟩ : Fin n) = ⟨k, hk'⟩ + 1 := by
            apply Fin.ext
            simp [Fin.val_add, Nat.mod_eq_of_lt hk]
          rw [h1, ← add_assoc]
          exact hstep _ (ih hk')
      obtain ⟨j1, hj1⟩ := hex_neg
      have hpos1 := hall_add (j1 - j0).val (j1 - j0).isLt
      rw [Fin.eta, add_sub_cancel] at hpos1
      linarith
    obtain ⟨j, hjpos, hjneg⟩ := hflip
    let c : ℝ := (-r (π (finRotate n j))) / r (π j)
    have hc : 0 < c := div_pos (neg_pos.mpr hjneg) hjpos
    have hopp : s.steps (π (finRotate n j)) = (-c) • s.steps (π j) := by
      rw [hr (π (finRotate n j)), hr (π j), smul_smul]
      congr 1
      dsimp only [c]
      field_simp [hjpos.ne']
    exact s.not_isSimpleWalk_of_opposite_adj π j hc hopp
  have : IsEmpty {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} := ⟨fun ⟨π, h⟩ => hnone π h⟩
  simp [treatProb]

/-- If two distinct steps of `s` (`n ≥ 3`) point in opposite directions, then
`p(s) ≤ 1 - 2 / (n - 1)`. -/
theorem treatProb_le_one_sub_two_div_of_opposite {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    {a b : Fin n} (hab : a ≠ b) {c : ℝ} (hc : 0 < c) (hopp : s.steps b = (-c) • s.steps a) :
    s.treatProb ≤ 1 - 2 / ((n : ℝ) - 1) := by
  classical
  let CycAdj : Equiv.Perm (Fin n) → Prop := fun π =>
    π⁻¹ b = cyclicShift n (π⁻¹ a) ∨ π⁻¹ a = cyclicShift n (π⁻¹ b)
  have hdisj : Disjoint (Finset.univ.filter s.IsSimpleWalk) (Finset.univ.filter CycAdj) := by
    rw [Finset.disjoint_filter]
    rintro π _ hsimp (h1 | h2)
    · let j : Fin n := π⁻¹ a
      have hπj : π j = a := by simp [j]
      have hπj' : π (finRotate n j) = b := by
        have : finRotate n j = π⁻¹ b := h1.symm
        rw [this]; simp
      exact s.not_isSimpleWalk_of_opposite_adj π j hc (by rw [hπj, hπj']; exact hopp) hsimp
    · let j : Fin n := π⁻¹ b
      have hπj : π j = b := by simp [j]
      have hπj' : π (finRotate n j) = a := by
        have : finRotate n j = π⁻¹ a := h2.symm
        rw [this]; simp
      have hopp' : s.steps a = (-c⁻¹) • s.steps b := by
        rw [hopp, smul_smul]
        have : (-c⁻¹) * (-c) = 1 := by field_simp [hc.ne']
        rw [this, one_smul]
      exact s.not_isSimpleWalk_of_opposite_adj π j (inv_pos.mpr hc)
        (by rw [hπj, hπj']; exact hopp') hsimp
  have hsum_le :
      (Finset.univ.filter s.IsSimpleWalk).card + (Finset.univ.filter CycAdj).card ≤
        Nat.factorial n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hle := Finset.card_le_univ
      ((Finset.univ.filter s.IsSimpleWalk) ∪ (Finset.univ.filter CycAdj))
    rwa [Fintype.card_perm, Fintype.card_fin] at hle
  have hsum_real :
      (Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} : ℝ) +
        (Nat.card {π : Equiv.Perm (Fin n) // CycAdj π} : ℝ) ≤ (Nat.factorial n : ℝ) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast hsum_le
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have hdiv :
      (Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} : ℝ) / (Nat.factorial n : ℝ) +
        (Nat.card {π : Equiv.Perm (Fin n) // CycAdj π} : ℝ) / (Nat.factorial n : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hfac_pos]
    exact hsum_real
  have hcyc := card_perm_cycAdj hn hab
  change s.treatProb +
      (Nat.card {π : Equiv.Perm (Fin n) // CycAdj π} : ℝ) / (Nat.factorial n : ℝ) ≤ 1 at hdiv
  linarith

/-! ### Closed and open half-plane conditions (Tukey depth 1) -/

/-- A step list `s` satisfies the *closed half-plane condition* (equivalently, Tukey depth `1`) if
some step `s_k` is strictly positive under a linear functional `ℓ : ℝ² →ₗ[ℝ] ℝ` while all other
steps satisfy `ℓ(s_j) ≤ 0`. -/
def HasClosedHalfPlane {n : ℕ} (s : StepList n) : Prop :=
  ∃ (k : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ), 0 < ℓ (s.steps k) ∧ ∀ j : Fin n, j ≠ k → ℓ (s.steps j) ≤ 0

/-- A step list `s` satisfies the *open half-plane condition* if some step `s_k` is strictly
positive under a linear functional `ℓ : ℝ² →ₗ[ℝ] ℝ` while all other steps are strictly negative. -/
def HasOpenHalfPlane {n : ℕ} (s : StepList n) : Prop :=
  ∃ (k : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ), 0 < ℓ (s.steps k) ∧ ∀ j : Fin n, j ≠ k → ℓ (s.steps j) < 0

lemma HasOpenHalfPlane.hasClosedHalfPlane {n : ℕ} {s : StepList n} (h : s.HasOpenHalfPlane) :
    s.HasClosedHalfPlane :=
  let ⟨k, ℓ, hk, hj⟩ := h
  ⟨k, ℓ, hk, fun j hjk => (hj j hjk).le⟩

lemma hasClosedHalfPlane_relabel {n : ℕ} (s : StepList n) (σ : Equiv.Perm (Fin n)) :
    (s.relabel σ).HasClosedHalfPlane ↔ s.HasClosedHalfPlane := by
  constructor
  · rintro ⟨k, ℓ, hk, hj⟩
    refine ⟨σ k, ℓ, hk, fun j hne => ?_⟩
    have hne' : σ⁻¹ j ≠ k := fun h => hne (by rw [← h]; simp)
    simpa [relabel] using hj (σ⁻¹ j) hne'
  · rintro ⟨k, ℓ, hk, hj⟩
    refine ⟨σ⁻¹ k, ℓ, by simpa [relabel] using hk, fun j hne => ?_⟩
    have hne' : σ j ≠ k := fun h => hne (by rw [← h]; simp)
    exact hj (σ j) hne'

lemma hasClosedHalfPlane_mapLinear {n : ℕ} (s : StepList n) (A : Plane ≃ₗ[ℝ] Plane) :
    (s.mapLinear A).HasClosedHalfPlane ↔ s.HasClosedHalfPlane := by
  constructor
  · rintro ⟨k, ℓ, hk, hj⟩
    exact ⟨k, ℓ.comp A.toLinearMap, hk, hj⟩
  · rintro ⟨k, ℓ, hk, hj⟩
    refine ⟨k, ℓ.comp A.symm.toLinearMap, ?_, ?_⟩
    · simpa [mapLinear] using hk
    · intro j hjk; simpa [mapLinear] using hj j hjk

/-! ### Cycle-lemma double counting on tail permutations -/

/-- Embed a permutation of the tail `Fin m` into `Equiv.Perm (Fin (m + 1))` fixing `0`. -/
private def embedTail {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

@[simp]
private lemma embedTail_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : embedTail σ 0 = 0 := rfl

@[simp]
private lemma embedTail_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    embedTail σ i.succ = (σ i).succ := rfl

/-- Extract the tail permutation on `Fin m` from any `π : Equiv.Perm (Fin (m + 1))` fixing `0`. -/
private def tailOfFixZero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = 0) :
    Equiv.Perm (Fin m) where
  toFun i := (π i.succ).pred (fun h => Fin.succ_ne_zero i (π.injective (h.trans h0.symm)))
  invFun i := (π⁻¹ i.succ).pred (fun h =>
    have hinv0 : π⁻¹ 0 = 0 := (Equiv.symm_apply_eq π).mpr h0.symm
    Fin.succ_ne_zero i (π⁻¹.injective (h.trans hinv0.symm)))
  left_inv i := Fin.succ_injective _ (by simp)
  right_inv i := Fin.succ_injective _ (by simp)

private lemma embedTail_tailOfFixZero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = 0) :
    embedTail (tailOfFixZero π h0) = π := by
  ext x
  refine Fin.cases (by simp [h0]) (fun i => by simp [tailOfFixZero]) x

private lemma tailOfFixZero_embedTail {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    tailOfFixZero (embedTail σ) (embedTail_zero σ) = σ := by
  ext i; simp [tailOfFixZero]

private lemma dihedralHom_r_mul_neg {m : ℕ} (r : Fin (m + 1)) :
    dihedralHom m (.r r) * dihedralHom m (.r (-r)) = 1 :=
  Equiv.ext fun i => by change (i + (-r)) + r = i; abel

private lemma dihedralHom_r_neg_mul {m : ℕ} (r : Fin (m + 1)) :
    dihedralHom m (.r (-r)) * dihedralHom m (.r r) = 1 :=
  Equiv.ext fun i => by change (i + r) + (-r) = i; abel

/-- By cyclic-shift invariance, `p(s)` equals the fraction of tail permutations `σ ∈ S_m` whose
extended walk `embedTail σ` (starting with step `0`) is simple. -/
private lemma treatProb_eq_embedTail {m : ℕ} (s : StepList (m + 1)) :
    s.treatProb =
      (Nat.card {σ : Equiv.Perm (Fin m) // s.IsSimpleWalk (embedTail σ)} : ℝ) /
        (Nat.factorial m : ℝ) := by
  have hfix0 : ∀ π : Equiv.Perm (Fin (m + 1)),
      (π * dihedralHom m (.r (π⁻¹ 0))) 0 = 0 := fun π => by
    change π ((0 : Fin (m + 1)) + π⁻¹ 0) = 0
    rw [zero_add]; simp [Equiv.Perm.inv_def]
  let e : Equiv.Perm (Fin m) × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun ⟨σ, r⟩ => embedTail σ * dihedralHom m (.r (-r))
      invFun := fun π => (tailOfFixZero (π * dihedralHom m (.r (π⁻¹ 0))) (hfix0 π), π⁻¹ 0)
      left_inv := fun ⟨σ, r⟩ => by
        have hinv0 : (embedTail σ * dihedralHom m (.r (-r)))⁻¹ 0 = r := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
          symm
          change embedTail σ (r + (-r)) = 0
          rw [add_neg_cancel, embedTail_zero]
        have hmul : (embedTail σ * dihedralHom m (.r (-r))) * dihedralHom m (.r r) =
            embedTail σ := by
          rw [mul_assoc, dihedralHom_r_neg_mul, mul_one]
        apply Prod.ext
        · ext i
          simp only [tailOfFixZero, hinv0, hmul, Equiv.coe_fn_mk, embedTail_succ, Fin.pred_succ]
        · exact hinv0
      right_inv := fun π => by
        dsimp only
        rw [embedTail_tailOfFixZero, mul_assoc, dihedralHom_r_mul_neg, mul_one] }
  have he_simp : ∀ p : Equiv.Perm (Fin m) × Fin (m + 1),
      s.IsSimpleWalk (e p) ↔ s.IsSimpleWalk (embedTail p.1) := fun ⟨σ, r⟩ => by
    have hg : dihedralHom m (.r (-r)) ∈ dihedralSubgroup (m + 1) := by
      rw [← range_dihedralHom m]; exact ⟨.r (-r), rfl⟩
    exact s.isSimpleWalk_comp_dihedral (embedTail σ) hg
  have hcard : Nat.card {π : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk π} =
      Nat.card {σ : Equiv.Perm (Fin m) // s.IsSimpleWalk (embedTail σ)} * (m + 1) := by
    let eS : {σ : Equiv.Perm (Fin m) // s.IsSimpleWalk (embedTail σ)} × Fin (m + 1) ≃
        {π : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk π} :=
      { toFun := fun ⟨⟨σ, hσ⟩, r⟩ => ⟨e (σ, r), (he_simp (σ, r)).mpr hσ⟩
        invFun := fun ⟨π, hπ⟩ => (⟨(e.symm π).1, (he_simp (e.symm π)).mp (by simpa using hπ)⟩,
          (e.symm π).2)
        left_inv := fun ⟨⟨σ, _⟩, r⟩ => by simp
        right_inv := fun ⟨π, _⟩ => Subtype.ext (e.apply_symm_apply π) }
    rw [← Nat.card_congr eS, Nat.card_prod, Nat.card_fin]
  unfold treatProb
  rw [hcard, Nat.factorial_succ]
  push_cast
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hm1]

/-- Double-counting identity over cyclic shifts of tail permutations: for `m ≥ 1`,
`m · |{σ ∈ S_m : IsSimpleWalk (embedTail σ)}|` equals
`∑ σ ∈ S_m, |{j : Fin m | IsSimpleWalk (embedTail (σ * finCycle j))}|`. -/
private lemma mul_card_embedTail_eq_sum_shifts {m : ℕ} [NeZero m] (s : StepList (m + 1)) :
    letI := Classical.decPred (fun σ : Equiv.Perm (Fin m) => s.IsSimpleWalk (embedTail σ))
    m * Nat.card {σ : Equiv.Perm (Fin m) // s.IsSimpleWalk (embedTail σ)} =
      ∑ σ : Equiv.Perm (Fin m),
        (Finset.univ.filter fun j : Fin m => s.IsSimpleWalk (embedTail (σ * finCycle j))).card := by
  classical
  have hsum :
      (∑ σ : Equiv.Perm (Fin m),
        (Finset.univ.filter fun j : Fin m => s.IsSimpleWalk (embedTail (σ * finCycle j))).card) =
      ∑ j : Fin m,
        ∑ σ : Equiv.Perm (Fin m),
          if s.IsSimpleWalk (embedTail (σ * finCycle j)) then 1 else 0 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hsum]
  have hinner : ∀ j : Fin m,
      (∑ σ : Equiv.Perm (Fin m),
          if s.IsSimpleWalk (embedTail (σ * finCycle j)) then 1 else 0) =
        Nat.card {σ : Equiv.Perm (Fin m) // s.IsSimpleWalk (embedTail σ)} := by
    intro j
    have hcomp := Equiv.sum_comp (Equiv.mulRight (finCycle j))
      (fun τ : Equiv.Perm (Fin m) => if s.IsSimpleWalk (embedTail τ) then 1 else 0)
    change (∑ σ : Equiv.Perm (Fin m),
        if s.IsSimpleWalk (embedTail ((Equiv.mulRight (finCycle j)) σ)) then 1 else 0) = _
    rw [hcomp, ← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Helper: `det2 w` distributes over finite sums. -/
private lemma det2_sum_right {ι : Type*} (w : Plane) (S : Finset ι) (g : ι → Plane) :
    det2 w (∑ i ∈ S, g i) = ∑ i ∈ S, det2 w (g i) :=
  map_sum (det2Linear w) g S

/-- Periodic waypoint height formula: for `σ ∈ S_m`, `j : Fin m`, and `t : Fin m`,
`det2 (s.steps 0) (waypoint (embedTail (σ * finCycle j)) (t.val + 1))` equals `y (j + t) - y j`,
where `y r = det2 (s.steps 0) (∑_{i < r} s.steps (σ i).succ)`. -/
private lemma det2_waypoint_embedTail_shift {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (σ : Equiv.Perm (Fin m)) (j t : Fin m) :
    det2 (s.steps 0) (s.waypoint (embedTail (σ * finCycle j)) (t.val + 1)) =
      det2 (s.steps 0) (∑ i : Fin m with i.val < (j + t).val, s.steps (σ i).succ) -
      det2 (s.steps 0) (∑ i : Fin m with i.val < j.val, s.steps (σ i).succ) := by
  let f : Fin m → ℝ := fun u => det2 (s.steps 0) (s.steps (σ u).succ)
  have hsum_all : ∑ u : Fin m, f u = 0 := by
    have h1 : ∑ u : Fin m, s.steps (σ u).succ = -s.steps 0 := by
      have htot := s.sum_eq_zero
      rw [Fin.sum_univ_succ] at htot
      have hperm : ∑ u : Fin m, s.steps (σ u).succ = ∑ u : Fin m, s.steps u.succ :=
        Equiv.sum_comp σ (fun u : Fin m => s.steps u.succ)
      rw [hperm]
      exact eq_neg_of_add_eq_zero_right htot
    rw [show (∑ u : Fin m, f u) = det2 (s.steps 0) (∑ u : Fin m, s.steps (σ u).succ) from
      (det2_sum_right (s.steps 0) Finset.univ _).symm, h1, det2_neg_right, det2_self, neg_zero]
  have hwp : s.waypoint (embedTail (σ * finCycle j)) (t.val + 1) =
      s.steps 0 + ∑ i : Fin m with i.val < t.val, s.steps (σ (i + j)).succ := by
    unfold waypoint
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
    simp [embedTail_zero, embedTail_succ, finCycle_apply]
  rw [hwp, det2_add_right, det2_self, zero_add, det2_sum_right, det2_sum_right, det2_sum_right]
  change (∑ i : Fin m with i.val < t.val, f (i + j)) =
      (∑ i : Fin m with i.val < (j + t).val, f i) - (∑ i : Fin m with i.val < j.val, f i)
  have hreindex :
      (∑ i ∈ Finset.univ.filter fun i : Fin m => i.val < t.val, f (i + j)) =
      ∑ u ∈ Finset.univ.filter fun u : Fin m => (u - j).val < t.val, f u := by
    refine Finset.sum_bij (fun i _ => i + j) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [add_sub_cancel_right] using hi
    · intro i₁ _ i₂ _ h; exact add_right_cancel h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨u - j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, sub_add_cancel u j⟩
    · intro _ _; rfl
  rw [hreindex]
  have hsub_val : ∀ u : Fin m,
      (u - j).val = if j.val ≤ u.val then u.val - j.val else m + u.val - j.val := by
    intro u
    rw [Fin.val_sub]
    split_ifs with h
    · rw [show m - j.val + u.val = (u.val - j.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show m - j.val + u.val = m + u.val - j.val by omega, Nat.mod_eq_of_lt (by omega)]
  rcases lt_or_ge (j.val + t.val) m with hlt | hge
  · have hjt : (j + t).val = j.val + t.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
    have hset : (Finset.univ.filter fun u : Fin m => u.val < (j + t).val) =
        (Finset.univ.filter fun u : Fin m => u.val < j.val) ∪
        (Finset.univ.filter fun u : Fin m => (u - j).val < t.val) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hjt, hsub_val]
      split_ifs with huj <;> omega
    have hdisj : Disjoint (Finset.univ.filter fun u : Fin m => u.val < j.val)
        (Finset.univ.filter fun u : Fin m => (u - j).val < t.val) := by
      rw [Finset.disjoint_filter]
      intro u _ hu1 hu2
      rw [hsub_val] at hu2
      split_ifs at hu2 with huj <;> omega
    rw [hset, Finset.sum_union hdisj, add_sub_cancel_left]
  · have hjt : (j + t).val = j.val + t.val - m := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hset : (Finset.univ.filter fun u : Fin m => (u - j).val < t.val) =
        (Finset.univ.filter fun u : Fin m => u.val < (j + t).val) ∪
        (Finset.univ.filter fun u : Fin m => j.val ≤ u.val) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hjt, hsub_val]
      split_ifs with huj <;> omega
    have hdisj : Disjoint (Finset.univ.filter fun u : Fin m => u.val < (j + t).val)
        (Finset.univ.filter fun u : Fin m => j.val ≤ u.val) := by
      rw [Finset.disjoint_filter]
      intro u _ hu1 hu2
      rw [hjt] at hu1; omega
    have hcomp : (∑ u ∈ Finset.univ.filter fun u : Fin m => u.val < j.val, f u) +
        (∑ u ∈ Finset.univ.filter fun u : Fin m => j.val ≤ u.val, f u) = 0 := by
      rw [← Finset.sum_union (by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega)]
      have huniv : (Finset.univ.filter fun u : Fin m => u.val < j.val) ∪
          (Finset.univ.filter fun u : Fin m => j.val ≤ u.val) = Finset.univ := by
        ext u; simp [lt_or_ge]
      rw [huniv, hsum_all]
    rw [hset, Finset.sum_union hdisj]
    linarith

/-- Under the closed half-plane condition at step `0`, for any tail permutation `π = embedTail σ`,
every point of the tail walk `γ_π([1, m + 1])` lies in the strip `0 ≤ ℓ(x) ≤ ℓ(s_0)`. -/
private lemma linear_walk_mem_Icc {m : ℕ} (s : StepList (m + 1)) (ℓ : Plane →ₗ[ℝ] ℝ)
    (hle : ∀ j : Fin m, ℓ (s.steps j.succ) ≤ 0) (σ : Equiv.Perm (Fin m))
    {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) (m + 1)) :
    0 ≤ ℓ (s.walk (embedTail σ) t) ∧ ℓ (s.walk (embedTail σ) t) ≤ ℓ (s.steps 0) := by
  have hwp_bounds : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 →
      0 ≤ ℓ (s.waypoint (embedTail σ) r) ∧ ℓ (s.waypoint (embedTail σ) r) ≤ ℓ (s.steps 0) := by
    intro r hr1 hrm
    have hsum0 : ℓ (s.steps 0) + ∑ i : Fin m, ℓ (s.steps (σ i).succ) = 0 := by
      have htot := congrArg ℓ s.sum_eq_zero
      rw [map_sum, map_zero, Fin.sum_univ_succ] at htot
      rwa [Equiv.sum_comp σ (fun i : Fin m => ℓ (s.steps i.succ))]
    have hwp_eq : ℓ (s.waypoint (embedTail σ) r) =
        ℓ (s.steps 0) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val + 1 < r),
          ℓ (s.steps (σ i).succ) := by
      unfold waypoint
      rw [map_sum, Finset.sum_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, show 0 < r by omega, ↓reduceIte, embedTail_zero, Fin.val_succ,
        embedTail_succ, Finset.sum_filter]
    rw [hwp_eq]
    constructor
    · have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬(i.val + 1 < r)),
          ℓ (s.steps (σ i).succ) ≤ 0 :=
        Finset.sum_nonpos fun i _ => hle (σ i)
      have hsplit : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val + 1 < r),
            ℓ (s.steps (σ i).succ)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬(i.val + 1 < r)),
            ℓ (s.steps (σ i).succ)) =
          ∑ i : Fin m, ℓ (s.steps (σ i).succ) :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      linarith
    · have hpref : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val + 1 < r),
          ℓ (s.steps (σ i).succ) ≤ 0 :=
        Finset.sum_nonpos fun i _ => hle (σ i)
      linarith
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, s.walk_n, map_zero]
    have h0 := (hwp_bounds 1 le_rfl (by omega)).1
    have h1 : s.waypoint (embedTail σ) 1 = s.steps 0 := by
      simpa using s.waypoint_succ (embedTail σ) 0
    rw [h1] at h0
    exact ⟨le_rfl, h0⟩
  · have ht0 : 0 ≤ t := by linarith [ht.1]
    have hk_lt : Nat.floor t < m + 1 := by
      exact_mod_cast (Nat.floor_lt ht0).mpr (by exact_mod_cast hlt)
    have hk_ge1 : 1 ≤ Nat.floor t := Nat.le_floor (by exact_mod_cast ht.1)
    let k : Fin (m + 1) := ⟨Nat.floor t, hk_lt⟩
    have htk : t ∈ Set.Icc (k.val : ℝ) (k.val + 1) :=
      ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
    rw [s.walk_eq_on_Icc (embedTail σ) k htk, map_add, map_smul, smul_eq_mul,
      ← s.waypoint_succ_sub (embedTail σ) k, map_sub]
    have hb1 := hwp_bounds k.val hk_ge1 k.isLt.le
    have hb2 := hwp_bounds (k.val + 1) (by omega) k.isLt
    have hu0 : 0 ≤ t - (k.val : ℝ) := by linarith [htk.1]
    have hu1 : t - (k.val : ℝ) ≤ 1 := by linarith [htk.2]
    constructor <;> nlinarith

/-- Helper: if `f : ℝ → ℝ` is strictly increasing on each unit interval `[r, r + 1]`
for `a ≤ r < b`, then `f` is strictly increasing on `[a, b]`. -/
private lemma strictMonoOn_Icc_of_unit_steps {a b : ℕ} {f : ℝ → ℝ}
    (hstep : ∀ r : ℕ, a ≤ r → r < b → StrictMonoOn f (Set.Icc (r : ℝ) (r + 1))) :
    StrictMonoOn f (Set.Icc (a : ℝ) b) := by
  have hwp : ∀ r₁ r₂ : ℕ, a ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ b → f r₁ ≤ f r₂ := by
    intro r₁ r₂ ha1 h12 h2b
    induction h12 with
    | refl => exact le_rfl
    | @step r hle ih =>
      have hs := hstep r (le_trans ha1 hle) (by omega)
        (a := (r : ℝ)) (b := (r : ℝ) + 1) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        (by linarith)
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      exact le_trans (ih (by omega)) hs.le
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hx.1
  have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg a) hy.1
  have hx_lt : x < (b : ℝ) := lt_of_lt_of_le hxy hy.2
  have hfx_ge : a ≤ Nat.floor x := Nat.le_floor hx.1
  have hfx_lt : Nat.floor x < b := by exact_mod_cast (Nat.floor_lt hx0).mpr hx_lt
  have hx_mem : x ∈ Set.Icc (Nat.floor x : ℝ) ((Nat.floor x : ℝ) + 1) :=
    ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
  rcases le_or_gt y ((Nat.floor x : ℝ) + 1) with hsame | hdiff
  · exact hstep (Nat.floor x) hfx_ge hfx_lt hx_mem ⟨le_trans hx_mem.1 hxy.le, hsame⟩ hxy
  · have h1 : f x < f ((Nat.floor x + 1 : ℕ) : ℝ) := by
      have hcast : ((Nat.floor x + 1 : ℕ) : ℝ) = (Nat.floor x : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      exact hstep (Nat.floor x) hfx_ge hfx_lt hx_mem ⟨by linarith, le_rfl⟩ (Nat.lt_floor_add_one x)
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · exact lt_of_lt_of_le h1 (hwp (Nat.floor x + 1) b (by omega) hfx_lt le_rfl)
    · have hfy_ge : Nat.floor x + 1 ≤ Nat.floor y :=
        Nat.le_floor (by push_cast; exact hdiff.le)
      have hfy_lt : Nat.floor y < b := by exact_mod_cast (Nat.floor_lt hy0).mpr hy_lt
      have h2 := hwp (Nat.floor x + 1) (Nat.floor y) (by omega) hfy_ge hfy_lt.le
      have h3 : f (Nat.floor y : ℝ) ≤ f y := by
        rcases eq_or_lt_of_le (Nat.floor_le hy0) with hyeq | hylt
        · rw [hyeq]
        · exact (hstep (Nat.floor y) (by omega) hfy_lt ⟨le_rfl, by linarith⟩
            ⟨Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩ hylt).le
      exact lt_of_lt_of_le h1 (le_trans h2 h3)

/-- **Closed Half-Plane Upper Bound (Cycle Lemma, all `n ≥ 3`)**: if `s ∈ 𝒜_n` has a step `s_k`
separated from all other steps by a line through the origin (`ℓ(s_k) > 0` and `ℓ(s_j) ≤ 0` for all
`j ≠ k`), then `p(s) ≤ 2 / (n - 1)`. -/
theorem treatProb_le_of_closedHalfPlane {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (h : s.HasClosedHalfPlane) : s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm2 : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨k, ℓ, hk_pos, hle⟩ := h
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k
  rw [← s.treatProb_relabel τ]
  let s' : StepList (m + 1) := s.relabel τ
  have h0_pos : 0 < ℓ (s'.steps 0) := by
    change 0 < ℓ (s.steps (Equiv.swap 0 k 0))
    simpa using hk_pos
  have hsucc_le : ∀ j : Fin m, ℓ (s'.steps j.succ) ≤ 0 := fun j => by
    change ℓ (s.steps (Equiv.swap 0 k j.succ)) ≤ 0
    apply hle
    intro heq
    have h0 : j.succ = 0 := (Equiv.swap 0 k).injective (by simpa using heq)
    exact Fin.succ_ne_zero j h0
  have hshift_le : ∀ σ : Equiv.Perm (Fin m),
      (Finset.univ.filter fun j : Fin m => s'.IsSimpleWalk (embedTail (σ * finCycle j))).card ≤
        2 := by
    intro σ
    let y : Fin m → ℝ := fun r =>
      det2 (s'.steps 0) (∑ i : Fin m with i.val < r.val, s'.steps (σ i).succ)
    have hsimp_ext : ∀ j : Fin m, s'.IsSimpleWalk (embedTail (σ * finCycle j)) →
        (∀ u : Fin m, u ≠ j → y j < y u) ∨ (∀ u : Fin m, u ≠ j → y u < y j) := by
      intro j hsimp
      let π : Equiv.Perm (Fin (m + 1)) := embedTail (σ * finCycle j)
      have hinj : Set.InjOn (s'.walk π) (Set.Ico (0 : ℝ) ((m + 1 : ℕ) : ℝ)) :=
        (s'.isSimpleWalk_iff_injOn_Ico (Nat.succ_pos m) π).mp hsimp
      have hdet_ne : ∀ t : ℝ, 1 < t → t < (m : ℝ) + 1 →
          det2 (s'.steps 0) (s'.walk π t) ≠ 0 := by
        intro t ht1 htm hdet0
        obtain ⟨c, hc⟩ := exists_smul_of_det2_eq_zero (s'.nonzero 0) hdet0
        have hstrip := linear_walk_mem_Icc s' ℓ hsucc_le (σ * finCycle j) ⟨ht1.le, htm.le⟩
        have hlc : ℓ (s'.walk π t) = c * ℓ (s'.steps 0) := by
          rw [hc, map_smul, smul_eq_mul]
        have hc0 : 0 ≤ c := by nlinarith
        have hc1 : c ≤ 1 := by nlinarith
        have hwc : s'.walk π c = s'.walk π t := by
          rw [s'.walk_eq_on_Icc π 0 (by simpa using ⟨hc0, hc1⟩)]
          simp [π, hc]
        have hcmem : c ∈ Set.Ico (0 : ℝ) ((m + 1 : ℕ) : ℝ) :=
          ⟨hc0, by push_cast; linarith⟩
        have htmem : t ∈ Set.Ico (0 : ℝ) ((m + 1 : ℕ) : ℝ) :=
          ⟨by linarith, by push_cast; exact htm⟩
        have heq := hinj hcmem htmem hwc
        linarith
      have hg_ne : ∀ r : Fin m, 0 < r.val →
          det2 (s'.steps 0) (s'.waypoint π (r.val + 1)) ≠ 0 := fun r hr => by
        have h1 : (1 : ℝ) < ((r.val + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < r.val + 1 by omega)
        have hm' : ((r.val + 1 : ℕ) : ℝ) < (m : ℝ) + 1 := by
          have : r.val + 1 < m + 1 := Nat.succ_lt_succ r.isLt
          exact_mod_cast this
        rw [← s'.walk_nat π (Nat.le_succ_of_le (Nat.succ_le_of_lt r.isLt))]
        exact hdet_ne _ h1 hm'
      have hsame_sign : ∀ r : ℕ, 1 ≤ r → r + 1 < m →
          (0 < det2 (s'.steps 0) (s'.waypoint π (r + 1)) ↔
            0 < det2 (s'.steps 0) (s'.waypoint π (r + 2))) := by
        intro r hr1 hrm
        let a := det2 (s'.steps 0) (s'.waypoint π (r + 1))
        let b := det2 (s'.steps 0) (s'.waypoint π (r + 2))
        have ha_ne : a ≠ 0 := hg_ne ⟨r, by omega⟩ (by dsimp; omega)
        have hb_ne : b ≠ 0 := hg_ne ⟨r + 1, by omega⟩ (by dsimp; omega)
        have hno_opp : ¬ ((a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)) := by
          rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · let α : ℝ := (-a) / (b - a)
            have hα0 : 0 < α := div_pos (by linarith) (by linarith)
            have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            let idx : Fin (m + 1) := ⟨r + 1, by omega⟩
            let t : ℝ := (idx.val : ℝ) + α
            have htk : t ∈ Set.Icc (idx.val : ℝ) (idx.val + 1) := ⟨by linarith, by linarith⟩
            have hw : det2 (s'.steps 0) (s'.walk π t) = 0 := by
              rw [s'.walk_eq_on_Icc π idx htk, det2_add_right, det2_smul_right,
                ← s'.waypoint_succ_sub π idx, det2_sub_right]
              have hsub : t - (idx.val : ℝ) = α := by dsimp [t]; ring
              rw [hsub]
              change a + α * (b - a) = 0
              dsimp [α]; field_simp [(by linarith : b - a ≠ 0)]; ring
            have ht1 : (1 : ℝ) < t := by
              have : (2 : ℝ) ≤ (idx.val : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
              linarith
            have htm : t < (m : ℝ) + 1 := by
              have : (idx.val : ℝ) + 1 ≤ (m : ℝ) + 1 := by
                exact_mod_cast (show r + 2 ≤ m + 1 by omega)
              linarith
            exact hdet_ne t ht1 htm hw
          · let α : ℝ := a / (a - b)
            have hα0 : 0 < α := div_pos (by linarith) (by linarith)
            have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            let idx : Fin (m + 1) := ⟨r + 1, by omega⟩
            let t : ℝ := (idx.val : ℝ) + α
            have htk : t ∈ Set.Icc (idx.val : ℝ) (idx.val + 1) := ⟨by linarith, by linarith⟩
            have hw : det2 (s'.steps 0) (s'.walk π t) = 0 := by
              rw [s'.walk_eq_on_Icc π idx htk, det2_add_right, det2_smul_right,
                ← s'.waypoint_succ_sub π idx, det2_sub_right]
              have hsub : t - (idx.val : ℝ) = α := by dsimp [t]; ring
              rw [hsub]
              change a + α * (b - a) = 0
              dsimp [α]; field_simp [(by linarith : a - b ≠ 0)]; ring
            have ht1 : (1 : ℝ) < t := by
              have : (2 : ℝ) ≤ (idx.val : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
              linarith
            have htm : t < (m : ℝ) + 1 := by
              have : (idx.val : ℝ) + 1 ≤ (m : ℝ) + 1 := by
                exact_mod_cast (show r + 2 ≤ m + 1 by omega)
              linarith
            exact hdet_ne t ht1 htm hw
        constructor <;> intro h1
        · rcases lt_or_gt_of_ne hb_ne with hb | hb
          · exact absurd (Or.inr ⟨h1, hb⟩) hno_opp
          · exact hb
        · rcases lt_or_gt_of_ne ha_ne with ha | ha
          · exact absurd (Or.inl ⟨ha, h1⟩) hno_opp
          · exact ha
      have hconst : ∀ r : Fin m, 0 < r.val →
          (0 < det2 (s'.steps 0) (s'.waypoint π (r.val + 1)) ↔
            0 < det2 (s'.steps 0) (s'.waypoint π 2)) := by
        intro r hr
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
        induction d generalizing r with
        | zero =>
          have : r.val = 1 := by omega
          rw [this]
        | succ d ih =>
          have hprev_lt : 1 + d < m := by omega
          have hstep := hsame_sign (1 + d) (by omega) (by omega)
          have hreq : r.val = 1 + d + 1 := by omega
          rw [hreq, ← hstep]
          exact ih ⟨1 + d, hprev_lt⟩ (by dsimp; omega) (by dsimp)
      have h2_ne : det2 (s'.steps 0) (s'.waypoint π 2) ≠ 0 := hg_ne ⟨1, by omega⟩ (by dsimp; omega)
      rcases lt_or_gt_of_ne h2_ne with h2neg | h2pos
      · right
        intro u huj
        let t : Fin m := u - j
        have ht0 : 0 < t.val := Nat.pos_of_ne_zero fun h0 =>
          huj (sub_eq_zero.mp (Fin.ext h0))
        have hneg : ¬ (0 < det2 (s'.steps 0) (s'.waypoint π (t.val + 1))) := by
          rw [hconst t ht0]; linarith
        have hlt : det2 (s'.steps 0) (s'.waypoint π (t.val + 1)) < 0 :=
          lt_of_le_of_ne (not_lt.mp hneg) (hg_ne t ht0)
        have hformula := det2_waypoint_embedTail_shift s' σ j t
        rw [add_sub_cancel] at hformula
        change det2 (s'.steps 0) (s'.waypoint π (t.val + 1)) = y u - y j at hformula
        linarith
      · left
        intro u huj
        let t : Fin m := u - j
        have ht0 : 0 < t.val := Nat.pos_of_ne_zero fun h0 =>
          huj (sub_eq_zero.mp (Fin.ext h0))
        have hpos : 0 < det2 (s'.steps 0) (s'.waypoint π (t.val + 1)) :=
          (hconst t ht0).mpr h2pos
        have hformula := det2_waypoint_embedTail_shift s' σ j t
        rw [add_sub_cancel] at hformula
        change det2 (s'.steps 0) (s'.waypoint π (t.val + 1)) = y u - y j at hformula
        linarith
    let Smin := Finset.univ.filter fun j : Fin m => ∀ u : Fin m, u ≠ j → y j < y u
    let Smax := Finset.univ.filter fun j : Fin m => ∀ u : Fin m, u ≠ j → y u < y j
    have hmin_le : Smin.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have h1 := (Finset.mem_filter.mp ha).2 b (Ne.symm hne)
      have h2 := (Finset.mem_filter.mp hb).2 a hne
      linarith
    have hmax_le : Smax.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have h1 := (Finset.mem_filter.mp ha).2 b (Ne.symm hne)
      have h2 := (Finset.mem_filter.mp hb).2 a hne
      linarith
    have hsub : (Finset.univ.filter fun j : Fin m =>
        s'.IsSimpleWalk (embedTail (σ * finCycle j))) ⊆ Smin ∪ Smax := by
      intro j hj
      rw [Finset.mem_union]
      rcases hsimp_ext j (Finset.mem_filter.mp hj).2 with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    calc
      (Finset.univ.filter fun j : Fin m => s'.IsSimpleWalk (embedTail (σ * finCycle j))).card
          ≤ (Smin ∪ Smax).card := Finset.card_le_card hsub
      _ ≤ Smin.card + Smax.card := Finset.card_union_le Smin Smax
      _ ≤ 1 + 1 := Nat.add_le_add hmin_le hmax_le
  have hdc := mul_card_embedTail_eq_sum_shifts s'
  have hle_nat : m * Nat.card {σ : Equiv.Perm (Fin m) // s'.IsSimpleWalk (embedTail σ)} ≤
      2 * Nat.factorial m := by
    rw [hdc]
    calc
      ∑ σ : Equiv.Perm (Fin m),
          (Finset.univ.filter fun j : Fin m => s'.IsSimpleWalk (embedTail (σ * finCycle j))).card
          ≤ ∑ _σ : Equiv.Perm (Fin m), 2 := Finset.sum_le_sum fun σ _ => hshift_le σ
      _ = 2 * Nat.factorial m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
          mul_comm]
  rw [treatProb_eq_embedTail s']
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hle_real : (m : ℝ) * (Nat.card {σ : Equiv.Perm (Fin m) //
      s'.IsSimpleWalk (embedTail σ)} : ℝ) ≤ 2 * (Nat.factorial m : ℝ) := by
    exact_mod_cast hle_nat
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hcast, div_le_div_iff₀ hfac_pos hm_pos]
  linarith

/-- **Full-Dimensional Open Cone of Maximizers (all `n ≥ 3`)**: if `s ∈ 𝒜_n` satisfies the open
half-plane condition at step `k` (`ℓ(s_k) > 0` and `ℓ(s_j) < 0` for all `j ≠ k`) and no nonempty
proper subset of the remaining steps sums to a multiple of `s_k`, then `p(s) = 2 / (n - 1)`. -/
theorem treatProb_eq_of_openHalfPlane_generic {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (k : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ)
    (hk_pos : 0 < ℓ (s.steps k))
    (hj_neg : ∀ j : Fin n, j ≠ k → ℓ (s.steps j) < 0)
    (hgen : ∀ S : Finset (Fin n), k ∉ S → S.Nonempty → S ≠ Finset.univ.erase k →
      det2 (s.steps k) (∑ j ∈ S, s.steps j) ≠ 0) :
    s.treatProb = 2 / ((n : ℝ) - 1) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm2 : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k
  rw [← s.treatProb_relabel τ]
  let s' : StepList (m + 1) := s.relabel τ
  have hsucc_neg : ∀ j : Fin m, ℓ (s'.steps j.succ) < 0 := fun j => by
    change ℓ (s.steps (Equiv.swap 0 k j.succ)) < 0
    apply hj_neg
    intro heq
    have h0 : j.succ = 0 := (Equiv.swap 0 k).injective (by simpa using heq)
    exact Fin.succ_ne_zero j h0
  have hgen' : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ →
      det2 (s'.steps 0) (∑ j ∈ S, s'.steps j.succ) ≠ 0 := by
    intro S hSne hSnu
    let emb : Fin m ↪ Fin (m + 1) := ⟨fun i => τ i.succ, fun _ _ h =>
      Fin.succ_injective _ (τ.injective h)⟩
    let T : Finset (Fin (m + 1)) := S.map emb
    have hkT : k ∉ T := by
      simp only [T, Finset.mem_map, not_exists, not_and]
      intro i _ hi
      have hi' : τ i.succ = k := hi
      exact Fin.succ_ne_zero i (τ.injective (by simpa [τ] using hi'))
    have hTne : T.Nonempty := hSne.map
    have hTnu : T ≠ Finset.univ.erase k := by
      intro hEq
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin] at hcard
      have hSall : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      exact hSnu hSall
    have hsumT : ∑ j ∈ T, s.steps j = ∑ j ∈ S, s'.steps j.succ := by
      rw [Finset.sum_map]; rfl
    have hsk0 : s'.steps 0 = s.steps k := by
      change s.steps (Equiv.swap 0 k 0) = s.steps k; simp
    rw [hsk0, ← hsumT]
    exact hgen T hkT hTne hTnu
  have hshift_ge : ∀ σ : Equiv.Perm (Fin m),
      2 ≤ (Finset.univ.filter fun j : Fin m =>
        s'.IsSimpleWalk (embedTail (σ * finCycle j))).card := by
    intro σ
    let y : Fin m → ℝ := fun r =>
      det2 (s'.steps 0) (∑ i : Fin m with i.val < r.val, s'.steps (σ i).succ)
    have hy_inj : Function.Injective y := by
      intro a b hab
      by_contra hne
      have hlt_case : ∀ u v : Fin m, u.val < v.val → y u ≠ y v := by
        intro u v huv heq
        let I : Finset (Fin m) := Finset.univ.filter fun i : Fin m => u.val ≤ i.val ∧ i.val < v.val
        let S : Finset (Fin m) := I.map ⟨σ, σ.injective⟩
        have hSne : S.Nonempty :=
          ⟨σ u, Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, huv⟩, rfl⟩⟩
        have hSnu : S ≠ Finset.univ := by
          intro hAll
          have hcard : I.card = Fintype.card (Fin m) := by
            have := congrArg Finset.card hAll
            simpa [S] using this
          have hmem : v ∈ I := by
            rw [Finset.eq_univ_of_card I hcard]; exact Finset.mem_univ v
          exact (lt_irrefl v.val) (Finset.mem_filter.mp hmem).2.2
        have hdiff : y v - y u = det2 (s'.steps 0) (∑ j ∈ S, s'.steps j.succ) := by
          have hsplit : (Finset.univ.filter fun i : Fin m => i.val < v.val) =
              (Finset.univ.filter fun i : Fin m => i.val < u.val) ∪ I := by
            ext i; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            omega
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => i.val < u.val) I := by
            rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
          have hsumS : ∑ j ∈ S, s'.steps j.succ = ∑ i ∈ I, s'.steps (σ i).succ := by
            rw [Finset.sum_map]; rfl
          rw [hsumS]
          dsimp only [y]
          rw [hsplit, Finset.sum_union hdisj, det2_add_right, add_sub_cancel_left]
        exact hgen' S hSne hSnu (by rw [← hdiff, heq, sub_self])
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hlt_case a b hlt hab
      · exact hlt_case b a hgt hab.symm
    obtain ⟨jmin, -, hjmin⟩ := Finset.exists_min_image Finset.univ y ⟨0, Finset.mem_univ _⟩
    obtain ⟨jmax, -, hjmax⟩ := Finset.exists_max_image Finset.univ y ⟨0, Finset.mem_univ _⟩
    have hjmin_lt : ∀ u : Fin m, u ≠ jmin → y jmin < y u := fun u hu =>
      lt_of_le_of_ne (hjmin u (Finset.mem_univ u)) (fun h => hu (hy_inj h).symm)
    have hjmax_gt : ∀ u : Fin m, u ≠ jmax → y u < y jmax := fun u hu =>
      lt_of_le_of_ne (hjmax u (Finset.mem_univ u)) (fun h => hu (hy_inj h))
    have hne_mm : jmin ≠ jmax := by
      intro heq
      subst heq
      rcases eq_or_ne jmin 0 with rfl | h0
      · have h1 : (⟨1, by omega⟩ : Fin m) ≠ 0 := by simp [Fin.ext_iff]
        linarith [hjmin_lt ⟨1, by omega⟩ h1, hjmax_gt ⟨1, by omega⟩ h1]
      · linarith [hjmin_lt 0 h0.symm, hjmax_gt 0 h0.symm]
    have hsimple_of_ext : ∀ j : Fin m,
        ((∀ u : Fin m, u ≠ j → y j < y u) ∨ (∀ u : Fin m, u ≠ j → y u < y j)) →
        s'.IsSimpleWalk (embedTail (σ * finCycle j)) := by
      intro j hext
      let π : Equiv.Perm (Fin (m + 1)) := embedTail (σ * finCycle j)
      rw [s'.isSimpleWalk_iff_injOn_Ico (Nat.succ_pos m) π]
      have hstrict_ℓ : StrictAntiOn (fun t => ℓ (s'.walk π t)) (Set.Icc (1 : ℝ) (m + 1)) := by
        have hmono : StrictMonoOn (fun t => -ℓ (s'.walk π t))
            (Set.Icc ((1 : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)) :=
          strictMonoOn_Icc_of_unit_steps fun r hr1 hrm a ha b hb hab => by
            let idx : Fin (m + 1) := ⟨r, hrm⟩
            change -ℓ (s'.walk π a) < -ℓ (s'.walk π b)
            rw [s'.walk_eq_on_Icc π idx ha, s'.walk_eq_on_Icc π idx hb,
              map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            obtain ⟨r', hr'⟩ := Fin.eq_succ_of_ne_zero
              (Fin.ne_of_val_ne (show idx.val ≠ (0 : Fin (m + 1)).val by dsimp [idx]; omega))
            have hneg : ℓ (s'.steps (π idx)) < 0 := by
              rw [hr']; exact hsucc_neg ((σ * finCycle j) r')
            nlinarith
        intro a ha b hb hab
        have hlt := hmono (by push_cast; exact ha) (by push_cast; exact hb) hab
        linarith
      have hdet_sign : ∀ t : ℝ, 1 < t → t < (m : ℝ) + 1 →
          det2 (s'.steps 0) (s'.walk π t) ≠ 0 := by
        have hwp_sign : ∀ (r : ℕ), 1 < r → r < m + 1 →
            ((∀ u : Fin m, u ≠ j → y j < y u) → 0 < det2 (s'.steps 0) (s'.waypoint π r)) ∧
            ((∀ u : Fin m, u ≠ j → y u < y j) → det2 (s'.steps 0) (s'.waypoint π r) < 0) := by
          intro r hr1 hrm
          let t' : Fin m := ⟨r - 1, by omega⟩
          have hreq : t'.val + 1 = r := by dsimp [t']; omega
          have hne0 : j + t' ≠ j := fun h => by
            have ht0 : t' = 0 := by simpa using congrArg (· - j) h
            have : t'.val = 0 := congrArg Fin.val ht0
            dsimp [t'] at this; omega
          have hf := det2_waypoint_embedTail_shift s' σ j t'
          rw [hreq] at hf
          change det2 (s'.steps 0) (s'.waypoint π r) = y (j + t') - y j at hf
          exact ⟨fun h => by linarith [h (j + t') hne0], fun h => by linarith [h (j + t') hne0]⟩
        intro t ht1 htm
        have ht0 : 0 ≤ t := by linarith
        have hfl_lt : Nat.floor t < m + 1 := by
          exact_mod_cast (Nat.floor_lt ht0).mpr (by exact_mod_cast htm)
        let idx : Fin (m + 1) := ⟨Nat.floor t, hfl_lt⟩
        have hk1 : 1 ≤ idx.val := Nat.le_floor (by exact_mod_cast ht1.le)
        have htk : t ∈ Set.Icc (idx.val : ℝ) (idx.val + 1) :=
          ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
        have hconv : det2 (s'.steps 0) (s'.walk π t) =
            (1 - (t - (idx.val : ℝ))) * det2 (s'.steps 0) (s'.waypoint π idx.val) +
            (t - (idx.val : ℝ)) * det2 (s'.steps 0) (s'.waypoint π (idx.val + 1)) := by
          rw [s'.walk_eq_on_Icc π idx htk, det2_add_right, det2_smul_right,
            ← s'.waypoint_succ_sub π idx, det2_sub_right]
          ring
        rw [hconv]
        have hu0 : 0 ≤ t - (idx.val : ℝ) := by linarith [htk.1]
        have hu1 : t - (idx.val : ℝ) ≤ 1 := by linarith [htk.2]
        have hwp1 : det2 (s'.steps 0) (s'.waypoint π 1) = 0 := by
          have : s'.waypoint π 1 = s'.steps 0 := by simpa [π] using s'.waypoint_succ π 0
          rw [this, det2_self]
        have hwpm : det2 (s'.steps 0) (s'.waypoint π (m + 1)) = 0 := by
          rw [s'.waypoint_self, det2_zero_right]
        rcases hext with hmin | hmax
        · apply ne_of_gt
          rcases eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
          · have htu : 0 < t - (idx.val : ℝ) := by rw [← hk_eq1]; push_cast; linarith
            rw [← hk_eq1, hwp1, mul_zero, zero_add]
            have hpos : 0 < det2 (s'.steps 0) (s'.waypoint π 2) :=
              (hwp_sign 2 (by omega) (by omega)).1 hmin
            exact mul_pos (by simpa [← hk_eq1] using htu) hpos
          · have hpos1 : 0 < det2 (s'.steps 0) (s'.waypoint π idx.val) :=
              (hwp_sign idx.val hk_gt1 idx.isLt).1 hmin
            rcases eq_or_lt_of_le (show idx.val + 1 ≤ m + 1 by omega) with hk_last | hk_mid
            · rw [hk_last, hwpm, mul_zero, add_zero]
              have htu : 0 < 1 - (t - (idx.val : ℝ)) := by
                have : (idx.val : ℝ) + 1 = (m : ℝ) + 1 := by exact_mod_cast hk_last
                linarith
              exact mul_pos htu hpos1
            · have hpos2 : 0 < det2 (s'.steps 0) (s'.waypoint π (idx.val + 1)) :=
                (hwp_sign (idx.val + 1) (by omega) hk_mid).1 hmin
              have hmin_le :
                  min (det2 (s'.steps 0) (s'.waypoint π idx.val))
                    (det2 (s'.steps 0) (s'.waypoint π (idx.val + 1))) ≤
                  (1 - (t - (idx.val : ℝ))) * det2 (s'.steps 0) (s'.waypoint π idx.val) +
                  (t - (idx.val : ℝ)) * det2 (s'.steps 0) (s'.waypoint π (idx.val + 1)) := by
                nlinarith [min_le_left (det2 (s'.steps 0) (s'.waypoint π idx.val))
                  (det2 (s'.steps 0) (s'.waypoint π (idx.val + 1))),
                  min_le_right (det2 (s'.steps 0) (s'.waypoint π idx.val))
                  (det2 (s'.steps 0) (s'.waypoint π (idx.val + 1)))]
              linarith [lt_min hpos1 hpos2]
        · apply ne_of_lt
          rcases eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
          · have htu : 0 < t - (idx.val : ℝ) := by rw [← hk_eq1]; push_cast; linarith
            rw [← hk_eq1, hwp1, mul_zero, zero_add]
            have hneg : det2 (s'.steps 0) (s'.waypoint π 2) < 0 :=
              (hwp_sign 2 (by omega) (by omega)).2 hmax
            exact mul_neg_of_pos_of_neg (by simpa [← hk_eq1] using htu) hneg
          · have hneg1 : det2 (s'.steps 0) (s'.waypoint π idx.val) < 0 :=
              (hwp_sign idx.val hk_gt1 idx.isLt).2 hmax
            rcases eq_or_lt_of_le (show idx.val + 1 ≤ m + 1 by omega) with hk_last | hk_mid
            · rw [hk_last, hwpm, mul_zero, add_zero]
              have htu : 0 < 1 - (t - (idx.val : ℝ)) := by
                have : (idx.val : ℝ) + 1 = (m : ℝ) + 1 := by exact_mod_cast hk_last
                linarith
              exact mul_neg_of_pos_of_neg htu hneg1
            · have hneg2 : det2 (s'.steps 0) (s'.waypoint π (idx.val + 1)) < 0 :=
                (hwp_sign (idx.val + 1) (by omega) hk_mid).2 hmax
              have hle_max :
                  (1 - (t - (idx.val : ℝ))) * det2 (s'.steps 0) (s'.waypoint π idx.val) +
                  (t - (idx.val : ℝ)) * det2 (s'.steps 0) (s'.waypoint π (idx.val + 1)) ≤
                  max (det2 (s'.steps 0) (s'.waypoint π idx.val))
                    (det2 (s'.steps 0) (s'.waypoint π (idx.val + 1))) := by
                nlinarith [le_max_left (det2 (s'.steps 0) (s'.waypoint π idx.val))
                  (det2 (s'.steps 0) (s'.waypoint π (idx.val + 1))),
                  le_max_right (det2 (s'.steps 0) (s'.waypoint π idx.val))
                  (det2 (s'.steps 0) (s'.waypoint π (idx.val + 1)))]
              linarith [max_lt hneg1 hneg2]
      intro t₁ ht₁ t₂ ht₂ heq
      have hcastm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      rw [hcastm] at ht₁ ht₂
      rcases le_or_gt t₁ 1 with h1le | h1gt
      · rcases le_or_gt t₂ 1 with h2le | h2gt
        · exact s'.walk_injOn_Icc_step π 0 (by simpa using ⟨ht₁.1, h1le⟩)
            (by simpa using ⟨ht₂.1, h2le⟩) heq
        · exfalso
          have hdet1 : det2 (s'.steps 0) (s'.walk π t₁) = 0 := by
            rw [s'.walk_eq_on_Icc π 0 (by simpa using ⟨ht₁.1, h1le⟩)]
            simp [π]
          exact hdet_sign t₂ h2gt ht₂.2 (heq ▸ hdet1)
      · rcases le_or_gt t₂ 1 with h2le | h2gt
        · exfalso
          have hdet2 : det2 (s'.steps 0) (s'.walk π t₂) = 0 := by
            rw [s'.walk_eq_on_Icc π 0 (by simpa using ⟨ht₂.1, h2le⟩)]
            simp [π]
          exact hdet_sign t₁ h1gt ht₁.2 (heq.symm ▸ hdet2)
        · exact hstrict_ℓ.injOn ⟨h1gt.le, ht₁.2.le⟩ ⟨h2gt.le, ht₂.2.le⟩ (congrArg ℓ heq)
    have hsub : ({jmin, jmax} : Finset (Fin m)) ⊆
        Finset.univ.filter fun j : Fin m => s'.IsSimpleWalk (embedTail (σ * finCycle j)) := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hj with hj1 | hj'
      · rw [hj1]
        exact hsimple_of_ext jmin (Or.inl hjmin_lt)
      · rw [Finset.mem_singleton.mp hj']
        exact hsimple_of_ext jmax (Or.inr hjmax_gt)
    calc
      2 = ({jmin, jmax} : Finset (Fin m)).card := (Finset.card_pair hne_mm).symm
      _ ≤ _ := Finset.card_le_card hsub
  apply le_antisymm
  · rw [s.treatProb_relabel τ]
    exact s.treatProb_le_of_closedHalfPlane hn ⟨k, ℓ, hk_pos, fun j hjk => (hj_neg j hjk).le⟩
  · have hdc := mul_card_embedTail_eq_sum_shifts s'
    have hge_nat : 2 * Nat.factorial m ≤
        m * Nat.card {σ : Equiv.Perm (Fin m) // s'.IsSimpleWalk (embedTail σ)} := by
      rw [hdc]
      calc
        2 * Nat.factorial m = ∑ _σ : Equiv.Perm (Fin m), 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
            mul_comm]
        _ ≤ ∑ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter fun j : Fin m =>
              s'.IsSimpleWalk (embedTail (σ * finCycle j))).card :=
          Finset.sum_le_sum fun σ _ => hshift_ge σ
    rw [treatProb_eq_embedTail s']
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
    have hge_real : 2 * (Nat.factorial m : ℝ) ≤
        (m : ℝ) * (Nat.card {σ : Equiv.Perm (Fin m) // s'.IsSimpleWalk (embedTail σ)} : ℝ) := by
      exact_mod_cast hge_nat
    have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hcast, div_le_div_iff₀ hm_pos hfac_pos]
    linarith

/-! ### Monotone Two-Chain Crossing Lemma (all `n ≥ 4`) -/

/-- **Monotone Two-Chain Crossing Lemma (all `n ≥ 4`)**: suppose a walk traverses `p ≥ 1` steps
strictly into the negative side of its final step `e = s_{π(n - 1)}` (`det2 e a_i < 0`), then
`n - 1 - p ≥ 1` steps strictly back across (`det2 e b_j > 0`), and at the bottom turnaround the
incident steps satisfy `det2 a_p b_1 > 0`. Then the descending and ascending chains intersect
strictly between `0` and `n - 1`, so the walk is not simple. -/
theorem not_isSimpleWalk_of_twoChain_cross {n : ℕ} (s : StepList n)
    (π : Equiv.Perm (Fin n)) (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p + 1 < n)
    (hA : ∀ i : Fin n, i.val < p → det2 (s.steps (π ⟨n - 1, by omega⟩)) (s.steps (π i)) < 0)
    (hB : ∀ i : Fin n, p ≤ i.val → i.val < n - 1 →
      0 < det2 (s.steps (π ⟨n - 1, by omega⟩)) (s.steps (π i)))
    (hturn : 0 < det2 (s.steps (π ⟨p - 1, by omega⟩)) (s.steps (π ⟨p, by omega⟩))) :
    ¬ s.IsSimpleWalk π := by
  have hn0 : 0 < n := by omega
  let e : Plane := s.steps (π ⟨n - 1, by omega⟩)
  have he_ne : e ≠ 0 := s.nonzero _
  have he_sq : 0 < e.1 ^ 2 + e.2 ^ 2 := by
    have h0 : e.1 ^ 2 + e.2 ^ 2 ≠ 0 := fun h =>
      he_ne (Prod.ext (by simp; nlinarith) (by simp; nlinarith))
    exact lt_of_le_of_ne (by positivity) h0.symm
  let ξ : Plane → ℝ := fun x => e.1 * x.1 + e.2 * x.2
  let y : Plane → ℝ := fun x => det2 e x
  have hxy_inj : ∀ u v : Plane, ξ u = ξ v → y u = y v → u = v := by
    intro u v hξ hy
    have h1 : e.1 * (u.1 - v.1) + e.2 * (u.2 - v.2) = 0 := by dsimp [ξ] at hξ; linarith
    have h2 : e.1 * (u.2 - v.2) - e.2 * (u.1 - v.1) = 0 := by dsimp [y, det2] at hy; linarith
    have hd1 : (e.1 ^ 2 + e.2 ^ 2) * (u.1 - v.1) = 0 := by
      calc
        (e.1 ^ 2 + e.2 ^ 2) * (u.1 - v.1)
            = e.1 * (e.1 * (u.1 - v.1) + e.2 * (u.2 - v.2)) -
              e.2 * (e.1 * (u.2 - v.2) - e.2 * (u.1 - v.1)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hd2 : (e.1 ^ 2 + e.2 ^ 2) * (u.2 - v.2) = 0 := by
      calc
        (e.1 ^ 2 + e.2 ^ 2) * (u.2 - v.2)
            = e.2 * (e.1 * (u.1 - v.1) + e.2 * (u.2 - v.2)) +
              e.1 * (e.1 * (u.2 - v.2) - e.2 * (u.1 - v.1)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    ext
    · nlinarith
    · nlinarith
  let yw : ℝ → ℝ := fun t => y (s.walk π t)
  have hyw_cont : Continuous yw := by
    change Continuous (fun t => e.1 * (s.walk π t).2 - e.2 * (s.walk π t).1)
    have hc := s.continuous_walk π
    fun_prop
  have hyw_0 : yw 0 = 0 := by simp [yw, y]
  have hyw_nm1 : yw ((n - 1 : ℕ) : ℝ) = 0 := by
    rw [show yw ((n - 1 : ℕ) : ℝ) = det2 e (s.waypoint π (n - 1)) by
      dsimp [yw, y]; rw [s.walk_nat π (by omega)]]
    have hlast : s.waypoint π (n - 1) = -e := by
      have hsucc := s.waypoint_succ π ⟨n - 1, by omega⟩
      have hne : n - 1 + 1 = n := by omega
      rw [hne, s.waypoint_self] at hsucc
      exact eq_neg_of_add_eq_zero_left hsucc.symm
    rw [hlast, det2_neg_right, det2_self, neg_zero]
  have hA_anti : StrictAntiOn yw (Set.Icc (0 : ℝ) p) := by
    have hmono : StrictMonoOn (fun t => -yw t) (Set.Icc ((0 : ℕ) : ℝ) p) :=
      strictMonoOn_Icc_of_unit_steps fun r _ hrb x hx z hz hxz => by
        let idx : Fin n := ⟨r, by omega⟩
        change -det2 e (s.walk π x) < -det2 e (s.walk π z)
        rw [s.walk_eq_on_Icc π idx hx, s.walk_eq_on_Icc π idx hz,
          det2_add_right, det2_add_right, det2_smul_right, det2_smul_right]
        have hneg : det2 e (s.steps (π idx)) < 0 := hA idx hrb
        nlinarith
    intro x hx z hz hxz
    have hlt := hmono (by simpa using hx) (by simpa using hz) hxz
    linarith
  have hB_mono : StrictMonoOn yw (Set.Icc (p : ℝ) ((n - 1 : ℕ) : ℝ)) :=
    strictMonoOn_Icc_of_unit_steps fun r hr1 hr2 x hx z hz hxz => by
      let idx : Fin n := ⟨r, by omega⟩
      change det2 e (s.walk π x) < det2 e (s.walk π z)
      rw [s.walk_eq_on_Icc π idx hx, s.walk_eq_on_Icc π idx hz,
        det2_add_right, det2_add_right, det2_smul_right, det2_smul_right]
      have hpos : 0 < det2 e (s.steps (π idx)) := hB idx hr1 hr2
      nlinarith
  set ymin : ℝ := yw p
  have hymin_lt : ymin < 0 := by
    have := hA_anti ⟨le_rfl, Nat.cast_nonneg p⟩ ⟨Nat.cast_nonneg p, le_rfl⟩
      (by exact_mod_cast hp1 : (0 : ℝ) < (p : ℝ))
    rwa [hyw_0] at this
  have hA_img : yw '' Set.Icc (0 : ℝ) p = Set.Icc ymin 0 := by
    have h := hyw_cont.continuousOn.image_Icc_of_antitoneOn (Nat.cast_nonneg p) hA_anti.antitoneOn
    simpa [hyw_0] using h
  have hB_img : yw '' Set.Icc (p : ℝ) ((n - 1 : ℕ) : ℝ) = Set.Icc ymin 0 := by
    have h := hyw_cont.continuousOn.image_Icc_of_monotoneOn
      (by exact_mod_cast (show p ≤ n - 1 by omega)) hB_mono.monotoneOn
    simpa [hyw_nm1] using h
  have eA_bij : Function.Bijective (fun t : Set.Icc (0 : ℝ) p =>
      (⟨yw t.val, hA_img ▸ ⟨t.val, t.property, rfl⟩⟩ : Set.Icc ymin 0)) := by
    constructor
    · intro t₁ t₂ h
      exact Subtype.ext (hA_anti.injOn t₁.property t₂.property (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← hA_img] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨⟨t, ht⟩, rfl⟩
  have eB_bij : Function.Bijective (fun t : Set.Icc (p : ℝ) ((n - 1 : ℕ) : ℝ) =>
      (⟨yw t.val, hB_img ▸ ⟨t.val, t.property, rfl⟩⟩ : Set.Icc ymin 0)) := by
    constructor
    · intro t₁ t₂ h
      exact Subtype.ext (hB_mono.injOn t₁.property t₂.property (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← hB_img] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨⟨t, ht⟩, rfl⟩
  let eA : Set.Icc (0 : ℝ) p ≃ₜ Set.Icc ymin 0 :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ eA_bij)
      ((hyw_cont.comp continuous_subtypeVal).subtype_mk _)
  let eB : Set.Icc (p : ℝ) ((n - 1 : ℕ) : ℝ) ≃ₜ Set.Icc ymin 0 :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ eB_bij)
      ((hyw_cont.comp continuous_subtypeVal).subtype_mk _)
  let h : Set.Icc ymin 0 → ℝ := fun z =>
    ξ (s.walk π (eA.symm z).val) - ξ (s.walk π (eB.symm z).val)
  have h_cont : Continuous h := by
    have hξ_cont : Continuous ξ := by
      change Continuous (fun x : Plane => e.1 * x.1 + e.2 * x.2); fun_prop
    have hc1 := (hξ_cont.comp (s.continuous_walk π)).comp
      (continuous_subtypeVal.comp eA.symm.continuous)
    have hc2 := (hξ_cont.comp (s.continuous_walk π)).comp
      (continuous_subtypeVal.comp eB.symm.continuous)
    exact hc1.sub hc2
  let zTop : Set.Icc ymin 0 := ⟨0, hymin_lt.le, le_rfl⟩
  have heA_top : (eA.symm zTop).val = 0 := by
    have h0 : eA ⟨0, le_rfl, Nat.cast_nonneg p⟩ = zTop := Subtype.ext hyw_0
    exact congrArg (fun x : Set.Icc (0 : ℝ) p => x.val) (eA.symm_apply_eq.mpr h0.symm)
  have heB_top : (eB.symm zTop).val = ((n - 1 : ℕ) : ℝ) := by
    have hnm : eB ⟨((n - 1 : ℕ) : ℝ), by exact_mod_cast (show p ≤ n - 1 by omega), le_rfl⟩ = zTop :=
      Subtype.ext hyw_nm1
    exact congrArg (fun x : Set.Icc (p : ℝ) ((n - 1 : ℕ) : ℝ) => x.val)
      (eB.symm_apply_eq.mpr hnm.symm)
  have hh_top : 0 < h zTop := by
    dsimp only [h]
    rw [heA_top, heB_top, s.walk_zero, s.walk_nat π (by omega)]
    have hlast : s.waypoint π (n - 1) = -e := by
      have hsucc := s.waypoint_succ π ⟨n - 1, by omega⟩
      have hne : n - 1 + 1 = n := by omega
      rw [hne, s.waypoint_self] at hsucc
      exact eq_neg_of_add_eq_zero_left hsucc.symm
    rw [hlast]
    dsimp only [ξ]
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg, mul_zero, add_zero,
      mul_neg]
    linarith [he_sq]
  let ap : Plane := s.steps (π ⟨p - 1, by omega⟩)
  let b1 : Plane := s.steps (π ⟨p, by omega⟩)
  have hap_neg : det2 e ap < 0 := hA ⟨p - 1, by omega⟩ (by dsimp; omega)
  have hb1_pos : 0 < det2 e b1 := hB ⟨p, by omega⟩ le_rfl (by dsimp; omega)
  let ε : ℝ := min (-det2 e ap) (det2 e b1) / 2
  have hε_pos : 0 < ε := div_pos (lt_min (by linarith) hb1_pos) (by norm_num)
  have hε_ltA : ε < -det2 e ap := by
    have : min (-det2 e ap) (det2 e b1) ≤ -det2 e ap := min_le_left _ _
    dsimp [ε]; linarith
  have hε_leB : ε ≤ det2 e b1 := by
    have : min (-det2 e ap) (det2 e b1) ≤ det2 e b1 := min_le_right _ _
    dsimp [ε]; linarith
  have hε_lt0 : ymin + ε < 0 := by
    have hprev_le : yw ((p - 1 : ℕ) : ℝ) ≤ 0 := by
      have hle := hA_anti.antitoneOn ⟨le_rfl, Nat.cast_nonneg p⟩
        ⟨Nat.cast_nonneg (p - 1), by exact_mod_cast (show p - 1 ≤ p by omega)⟩
        (Nat.cast_nonneg (p - 1))
      rwa [hyw_0] at hle
    have hstep_eq : ymin = yw ((p - 1 : ℕ) : ℝ) + det2 e ap := by
      dsimp only [ymin, yw, y]
      rw [s.walk_nat π (by omega), s.walk_nat π (by omega)]
      have hsucc := s.waypoint_succ π ⟨p - 1, by omega⟩
      have hpeq : p - 1 + 1 = p := by omega
      rw [hpeq] at hsucc
      rw [hsucc, det2_add_right]
    linarith
  let tA0 : ℝ := (p : ℝ) - ε / (-det2 e ap)
  let tB0 : ℝ := (p : ℝ) + ε / det2 e b1
  have htA0_step : tA0 ∈ Set.Icc (((p - 1 : ℕ) : ℝ)) (p : ℝ) := by
    have hdiv_le : ε / (-det2 e ap) ≤ 1 := (div_le_one (by linarith)).mpr hε_ltA.le
    have hdiv_pos : 0 < ε / (-det2 e ap) := div_pos hε_pos (by linarith)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1]; norm_num
    rw [hcast]; exact ⟨by dsimp [tA0]; linarith, by dsimp [tA0]; linarith⟩
  have htB0_step : tB0 ∈ Set.Icc (p : ℝ) ((p : ℝ) + 1) := by
    have hdiv_le : ε / det2 e b1 ≤ 1 := (div_le_one hb1_pos).mpr hε_leB
    have hdiv_pos : 0 < ε / det2 e b1 := div_pos hε_pos hb1_pos
    exact ⟨by dsimp [tB0]; linarith, by dsimp [tB0]; linarith⟩
  have hwalk_tA0 : s.walk π tA0 = s.waypoint π p - (ε / (-det2 e ap)) • ap := by
    have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
      rw [Nat.cast_sub hp1]; norm_num
    have hmem : tA0 ∈ Set.Icc (((⟨p - 1, by omega⟩ : Fin n).val : ℝ))
        (((⟨p - 1, by omega⟩ : Fin n).val : ℝ) + 1) := by
      simpa [hcast] using htA0_step
    rw [s.walk_eq_on_Icc π ⟨p - 1, by omega⟩ hmem]
    have hsucc := s.waypoint_succ π ⟨p - 1, by omega⟩
    have hpeq : p - 1 + 1 = p := by omega
    rw [hpeq] at hsucc
    have hdiff : tA0 - ((p - 1 : ℕ) : ℝ) = 1 - ε / (-det2 e ap) := by
      dsimp [tA0]; linarith [hcast]
    rw [hdiff, hsucc, sub_smul, one_smul]
    change s.waypoint π (p - 1) + (ap - (ε / (-det2 e ap)) • ap) =
      s.waypoint π (p - 1) + ap - (ε / (-det2 e ap)) • ap
    abel
  have hwalk_tB0 : s.walk π tB0 = s.waypoint π p + (ε / det2 e b1) • b1 := by
    rw [s.walk_eq_on_Icc π ⟨p, by omega⟩ htB0_step]
    have hdiff : tB0 - (p : ℝ) = ε / det2 e b1 := by dsimp [tB0]; ring
    rw [hdiff]
  let zBot : Set.Icc ymin 0 := ⟨ymin + ε, by linarith, hε_lt0.le⟩
  have hyw_tA0 : yw tA0 = ymin + ε := by
    dsimp only [yw, y, ymin]
    rw [hwalk_tA0, s.walk_nat π (by omega), det2_sub_right, det2_smul_right]
    have hne : det2 e ap ≠ 0 := hap_neg.ne
    field_simp [hne]
    ring
  have hyw_tB0 : yw tB0 = ymin + ε := by
    dsimp only [yw, y, ymin]
    rw [hwalk_tB0, s.walk_nat π (by omega), det2_add_right, det2_smul_right]
    field_simp [hb1_pos.ne']
  have heA_bot : (eA.symm zBot).val = tA0 := by
    have hmem : tA0 ∈ Set.Icc (0 : ℝ) p := ⟨le_trans (Nat.cast_nonneg _) htA0_step.1, htA0_step.2⟩
    have h0 : eA ⟨tA0, hmem⟩ = zBot := Subtype.ext hyw_tA0
    exact congrArg (fun x : Set.Icc (0 : ℝ) p => x.val) (eA.symm_apply_eq.mpr h0.symm)
  have heB_bot : (eB.symm zBot).val = tB0 := by
    have hmem : tB0 ∈ Set.Icc (p : ℝ) ((n - 1 : ℕ) : ℝ) :=
      ⟨htB0_step.1, le_trans htB0_step.2 (by exact_mod_cast (show p + 1 ≤ n - 1 by omega))⟩
    have h0 : eB ⟨tB0, hmem⟩ = zBot := Subtype.ext hyw_tB0
    exact congrArg (fun x : Set.Icc (p : ℝ) ((n - 1 : ℕ) : ℝ) => x.val)
      (eB.symm_apply_eq.mpr h0.symm)
  have hh_bot : h zBot < 0 := by
    dsimp only [h]
    rw [heA_bot, heB_bot, hwalk_tA0, hwalk_tB0]
    have hξ_diff :
        ξ (s.waypoint π p - (ε / (-det2 e ap)) • ap) -
        ξ (s.waypoint π p + (ε / det2 e b1) • b1) =
        -(ε / ((-det2 e ap) * det2 e b1)) * ((e.1 ^ 2 + e.2 ^ 2) * det2 ap b1) := by
      have h1 : e.1 * ap.2 - e.2 * ap.1 ≠ 0 := by dsimp only [det2] at hap_neg; linarith
      have h2 : e.1 * b1.2 - e.2 * b1.1 ≠ 0 := by dsimp only [det2] at hb1_pos; linarith
      dsimp only [ξ, det2]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      field_simp [h1, h2]
      ring
    rw [hξ_diff]
    have hcoef_pos : 0 < ε / ((-det2 e ap) * det2 e b1) :=
      div_pos hε_pos (mul_pos (by linarith) hb1_pos)
    have hprod_pos : 0 < (e.1 ^ 2 + e.2 ^ 2) * det2 ap b1 := mul_pos he_sq hturn
    nlinarith
  let clamp : ℝ → Set.Icc ymin 0 := fun z =>
    ⟨max ymin (min 0 z), le_max_left _ _, max_le hymin_lt.le (min_le_left _ _)⟩
  let H : ℝ → ℝ := fun z => h (clamp z)
  have hH_cont : Continuous H :=
    h_cont.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
  have hclamp_eq : ∀ z : Set.Icc ymin 0, clamp z.val = z := fun ⟨z, hz1, hz2⟩ => by
    ext; simp [clamp, min_eq_right hz2, max_eq_right hz1]
  have hH_bot : H (ymin + ε) = h zBot := congrArg h (hclamp_eq zBot)
  have hH_top : H 0 = h zTop := congrArg h (hclamp_eq zTop)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (H (ymin + ε)) (H 0) := by
    rw [hH_bot, hH_top]; exact ⟨hh_bot.le, hh_top.le⟩
  obtain ⟨zStar, hzStar_mem, hzStar_eq⟩ :=
    intermediate_value_Icc hε_lt0.le hH_cont.continuousOn hmem0
  have hzStar_Icc : zStar ∈ Set.Icc ymin 0 := ⟨by linarith [hzStar_mem.1], hzStar_mem.2⟩
  let zS : Set.Icc ymin 0 := ⟨zStar, hzStar_Icc⟩
  have hh_zS : h zS = 0 := by
    have : H zStar = h zS := congrArg h (hclamp_eq zS)
    rwa [← this]
  let t1 : ℝ := (eA.symm zS).val
  let t2 : ℝ := (eB.symm zS).val
  have hy1 : y (s.walk π t1) = zStar := congrArg Subtype.val (eA.apply_symm_apply zS)
  have hy2 : y (s.walk π t2) = zStar := congrArg Subtype.val (eB.apply_symm_apply zS)
  have hξeq : ξ (s.walk π t1) = ξ (s.walk π t2) := sub_eq_zero.mp hh_zS
  have hwalk_eq : s.walk π t1 = s.walk π t2 := hxy_inj _ _ hξeq (hy1.trans hy2.symm)
  have ht1_lt_p : t1 < (p : ℝ) := lt_of_le_of_ne (eA.symm zS).property.2 fun hp_eq => by
    have : yw t1 = ymin := by rw [hp_eq]
    have : zStar = ymin := hy1.symm.trans this
    linarith [hzStar_mem.1]
  have ht2_gt_p : (p : ℝ) < t2 := lt_of_le_of_ne (eB.symm zS).property.1 fun hp_eq => by
    have : yw t2 = ymin := by rw [← hp_eq]
    have : zStar = ymin := hy2.symm.trans this
    linarith [hzStar_mem.1]
  have ht1_mem : t1 ∈ Set.Ico (0 : ℝ) n :=
    ⟨(eA.symm zS).property.1, lt_trans ht1_lt_p (by exact_mod_cast (show p < n by omega))⟩
  have ht2_mem : t2 ∈ Set.Ico (0 : ℝ) n :=
    ⟨le_trans (Nat.cast_nonneg p) (eB.symm zS).property.1,
      lt_of_le_of_lt (eB.symm zS).property.2 (by exact_mod_cast (show n - 1 < n by omega))⟩
  intro hsimp
  have hinj := (s.isSimpleWalk_iff_injOn_Ico hn0 π).mp hsimp
  have ht12 := hinj ht1_mem ht2_mem hwalk_eq
  linarith

end StepList

/-! ### Corollaries for `conjecturedList` and `MainConjecture` -/

/-- For every `n ≥ 3`, the conjectured extremal list `s^(n)` satisfies the strict open half-plane
condition (hence lies in the interior of the Tukey-depth-1 cone, making it a local maximizer of
`treatProb` for all `n ≥ 3`). -/
theorem conjecturedList_hasOpenHalfPlane {n : ℕ} (hn : 3 ≤ n) :
    (conjecturedList n hn).HasOpenHalfPlane := by
  refine ⟨⟨0, by omega⟩, det2Linear (1, 2), ?_, ?_⟩
  · change det2 (1, 2) (2 - (n : ℝ), 0) > 0
    simp only [det2]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · intro j hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    change det2 (1, 2) ((conjecturedList n hn).steps j) < 0
    simp only [conjecturedList, hj0, ↓reduceIte]
    split_ifs
    · simp only [det2]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    · simp only [det2]; norm_num

/-- By the Closed Half-Plane Upper Bound, `MainConjecture` is equivalent to bounding `p(s)` on
admissible step lists of Tukey depth `≥ 2` (those with `¬ s.HasClosedHalfPlane`). -/
theorem mainConjecture_iff_not_hasClosedHalfPlane :
    MainConjecture ↔
      ∀ (n : ℕ), 3 ≤ n → ∀ s : StepList n, ¬ s.HasClosedHalfPlane →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_forall_le]
  constructor
  · intro h n hn s _
    exact h n hn s
  · intro h n hn s
    by_cases hhp : s.HasClosedHalfPlane
    · exact s.treatProb_le_of_closedHalfPlane hn hhp
    · exact h n hn s hhp

end Rwd
