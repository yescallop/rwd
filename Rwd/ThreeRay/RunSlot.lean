/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Fiber.PeriodicLift
public import Rwd.ThreeRay.AdjacentSplit

/-!
# Single-Step Fiber Decomposition & Exact Run-Slot Reduction

For any admissible planar step list `s : StepList (m + 1)` (`m ≥ 2`) and any step
`x : Fin (m + 1)` with `n_A - 1 ≥ 1` same-ray siblings (`sameRaySiblings s x`), this module:

1. Specializes `Rwd.ThreeRay.treatProb_le_of_sum_adjPairSubset` to the `2 * (n_A - 1)` ordered
   same-ray pairs incident to `x` (`incidentSameRayPairs s x`), reducing `s.treatProb ≤ 2 / m`
   inductively to the single-step neighbor-count inequality
   `2 * (n_A - 1) * |S(s)| ≤ (m - 1) * ∑_{π ∈ S(s)} p_x(π)`.
2. Decomposes both `|S(s)|` and `∑_{π ∈ S(s)} p_x(π)` fiberwise over `σ : Equiv.Perm (Fin m)`
   (representing cyclic orderings of `s \ {x}`), connecting directly to `Rwd.Fiber.IsSimpleGap`.
3. Proves **Same-Ray Commutation** (`isSimpleGap_cyclicShift_iff_of_samePosRay`): inserting `x`
   immediately before a same-ray step `e_k` yields a simple polygon iff inserting `x` immediately
   after `e_k` does.
4. Derives the **Exact Run-Slot Identity** on every fiber `σ`:
   - `f_x(σ) = g(σ) + s(σ) + u(σ)`
   - `∑_{k ∈ F(σ)} p_x(σ, k) = 2 * g(σ)`
   and the **Run-Slot Reduction Theorem** (`treatProb_le_of_runSlot_sum`): `s.treatProb ≤ 2 / m`
   follows from `(m_other - 1) * ∑_σ g(σ) ≥ (n_A - 1) * ∑_σ (s(σ) + u(σ))`, where
   `m_other = m - (n_A - 1)`.
5. Proves **Universal Full-`g` Non-Negativity** (`fullG_runSlot_le`): every fiber with
   `f_x(σ) ≤ m - 1` (e.g. via `Rwd.Fiber.fiber_card_le_and_dichotomy`) and `g(σ) = n_A - 1`
   automatically satisfies `(n_A - 1) * (s(σ) + u(σ)) ≤ (m_other - 1) * g(σ)`.
-/

@[expose] public section

namespace Rwd

namespace ThreeRay

/-! ### Section 1: Incident Same-Ray Pairs and Single-Step Reduction -/

open Classical in
/-- All steps `y ≠ x` pointing along the same positive ray as `s.steps x`. -/
noncomputable def sameRaySiblings {n : ℕ} (s : StepList n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y : Fin n => y ≠ x ∧ SamePosRay (s.steps x) (s.steps y)

open Classical in
/-- Ordered same-ray pairs `(i, j)` of `s` that are incident to `x` (`i = x` or `j = x`). -/
noncomputable def incidentSameRayPairs {n : ℕ} (s : StepList n) (x : Fin n) :
    Finset (Fin n × Fin n) :=
  (orderedSameRayPairs s).filter fun p => p.1 = x ∨ p.2 = x

lemma incidentSameRayPairs_subset {n : ℕ} (s : StepList n) (x : Fin n) :
    incidentSameRayPairs s x ⊆ orderedSameRayPairs s :=
  Finset.filter_subset _ _

open Classical in
lemma card_incidentSameRayPairs {n : ℕ} (s : StepList n) (x : Fin n) :
    (incidentSameRayPairs s x).card = 2 * (sameRaySiblings s x).card := by
  let S₁ : Finset (Fin n × Fin n) := (orderedSameRayPairs s).filter fun p => p.1 = x
  let S₂ : Finset (Fin n × Fin n) := (orderedSameRayPairs s).filter fun p => p.2 = x
  have hunion : incidentSameRayPairs s x = S₁ ∪ S₂ := by
    ext p
    simp only [incidentSameRayPairs, S₁, S₂, Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact hp1.1.1 (hp1.2.trans hp2.2.symm)
  have hcard1 : S₁.card = (sameRaySiblings s x).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [S₁, orderedSameRayPairs, sameRaySiblings, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      exact ⟨by rw [← hp.2]; exact hp.1.1.symm, by rw [← hp.2]; exact hp.1.2⟩
    · intro p₁ hp1 p₂ hp2 h
      simp only [S₁, Finset.mem_filter] at hp1 hp2
      exact Prod.ext (hp1.2.trans hp2.2.symm) h
    · intro y hy
      simp only [sameRaySiblings, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(x, y), ?_, rfl⟩
      simp only [S₁, orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hy.1.symm, hy.2⟩, trivial⟩
  have hcard2 : S₂.card = (sameRaySiblings s x).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [S₂, orderedSameRayPairs, sameRaySiblings, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      exact ⟨by rw [← hp.2]; exact hp.1.1, by rw [← hp.2]; exact hp.1.2.symm⟩
    · intro p₁ hp1 p₂ hp2 h
      simp only [S₂, Finset.mem_filter] at hp1 hp2
      exact Prod.ext h (hp1.2.trans hp2.2.symm)
    · intro y hy
      simp only [sameRaySiblings, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(y, x), ?_, rfl⟩
      simp only [S₂, orderedSameRayPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hy.1, hy.2.symm⟩, trivial⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2, two_mul]

open Classical in
/-- Number `p_x(π) ∈ {0, 1, 2}` of cyclic neighbors of `x` in `π` lying on the same positive ray
as `x`. -/
noncomputable def sameRayNeighborCount {n : ℕ} (s : StepList n) (x : Fin n)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (if SamePosRay (s.steps x) (s.steps (π (cyclicShift n (π.symm x)))) then 1 else 0) +
  (if SamePosRay (s.steps x) (s.steps (π ((cyclicShift n).symm (π.symm x)))) then 1 else 0)

lemma cyclicShift_ne_self {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1)) :
    cyclicShift (m + 1) k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  rw [cyclicShift_apply] at hv
  have h1 : (1 : Fin (m + 1)).val = 1 := by
    change 1 % (m + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [Fin.val_add, h1] at hv
  by_cases hlt : k.val + 1 < m + 1
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hk : k.val = m := by omega
    rw [hk, Nat.mod_self] at hv; omega

open Classical in
lemma adjPairSubsetCount_incidentSameRayPairs_eq {m : ℕ} (hm : 1 ≤ m) (s : StepList (m + 1))
    (x : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) :
    adjPairSubsetCount (incidentSameRayPairs s x) π = sameRayNeighborCount s x π := by
  set p := π.symm x
  set q := (cyclicShift (m + 1)).symm p
  have hpq : p ≠ q := by
    intro h
    have := congrArg (cyclicShift (m + 1)) h
    simp only [q, Equiv.apply_symm_apply] at this
    exact cyclicShift_ne_self hm p this
  let F := Finset.univ.filter fun k : Fin (m + 1) =>
    (π k, π (cyclicShift (m + 1) k)) ∈ incidentSameRayPairs s x
  let A := Finset.univ.filter fun k : Fin (m + 1) =>
    k = p ∧ SamePosRay (s.steps x) (s.steps (π (cyclicShift (m + 1) p)))
  let B := Finset.univ.filter fun k : Fin (m + 1) =>
    k = q ∧ SamePosRay (s.steps x) (s.steps (π q))
  have hF : F = A ∪ B := by
    ext k
    simp only [F, A, B, incidentSameRayPairs, orderedSameRayPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨⟨hne, hsame⟩, h1 | h2⟩
      · left
        have hk : k = p := π.injective (by simpa [p] using h1)
        refine ⟨hk, ?_⟩
        rw [← hk, ← h1]; exact hsame
      · right
        have hk : k = q := by
          have hck : cyclicShift (m + 1) k = p := π.injective (by simpa [p] using h2)
          exact (Equiv.eq_symm_apply _).mpr hck
        refine ⟨hk, ?_⟩
        rw [← hk, ← h2]; exact hsame.symm
    · rintro (⟨rfl, hsame⟩ | ⟨rfl, hsame⟩)
      · have hπp : π p = x := by simp [p]
        refine ⟨⟨?_, ?_⟩, Or.inl hπp⟩
        · intro heq; exact cyclicShift_ne_self hm p (π.injective heq).symm
        · rw [hπp]; exact hsame
      · have hπcq : π (cyclicShift (m + 1) q) = x := by simp [q, p]
        refine ⟨⟨?_, ?_⟩, Or.inr hπcq⟩
        · intro heq; exact cyclicShift_ne_self hm q (π.injective heq).symm
        · rw [hπcq]; exact hsame.symm
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hkA hkB
    exact hpq (hkA.1.symm.trans hkB.1)
  have hcardA : A.card =
      if SamePosRay (s.steps x) (s.steps (π (cyclicShift (m + 1) p))) then 1 else 0 := by
    split_ifs with h
    · have : A = {p} := by
        ext k
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hk => hk.1, fun hk => ⟨hk, h⟩⟩
      rw [this, Finset.card_singleton]
    · have : A = ∅ := by
        ext k
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hk => h hk.2
      rw [this, Finset.card_empty]
  have hcardB : B.card = if SamePosRay (s.steps x) (s.steps (π q)) then 1 else 0 := by
    split_ifs with h
    · have : B = {q} := by
        ext k
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hk => hk.1, fun hk => ⟨hk, h⟩⟩
      rw [this, Finset.card_singleton]
    · have : B = ∅ := by
        ext k
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hk => h hk.2
      rw [this, Finset.card_empty]
  change F.card = _
  rw [hF, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
  rfl

open Classical in
lemma sameRayNeighborCount_comp_cyclicShift {n : ℕ} (s : StepList n) (x : Fin n)
    (π : Equiv.Perm (Fin n)) :
    sameRayNeighborCount s x (π * cyclicShift n) = sameRayNeighborCount s x π := by
  unfold sameRayNeighborCount
  have hsymm : (π * cyclicShift n).symm x = (cyclicShift n).symm (π.symm x) := by
    simp [Equiv.Perm.mul_def]
  rw [hsymm]
  simp [Equiv.Perm.mul_apply]

open Classical in
/-- **Single-Step Inductive `treatProb` Reduction**: if `m ≥ 2`, `x` has at least one same-ray
sibling, every merge of `x` with a sibling satisfies `treatProb ≤ 2 / (m - 1)`, and
`2 * (sameRaySiblings s x).card * simpleCount s ≤`
`(m - 1) * ∑_{π simple} sameRayNeighborCount s x π`,
then `s.treatProb ≤ 2 / m`. -/
theorem treatProb_le_of_sum_sameRayNeighborCount {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 1))
    (x : Fin (m + 1)) (hsib : 0 < (sameRaySiblings s x).card)
    (hIH : ∀ p ∈ incidentSameRayPairs s x,
      ∀ (hij : p.1 ≠ p.2) (hsame : SamePosRay (s.steps p.1) (s.steps p.2)),
        (mergeStepList s p.1 p.2 hij hsame).treatProb ≤ 2 / ((m : ℝ) - 1))
    (hExp :
      (2 * (sameRaySiblings s x).card : ℕ) * simpleCount s ≤
        (m - 1) * ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, sameRayNeighborCount s x π) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  refine treatProb_le_of_sum_adjPairSubset hm s (incidentSameRayPairs s x)
    (incidentSameRayPairs_subset s x) ?_ hIH ?_
  · rw [card_incidentSameRayPairs]; omega
  · rw [card_incidentSameRayPairs]
    have hsum :
        ∑ π ∈ Finset.univ.filter s.IsSimpleWalk,
            adjPairSubsetCount (incidentSameRayPairs s x) π =
        ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, sameRayNeighborCount s x π :=
      Finset.sum_congr rfl fun π _ => adjPairSubsetCount_incidentSameRayPairs_eq (by omega) s x π
    rw [hsum]
    set S : ℕ := ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, sameRayNeighborCount s x π
    have hcast : ((2 * (sameRaySiblings s x).card : ℕ) : ℝ) * (simpleCount s : ℝ) ≤
        ((m - 1 : ℕ) : ℝ) * (S : ℝ) := by exact_mod_cast hExp
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hm1] at hcast
    exact hcast

/-! ### Section 2: Fiberwise Deletion of `x` and Exact Double-Counting -/

/-- The `m`-step list `e_σ` obtained by deleting step `x` from `s` and ordering the remaining `m`
steps by `σ : Equiv.Perm (Fin m)`. -/
def delSteps {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Fin m → Plane :=
  fun i => s.steps (x.succAbove (σ i))

lemma delSteps_ne_zero {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (i : Fin m) : delSteps s x σ i ≠ 0 :=
  s.nonzero _

lemma periodSum_delSteps {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Fiber.periodSum (delSteps s x σ) = -s.steps x := by
  unfold Fiber.periodSum delSteps
  rw [Equiv.sum_comp σ (fun j => s.steps (x.succAbove j))]
  have hsum := Fin.sum_univ_succAbove s.steps x
  rw [s.sum_eq_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum.symm

lemma periodSum_delSteps_ne_zero {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) : Fiber.periodSum (delSteps s x σ) ≠ 0 := by
  rw [periodSum_delSteps]
  exact neg_ne_zero.mpr (s.nonzero x)

/-- Relabeling permutation of `Fin (m + 1)` sending `Fin.castSucc i ↦ x.succAbove (σ i)` and
`Fin.last m ↦ x`. -/
noncomputable def relabelPerm {m : ℕ} (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (Fin.snoc (fun i : Fin m => x.succAbove (σ i)) x)
    (by
      have hinj : Function.Injective (Fin.snoc (α := fun _ => Fin (m + 1))
          (fun i : Fin m => x.succAbove (σ i)) x) := by
        intro a b
        refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
        · intro _; rfl
        · intro j hab
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (Fin.succAbove_ne x _ hab.symm).elim
        · intro i hab
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact (Fin.succAbove_ne x _ hab).elim
        · intro i j hab
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
          have hij := σ.injective (Fin.succAbove_right_injective hab)
          rw [hij]
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

@[simp]
lemma relabelPerm_castSucc {m : ℕ} (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    relabelPerm x σ i.castSucc = x.succAbove (σ i) := by
  change Fin.snoc (α := fun _ => Fin (m + 1)) (fun j : Fin m => x.succAbove (σ j)) x i.castSucc = _
  exact Fin.snoc_castSucc (α := fun _ => Fin (m + 1)) x (fun j : Fin m => x.succAbove (σ j)) i

@[simp]
lemma relabelPerm_last {m : ℕ} (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    relabelPerm x σ (Fin.last m) = x := by
  change Fin.snoc (α := fun _ => Fin (m + 1))
    (fun j : Fin m => x.succAbove (σ j)) x (Fin.last m) = x
  exact Fin.snoc_last (α := fun _ => Fin (m + 1)) x (fun j : Fin m => x.succAbove (σ j))

lemma relabelPerm_injective {m : ℕ} (x : Fin (m + 1)) :
    Function.Injective (relabelPerm (m := m) x) := by
  intro σ₁ σ₂ h
  ext i
  have h1 := relabelPerm_castSucc x σ₁ i
  have h2 := relabelPerm_castSucc x σ₂ i
  rw [h] at h1
  exact congrArg Fin.val (Fin.succAbove_right_injective (h1.symm.trans h2))

lemma exists_relabelPerm_of_last {m : ℕ} (x : Fin (m + 1)) (τ : Equiv.Perm (Fin (m + 1)))
    (hlast : τ (Fin.last m) = x) :
    ∃ σ : Equiv.Perm (Fin m), relabelPerm x σ = τ := by
  have hne : ∀ i : Fin m, τ i.castSucc ≠ x := fun i heq => by
    have h := τ.injective (heq.trans hlast.symm)
    exact Fin.castSucc_ne_last i h
  let f : Fin m → Fin m := fun i => (Fin.exists_succAbove_eq (hne i)).choose
  have hf : ∀ i : Fin m, x.succAbove (f i) = τ i.castSucc := fun i =>
    (Fin.exists_succAbove_eq (hne i)).choose_spec
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 := (hf i).symm.trans (congrArg x.succAbove hij) |>.trans (hf j)
    exact Fin.castSucc_inj.mp (τ.injective h1)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨σ, ?_⟩
  ext j
  refine Fin.lastCases ?_ ?_ j
  · rw [relabelPerm_last, hlast]
  · intro i
    rw [relabelPerm_castSucc]
    exact congrArg Fin.val (hf i)

/-- The `(m + 1)`-permutation obtained by inserting `x` into gap `k` of `σ` (with `x` placed at
`Fin.last m`). -/
noncomputable def fiberInsertPerm {m : ℕ} (hm : 0 < m) (x : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (k : Fin m) : Equiv.Perm (Fin (m + 1)) :=
  relabelPerm x σ * Fiber.insertPerm hm k.val

lemma fiberInsertPerm_last {m : ℕ} (hm : 0 < m) (x : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    fiberInsertPerm hm x σ k (Fin.last m) = x := by
  change relabelPerm x σ (Fiber.insertPerm hm k.val (Fin.last m)) = x
  simp [Fiber.insertPerm]

lemma fiberInsertPerm_castSucc {m : ℕ} (hm : 0 < m) (x : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (k i : Fin m) :
    fiberInsertPerm hm x σ k i.castSucc =
      x.succAbove (σ ⟨(k.val + i.val) % m, Nat.mod_lt _ hm⟩) := by
  change relabelPerm x σ (Fiber.insertPerm hm k.val i.castSucc) = _
  have hfin : Fiber.insertPerm hm k.val i.castSucc =
      (⟨(k.val + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m).castSucc := by
    simp [Fiber.insertPerm]
  rw [hfin, relabelPerm_castSucc]

lemma isSimpleGap_delSteps_iff {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (x : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    Fiber.IsSimpleGap (delSteps s x σ) (delSteps_ne_zero s x σ)
        (periodSum_delSteps_ne_zero s x σ) hm k.val ↔
      s.IsSimpleWalk (fiberInsertPerm hm x σ k) := by
  unfold Fiber.IsSimpleGap
  have hsteps : ∀ j : Fin (m + 1),
      (Fiber.insertStepList (delSteps s x σ) (delSteps_ne_zero s x σ)
        (periodSum_delSteps_ne_zero s x σ)).steps j =
      s.steps (relabelPerm x σ j) := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fiber.insertStepList, periodSum_delSteps]
    · intro i
      simp [Fiber.insertStepList, delSteps]
  have hwp : ∀ r : ℕ,
      (Fiber.insertStepList (delSteps s x σ) (delSteps_ne_zero s x σ)
        (periodSum_delSteps_ne_zero s x σ)).waypoint (Fiber.insertPerm hm k.val) r =
      s.waypoint (fiberInsertPerm hm x σ k) r := by
    intro r
    unfold StepList.waypoint
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsteps]
    rfl
  rw [StepList.isSimpleWalk_iff_pairwise_disjoint_halfOpen _ (by omega),
    StepList.isSimpleWalk_iff_pairwise_disjoint_halfOpen _ (by omega)]
  have hseg :
      (Fiber.insertStepList (delSteps s x σ) (delSteps_ne_zero s x σ)
        (periodSum_delSteps_ne_zero s x σ)).halfOpenStepSeg (Fiber.insertPerm hm k.val) =
      s.halfOpenStepSeg (fiberInsertPerm hm x σ k) := by
    funext r
    unfold StepList.halfOpenStepSeg
    rw [hwp r.val, hwp (r.val + 1)]
  rw [hseg]

open Classical in
/-- Set of simple `x`-insertion gaps `k ∈ Fin m` in the fiber `σ`. -/
noncomputable def fiberSimpleGaps {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1)) (hm : 0 < m)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun k : Fin m => s.IsSimpleWalk (fiberInsertPerm hm x σ k)

/-- Predicate: step `k` of `delSteps s x σ` lies on the same positive ray as `x`. -/
def isRayStep {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (k : Fin m) : Prop :=
  SamePosRay (s.steps x) (delSteps s x σ k)

open Classical in
/-- Number of same-ray neighbors of `x` when inserted at gap `k` of `σ`. -/
noncomputable def gapNeighborCount {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) (k : Fin m) : ℕ :=
  (if isRayStep s x σ k then 1 else 0) +
  (if isRayStep s x σ ((cyclicShift m).symm k) then 1 else 0)

open Classical in
lemma sameRayNeighborCount_fiberInsertPerm {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    sameRayNeighborCount s x (fiberInsertPerm hm x σ k) = gapNeighborCount s x σ k := by
  have : NeZero m := ⟨by omega⟩
  unfold sameRayNeighborCount gapNeighborCount isRayStep delSteps
  have hsymm : (fiberInsertPerm hm x σ k).symm x = Fin.last m :=
    (fiberInsertPerm hm x σ k).symm_apply_eq.mpr (fiberInsertPerm_last hm x σ k).symm
  rw [hsymm]
  have hnext : cyclicShift (m + 1) (Fin.last m) = (⟨0, hm⟩ : Fin m).castSucc := by
    rw [cyclicShift_apply]
    ext
    change (m + 1 % (m + 1)) % (m + 1) = 0
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_self]
  have hprev : (cyclicShift (m + 1)).symm (Fin.last m) = (⟨m - 1, by omega⟩ : Fin m).castSucc := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    rw [cyclicShift_apply]
    ext
    have h1 : (1 : Fin (m + 1)).val = 1 := by
      change 1 % (m + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_last, Fin.val_add, Fin.val_castSucc, h1]
    rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
  have h0 : (⟨(k.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = k := by
    ext; simp [Nat.mod_eq_of_lt k.isLt]
  have hm1 : (⟨(k.val + (m - 1)) % m, Nat.mod_lt _ hm⟩ : Fin m) = (cyclicShift m).symm k := by
    refine ((Equiv.symm_apply_eq _).mpr ?_).symm
    rw [cyclicShift_apply]
    ext
    by_cases hm1' : m = 1
    · subst hm1'; omega
    · have h1 : (1 : Fin m).val = 1 := by
        change 1 % m = 1
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_add, h1]
      have hmod : ((k.val + (m - 1)) % m + 1) % m = (k.val + m) % m := by
        calc ((k.val + (m - 1)) % m + 1) % m
            = ((k.val + (m - 1)) + 1) % m := Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
          _ = (k.val + m) % m := by congr 1; omega
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  rw [hnext, hprev, fiberInsertPerm_castSucc, fiberInsertPerm_castSucc, h0, hm1]

/-- For any cyclic-shift-invariant weight `w : Equiv.Perm (Fin (m + 1)) → ℕ`, summing over all
permutations equals `(m + 1)` times the sum over permutations fixing `Fin.last m ↦ x`. -/
lemma sum_perm_eq_mul_sum_last {m : ℕ} (x : Fin (m + 1))
    (w : Equiv.Perm (Fin (m + 1)) → ℕ)
    (hrot : ∀ π, w (π * cyclicShift (m + 1)) = w π) :
    ∑ π : Equiv.Perm (Fin (m + 1)), w π =
      (m + 1) * ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
        π (Fin.last m) = x), w π := by
  have hpow : ∀ (d : ℕ) (π : Equiv.Perm (Fin (m + 1))),
      w (π * cyclicShift (m + 1) ^ d) = w π := by
    intro d
    induction d with
    | zero => intro π; simp
    | succ d ih =>
      intro π
      rw [pow_succ, ← mul_assoc, hrot, ih]
  have hshift_val : ∀ (d : ℕ) (i : Fin (m + 1)),
      ((cyclicShift (m + 1) ^ d) i).val = (i.val + d) % (m + 1) := by
    intro d
    induction d with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ d ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, cyclicShift_apply]
      have h1 : (1 : Fin (m + 1)).val = 1 % (m + 1) := rfl
      simp only [Fin.val_add, ih i, h1]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hshift_last : ∀ p : Fin (m + 1),
      (cyclicShift (m + 1) ^ (p.val + 1)) (Fin.last m) = p := by
    intro p
    ext
    rw [hshift_val]
    simp only [Fin.val_last]
    have hadd : m + (p.val + 1) = p.val + (m + 1) := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  let SLast := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) = x
  have hbij :
      ∑ π : Equiv.Perm (Fin (m + 1)), w π =
      ∑ q ∈ SLast ×ˢ (Finset.univ : Finset (Fin (m + 1))), w q.1 := by
    refine Finset.sum_bij
      (fun π _ => (π * cyclicShift (m + 1) ^ ((π.symm x).val + 1), π.symm x)) ?_ ?_ ?_ ?_
    · intro π _
      simp only [Finset.mem_product, SLast, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      change π ((cyclicShift (m + 1) ^ ((π.symm x).val + 1)) (Fin.last m)) = x
      rw [hshift_last, Equiv.apply_symm_apply]
    · intro π₁ _ π₂ _ h
      simp only [Prod.mk.injEq] at h
      rw [h.2] at h
      exact mul_right_cancel h.1
    · intro ⟨π₀, p⟩ hq
      simp only [Finset.mem_product, SLast, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hq
      set c := cyclicShift (m + 1) ^ (p.val + 1)
      let π := π₀ * c⁻¹
      have hπp : π p = x := by
        change π₀ (c⁻¹ p) = x
        have hinv : c⁻¹ p = Fin.last m := by
          have hc : c (Fin.last m) = p := hshift_last p
          rw [← hc]
          exact Equiv.symm_apply_apply c (Fin.last m)
        rw [hinv, hq]
      have hsymm : π.symm x = p := (π.symm_apply_eq).mpr hπp.symm
      refine ⟨π, Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ hsymm
      rw [hsymm]
      simp [π, c]
    · intro π _
      rw [hpow]
  rw [hbij, Finset.sum_product_right]
  simp [SLast, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Double-counting permutations fixing `Fin.last m ↦ x` over `(σ, k) : Perm (Fin m) × Fin m`. -/
lemma mul_sum_last_eq_fiber_sum {m : ℕ} (hm : 0 < m) (x : Fin (m + 1))
    (w : Equiv.Perm (Fin (m + 1)) → ℕ) :
    m * ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) = x), w π =
      ∑ σ : Equiv.Perm (Fin m), ∑ k : Fin m, w (fiberInsertPerm hm x σ k) := by
  let SLast := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) = x
  have hLHS :
      m * ∑ π ∈ SLast, w π =
      ∑ q ∈ SLast ×ˢ (Finset.univ : Finset (Fin m)), w q.1 := by
    rw [Finset.sum_product_right]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hRHS :
      ∑ σ : Equiv.Perm (Fin m), ∑ k : Fin m, w (fiberInsertPerm hm x σ k) =
      ∑ q ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))) ×ˢ (Finset.univ : Finset (Fin m)),
        w (fiberInsertPerm hm x q.1 q.2) :=
    (Finset.sum_product' _ _ _).symm
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_bij (fun q _ => (fiberInsertPerm hm x q.1 q.2, q.2)) ?_ ?_ ?_ ?_
  · intro q _
    simp only [Finset.mem_product, SLast, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact fiberInsertPerm_last hm x q.1 q.2
  · intro ⟨σ₁, k₁⟩ _ ⟨σ₂, k₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h1, rfl⟩
    unfold fiberInsertPerm at h1
    have hrel := mul_right_cancel h1
    exact Prod.ext (relabelPerm_injective x hrel) rfl
  · intro ⟨π, k⟩ hq
    simp only [Finset.mem_product, SLast, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hq
    let τ := π * (Fiber.insertPerm hm k.val)⁻¹
    have hτlast : τ (Fin.last m) = x := by
      change π ((Fiber.insertPerm hm k.val)⁻¹ (Fin.last m)) = x
      have hinv : (Fiber.insertPerm hm k.val)⁻¹ (Fin.last m) = Fin.last m := by
        simp [Fiber.insertPerm]
      rw [hinv, hq]
    obtain ⟨σ, hσ⟩ := exists_relabelPerm_of_last x τ hτlast
    refine ⟨(σ, k), Finset.mem_univ _, ?_⟩
    refine Prod.ext ?_ rfl
    unfold fiberInsertPerm
    rw [hσ]
    simp [τ]
  · intro q _; rfl

/-- General fiberwise double-counting identity for any cyclic-shift-invariant weight `w`. -/
lemma mul_sum_perm_eq_fiber_sum {m : ℕ} (hm : 0 < m) (x : Fin (m + 1))
    (w : Equiv.Perm (Fin (m + 1)) → ℕ)
    (hrot : ∀ π, w (π * cyclicShift (m + 1)) = w π) :
    m * ∑ π : Equiv.Perm (Fin (m + 1)), w π =
      (m + 1) * ∑ σ : Equiv.Perm (Fin m), ∑ k : Fin m, w (fiberInsertPerm hm x σ k) := by
  rw [sum_perm_eq_mul_sum_last x w hrot, ← mul_assoc, mul_comm m (m + 1), mul_assoc,
    mul_sum_last_eq_fiber_sum hm x w]

open Classical in
lemma mul_simpleCount_eq_fiber_sum {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (x : Fin (m + 1)) :
    m * simpleCount s =
      (m + 1) * ∑ σ : Equiv.Perm (Fin m), (fiberSimpleGaps s x hm σ).card := by
  let w : Equiv.Perm (Fin (m + 1)) → ℕ := fun π => if s.IsSimpleWalk π then 1 else 0
  have hrot : ∀ π, w (π * cyclicShift (m + 1)) = w π := fun π => by
    simp [w, s.isSimpleWalk_comp_cyclicShift]
  have h := mul_sum_perm_eq_fiber_sum hm x w hrot
  have hLHS : ∑ π : Equiv.Perm (Fin (m + 1)), w π = simpleCount s := by
    simp [w, simpleCount, Finset.sum_boole]
  have hRHS : ∀ σ : Equiv.Perm (Fin m),
      ∑ k : Fin m, w (fiberInsertPerm hm x σ k) = (fiberSimpleGaps s x hm σ).card := fun σ => by
    simp [w, fiberSimpleGaps, Finset.sum_boole]
  rw [hLHS] at h
  simp_rw [hRHS] at h
  exact h

open Classical in
lemma mul_sum_sameRayNeighborCount_eq_fiber_sum {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (x : Fin (m + 1)) :
    m * ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, sameRayNeighborCount s x π =
      (m + 1) * ∑ σ : Equiv.Perm (Fin m),
        ∑ k ∈ fiberSimpleGaps s x hm σ, gapNeighborCount s x σ k := by
  let w : Equiv.Perm (Fin (m + 1)) → ℕ := fun π =>
    if s.IsSimpleWalk π then sameRayNeighborCount s x π else 0
  have hrot : ∀ π, w (π * cyclicShift (m + 1)) = w π := fun π => by
    simp [w, s.isSimpleWalk_comp_cyclicShift, sameRayNeighborCount_comp_cyclicShift]
  have h := mul_sum_perm_eq_fiber_sum hm x w hrot
  have hLHS : ∑ π : Equiv.Perm (Fin (m + 1)), w π =
      ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, sameRayNeighborCount s x π := by
    simp [w, Finset.sum_filter]
  have hRHS : ∀ σ : Equiv.Perm (Fin m),
      ∑ k : Fin m, w (fiberInsertPerm hm x σ k) =
        ∑ k ∈ fiberSimpleGaps s x hm σ, gapNeighborCount s x σ k := fun σ => by
    simp only [w, fiberSimpleGaps, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [sameRayNeighborCount_fiberInsertPerm]
  rw [hLHS] at h
  simp_rw [hRHS] at h
  exact h

/-! ### Section 3: Same-Ray Commutation and Exact Run-Slot Identity -/

/-- Swapping positions `0` and `1` of a simple walk preserves simplicity when those two steps lie
on the same positive ray. -/
lemma isSimpleWalk_swap_zero_one_of_samePosRay {m : ℕ} (hm : 1 ≤ m) (s : StepList (m + 1))
    (π : Equiv.Perm (Fin (m + 1)))
    (hsame : SamePosRay (s.steps (π ⟨0, by omega⟩)) (s.steps (π ⟨1, by omega⟩))) :
    s.IsSimpleWalk (π * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ↔ s.IsSimpleWalk π := by
  have hdir : ∀ (τ : Equiv.Perm (Fin (m + 1))),
      SamePosRay (s.steps (τ ⟨0, by omega⟩)) (s.steps (τ ⟨1, by omega⟩)) →
      s.IsSimpleWalk τ →
      s.IsSimpleWalk (τ * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    intro τ hst hsimp
    set i0 : Fin (m + 1) := ⟨0, by omega⟩
    set i1 : Fin (m + 1) := ⟨1, by omega⟩
    set τ' : Equiv.Perm (Fin (m + 1)) := τ * Equiv.swap i0 i1
    set u : Plane := s.steps (τ i0)
    set v : Plane := s.steps (τ i1)
    have hτ'0 : τ' i0 = τ i1 := by simp [τ', Equiv.Perm.mul_apply]
    have hτ'1 : τ' i1 = τ i0 := by simp [τ', Equiv.Perm.mul_apply]
    have hτ'ge : ∀ r : Fin (m + 1), 2 ≤ r.val → τ' r = τ r := fun r hr => by
      have hr0 : r ≠ i0 := by intro h; rw [h] at hr; simp [i0] at hr
      have hr1 : r ≠ i1 := by intro h; rw [h] at hr; simp [i1] at hr
      simp [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
    have hwp1_τ : s.waypoint τ 1 = u := by
      have := s.waypoint_succ τ i0
      change s.waypoint τ 1 = s.waypoint τ 0 + u at this
      simpa using this
    have hwp1 : s.waypoint τ' 1 = v := by
      have := s.waypoint_succ τ' i0
      change s.waypoint τ' 1 = s.waypoint τ' 0 + s.steps (τ' i0) at this
      rw [s.waypoint_zero, zero_add, hτ'0] at this
      exact this
    have hwp2_τ : s.waypoint τ 2 = u + v := by
      have := s.waypoint_succ τ i1
      change s.waypoint τ 2 = s.waypoint τ 1 + v at this
      rw [hwp1_τ] at this
      exact this
    have hwp2 : s.waypoint τ' 2 = u + v := by
      have := s.waypoint_succ τ' i1
      change s.waypoint τ' 2 = s.waypoint τ' 1 + s.steps (τ' i1) at this
      rw [hwp1, hτ'1] at this
      exact this.trans (add_comm v u)
    have hwp_ge : ∀ r : ℕ, 2 ≤ r → r ≤ m + 1 → s.waypoint τ' r = s.waypoint τ r := by
      intro r hr hle
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr1 : r = 1
        · subst hr1; rw [hwp2, hwp2_τ]
        · have hr2 : 2 ≤ r := by omega
          let rf : Fin (m + 1) := ⟨r, by omega⟩
          have h1 := s.waypoint_succ τ' rf
          have h2 := s.waypoint_succ τ rf
          change s.waypoint τ' (r + 1) = _ at h1
          change s.waypoint τ (r + 1) = _ at h2
          rw [h1, h2, ih hr2 (by omega), hτ'ge rf hr2]
    have hseg_ge : ∀ r : Fin (m + 1), 2 ≤ r.val →
        s.halfOpenStepSeg τ' r = s.halfOpenStepSeg τ r := fun r hr => by
      unfold StepList.halfOpenStepSeg
      rw [hwp_ge r.val hr (by omega), hwp_ge (r.val + 1) (by omega) (by omega)]
    have hseg0_τ : s.halfOpenStepSeg τ i0 = halfOpenSeg 0 u := by
      simp [StepList.halfOpenStepSeg, i0, hwp1_τ]
    have hseg1_τ : s.halfOpenStepSeg τ i1 = halfOpenSeg u (u + v) := by
      simp [StepList.halfOpenStepSeg, i1, hwp1_τ, hwp2_τ]
    have hseg0_τ' : s.halfOpenStepSeg τ' i0 = halfOpenSeg 0 v := by
      simp [StepList.halfOpenStepSeg, i0, hwp1]
    have hseg1_τ' : s.halfOpenStepSeg τ' i1 = halfOpenSeg v (v + u) := by
      have h2 : s.waypoint τ' 2 = v + u := by rw [hwp2, add_comm]
      simp [StepList.halfOpenStepSeg, i1, hwp1, h2]
    have hunion : s.halfOpenStepSeg τ' i0 ∪ s.halfOpenStepSeg τ' i1 =
        s.halfOpenStepSeg τ i0 ∪ s.halfOpenStepSeg τ i1 := by
      rw [hseg0_τ', hseg1_τ', hseg0_τ, hseg1_τ]
      have h1 := halfOpenSeg_union_samePosRay 0 hst.symm
      have h2 := halfOpenSeg_union_samePosRay 0 hst
      simp only [zero_add] at h1 h2
      rw [h1, h2, add_comm v u]
    have hdisj01 : Disjoint (s.halfOpenStepSeg τ' i0) (s.halfOpenStepSeg τ' i1) := by
      rw [hseg0_τ', hseg1_τ']
      simpa [zero_add] using halfOpenSeg_disjoint_samePosRay 0 (s.nonzero (τ i1)) hst.symm
    have hlt2 : ∀ c : Fin (m + 1), c.val < 2 → c = i0 ∨ c = i1 := fun c hc => by
      by_cases h0 : c.val = 0
      · left; exact Fin.ext h0
      · right; apply Fin.ext; change c.val = 1; omega
    rw [s.isSimpleWalk_iff_pairwise_disjoint_halfOpen (by omega)] at hsimp ⊢
    intro a b hab
    change Disjoint (s.halfOpenStepSeg τ' a) (s.halfOpenStepSeg τ' b)
    by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
    · rcases hlt2 a ha with rfl | rfl <;> rcases hlt2 b hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hdisj01
      · exact hdisj01.symm
      · exact (hab rfl).elim
    · push Not at hb
      rw [hseg_ge b hb]
      have ha_sub : s.halfOpenStepSeg τ' a ⊆ s.halfOpenStepSeg τ i0 ∪ s.halfOpenStepSeg τ i1 := by
        rw [← hunion]
        rcases hlt2 a ha with rfl | rfl
        · exact Set.subset_union_left
        · exact Set.subset_union_right
      refine Disjoint.mono_left ha_sub ?_
      rw [Set.disjoint_union_left]
      refine ⟨hsimp ?_, hsimp ?_⟩ <;> intro h <;> rw [← h] at hb <;> simp [i0, i1] at hb
    · push Not at ha
      rw [hseg_ge a ha]
      have hb_sub : s.halfOpenStepSeg τ' b ⊆ s.halfOpenStepSeg τ i0 ∪ s.halfOpenStepSeg τ i1 := by
        rw [← hunion]
        rcases hlt2 b hb with rfl | rfl
        · exact Set.subset_union_left
        · exact Set.subset_union_right
      refine Disjoint.mono_right hb_sub ?_
      rw [Set.disjoint_union_right]
      refine ⟨hsimp ?_, hsimp ?_⟩ <;> intro h <;> rw [h] at ha <;> simp [i0, i1] at ha
    · push Not at ha hb
      rw [hseg_ge a ha, hseg_ge b hb]
      exact hsimp hab
  set i0 : Fin (m + 1) := ⟨0, by omega⟩
  set i1 : Fin (m + 1) := ⟨1, by omega⟩
  constructor
  · intro h
    have hst' : SamePosRay (s.steps ((π * Equiv.swap i0 i1) i0))
        (s.steps ((π * Equiv.swap i0 i1) i1)) := by
      simpa [Equiv.Perm.mul_apply] using hsame.symm
    have hback := hdir (π * Equiv.swap i0 i1) hst' h
    have hcancel : π * Equiv.swap i0 i1 * Equiv.swap i0 i1 = π := by
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    rwa [hcancel] at hback
  · exact hdir π hsame

/-- **Same-Ray Commutation (Run-Consistency)**: if step `k` of `delSteps s x σ` lies on the same
positive ray as `x`, then inserting `x` at gap `k` yields a simple walk iff inserting `x` at gap
`cyclicShift m k` does. -/
lemma isSimpleGap_cyclicShift_iff_of_samePosRay {m : ℕ} (hm : 1 ≤ m) (s : StepList (m + 1))
    (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) (k : Fin m)
    (hray : isRayStep s x σ k) :
    s.IsSimpleWalk (fiberInsertPerm (by omega : 0 < m) x σ (cyclicShift m k)) ↔
      s.IsSimpleWalk (fiberInsertPerm (by omega : 0 < m) x σ k) := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : 0 < m := by omega
  set i0 : Fin (m + 1) := ⟨0, by omega⟩
  set i1 : Fin (m + 1) := ⟨1, by omega⟩
  set π₁ : Equiv.Perm (Fin (m + 1)) :=
    fiberInsertPerm hm0 x σ k * (cyclicShift (m + 1)).symm
  have hc_val : ∀ r : Fin (m + 1), (cyclicShift (m + 1) r).val = (r.val + 1) % (m + 1) := by
    intro r
    rw [cyclicShift_apply]
    have h1 : (1 : Fin (m + 1)).val = 1 := by
      change 1 % (m + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_add, h1]
  have hcs_i0 : (cyclicShift (m + 1)).symm i0 = Fin.last m := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    ext; rw [hc_val]; simp [i0]
  have hcs_i1 : (cyclicShift (m + 1)).symm i1 = i0 := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    ext; rw [hc_val]; simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  have hπ₁0 : π₁ i0 = x := by
    change fiberInsertPerm hm0 x σ k ((cyclicShift (m + 1)).symm i0) = x
    rw [hcs_i0, fiberInsertPerm_last]
  have hπ₁1 : π₁ i1 = x.succAbove (σ k) := by
    change fiberInsertPerm hm0 x σ k ((cyclicShift (m + 1)).symm i1) = _
    rw [hcs_i1]
    have hi0_eq : i0 = (⟨0, hm0⟩ : Fin m).castSucc := rfl
    rw [hi0_eq, fiberInsertPerm_castSucc]
    congr 2; ext; simp [Nat.mod_eq_of_lt k.isLt]
  have hperm_eq :
      fiberInsertPerm hm0 x σ (cyclicShift m k) =
        π₁ * Equiv.swap i0 i1 * cyclicShift (m + 1) * cyclicShift (m + 1) := by
    ext r
    have hRHS :
        (π₁ * Equiv.swap i0 i1 * cyclicShift (m + 1) * cyclicShift (m + 1)) r =
          π₁ (Equiv.swap i0 i1 (cyclicShift (m + 1) (cyclicShift (m + 1) r))) := rfl
    rw [hRHS]
    refine Fin.lastCases ?_ ?_ r
    · rw [fiberInsertPerm_last]
      have hc2 : cyclicShift (m + 1) (cyclicShift (m + 1) (Fin.last m)) = i1 := by
        ext; rw [hc_val, hc_val]; simp [i1, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
      rw [hc2, Equiv.swap_apply_right, hπ₁0]
    · intro j
      rw [fiberInsertPerm_castSucc]
      have hck_val : (cyclicShift m k).val = (k.val + 1) % m := by
        rw [cyclicShift_apply]
        by_cases hm1 : m = 1
        · subst hm1; omega
        · have h1 : (1 : Fin m).val = 1 := by
            change 1 % m = 1
            exact Nat.mod_eq_of_lt (by omega)
          simp only [Fin.val_add, h1]
      by_cases hj : j.val + 1 < m
      · have hc2 : cyclicShift (m + 1) (cyclicShift (m + 1) j.castSucc) =
            ⟨j.val + 2, by omega⟩ := by
          ext; rw [hc_val, hc_val]
          simp only [Fin.val_castSucc]
          rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m + 1),
            Nat.mod_eq_of_lt (by omega : j.val + 2 < m + 1)]
        rw [hc2]
        have hne0 : (⟨j.val + 2, by omega⟩ : Fin (m + 1)) ≠ i0 := by
          intro h; have hv := congrArg Fin.val h; change j.val + 2 = 0 at hv; omega
        have hne1 : (⟨j.val + 2, by omega⟩ : Fin (m + 1)) ≠ i1 := by
          intro h; have hv := congrArg Fin.val h; change j.val + 2 = 1 at hv; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        have hcs_j : (cyclicShift (m + 1)).symm ⟨j.val + 2, by omega⟩ =
            (⟨j.val + 1, hj⟩ : Fin m).castSucc := by
          refine (Equiv.symm_apply_eq _).mpr ?_
          ext; rw [hc_val]
          simp only [Fin.val_castSucc]
          exact (Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < m + 1)).symm
        change _ = (fiberInsertPerm hm0 x σ k
          ((cyclicShift (m + 1)).symm ⟨j.val + 2, by omega⟩)).val
        rw [hcs_j, fiberInsertPerm_castSucc]
        congr 3; ext
        simp only [hck_val]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 j.val]
      · have hj_eq : j.val = m - 1 := by omega
        have hc2 : cyclicShift (m + 1) (cyclicShift (m + 1) j.castSucc) = i0 := by
          ext; rw [hc_val, hc_val]
          simp only [Fin.val_castSucc, hj_eq, i0]
          rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega : m < m + 1), Nat.mod_self]
        rw [hc2, Equiv.swap_apply_left, hπ₁1]
        congr 3; ext
        simp only [hck_val, hj_eq]
        have hmod : ((k.val + 1) % m + (m - 1)) % m = (k.val + m) % m := by
          calc ((k.val + 1) % m + (m - 1)) % m
              = ((k.val + 1) + (m - 1)) % m := Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
            _ = (k.val + m) % m := by congr 1; omega
        rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  rw [hperm_eq, s.isSimpleWalk_comp_cyclicShift, s.isSimpleWalk_comp_cyclicShift]
  have hsame : SamePosRay (s.steps (π₁ i0)) (s.steps (π₁ i1)) := by
    rw [hπ₁0, hπ₁1]; exact hray
  rw [isSimpleWalk_swap_zero_one_of_samePosRay hm s π₁ hsame]
  have hback : fiberInsertPerm hm0 x σ k = π₁ * cyclicShift (m + 1) := by
    dsimp [π₁]
    rw [mul_assoc, ← Equiv.Perm.inv_def, inv_mul_cancel, mul_one]
  rw [hback, s.isSimpleWalk_comp_cyclicShift]

open Classical in
/-- `g(σ)`: number of stretchable same-ray steps in fiber `σ`. -/
noncomputable def fiberStretchSteps {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1)) (hm : 0 < m)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  (fiberSimpleGaps s x hm σ).filter fun k => isRayStep s x σ k

open Classical in
/-- `s(σ)`: number of stretchable same-ray runs (counted by their right endpoints `k ∉ A`,
`k - 1 ∈ A`) in fiber `σ`. -/
noncomputable def fiberStretchRuns {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1)) (hm : 0 < m)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  (fiberSimpleGaps s x hm σ).filter fun k =>
    ¬ isRayStep s x σ k ∧ isRayStep s x σ ((cyclicShift m).symm k)

open Classical in
/-- `u(σ)`: number of valid non-adjacent gaps (`k ∉ A` and `k - 1 ∉ A`) in fiber `σ`. -/
noncomputable def fiberNonAdjGaps {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1)) (hm : 0 < m)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  (fiberSimpleGaps s x hm σ).filter fun k =>
    ¬ isRayStep s x σ k ∧ ¬ isRayStep s x σ ((cyclicShift m).symm k)

open Classical in
/-- **Exact Run-Slot Partition**: `f_x(σ) = g(σ) + s(σ) + u(σ)`. -/
theorem card_fiberSimpleGaps_eq_runSlot {m : ℕ} (s : StepList (m + 1)) (x : Fin (m + 1))
    (hm : 0 < m) (σ : Equiv.Perm (Fin m)) :
    (fiberSimpleGaps s x hm σ).card =
      (fiberStretchSteps s x hm σ).card +
      (fiberStretchRuns s x hm σ).card +
      (fiberNonAdjGaps s x hm σ).card := by
  have hunion :
      fiberSimpleGaps s x hm σ =
        fiberStretchSteps s x hm σ ∪
          (fiberStretchRuns s x hm σ ∪ fiberNonAdjGaps s x hm σ) := by
    ext k
    simp only [fiberStretchSteps, fiberStretchRuns, fiberNonAdjGaps, Finset.mem_union,
      Finset.mem_filter]
    tauto
  have hd1 : Disjoint (fiberStretchRuns s x hm σ) (fiberNonAdjGaps s x hm σ) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [fiberStretchRuns, fiberNonAdjGaps, Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2.2
  have hd2 : Disjoint (fiberStretchSteps s x hm σ)
      (fiberStretchRuns s x hm σ ∪ fiberNonAdjGaps s x hm σ) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [fiberStretchSteps, fiberStretchRuns, fiberNonAdjGaps, Finset.mem_union,
      Finset.mem_filter] at h1 h2
    rcases h2 with h2 | h2
    · exact h2.2.1 h1.2
    · exact h2.2.1 h1.2
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Nat.add_assoc]

open Classical in
/-- **Exact Run-Slot Neighbor-Sum Identity**: `∑_{k ∈ F(σ)} p_x(σ, k) = 2 * g(σ)`. -/
theorem sum_gapNeighborCount_eq_two_mul_g {m : ℕ} (hm : 1 ≤ m) (s : StepList (m + 1))
    (x : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    ∑ k ∈ fiberSimpleGaps s x (by omega : 0 < m) σ, gapNeighborCount s x σ k =
      2 * (fiberStretchSteps s x (by omega : 0 < m) σ).card := by
  have hm0 : 0 < m := by omega
  unfold gapNeighborCount
  rw [Finset.sum_add_distrib]
  have h1 :
      ∑ k ∈ fiberSimpleGaps s x hm0 σ, (if isRayStep s x σ k then 1 else 0) =
        (fiberStretchSteps s x hm0 σ).card := by
    simp [fiberStretchSteps, Finset.sum_boole]
  have h2 :
      ∑ k ∈ fiberSimpleGaps s x hm0 σ,
          (if isRayStep s x σ ((cyclicShift m).symm k) then 1 else 0) =
        (fiberStretchSteps s x hm0 σ).card := by
    rw [Finset.sum_boole]
    refine Finset.card_bij (fun k _ => (cyclicShift m).symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, fiberSimpleGaps, fiberStretchSteps, Finset.mem_univ,
        true_and] at hk ⊢
      have hiff := isSimpleGap_cyclicShift_iff_of_samePosRay hm s x σ ((cyclicShift m).symm k) hk.2
      simp only [Equiv.apply_symm_apply] at hiff
      exact ⟨hiff.mp hk.1, hk.2⟩
    · intro k₁ _ k₂ _ h
      exact (cyclicShift m).symm.injective h
    · intro j hj
      simp only [fiberStretchSteps, fiberSimpleGaps, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj
      refine ⟨cyclicShift m j, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, fiberSimpleGaps, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply]
      exact ⟨(isSimpleGap_cyclicShift_iff_of_samePosRay hm s x σ j hj.2).mpr hj.1, hj.2⟩
  rw [h1, h2, two_mul]

open Classical in
/-- **Exact Run-Slot Reduction Theorem**: if `m ≥ 2`, `x` has `k_sib = (sameRaySiblings s x).card`
with `1 ≤ k_sib` and `k_sib + 1 ≤ m`, every merge of `x` with a sibling satisfies
`treatProb ≤ 2 / (m - 1)`, and the fiberwise **Run-Slot Inequality**
$$k_{\mathrm{sib}} \sum_\sigma \big(s(\sigma) + u(\sigma)\big)
  \;\le\; (m - k_{\mathrm{sib}} - 1) \sum_\sigma g(\sigma)$$
holds, then `s.treatProb ≤ 2 / m`. -/
theorem treatProb_le_of_runSlot_sum {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 1))
    (x : Fin (m + 1))
    (hsib_pos : 0 < (sameRaySiblings s x).card)
    (hsib_lt : (sameRaySiblings s x).card + 1 ≤ m)
    (hIH : ∀ p ∈ incidentSameRayPairs s x,
      ∀ (hij : p.1 ≠ p.2) (hsame : SamePosRay (s.steps p.1) (s.steps p.2)),
        (mergeStepList s p.1 p.2 hij hsame).treatProb ≤ 2 / ((m : ℝ) - 1))
    (hRunSlot :
      (sameRaySiblings s x).card *
          ∑ σ : Equiv.Perm (Fin m),
            ((fiberStretchRuns s x (by omega : 0 < m) σ).card +
              (fiberNonAdjGaps s x (by omega : 0 < m) σ).card) ≤
        (m - (sameRaySiblings s x).card - 1) *
          ∑ σ : Equiv.Perm (Fin m), (fiberStretchSteps s x (by omega : 0 < m) σ).card) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  have hm0 : 0 < m := by omega
  refine treatProb_le_of_sum_sameRayNeighborCount hm s x hsib_pos hIH ?_
  set k := (sameRaySiblings s x).card
  set G := ∑ σ : Equiv.Perm (Fin m), (fiberStretchSteps s x hm0 σ).card
  set SU := ∑ σ : Equiv.Perm (Fin m),
    ((fiberStretchRuns s x hm0 σ).card + (fiberNonAdjGaps s x hm0 σ).card)
  have hF : ∑ σ : Equiv.Perm (Fin m), (fiberSimpleGaps s x hm0 σ).card = G + SU := by
    dsimp [G, SU]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [card_fiberSimpleGaps_eq_runSlot, Nat.add_assoc]
  have hP : ∑ σ : Equiv.Perm (Fin m),
      ∑ k_gap ∈ fiberSimpleGaps s x hm0 σ, gapNeighborCount s x σ k_gap = 2 * G := by
    dsimp [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => sum_gapNeighborCount_eq_two_mul_g (by omega) s x σ
  have hmul_simple := mul_simpleCount_eq_fiber_sum hm0 s x
  have hmul_neigh := mul_sum_sameRayNeighborCount_eq_fiber_sum hm0 s x
  have hstep : 2 * k * (G + SU) ≤ (m - 1) * (2 * G) := by
    have hsplit : m - 1 = k + (m - k - 1) := by omega
    rw [hsplit]
    have h1 : k * SU ≤ (m - k - 1) * G := hRunSlot
    nlinarith
  have hmul_ineq :
      m * (2 * k * simpleCount s) ≤
        m * ((m - 1) * ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, sameRayNeighborCount s x π) := by
    have hL : m * (2 * k * simpleCount s) = (m + 1) * (2 * k * (G + SU)) := by
      calc m * (2 * k * simpleCount s)
          = 2 * k * (m * simpleCount s) := by ring
        _ = 2 * k * ((m + 1) * (G + SU)) := by rw [hmul_simple, hF]
        _ = (m + 1) * (2 * k * (G + SU)) := by ring
    have hR : m * ((m - 1) * ∑ π ∈ Finset.univ.filter s.IsSimpleWalk,
        sameRayNeighborCount s x π) = (m + 1) * ((m - 1) * (2 * G)) := by
      calc m * ((m - 1) * ∑ π ∈ Finset.univ.filter s.IsSimpleWalk, sameRayNeighborCount s x π)
          = (m - 1) * (m * ∑ π ∈ Finset.univ.filter s.IsSimpleWalk,
              sameRayNeighborCount s x π) := by ring
        _ = (m - 1) * ((m + 1) * (2 * G)) := by rw [hmul_neigh, hP]
        _ = (m + 1) * ((m - 1) * (2 * G)) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul_left (m + 1) hstep
  exact Nat.le_of_mul_le_mul_left hmul_ineq hm0

open Classical in
/-- **Universal Full-`g` Non-Negativity**: on any fiber `σ` satisfying `f_x(σ) ≤ m - 1`
(which holds unconditionally by `Rwd.Fiber.fiber_card_le_and_dichotomy` whenever `delSteps s x σ`
has unique height extrema) and `g(σ) = (sameRaySiblings s x).card`, we automatically have
`s(σ) + u(σ) ≤ m - (sameRaySiblings s x).card - 1`, hence the Run-Slot surplus is nonnegative. -/
theorem fullG_runSlot_le {m : ℕ} (hm : 1 ≤ m) (s : StepList (m + 1)) (x : Fin (m + 1))
    (σ : Equiv.Perm (Fin m))
    (hf : (fiberSimpleGaps s x (by omega : 0 < m) σ).card ≤ m - 1)
    (hg : (fiberStretchSteps s x (by omega : 0 < m) σ).card = (sameRaySiblings s x).card) :
    (sameRaySiblings s x).card *
        ((fiberStretchRuns s x (by omega : 0 < m) σ).card +
          (fiberNonAdjGaps s x (by omega : 0 < m) σ).card) ≤
      (m - (sameRaySiblings s x).card - 1) *
        (fiberStretchSteps s x (by omega : 0 < m) σ).card := by
  have hpart := card_fiberSimpleGaps_eq_runSlot s x (by omega : 0 < m) σ
  have hsu :
      (fiberStretchRuns s x (by omega : 0 < m) σ).card +
        (fiberNonAdjGaps s x (by omega : 0 < m) σ).card ≤
      m - (sameRaySiblings s x).card - 1 := by
    omega
  rw [hg, Nat.mul_comm (m - (sameRaySiblings s x).card - 1)]
  exact Nat.mul_le_mul_left (sameRaySiblings s x).card hsu

end ThreeRay

end Rwd
