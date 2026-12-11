/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Conjecture
public import Rwd.MainLie.Dissection

/-!
# Labeled cyclic normalization and strictness

A simple order can be rooted at any designated label. The rooted count gives the exact
probability, and comparing its two orientations to the positive-word count gives the sharp
upper bound and useful strictness tests.
-/

@[expose] public section

namespace Rwd.MainLie

/-- Simple orders rooted at the designated label `a` in position zero. -/
def RootedSimple {m : ℕ} (s : StepList (m + 1)) (a : Fin (m + 1)) :=
  {π : Equiv.Perm (Fin (m + 1)) // π 0 = a ∧ s.IsSimpleWalk π}

private lemma simple_finCycle {m : ℕ} (s : StepList (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 1)) :
    s.IsSimpleWalk (π * finCycle p) ↔ s.IsSimpleWalk π := by
  apply s.isSimpleWalk_comp_dihedral
  rw [← range_dihedralHom m]
  exact ⟨DihedralGroup.r p, rfl⟩

private def rootEquiv {m : ℕ} (s : StepList (m + 1)) (a : Fin (m + 1)) :
    {π : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk π} ≃
      RootedSimple s a × Fin (m + 1) where
  toFun := fun ⟨π, hπ⟩ =>
    let p := π.symm a
    ⟨⟨π * finCycle p, by simp [Equiv.Perm.mul_apply, p], (simple_finCycle s π p).2 hπ⟩, p⟩
  invFun := fun ⟨⟨π, _, hπ⟩, p⟩ =>
    ⟨π * (finCycle p)⁻¹, (simple_finCycle s _ p).1 (by simpa [mul_assoc] using hπ)⟩
  left_inv := by
    rintro ⟨π, _⟩
    apply Subtype.ext
    simp [mul_assoc]
  right_inv := by
    rintro ⟨⟨π, hp, _⟩, p⟩
    have h : (π * (finCycle p)⁻¹).symm a = p := by
      apply (Equiv.symm_apply_eq _).2
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hp.symm
    apply Prod.ext
    · apply Subtype.ext
      change π * (finCycle p)⁻¹ * finCycle ((π * (finCycle p)⁻¹).symm a) = π
      simp [h, mul_assoc]
    · exact h

/-- The exact equality between rooted simplicity count and treat probability. -/
theorem treatProb_eq_rootedSimple {m : ℕ} (s : StepList (m + 1)) (a : Fin (m + 1)) :
    s.treatProb = (Nat.card (RootedSimple s a) : ℝ) / m.factorial := by
  rw [StepList.treatProb, Nat.card_congr (rootEquiv s a), Nat.card_prod, Nat.card_fin]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

private theorem fst_decomposeFin {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (Equiv.Perm.decomposeFin π).1 = π 0 := by
  have h := Equiv.Perm.decomposeFin_symm_apply_zero
    (Equiv.Perm.decomposeFin π).1 (Equiv.Perm.decomposeFin π).2
  rwa [Prod.eta, Equiv.Perm.decomposeFin.symm_apply_apply, eq_comm] at h

private theorem succ_decomposeFin {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h : π 0 = 0)
    (i : Fin m) : π i.succ = ((Equiv.Perm.decomposeFin π).2 i).succ := by
  have ha := Equiv.Perm.decomposeFin_symm_apply_succ
    (Equiv.Perm.decomposeFin π).2 (Equiv.Perm.decomposeFin π).1 i
  rwa [Prod.eta, Equiv.Perm.decomposeFin.symm_apply_apply, fst_decomposeFin, h,
    Equiv.swap_self, Equiv.refl_apply] at ha

/-- Orientation certificates for the tail read after a fixed first step of a simple walk. -/
def GoodTail {m : ℕ} (s : StepList (m + 1)) (π : Equiv.Perm (Fin (m + 1))) : Prop :=
  Good id (List.ofFn fun i : Fin m => s.steps (π i.succ)) ∨
    Good id (List.ofFn fun i : Fin m => s.steps (π i.rev.succ))

/-- Vectors of the remaining labels after rooting at label zero. -/
abbrev tailVectors {m : ℕ} (s : StepList (m + 1)) : Fin m → Plane :=
  fun i => s.steps i.succ

/-- Compare rooted simple orders to the count of all positively bracketable orders. -/
theorem card_rootedSimple_le {m : ℕ} (s : StepList (m + 1))
    (hgeom : ∀ π, s.IsSimpleWalk π → GoodTail s π) :
    Nat.card (RootedSimple s 0) ≤ 2 * (goodPerms (tailVectors s)).card := by
  classical
  let A := goodPerms (tailVectors s)
  let rev : Equiv.Perm (Fin m) ↪ Equiv.Perm (Fin m) :=
    ⟨fun ρ => ρ * Fin.revPerm, fun _ _ h => mul_right_cancel h⟩
  have hrev : (Fin.revPerm : Equiv.Perm (Fin m)) * Fin.revPerm = 1 := by
    ext i
    simp [Equiv.Perm.mul_apply]
  let f (π : RootedSimple s 0) := (Equiv.Perm.decomposeFin π.val).2
  have hf (π : RootedSimple s 0) : f π ∈ A ∪ A.map rev := by
    obtain ⟨π, h0, hs⟩ := π
    have hh := hgeom π hs
    simp only [GoodTail, succ_decomposeFin _ h0] at hh
    rcases hh with h | h
    · apply Finset.mem_union_left
      apply (mem_goodPerms _ _).2
      apply Good.of_map
      rw [List.map_ofFn]
      exact h
    · apply Finset.mem_union_right
      refine Finset.mem_map.mpr ⟨f ⟨π, h0, hs⟩ * Fin.revPerm, ?_, ?_⟩
      · apply (mem_goodPerms _ _).2
        apply Good.of_map
        rw [List.map_ofFn]
        exact h
      · change f ⟨π, h0, hs⟩ * Fin.revPerm * Fin.revPerm = _
        rw [mul_assoc, hrev, mul_one]
  have hinj : Function.Injective f := by
    intro π σ h
    apply Subtype.ext
    apply Equiv.Perm.decomposeFin.injective
    exact Prod.ext (by rw [fst_decomposeFin, fst_decomposeFin,
      π.property.1, σ.property.1]) h
  calc
    Nat.card (RootedSimple s 0) ≤ (A ∪ A.map rev).card := by
      simpa using Nat.card_le_card_of_injective (fun π => ⟨f π, hf π⟩)
        (fun π σ h => hinj (congrArg Subtype.val h))
    _ ≤ A.card + (A.map rev).card := Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_map, two_mul]

/-- A quantitative upper bound using the actual positive-word count. -/
theorem treatProb_le_positiveCount {m : ℕ} (s : StepList (m + 1))
    (hgeom : ∀ π, s.IsSimpleWalk π → GoodTail s π) :
    s.treatProb ≤ (2 * ((goodPerms (tailVectors s)).card : ℝ)) / m.factorial := by
  rw [treatProb_eq_rootedSimple s 0]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_rootedSimple_le s hgeom)
    (by positivity)

private lemma factorial_target {m : ℕ} (hm : 0 < m) :
    (2 * ((m - 1).factorial : ℝ)) / m.factorial = 2 / (m : ℝ) := by
  have h : m.factorial = m * (m - 1).factorial := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
    congr 1
    omega
  rw [h]
  push_cast
  field_simp

/-- A deficient positive-word count forces strict suboptimality. -/
theorem treatProb_lt_of_positiveCount_lt {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (hgeom : ∀ π, s.IsSimpleWalk π → GoodTail s π)
    (h : (goodPerms (tailVectors s)).card < (m - 1).factorial) :
    s.treatProb < 2 / (m : ℝ) := by
  rw [← factorial_target hm]
  apply (treatProb_le_positiveCount s hgeom).trans_lt
  have hcast : ((goodPerms (tailVectors s)).card : ℝ) < (m - 1).factorial := by exact_mod_cast h
  gcongr

/-- Optimal probability occurs exactly at the full rooted simplicity quota. -/
theorem treatProb_eq_target_iff {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (a : Fin (m + 1)) :
    s.treatProb = 2 / (m : ℝ) ↔ Nat.card (RootedSimple s a) = 2 * (m - 1).factorial := by
  rw [treatProb_eq_rootedSimple s a, ← factorial_target hm]
  constructor
  · intro h
    have hh := (div_left_inj₀ (by positivity : (m.factorial : ℝ) ≠ 0)).mp h
    exact_mod_cast hh
  · intro h
    rw [h]
    push_cast
    rfl

/-- Combine the geometric certificate and the positive-word rank with the known lower bound. -/
theorem mainConjecture_of_goodTail
    (hgeom : ∀ {m : ℕ}, 3 ≤ m + 1 → ∀ (s : StepList (m + 1)) π,
      s.IsSimpleWalk π → GoodTail s π)
    (hcard : ∀ {m : ℕ} (v : Fin m → Plane), 0 < m →
      (goodPerms v).card ≤ (m - 1).factorial) : MainConjecture := by
  apply mainConjecture_iff_forall_le.mpr
  intro n hn s
  cases n with
  | zero => omega
  | succ m =>
    have hm : 0 < m := by omega
    rw [Nat.cast_succ, add_sub_cancel_right, ← factorial_target hm]
    apply (treatProb_le_positiveCount s (hgeom hn s)).trans
    have hcast : ((goodPerms (tailVectors s)).card : ℝ) ≤ (m - 1).factorial := by
      exact_mod_cast hcard (tailVectors s) hm
    gcongr

private lemma edge_ofStepList {m : ℕ} (hn : 3 ≤ m + 1) (s : StepList (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) (hp : s.IsSimpleWalk π) (i : Fin (m + 1)) :
    (SimplePoly.ofStepList hn s π hp).edge i = s.steps (π i) := by
  change s.waypoint π (i + 1).val - s.waypoint π i.val = _
  by_cases hi : i = Fin.last m
  · subst i
    rw [Fin.last_add_one, Fin.val_zero, s.waypoint_zero, ← s.waypoint_self π]
    exact s.waypoint_succ_sub π (Fin.last m)
  · have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hi
    rw [Fin.val_add_one_of_lt hlt, s.waypoint_succ_sub]

private lemma edge_shift {m : ℕ} (P : SimplePoly (m + 1)) (k i : Fin (m + 1)) :
    (P.shift k).edge i = P.edge (i + k) := by
  change P.v (i + 1 + k) - P.v (i + k) = P.v (i + k + 1) - P.v (i + k)
  rw [show i + 1 + k = i + k + 1 by abel]

private lemma edge_reverse_shift_last {m : ℕ} (P : SimplePoly (m + 1)) (i : Fin (m + 1)) :
    (P.reverse.shift (Fin.last m)).edge i = -P.edge i.rev := by
  rw [edge_shift]
  have h : i + Fin.last m + 1 = i := by rw [add_assoc, Fin.last_add_one, add_zero]
  change P.v (i + Fin.last m + 1).rev - P.v (i + Fin.last m).rev =
    -(P.v (i.rev + 1) - P.v i.rev)
  rw [h, Fin.rev_add]
  have hlast : Fin.last m = -(1 : Fin (m + 1)) := by
    apply add_right_cancel (b := (1 : Fin (m + 1)))
    rw [Fin.last_add_one, neg_add_cancel]
  rw [hlast, sub_neg_eq_add, neg_sub]

/-- Delete the last edge of a positively bracketable cyclic polygon boundary. -/
lemma good_polygonPrefix {m : ℕ} (P : SimplePoly (m + 1))
    (h : CyclicGood id (List.ofFn P.edge)) :
    Good id (List.ofFn fun i : Fin m => P.edge i.castSucc) := by
  simpa only [List.nil_append] using
    h (List.ofFn fun i : Fin m => P.edge i.castSucc) [] (P.edge (Fin.last m)) (by
      rw [List.ofFn_succ', List.concat_eq_append])


private lemma rooted_good_of_lexGeometry {m : ℕ} (hn : 3 ≤ m + 1) (s : StepList (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) (hs : s.IsSimpleWalk π)
    (hgeom : ∀ (P : SimplePoly (m + 1)) (i : Fin (m + 1)),
      (∀ j, SimplePoly.lexLe (P.v i) (P.v j)) →
      0 < det2 (P.edge (i - 1)) (P.edge i) → CyclicGood id (List.ofFn P.edge)) :
    GoodTail s π := by
  let P := SimplePoly.ofStepList hn s π hs
  obtain ⟨i, hi⟩ := P.exists_lexMin
  rcases lt_or_gt_of_ne (P.det2_ne_zero_of_lexMin hi) with hneg | hpos
  · right
    let Q := P.reverse.shift (Fin.last m)
    let j := i.rev - Fin.last m
    have hlast : Fin.last m = -(1 : Fin (m + 1)) := by
      apply add_right_cancel (b := (1 : Fin (m + 1)))
      rw [Fin.last_add_one, neg_add_cancel]
    have hj : j + Fin.last m = i.rev := sub_add_cancel _ _
    have hmin : ∀ k, SimplePoly.lexLe (Q.v j) (Q.v k) := by
      intro k
      change SimplePoly.lexLe (P.v (j + Fin.last m).rev) (P.v (k + Fin.last m).rev)
      rw [hj, Fin.rev_rev]
      exact hi _
    have hpred : (j - 1).rev = i := by
      dsimp only [j]
      rw [hlast, sub_neg_eq_add, add_sub_cancel_right, Fin.rev_rev]
    have hjrev : j.rev = i - 1 := by
      dsimp only [j]
      rw [Fin.rev_sub, Fin.rev_rev, hlast, sub_eq_add_neg]
    have ht : 0 < det2 (Q.edge (j - 1)) (Q.edge j) := by
      simp only [Q, edge_reverse_shift_last, hpred, hjrev, det2_neg_left,
        det2_neg_right, neg_neg]
      rw [det2_swap (P.edge (i - 1)) (P.edge i)]
      exact neg_pos.mpr hneg
    have hw : List.ofFn (fun k : Fin m => Q.edge k.castSucc) =
        (List.ofFn fun k : Fin m => s.steps (π k.rev.succ)).map (fun x => -x) := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext k
      rw [show Q.edge k.castSucc = -P.edge k.castSucc.rev from edge_reverse_shift_last P _,
        Fin.rev_castSucc]
      exact congrArg Neg.neg (edge_ofStepList hn s π hs k.rev.succ)
    have hg : Good id ((List.ofFn fun k : Fin m => s.steps (π k.rev.succ)).map
        (fun x => -x)) := hw ▸ good_polygonPrefix Q (hgeom Q j hmin ht)
    simpa [Function.comp_def] using hg.neg_map
  · left
    have hg := hgeom P i hi hpos []
      (List.ofFn fun k : Fin m => P.edge k.succ) (P.edge 0) (by rw [List.ofFn_succ]; rfl)
    rw [List.append_nil] at hg
    convert hg using 1
    apply congrArg List.ofFn
    funext k
    exact (edge_ofStepList hn s π hs k.succ).symm


/-- At least one orientation of a simple rooted walk has a positive tail. -/
theorem goodTail_of_isSimpleWalk {m : ℕ} (hn : 3 ≤ m + 1) (s : StepList (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) (hs : s.IsSimpleWalk π) : GoodTail s π :=
  rooted_good_of_lexGeometry hn s π hs fun P _ hmin hpos =>
    P.cyclicGood_edges_of_lexMin hmin hpos

end Rwd.MainLie

namespace Rwd

/-- The maximum treat probability is `2 / (n - 1)` for every `n ≥ 3`. -/
theorem mainConjecture : MainConjecture :=
  MainLie.mainConjecture_of_goodTail MainLie.goodTail_of_isSimpleWalk
    MainLie.card_goodPerms_le_factorial

end Rwd
