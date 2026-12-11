/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.MainLie.Cycle
public import Rwd.Conjecture
public import Rwd.ThreeRay.CircleArc
public import Rwd.Umlaufsatz.DiagSplit

/-!
# From positive binary orders to the probability bound

Root a labeled cyclic order at label zero. The remaining word is a permutation of the other
labels. For a simple walk, one of its two orientations gives a positively bracketable remaining
word. Reversal is a bijection on orders, so the cardinal bound for one orientation suffices.
-/

@[expose] public section

namespace Rwd.MainLie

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

private lemma castSucc_add_one_eq_succ {m : ℕ} (i : Fin m) :
    i.castSucc + 1 = i.succ := by
  apply Fin.ext
  have hlt : i.castSucc < Fin.last m := i.isLt
  rw [Fin.val_add_one_of_lt hlt, Fin.val_castSucc, Fin.val_succ]

/-- Delete the last edge of a positively bracketable cyclic polygon boundary. -/
lemma good_polygonPrefix {m : ℕ} (P : SimplePoly (m + 1))
    (h : CyclicGood id (List.ofFn P.edge)) :
    Good id (List.ofFn fun i : Fin m => P.edge i.castSucc) := by
  simpa only [List.nil_append] using
    h (List.ofFn fun i : Fin m => P.edge i.castSucc) [] (P.edge (Fin.last m)) (by
      rw [List.ofFn_succ', List.concat_eq_append])

private lemma decomposeFin_fst_eq {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (Equiv.Perm.decomposeFin π).1 = π 0 := by
  conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply π]
  rw [show Equiv.Perm.decomposeFin π =
    ((Equiv.Perm.decomposeFin π).1, (Equiv.Perm.decomposeFin π).2) from rfl,
    Equiv.Perm.decomposeFin_symm_apply_zero]

private lemma decomposeFin_succ_eq {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (hπ : π 0 = 0)
    (i : Fin m) : π i.succ = ((Equiv.Perm.decomposeFin π).2 i).succ := by
  conv_lhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply π]
  rw [show Equiv.Perm.decomposeFin π =
    ((Equiv.Perm.decomposeFin π).1, (Equiv.Perm.decomposeFin π).2) from rfl,
    Equiv.Perm.decomposeFin_symm_apply_succ, decomposeFin_fst_eq, hπ]
  simp

private lemma good_rooted_or_reverse {m : ℕ} (hn : 3 ≤ m + 1) (s : StepList (m + 1))
    (hgeom : ∀ P : SimplePoly (m + 1), P.turningSum = 2 * Real.pi →
      CyclicGood id (List.ofFn P.edge))
    (π : Equiv.Perm (Fin (m + 1))) (hπ : π 0 = 0) (hs : s.IsSimpleWalk π) :
    let ρ := (Equiv.Perm.decomposeFin π).2
    let v := fun i : Fin m => s.steps i.succ
    ρ ∈ goodPerms v ∨ ρ * Fin.revPerm ∈ goodPerms v := by
  intro ρ v
  let P := SimplePoly.ofStepList hn s π hs
  have hstep (i : Fin m) : P.edge i.succ = v (ρ i) := by
    rw [edge_ofStepList hn s π hs, decomposeFin_succ_eq π hπ]
  rcases P.turningSum_eq_pm_two_pi with hpos | hneg
  · left
    let Q := P.shift 1
    have hQ : Q.turningSum = 2 * Real.pi := (P.turningSum_shift 1).trans hpos
    have hw : List.ofFn (fun i : Fin m => Q.edge i.castSucc) = (List.ofFn ρ).map v := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      rw [edge_shift P 1, castSucc_add_one_eq_succ, hstep]
      rfl
    exact (mem_goodPerms _ _).mpr (Good.of_map (hw ▸ good_polygonPrefix Q (hgeom Q hQ)))
  · right
    let Q := P.reverse.shift (Fin.last m)
    have hQ : Q.turningSum = 2 * Real.pi := by
      rw [SimplePoly.turningSum_shift, SimplePoly.turningSum_reverse, hneg, neg_neg]
    have hw : List.ofFn (fun i : Fin m => Q.edge i.castSucc) =
        (List.ofFn (ρ * Fin.revPerm : Equiv.Perm (Fin m))).map (fun a => -v a) := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      rw [edge_reverse_shift_last P, Fin.rev_castSucc, hstep]
      rfl
    have hg : Good (fun a => -v a) (List.ofFn (ρ * Fin.revPerm : Equiv.Perm (Fin m))) :=
      Good.of_map (hw ▸ good_polygonPrefix Q (hgeom Q hQ))
    apply (mem_goodPerms _ _).mpr
    simpa only [neg_neg] using hg.neg

open Classical in
/-- The geometry and the one-orientation cardinal bound imply the sharp walk probability. -/
theorem treatProb_le_of_cyclicGood_of_card {m : ℕ} (hn : 3 ≤ m + 1) (s : StepList (m + 1))
    (hgeom : ∀ P : SimplePoly (m + 1), P.turningSum = 2 * Real.pi →
      CyclicGood id (List.ofFn P.edge))
    (hcard : (goodPerms (fun i : Fin m => s.steps i.succ)).card ≤ (m - 1).factorial) :
    s.treatProb ≤ 2 / ((↑(m + 1) : ℝ) - 1) := by
  apply ThreeRay.treatProb_le_of_card_start_zero hn s 0
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => π 0 = 0 ∧ s.IsSimpleWalk π
  let A := goodPerms (fun i : Fin m => s.steps i.succ)
  let rev : Equiv.Perm (Fin m) ↪ Equiv.Perm (Fin m) :=
    ⟨fun ρ => ρ * Fin.revPerm, fun _ _ h => mul_right_cancel h⟩
  change S.card ≤ 2 * (m + 1 - 2).factorial
  have hrev : (Fin.revPerm : Equiv.Perm (Fin m)) * Fin.revPerm = 1 := by
    ext i
    simp [Equiv.Perm.mul_apply]
  have hle : S.card ≤ (A ∪ A.map rev).card := by
    refine Finset.card_le_card_of_injOn (fun π => (Equiv.Perm.decomposeFin π).2) ?_ ?_
    · intro π hπ
      have hp : π 0 = 0 ∧ s.IsSimpleWalk π := by simpa [S] using hπ
      rcases good_rooted_or_reverse hn s hgeom π hp.1 hp.2 with h | h
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, h, ?_⟩)
        change (Equiv.Perm.decomposeFin π).2 * Fin.revPerm * Fin.revPerm = _
        rw [mul_assoc, hrev, mul_one]
    · intro π hπ ψ hψ hh
      have hp : π 0 = 0 ∧ s.IsSimpleWalk π := by simpa [S] using hπ
      have hq : ψ 0 = 0 ∧ s.IsSimpleWalk ψ := by simpa [S] using hψ
      apply Equiv.Perm.decomposeFin.injective
      exact Prod.ext (by rw [decomposeFin_fst_eq, decomposeFin_fst_eq, hp.1, hq.1]) hh
  calc
    S.card ≤ (A ∪ A.map rev).card := hle
    _ ≤ A.card + (A.map rev).card := Finset.card_union_le _ _
    _ = 2 * A.card := by rw [Finset.card_map, two_mul]
    _ ≤ 2 * (m + 1 - 2).factorial := by
      rw [show m + 1 - 2 = m - 1 by omega]
      exact Nat.mul_le_mul_left _ hcard

/-- Assembly of the main conjecture from the geometric and algebraic positive-word theorems. -/
theorem mainConjecture_of_cyclicGood_of_card
    (hgeom : ∀ {m : ℕ} (P : SimplePoly (m + 1)), P.turningSum = 2 * Real.pi →
      CyclicGood id (List.ofFn P.edge))
    (hcard : ∀ {m : ℕ} (v : Fin m → Plane), 0 < m →
      (goodPerms v).card ≤ (m - 1).factorial) :
    MainConjecture := by
  apply mainConjecture_iff_forall_le.mpr
  intro n hn s
  cases n with
  | zero => omega
  | succ m =>
    exact treatProb_le_of_cyclicGood_of_card hn s hgeom (hcard _ (by omega))

end Rwd.MainLie
