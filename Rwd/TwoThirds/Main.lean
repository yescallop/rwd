/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.CoreTailDisintegration
public import Rwd.TwoThirds.AngularAlternative
public import Rwd.HighDepth
public import Rwd.LowDepth
public import Rwd.TwoThirds.Assembly
public import Rwd.TwoThirds.Tails

/-!
# Unconditional `O(n^(-2/3) (1 + log n)^3)` Bound for the Randomly Walked Dog

This module assembles the final unconditional upper bound
`p(s) ≤ p*(n) ≤ C * n^(-2/3) * (1 + log n)^3` for all `n ≥ 3` and all admissible step lists
`s : StepList n`.

## Main Results

* `Rwd.maxTreatProb_le_two_thirds`:
  `∃ C > 0, ∀ n ≥ 3, maxTreatProb n ≤ C * n^(-2/3) * (1 + Real.log n)^3`.
* `Rwd.StepList.treatProb_le_two_thirds`:
  `∃ C > 0, ∀ {n : ℕ}, 3 ≤ n → ∀ s : StepList n, s.treatProb ≤ C * n^(-2/3) * (1 + log n)^3`.
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Cyclic-shift invariance of protected and flagged corner predicates -/

private lemma cyclicShift_eq_finRotate (n : ℕ) [NeZero n] (x : Fin n) :
    cyclicShift n x = finRotate n x := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [cyclicShift_apply]
    by_cases hlast : x = Fin.last m
    · rw [hlast, finRotate_last]
      apply Fin.ext
      rw [Fin.val_add, Fin.val_last, Fin.val_zero]
      rcases m with _ | m'
      · simp
      · have h1 : (1 : Fin (m' + 2)).val = 1 := by
          change 1 % (m' + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_self]
    · apply Fin.ext
      have hlt : x.val < m := by
        have := x.isLt
        have hne : x.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.val_last] using h))
        omega
      rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast), Fin.val_add]
      have h1 : (1 : Fin (m + 1)).val = 1 := by
        change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma addRight_eq_cyclicShift_pow (n : ℕ) [NeZero n] (q : Fin n) :
    Equiv.addRight q = cyclicShift n ^ q.val := by
  have hpow : ∀ (r : ℕ) (x : Fin n), (cyclicShift n ^ r) x = x + Fin.ofNat n r := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cyclicShift_apply, ih]
      have h1 : Fin.ofNat n (r + 1) = Fin.ofNat n r + 1 := by
        apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
      rw [h1]; abel
  ext x
  have h1 : (Equiv.addRight q) x = x + q := rfl
  have hq : Fin.ofNat n q.val = q := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt q.isLt])
  rw [h1, hpow q.val x, hq]

private lemma mul_addRight_iff_of_mul_cyclicShift {n : ℕ} [NeZero n]
    (P : Equiv.Perm (Fin n) → Prop)
    (h1 : ∀ π : Equiv.Perm (Fin n), P (π * cyclicShift n) ↔ P π)
    (π : Equiv.Perm (Fin n)) (q : Fin n) :
    P (π * Equiv.addRight q) ↔ P π := by
  rw [addRight_eq_cyclicShift_pow]
  induction q.val generalizing π with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, h1, ih]

private lemma waypoint_mul_cyclicShift {n : ℕ} [NeZero n] (s : StepList n)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    s.waypoint (π * cyclicShift n) j.val =
      s.waypoint π ((cyclicShift n j).val) - s.steps (π 0) := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · have hrot : cyclicShift (m + 1) j = finRotate (m + 1) j := cyclicShift_eq_finRotate _ j
    rw [hrot]
    have hwp_step : ∀ k : ℕ, k ≤ m →
        s.waypoint (π * cyclicShift (m + 1)) k =
          s.waypoint π (k + 1) - s.steps (π 0) := by
      intro k hk
      induction k with
      | zero =>
        have h1 := s.waypoint_succ π 0
        rw [Fin.val_zero, s.waypoint_zero, zero_add] at h1
        rw [s.waypoint_zero, h1]
        ext <;> simp
      | succ r ih =>
        have hr_lt : r < m := by omega
        have hsucc1 := s.waypoint_succ (π * cyclicShift (m + 1)) ⟨r, by omega⟩
        have hsucc2 := s.waypoint_succ π ⟨r + 1, by omega⟩
        dsimp only at hsucc1 hsucc2
        rw [hsucc1, ih (by omega), hsucc2]
        have hcyc_r : cyclicShift (m + 1) ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ := by
          rw [cyclicShift_eq_finRotate]
          apply Fin.ext
          have hne : (⟨r, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := fun h => by
            have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
          rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hne)]
        have hstep_eq : (π * cyclicShift (m + 1)) ⟨r, by omega⟩ = π ⟨r + 1, by omega⟩ := by
          rw [Equiv.Perm.coe_mul, Function.comp_apply, hcyc_r]
        rw [hstep_eq]
        ext <;> simp <;> ring
    by_cases hlast : j = Fin.last m
    · rw [hlast, finRotate_last, Fin.val_last, Fin.val_zero, hwp_step m le_rfl,
        s.waypoint_self, s.waypoint_zero]
    · have hlt : j.val < m := by
        have := j.isLt
        have hne : j.val ≠ m := fun h => hlast (Fin.ext (by simpa [Fin.val_last] using h))
        omega
      have hval : (finRotate (m + 1) j).val = j.val + 1 := by
        rw [coe_finRotate, ite_eq_right_iff.mpr (fun h => absurd h hlast)]
      rw [hval]
      exact hwp_step j.val hlt.le

private lemma isProtectedExposedCorner_mul_cyclicShift {n : ℕ} [NeZero n] (s : StepList n)
    (b₀ b₁ : Plane) (π : Equiv.Perm (Fin n)) :
    s.IsProtectedExposedCorner b₀ b₁ (π * cyclicShift n) ↔
      s.IsProtectedExposedCorner b₀ b₁ π := by
  have hcyc_eq : cyclicShift n = finRotate n := Equiv.ext (cyclicShift_eq_finRotate n)
  have hcomm : ∀ x : Fin n,
      cyclicShift n ((finRotate n)⁻¹ x) = (finRotate n)⁻¹ (cyclicShift n x) := by
    intro x
    rw [hcyc_eq]
    change finRotate n ((finRotate n).symm x) = (finRotate n).symm (finRotate n x)
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨pos, d, hd0, hd1, hu₀, hu₁, hv₀, hv₁, huv, hmin⟩
    refine ⟨cyclicShift n pos, d, hd0, hd1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hcomm] using hu₀
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hcomm] using hu₁
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply] using hv₀
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply] using hv₁
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hcomm] using huv
    · intro j hj
      let j' := (cyclicShift n)⁻¹ j
      have hj'_eq : cyclicShift n j' = j := Equiv.apply_symm_apply _ _
      have hj'_ne : j' ≠ pos := fun h => hj (by rw [← hj'_eq, h])
      have hlt := hmin j' hj'_ne
      rw [waypoint_mul_cyclicShift, waypoint_mul_cyclicShift, hj'_eq] at hlt
      have hsub : ∀ p q : Plane, det2 d (p - q) = det2 d p - det2 d q := fun p q => by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hsub, hsub] at hlt
      linarith
  · rintro ⟨pos, d, hd0, hd1, hu₀, hu₁, hv₀, hv₁, huv, hmin⟩
    let pos' := (cyclicShift n)⁻¹ pos
    have hpos'_eq : cyclicShift n pos' = pos := Equiv.apply_symm_apply _ _
    have hpos'_rot : pos' = (finRotate n)⁻¹ pos := by dsimp only [pos']; rw [hcyc_eq]
    have hprev_eq : cyclicShift n ((finRotate n)⁻¹ pos') = (finRotate n)⁻¹ pos := by
      rw [hcomm, hpos'_eq]
    refine ⟨pos', d, hd0, hd1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hprev_eq]; exact hu₀
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hprev_eq]; exact hu₁
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hpos'_eq]; exact hv₀
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hpos'_eq]; exact hv₁
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hprev_eq, hpos'_eq]; exact huv
    · intro j hj
      have hcj_ne : cyclicShift n j ≠ pos := fun h =>
        hj ((cyclicShift n).injective (h.trans hpos'_eq.symm))
      have hlt := hmin (cyclicShift n j) hcj_ne
      rw [waypoint_mul_cyclicShift, waypoint_mul_cyclicShift, hpos'_eq]
      have hsub : ∀ p q : Plane, det2 d (p - q) = det2 d p - det2 d q := fun p q => by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hsub, hsub]
      linarith

private lemma isFlaggedIncomingCorner_mul_cyclicShift {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) :
    s.IsFlaggedIncomingCorner u (π * cyclicShift (m + 1)) ↔ s.IsFlaggedIncomingCorner u π := by
  have hadd : ∀ j : Fin (m + 1), cyclicShift (m + 1) (j + 1) = cyclicShift (m + 1) j + 1 := by
    intro j; simp [cyclicShift_apply]
  have hsub : ∀ j : Fin (m + 1), cyclicShift (m + 1) (j - 1) = cyclicShift (m + 1) j - 1 := by
    intro j; simp [cyclicShift_apply]
  constructor
  · rintro ⟨hsimp, j, hj, hcone⟩
    refine ⟨(s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup _)).mp hsimp,
      cyclicShift (m + 1) j, ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply] using hj
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hadd, hsub] using hcone
  · rintro ⟨hsimp, j, hj, hcone⟩
    let j' := (cyclicShift (m + 1))⁻¹ j
    have hj'_eq : cyclicShift (m + 1) j' = j := Equiv.apply_symm_apply _ _
    refine ⟨(s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup _)).mpr hsimp,
      j', ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hj'_eq] using hj
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hadd, hsub, hj'_eq] using hcone

private lemma isFlaggedOutgoingCorner_mul_cyclicShift {m : ℕ} [NeZero m] (s : StepList (m + 1))
    (u : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) :
    s.IsFlaggedOutgoingCorner u (π * cyclicShift (m + 1)) ↔ s.IsFlaggedOutgoingCorner u π := by
  have hadd : ∀ j : Fin (m + 1), cyclicShift (m + 1) (j + 1) = cyclicShift (m + 1) j + 1 := by
    intro j; simp [cyclicShift_apply]
  have hsub : ∀ j : Fin (m + 1), cyclicShift (m + 1) (j - 1) = cyclicShift (m + 1) j - 1 := by
    intro j; simp [cyclicShift_apply]
  constructor
  · rintro ⟨hsimp, j, hj, hcone⟩
    refine ⟨(s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup _)).mp hsimp,
      cyclicShift (m + 1) j, ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply] using hj
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hadd, hsub] using hcone
  · rintro ⟨hsimp, j, hj, hcone⟩
    let j' := (cyclicShift (m + 1))⁻¹ j
    have hj'_eq : cyclicShift (m + 1) j' = j := Equiv.apply_symm_apply _ _
    refine ⟨(s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup _)).mpr hsimp,
      j', ?_, ?_⟩
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hj'_eq] using hj
    · simpa [Equiv.Perm.coe_mul, Function.comp_apply, hadd, hsub, hj'_eq] using hcone

/-! ### Section 2: Core–tail disintegration averaging over `(c, ρ)` -/

private lemma card_weakComp_mul_factorials {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * ((k.factorial : ℝ) ^ 2) =
      (k : ℝ) * (k.factorial : ℝ) * ((n.factorial : ℝ) / (n : ℝ)) := by
  have hcard : (weakComp k (n - k)).card = Nat.choose (n - 1) (k - 1) := by
    rw [card_weakComp hk, show n - k + k - 1 = n - 1 by omega]
  have hch : Nat.choose (n - 1) (k - 1) * (k - 1).factorial * (n - k).factorial =
      (n - 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
    rwa [show n - 1 - (k - 1) = n - k by omega] at this
  have hfac_k : k * (k - 1).factorial = k.factorial := by
    cases k with
    | zero => omega
    | succ k' => simpa using (Nat.factorial_succ k').symm
  have hfac_n : n * (n - 1).factorial = n.factorial := by
    cases n with
    | zero => omega
    | succ n' => simpa using (Nat.factorial_succ n').symm
  have hnat : (weakComp k (n - k)).card * (n - k).factorial * k.factorial * n =
      k * n.factorial := by
    rw [hcard]
    calc Nat.choose (n - 1) (k - 1) * (n - k).factorial * k.factorial * n
        = Nat.choose (n - 1) (k - 1) * (n - k).factorial * (k * (k - 1).factorial) * n := by
          rw [hfac_k]
      _ = k * (n * (Nat.choose (n - 1) (k - 1) * (k - 1).factorial * (n - k).factorial)) := by
          ring
      _ = k * (n * (n - 1).factorial) := by rw [hch]
      _ = k * n.factorial := by rw [hfac_n]
  have hreal : ((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) *
      (n : ℝ) = (k : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  field_simp [hn_pos.ne']
  nlinarith

set_option maxHeartbeats 400000 in
-- Combines disintegration identity with empty-gap, size-bias, and protected-corner bounds.
open Classical in
/-- Averaging the retained-multiset conditional protected-corner bound, the empty-gap tail bound,
and the nonempty-capture size-bias bound over all weak compositions `c` and tail orderings `ρ`. -/
private lemma prob_unflaggedProtected_le {C_ret : ℝ} (hC_ret : 0 < C_ret)
    (hret : ∀ {m k K h : ℕ} [NeZero m] [NeZero k], K + 2 = k → 4 ≤ k →
      k < m + 1 → 1 ≤ h → ∀ {C : Finset (Fin (m + 1))}, C.card = k →
      ∀ (s : StepList (m + 1)) (b₀ b₁ : Plane), 0 < det2 b₀ b₁ →
      (∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁) →
      ∀ (W : TaggedWords C k),
      let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
        Finset.univ.filter fun x => det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0
      let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
        Finset.univ.filter fun x => 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val)
      let F : Finset (Fin (m + 1)) := flaggedCoreSet s b₀ b₁ Cminus Cplus h
      (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cminus.card : ℝ) →
      (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cplus.card : ℝ) →
      ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin (m + 1) // x ∈ C}) × Equiv.Perm (Fin k) =>
        s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) ∧
        s.IsProtectedExposedCorner b₀ b₁ (W.assemblePerm αβ.1 αβ.2) ∧
        ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u (W.assemblePerm αβ.1 αβ.2) ∨
          s.IsFlaggedOutgoingCorner u (W.assemblePerm αβ.1 αβ.2))).card : ℝ) /
        ((k.factorial : ℝ) ^ 2) ≤
      C_ret * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5 +
        ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
          (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)))
    {m k K h j₀ : ℕ} [NeZero m] [NeZero k] (hK : K + 2 = k) (hk4 : 4 ≤ k)
    (hkm : k < m + 1) (hh1 : 1 ≤ h)
    {C : Finset (Fin (m + 1))} (hC : C.card = k) (s : StepList (m + 1))
    (b₀ b₁ : Plane) (hD : 0 < det2 b₀ b₁)
    (htail_cone : ∀ z : Fin (m + 1), z ∉ C → 0 ≤ det2 b₀ (-s.steps z) ∧ 0 ≤ det2 (-s.steps z) b₁)
    (hj₀_ge : 6 * (k : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) + 6 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) ≤
      (j₀ : ℝ)) :
    let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
      Finset.univ.filter fun x => det2 b₀ (s.steps x.val) < 0 ∧ det2 b₁ (s.steps x.val) < 0
    let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
      Finset.univ.filter fun x => 0 < det2 b₀ (s.steps x.val) ∧ 0 < det2 b₁ (s.steps x.val)
    let F : Finset (Fin (m + 1)) := flaggedCoreSet s b₀ b₁ Cminus Cplus h
    (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cminus.card : ℝ) →
    (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cplus.card : ℝ) →
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      s.IsSimpleWalk π ∧
      s.IsProtectedExposedCorner b₀ b₁ π ∧
      ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u π ∨
        s.IsFlaggedOutgoingCorner u π)).card : ℝ) / (((m + 1).factorial : ℕ) : ℝ) ≤
      2 / (((m + 1 : ℕ) : ℝ) ^ 2) +
        C_ret * (((j₀ : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 +
          ((j₀ : ℝ) / (k : ℝ)) * (16 * (1 + Real.log ((m + 1 : ℕ) : ℝ))) *
            (1 + Real.log ((m + 1 : ℕ) : ℝ)) ^ 4 / (h : ℝ)) := by
  intro Cminus Cplus F hCm_ge hCp_ge
  let n : ℕ := m + 1
  have hn3 : 3 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  let L : ℝ := 1 + Real.log (n : ℝ)
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hlog_k_le : 1 + Real.log (k : ℝ) ≤ L := by
    dsimp only [L]
    linarith [Real.log_le_log (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk1)
      (show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast hkm.le)]
  have hlog_k_nn : 0 ≤ 1 + Real.log (k : ℝ) := by
    have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    linarith
  let P : Equiv.Perm (Fin (m + 1)) → Prop := fun π =>
    s.IsSimpleWalk π ∧ s.IsProtectedExposedCorner b₀ b₁ π ∧
    ¬ (∃ u ∈ F, s.IsFlaggedIncomingCorner u π ∨ s.IsFlaggedOutgoingCorner u π)
  have hP_cyc1 : ∀ π : Equiv.Perm (Fin (m + 1)), P (π * cyclicShift (m + 1)) ↔ P π := by
    intro π
    dsimp only [P]
    refine and_congr (s.isSimpleWalk_comp_dihedral π (cyclicShift_mem_dihedralSubgroup (m + 1)))
      (and_congr (isProtectedExposedCorner_mul_cyclicShift s b₀ b₁ π) (not_congr ?_))
    constructor <;> rintro ⟨u, huF, h1 | h2⟩
    · exact ⟨u, huF, Or.inl ((isFlaggedIncomingCorner_mul_cyclicShift s u π).mp h1)⟩
    · exact ⟨u, huF, Or.inr ((isFlaggedOutgoingCorner_mul_cyclicShift s u π).mp h2)⟩
    · exact ⟨u, huF, Or.inl ((isFlaggedIncomingCorner_mul_cyclicShift s u π).mpr h1)⟩
    · exact ⟨u, huF, Or.inr ((isFlaggedOutgoingCorner_mul_cyclicShift s u π).mpr h2)⟩
  have hP_cyc : ∀ (π : Equiv.Perm (Fin (m + 1))) (q : Fin (m + 1)),
      P (π * Equiv.addRight q) ↔ P π :=
    mul_addRight_iff_of_mul_cyclicShift P hP_cyc1
  have hcard_notC : Fintype.card {x : Fin (m + 1) // x ∉ C} = m + 1 - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hC]
  let eTail : Fin (m + 1 - k) ≃ {x : Fin (m + 1) // x ∉ C} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_notC])
  -- Step 1: Exact disintegration identity.
  have hcyc_eq := card_filter_mul_eq_of_cyclic_inv C P hP_cyc
  have hdis_eq := sum_comp_tail_assemblePerm_eq hk1 hkm C hC eTail P
  let N_wc : ℕ := (weakComp k (n - k)).card
  have hN_wc_pos : (0 : ℝ) < (N_wc : ℝ) := by
    dsimp only [N_wc]
    rw [card_weakComp hk1]
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - k + k - 1)
  have hfac_t_pos : (0 : ℝ) < ((n - k).factorial : ℝ) := by positivity
  have hfac_k_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hfac_n_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnorm : ((Finset.univ.filter P).card : ℝ) / (n.factorial : ℝ) =
      (1 / ((N_wc : ℝ) * ((n - k).factorial : ℝ))) *
        ∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) /
              ((k.factorial : ℝ) ^ 2) := by
    have h1 : (k : ℝ) * ((Finset.univ.filter P).card : ℝ) =
        (n : ℝ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card : ℝ) := by
      have h1nat : k * (Finset.univ.filter P).card =
          n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card := by
        rw [← hC]; convert hcyc_eq
      exact_mod_cast h1nat
    have h2 : (k.factorial : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card : ℝ) =
        ∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) := by
      have h2nat : k.factorial *
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card =
          ∑ c ∈ (weakComp k (n - k)).attach,
            ∑ ρ : Equiv.Perm (Fin (n - k)),
              (Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
                P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card := by
        convert hdis_eq
      exact_mod_cast h2nat
    have h3 := card_weakComp_mul_factorials hk1 hkm
    have hsum_div :
        ∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) /
              ((k.factorial : ℝ) ^ 2) =
        (∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ)) /
          ((k.factorial : ℝ) ^ 2) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum_div, ← h2]
    dsimp only [N_wc]
    have hmul_eq : (k : ℝ) * (k.factorial : ℝ) * ((Finset.univ.filter P).card : ℝ) =
        (n : ℝ) * ((k.factorial : ℝ) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card : ℝ)) := by
      calc (k : ℝ) * (k.factorial : ℝ) * ((Finset.univ.filter P).card : ℝ)
          = (k.factorial : ℝ) * ((k : ℝ) * ((Finset.univ.filter P).card : ℝ)) := by ring
        _ = (k.factorial : ℝ) * ((n : ℝ) *
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card : ℝ)) := by
            rw [h1]
        _ = (n : ℝ) * ((k.factorial : ℝ) *
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card : ℝ)) := by
            ring
    have h3' : ((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2 *
        (n : ℝ) = (k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ) := by
      calc ((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2 *
            (n : ℝ)
          = ((k : ℝ) * (k.factorial : ℝ) * ((n.factorial : ℝ) / (n : ℝ))) * (n : ℝ) := by rw [h3]
        _ = (k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ) := by field_simp [hn_pos.ne']
    have hmul_n : ((Finset.univ.filter P).card : ℝ) *
        (((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2) =
        ((k.factorial : ℝ) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card : ℝ)) *
          (n.factorial : ℝ) := by
      apply mul_right_cancel₀ hn_pos.ne'
      calc ((Finset.univ.filter P).card : ℝ) *
            (((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2) *
            (n : ℝ)
          = ((Finset.univ.filter P).card : ℝ) *
              (((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) ^ 2 *
                (n : ℝ)) := by ring
        _ = ((Finset.univ.filter P).card : ℝ) *
              ((k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ)) := by rw [h3']
        _ = ((k : ℝ) * (k.factorial : ℝ) * ((Finset.univ.filter P).card : ℝ)) *
              (n.factorial : ℝ) := by ring
        _ = ((n : ℝ) * ((k.factorial : ℝ) *
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card : ℝ))) *
              (n.factorial : ℝ) := by rw [hmul_eq]
        _ = ((k.factorial : ℝ) *
              ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π 0 ∈ C ∧ P π).card : ℝ)) *
              (n.factorial : ℝ) * (n : ℝ) := by ring
    have hden_ne : (k.factorial : ℝ) ^ 2 *
        (((weakComp k (n - k)).card : ℝ) * ((n - k).factorial : ℝ)) ≠ 0 := by positivity
    rw [one_div_mul_eq_div, div_div, div_eq_div_iff hfac_n_pos.ne' hden_ne]
    linarith [hmul_n]
  -- Step 2: Bound each inner `(c, ρ)` term by `I(j₀ ≤ zeroCount c) + 1/n^2 + GoodBound`.
  let GoodBound : ℝ := C_ret * (((j₀ : ℝ) / (k : ℝ)) ^ 2 * L ^ 5 +
    ((j₀ : ℝ) / (k : ℝ)) * (16 * L) * L ^ 4 / (h : ℝ))
  have hGood_nn : 0 ≤ GoodBound := by positivity
  have hterm_le : ∀ (c : {c // c ∈ weakComp k (n - k)}) (ρ : Equiv.Perm (Fin (n - k))),
      ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
        P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) /
        ((k.factorial : ℝ) ^ 2) ≤
      (if j₀ ≤ zeroCount c.val then (1 : ℝ) else 0) + 1 / ((n : ℝ) ^ 2) + GoodBound := by
    intro c ρ
    let W := taggedWordsOfComp C eTail c.property ρ
    by_cases hj : j₀ ≤ zeroCount c.val
    · simp only [hj, ↓reduceIte]
      have hle1 : ((Finset.univ.filter
          fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
          P (W.assemblePerm αβ.1 αβ.2)).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hfac_k_pos)]
        have hcard_univ : Fintype.card ((Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k)) =
            k.factorial ^ 2 := by
          rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq
            (by rw [Fintype.card_fin, Fintype.card_coe, hC])), Fintype.card_perm, Fintype.card_fin]
          ring
        have hle := Finset.card_filter_le Finset.univ
          (fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
            P (W.assemblePerm αβ.1 αβ.2))
        rw [Finset.card_univ, hcard_univ] at hle
        exact_mod_cast hle
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2) := by positivity
      linarith
    · simp only [hj, ↓reduceIte, zero_add]
      by_cases hD_big : 16 * L < taggedMeanCaptures s W
      · have hsub : (Finset.univ.filter
            fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
            P (W.assemblePerm αβ.1 αβ.2)) ⊆
            Finset.univ.filter fun αβ => s.IsSimpleWalk (W.assemblePerm αβ.1 αβ.2) :=
          fun αβ hαβ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hαβ).2.1⟩
        have h1 : ((Finset.univ.filter
            fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
            P (W.assemblePerm αβ.1 αβ.2)).card : ℝ) / ((k.factorial : ℝ) ^ 2) ≤
            Real.exp (-(taggedMeanCaptures s W) / 8) :=
          le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (sq_nonneg _)) (card_simple_assemblePerm_le_exp hk4 hkm hC s W)
        have h2 : Real.exp (-(taggedMeanCaptures s W) / 8) ≤ 1 / ((n : ℝ) ^ 2) := by
          have hexp_eq : 1 / ((n : ℝ) ^ 2) = Real.exp (-(2 * Real.log (n : ℝ))) := by
            rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hn_pos, one_div]
            norm_cast
          rw [hexp_eq]
          apply Real.exp_le_exp.mpr
          dsimp only [L] at hD_big
          linarith
        linarith
      · push Not at hD_big hj
        have hret_W := hret hK hk4 hkm hh1 hC s b₀ b₁ hD htail_cone W hCm_ge hCp_ge
        have he_le : (W.emptyTags.card : ℝ) ≤ (j₀ : ℝ) := by
          rw [emptyTags_card_taggedWordsOfComp]
          exact_mod_cast hj.le
        have hterm1 : ((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5 ≤
            ((j₀ : ℝ) / (k : ℝ)) ^ 2 * L ^ 5 := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right he_le hk_pos.le) 2)
            (pow_le_pow_left₀ hlog_k_nn hlog_k_le 5) (pow_nonneg hlog_k_nn 5) (by positivity)
        have hD_nn : 0 ≤ taggedMeanCaptures s W := by
          unfold taggedMeanCaptures
          apply div_nonneg _ (by
            have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
            nlinarith)
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hterm2 : ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ) ≤
            ((j₀ : ℝ) / (k : ℝ)) * (16 * L) * L ^ 4 / (h : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right he_le hk_pos.le)
            hD_big hD_nn (by positivity))
            (pow_le_pow_left₀ hlog_k_nn hlog_k_le 4) (pow_nonneg hlog_k_nn 4) (by positivity)
        have hmain : C_ret * (((W.emptyTags.card : ℝ) / (k : ℝ)) ^ 2 * (1 + Real.log (k : ℝ)) ^ 5 +
            ((W.emptyTags.card : ℝ) / (k : ℝ)) * taggedMeanCaptures s W *
              (1 + Real.log (k : ℝ)) ^ 4 / (h : ℝ)) ≤ GoodBound :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_ret.le
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2) := by positivity
        linarith
  -- Step 3: Average `hterm_le` over `(c, ρ)` and apply `weakComp_many_zeros_prob_le_inv_sq`.
  have hcard_rho : Fintype.card (Equiv.Perm (Fin (n - k))) = (n - k).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hsum_le :
      (1 / ((N_wc : ℝ) * ((n - k).factorial : ℝ))) *
        ∑ c ∈ (weakComp k (n - k)).attach,
          ∑ ρ : Equiv.Perm (Fin (n - k)),
            ((Finset.univ.filter fun αβ : (Fin k ≃ {x : Fin n // x ∈ C}) × Equiv.Perm (Fin k) =>
              P ((taggedWordsOfComp C eTail c.property ρ).assemblePerm αβ.1 αβ.2)).card : ℝ) /
              ((k.factorial : ℝ) ^ 2) ≤
      (((weakComp k (n - k)).filter fun c => j₀ ≤ zeroCount c).card : ℝ) / (N_wc : ℝ) +
        1 / ((n : ℝ) ^ 2) + GoodBound := by
    have h1 := Finset.sum_le_sum fun c (_ : c ∈ (weakComp k (n - k)).attach) =>
      Finset.sum_le_sum fun ρ (_ : ρ ∈ Finset.univ) => hterm_le c ρ
    have h2 : ∑ c ∈ (weakComp k (n - k)).attach,
        ∑ _ρ : Equiv.Perm (Fin (n - k)),
          ((if j₀ ≤ zeroCount c.val then (1 : ℝ) else 0) + 1 / ((n : ℝ) ^ 2) + GoodBound) =
        ((n - k).factorial : ℝ) *
          ((((weakComp k (n - k)).filter fun c => j₀ ≤ zeroCount c).card : ℝ) +
            (N_wc : ℝ) * (1 / ((n : ℝ) ^ 2) + GoodBound)) := by
      simp_rw [Finset.sum_const, Finset.card_univ, hcard_rho, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      simp_rw [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
        nsmul_eq_mul]
      dsimp only [N_wc]
      rw [Finset.sum_attach (weakComp k (n - k))
        (fun c => if j₀ ≤ zeroCount c then (1 : ℝ) else 0), Finset.sum_boole]
      ring
    calc (1 / ((N_wc : ℝ) * ((n - k).factorial : ℝ))) * _
        ≤ (1 / ((N_wc : ℝ) * ((n - k).factorial : ℝ))) *
            (((n - k).factorial : ℝ) *
              ((((weakComp k (n - k)).filter fun c => j₀ ≤ zeroCount c).card : ℝ) +
                (N_wc : ℝ) * (1 / ((n : ℝ) ^ 2) + GoodBound))) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((weakComp k (n - k)).filter fun c => j₀ ≤ zeroCount c).card : ℝ) / (N_wc : ℝ) +
            1 / ((n : ℝ) ^ 2) + GoodBound := by
          field_simp [hN_wc_pos.ne', hfac_t_pos.ne']; ring
  have hzero_tail : (((weakComp k (n - k)).filter fun c => j₀ ≤ zeroCount c).card : ℝ) /
      (N_wc : ℝ) ≤ 1 / ((n : ℝ) ^ 2) := weakComp_many_zeros_prob_le_inv_sq hn3 hk1 hkm hj₀_ge
  rw [hnorm]
  have : 1 / ((n : ℝ) ^ 2) + 1 / ((n : ℝ) ^ 2) = 2 / ((n : ℝ) ^ 2) := by ring
  linarith

/-! ### Section 3: Asymptotic threshold bounds for `n ≥ 2 ^ 120` -/

/-- For `n ≥ 2 ^ 120`, setting `u = n ^ (1 / 24)` gives `32 ≤ u` and `1 + log n ≤ u ^ 2`, which
makes all parameter comparisons (`4 √(n L) ≤ t`, `3 t + 2 ≤ n / 2`, `7 L ≤ (2 t)^2 / n`)
immediate. -/
private lemma asymptotic_params_ge {n : ℕ} (hn : 2 ^ 120 ≤ n) :
    let L : ℝ := 1 + Real.log (n : ℝ)
    let d_max : ℕ := Nat.floor (4 * Real.sqrt ((n : ℝ) * L))
    let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L)
    let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2)
    1 ≤ L ∧ 4 ≤ t ∧ 1 ≤ h ∧ d_max ≤ t ∧ 3 * t + 2 ≤ n / 2 ∧
      7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
  intro L d_max t h
  have hn_ge4 : 4 ≤ n :=
    le_trans (le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 2 ≤ 120))) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge : (2 : ℝ) ^ (120 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  clear hn
  let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 24)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu_ge : (32 : ℝ) ≤ u := by
    have h32 : (32 : ℝ) = ((2 : ℝ) ^ (120 : ℕ)) ^ ((1 : ℝ) / 24) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h32]
    exact Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
  clear hn_ge
  have hn_eq : (n : ℝ) = u ^ (24 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hn23 : (n : ℝ) ^ ((2 : ℝ) / 3) = u ^ (16 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hn13 : (n : ℝ) ^ ((1 : ℝ) / 3) = u ^ (8 : ℕ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hL_ge : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))]
  have hL_le : L ≤ u ^ 2 := by
    have hlog_le : Real.log (n : ℝ) ≤ 24 * u := by
      have h1 := Real.log_le_sub_one_of_pos hu_pos
      have h2 : Real.log u = (1 / 24 : ℝ) * Real.log (n : ℝ) := by
        dsimp only [u]; rw [Real.log_rpow hn_pos]
      linarith
    dsimp only [L]
    nlinarith
  have ht_ge_u14 : u ^ (14 : ℕ) ≤ (t : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hn23, le_div_iff₀ (by linarith)]
    have h1 : u ^ (14 : ℕ) * L ≤ u ^ (14 : ℕ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left hL_le (by positivity)
    calc u ^ (14 : ℕ) * L ≤ u ^ (14 : ℕ) * u ^ 2 := h1
      _ = u ^ (16 : ℕ) := by ring
  have ht4 : 4 ≤ t := by
    have hu14 : (4 : ℝ) ≤ u ^ (14 : ℕ) :=
      le_trans (by linarith : (4 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 14 ≠ 0))
    exact_mod_cast (le_trans hu14 ht_ge_u14)
  have hh1 : 1 ≤ h := by
    have hu8 : (1 : ℝ) ≤ u ^ (8 : ℕ) := one_le_pow₀ (by linarith)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2 := by
      rw [hn13]
      exact one_le_mul_of_one_le_of_one_le hu8 (one_le_pow₀ hL_ge)
    exact_mod_cast (le_trans h1 (Nat.le_ceil _))
  have hd_le_t : d_max ≤ t := by
    have hsqrt_le : 4 * Real.sqrt ((n : ℝ) * L) ≤ u ^ (14 : ℕ) := by
      have hsq : (n : ℝ) * L ≤ (u ^ (13 : ℕ)) ^ 2 := by
        rw [hn_eq]
        calc u ^ (24 : ℕ) * L ≤ u ^ (24 : ℕ) * u ^ 2 :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = (u ^ (13 : ℕ)) ^ 2 := by ring
      have hsr : Real.sqrt ((n : ℝ) * L) ≤ u ^ (13 : ℕ) := by
        calc Real.sqrt ((n : ℝ) * L) ≤ Real.sqrt ((u ^ (13 : ℕ)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = u ^ (13 : ℕ) := Real.sqrt_sq (by positivity)
      calc 4 * Real.sqrt ((n : ℝ) * L) ≤ 4 * u ^ (13 : ℕ) := by linarith
        _ ≤ u * u ^ (13 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = u ^ (14 : ℕ) := by ring
    have hcast : (d_max : ℝ) ≤ (t : ℝ) :=
      le_trans (Nat.floor_le (by positivity)) (le_trans hsqrt_le ht_ge_u14)
    exact_mod_cast hcast
  have h3t_le : 3 * t + 2 ≤ n / 2 := by
    have ht_le : (t : ℝ) ≤ u ^ (16 : ℕ) + 1 := by
      have h1 : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) / L + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (n : ℝ) ^ ((2 : ℝ) / 3) / L ≤ u ^ (16 : ℕ) := by
        rw [hn23, div_le_iff₀ (by linarith)]
        exact le_mul_of_one_le_right (by positivity) hL_ge
      linarith
    have hu8_ge : (12 : ℝ) ≤ u ^ (8 : ℕ) :=
      le_trans (by linarith : (12 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 8 ≠ 0))
    have hu16_ge : (11 : ℝ) ≤ u ^ (16 : ℕ) :=
      le_trans (by linarith : (11 : ℝ) ≤ u) (le_self_pow₀ (by linarith) (by norm_num : 16 ≠ 0))
    have h2 : 6 * (t : ℝ) + 5 ≤ (n : ℝ) := by
      rw [hn_eq]
      have h1 : 6 * (t : ℝ) + 5 ≤ 6 * u ^ (16 : ℕ) + 11 := by linarith
      have h3 : 6 * u ^ (16 : ℕ) + 11 ≤ 12 * u ^ (16 : ℕ) := by linarith
      have h4 : 12 * u ^ (16 : ℕ) ≤ u ^ (8 : ℕ) * u ^ (16 : ℕ) :=
        mul_le_mul_of_nonneg_right hu8_ge (by positivity)
      have h5 : u ^ (8 : ℕ) * u ^ (16 : ℕ) = u ^ (24 : ℕ) := by ring
      linarith
    have hnat : 6 * t + 5 ≤ n := by exact_mod_cast h2
    omega
  have h7L : 7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, hn_eq]
    have h2t : 2 * u ^ (14 : ℕ) ≤ ((2 * t : ℕ) : ℝ) := by push_cast; linarith
    have h2tsq : 4 * u ^ (28 : ℕ) ≤ ((2 * t : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2t 2
      linarith [show (2 * u ^ (14 : ℕ)) ^ 2 = 4 * u ^ (28 : ℕ) by ring]
    have h7 : 7 * L * u ^ (24 : ℕ) ≤ 7 * u ^ (26 : ℕ) := by
      calc 7 * L * u ^ (24 : ℕ) ≤ 7 * u ^ 2 * u ^ (24 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (by norm_num))
              (by positivity)
        _ = 7 * u ^ (26 : ℕ) := by ring
    have h7u : 7 * u ^ (26 : ℕ) ≤ 4 * u ^ (28 : ℕ) := by
      have h74 : (7 : ℝ) ≤ 4 * u ^ 2 := by nlinarith
      calc 7 * u ^ (26 : ℕ) ≤ (4 * u ^ 2) * u ^ (26 : ℕ) :=
            mul_le_mul_of_nonneg_right h74 (by positivity)
        _ = 4 * u ^ (28 : ℕ) := by ring
    linarith
  exact ⟨hL_ge, ht4, hh1, hd_le_t, h3t_le, h7L⟩

/-! ### Section 4: Five-term bound and final unconditional `O(n^(-2/3) (1 + log n)^3)` theorem -/

set_option maxHeartbeats 800000 in
-- Five-term assembly combines high-depth, angular-sweep, flagged-flank, and disintegration bounds.
open Classical in
/-- **Five-term upper bound for `maxTreatProb n`** for all `n ≥ 2 ^ 120`: combines the high-depth
exponential bound, the angular-sweep supporting-chord dichotomy, the flagged-flank bound, and the
core–tail disintegration (empty-gap tail + nonempty-capture size-bias + protected-corner
persistence). -/
private lemma maxTreatProb_five_term :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 2 ^ 120 ≤ n →
      let L : ℝ := 1 + Real.log (n : ℝ)
      let d_max : ℕ := Nat.floor (4 * Real.sqrt ((n : ℝ) * L))
      let t : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3) / L)
      let h : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2)
      let k : ℕ := d_max + 2 * t
      maxTreatProb n ≤ C₀ * ((n : ℝ)⁻¹ + L ^ 2 / (k : ℝ) + ((k : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 +
        (h : ℝ) / (n : ℝ) + ((k : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ)) := by
  obtain ⟨C_ret, hC_ret_pos, hret⟩ :=
    card_unflaggedProtected_assemblePerm_le (show (0 : ℝ) < 1 / 4 by norm_num)
  let C₀ : ℝ := max 300 (300 * C_ret)
  refine ⟨C₀, by positivity, fun n hn => ?_⟩
  intro L d_max t h k_ref
  obtain ⟨hL_ge, ht4, hh1, hd_le_t, h3t_le, h7L⟩ := asymptotic_params_ge hn
  change 1 ≤ L at hL_ge
  change 4 ≤ t at ht4
  change 1 ≤ h at hh1
  change d_max ≤ t at hd_le_t
  change 3 * t + 2 ≤ n / 2 at h3t_le
  change 7 * L ≤ ((2 * t : ℕ) : ℝ) ^ 2 / (n : ℝ) at h7L
  have hk_ref_eq : k_ref = d_max + 2 * t := rfl
  have hn4 : 4 ≤ n :=
    le_trans (le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 2 ≤ 120))) hn
  clear hn
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_ref_pos : (0 : ℝ) < (k_ref : ℝ) := by exact_mod_cast (by omega : 0 < k_ref)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hfive_nn :
      0 ≤ (n : ℝ)⁻¹ ∧ 0 ≤ L ^ 2 / (k_ref : ℝ) ∧ 0 ≤ ((k_ref : ℝ) / (n : ℝ)) ^ 2 * L ^ 5 ∧
      0 ≤ (h : ℝ) / (n : ℝ) ∧ 0 ≤ ((k_ref : ℝ) / (n : ℝ)) * L ^ 5 / (h : ℝ) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  obtain ⟨s, hs_eq⟩ := (isGreatest_maxTreatProb hn3).1
  rw [← hs_eq]
  -- Case A: High Tukey depth (`¬ s.HasClosedDepth d_max`) gives `s.treatProb ≤ 4 / n`.
  by_cases hdepth : s.HasClosedDepth d_max
  swap
  · have hd_hi : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ ((d_max + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ L := by dsimp only [L]; linarith
      have h2 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ Real.sqrt ((n : ℝ) * L) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hn_pos.le)
      have h3 : 4 * Real.sqrt ((n : ℝ) * L) < (d_max : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      linarith
    have hhi := s.treatProb_le_two_div_of_highDepth hn4 (by omega : 1 ≤ d_max + 1)
      (by simpa using hdepth) hd_hi
    have h4n : 2 / ((n : ℝ) - 1) ≤ 4 * (n : ℝ)⁻¹ := by
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      rw [div_le_iff₀ (by linarith)]
      have : 4 * (n : ℝ)⁻¹ * ((n : ℝ) - 1) = 4 - 4 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [this]
      have : 4 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      linarith
    have hC0_ge : (4 : ℝ) ≤ C₀ := le_trans (by norm_num) (le_max_left _ _)
    nlinarith [hfive_nn.1, hfive_nn.2.1, hfive_nn.2.2.1, hfive_nn.2.2.2.1, hfive_nn.2.2.2.2]
  -- Case B: Low Tukey depth (`s.HasClosedDepth d_max`).
  obtain ⟨d', s', hd'1, hd'_le, hd'_lt, hs_le_s', hgp, hup, hdown⟩ :=
    exists_generalPosition_openDepth_of_hasClosedDepth hn3 s hdepth
  refine le_trans hs_le_s' ?_
  by_cases hgt : 1 / (n : ℝ) < s'.treatProb
  swap
  · push Not at hgt
    have hC0_ge : (1 : ℝ) ≤ C₀ := le_trans (by norm_num) (le_max_left _ _)
    rw [one_div] at hgt
    nlinarith [hfive_nn.1, hfive_nn.2.1, hfive_nn.2.2.1, hfive_nn.2.2.2.1, hfive_nn.2.2.2.2]
  have hbad := s'.card_badTriples_le_of_treatProb_gt_inv hn4 hgt
  have h2t : 2 * t + 2 ≤ n - d' := by omega
  obtain ⟨i_lo, i_hi, _, _, hlo_x, hhi_x, hD, hbot, htop, htail_c, hJ_triple⟩ :=
    s'.exists_tailInterval_and_marked_triple_bound hn4 hd'_lt.le (by omega) h2t hgp hdown
  let b₀ : Plane := -s'.steps i_lo
  let b₁ : Plane := -s'.steps i_hi
  have hno_ray : ∀ i : Fin n,
      ¬ (0 ≤ det2 (s'.steps i) b₁ ∧ det2 b₀ (s'.steps i) = 0) ∧
      ¬ (0 ≤ det2 b₀ (s'.steps i) ∧ det2 (s'.steps i) b₁ = 0) := by
    intro i
    constructor
    · rintro ⟨hge, hzero⟩
      have hcol : det2 (s'.steps i_lo) (s'.steps i) = 0 := by
        have : det2 b₀ (s'.steps i) = -det2 (s'.steps i_lo) (s'.steps i) := by
          dsimp only [b₀]; simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
        linarith
      have hi_eq : i = i_lo := by
        by_contra hne
        have hdisj : Disjoint ({i_lo} : Finset (Fin n)) {i} :=
          Finset.disjoint_singleton.mpr (Ne.symm hne)
        have hne_univ : ({i_lo} : Finset (Fin n)) ∪ {i} ≠ Finset.univ := by
          intro hu
          have hcard := congrArg Finset.card hu
          rw [Finset.card_univ, Fintype.card_fin] at hcard
          have hle := Finset.card_union_le ({i_lo} : Finset (Fin n)) {i}
          rw [Finset.card_singleton, Finset.card_singleton] at hle; omega
        have hdet := hgp.2 {i_lo} {i} hdisj (Finset.singleton_nonempty _)
          (Finset.singleton_nonempty _) hne_univ
        simp only [Finset.sum_singleton] at hdet
        exact hdet hcol
      rw [hi_eq] at hge
      have : det2 (s'.steps i_lo) b₁ = -det2 b₀ b₁ := by
        dsimp only [b₀]; simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    · rintro ⟨hge, hzero⟩
      have hcol : det2 (s'.steps i) (s'.steps i_hi) = 0 := by
        have : det2 (s'.steps i) b₁ = -det2 (s'.steps i) (s'.steps i_hi) := by
          dsimp only [b₁]; simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
        linarith
      have hi_eq : i = i_hi := by
        by_contra hne
        have hdisj : Disjoint ({i} : Finset (Fin n)) {i_hi} :=
          Finset.disjoint_singleton.mpr hne
        have hne_univ : ({i} : Finset (Fin n)) ∪ {i_hi} ≠ Finset.univ := by
          intro hu
          have hcard := congrArg Finset.card hu
          rw [Finset.card_univ, Fintype.card_fin] at hcard
          have hle := Finset.card_union_le ({i} : Finset (Fin n)) {i_hi}
          rw [Finset.card_singleton, Finset.card_singleton] at hle; omega
        have hdet := hgp.2 {i} {i_hi} hdisj (Finset.singleton_nonempty _)
          (Finset.singleton_nonempty _) hne_univ
        simp only [Finset.sum_singleton] at hdet
        exact hdet hcol
      rw [hi_eq] at hge
      have : det2 b₀ (s'.steps i_hi) = -det2 b₀ b₁ := by
        dsimp only [b₁]; simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
  have hdich := s'.treatProb_le_supportingChord_add_two_protectedCorner hn4 hgp hD hno_ray
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
    0 < det2 b₀ (s'.steps j) ∧ 0 < det2 (s'.steps j) b₁
  have hchord_le : (2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (n - 2)) / ((n : ℝ) - 1) ≤
      216 * (L ^ 2 / (k_ref : ℝ)) := by
    have hH_le : harmonicSum (n - 2) ≤ L := by
      refine le_trans (harmonicSum_le_one_add_log (by omega)) ?_
      dsimp only [L]
      linarith [Real.log_le_log
        (show (0 : ℝ) < ((n - 2 : ℕ) : ℝ) by exact_mod_cast (by omega : 0 < n - 2))
        (show ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : n - 2 ≤ n))]
    have hnum_le : 2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (n - 2) ≤
        6 * (J.card : ℝ) * L := by
      have hJ_nn : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hJ_le : (J.card : ℝ) ≤ 18 * (n : ℝ) * L / (k_ref : ℝ) := by
      have hJ_r : (J.card : ℝ) * ((t : ℝ) * ((n - d' - t : ℕ) : ℝ)) ≤
          3 * (n : ℝ) ^ 2 * L := by
        have h1 : (J.card : ℝ) * ((t : ℝ) * ((n - d' - t : ℕ) : ℝ)) ≤
            (s'.badTripleCount : ℝ) := by exact_mod_cast hJ_triple
        have h2 : 3 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ 3 * (n : ℝ) ^ 2 * L := by
          dsimp only [L]; nlinarith [sq_nonneg (n : ℝ)]
        linarith
      have ht_ge_k : (k_ref : ℝ) / 3 ≤ (t : ℝ) := by
        have : k_ref ≤ 3 * t := by omega
        have : (k_ref : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast this
        linarith
      have hndt_ge : (n : ℝ) / 2 ≤ ((n - d' - t : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - d' - t) := by omega
        have : (n : ℝ) ≤ 2 * ((n - d' - t : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hprod_ge : (k_ref : ℝ) * (n : ℝ) / 6 ≤ (t : ℝ) * ((n - d' - t : ℕ) : ℝ) := by
        nlinarith [hk_ref_pos, hn_pos]
      rw [le_div_iff₀ hk_ref_pos]
      have hJ_nn : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _
      have hmul : (J.card : ℝ) * ((k_ref : ℝ) * (n : ℝ) / 6) ≤ 3 * (n : ℝ) ^ 2 * L :=
        le_trans (mul_le_mul_of_nonneg_left hprod_ge hJ_nn) hJ_r
      nlinarith
    have hn1_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hn1_pos]
    calc 2 * (J.card : ℝ) + 4 * (J.card : ℝ) * harmonicSum (n - 2)
        ≤ 6 * (J.card : ℝ) * L := hnum_le
      _ ≤ 6 * (18 * (n : ℝ) * L / (k_ref : ℝ)) * L := by nlinarith [hL_ge]
      _ = 216 * (L ^ 2 / (k_ref : ℝ)) * ((n : ℝ) / 2) := by ring
      _ ≤ 216 * (L ^ 2 / (k_ref : ℝ)) * ((n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hn1_ge (by positivity)
  -- Rewrite `n = m + 1` to apply `card_flaggedFlank_le` and `prob_unflaggedProtected_le`.
  rcases n with _ | m
  · omega
  have : NeZero m := ⟨by omega⟩
  let C : Finset (Fin (m + 1)) := s'.coreSet d' t
  let k' : ℕ := d' + 2 * t
  have : NeZero k' := ⟨by omega⟩
  have hk'_eq : k' = d' + 2 * t := rfl
  have hC_card : C.card = k' := s'.card_coreSet (by omega) hd'_lt.le (by omega) hgp hdown
  have hk'4 : 4 ≤ k' := by omega
  have hk'm : k' < m + 1 := by omega
  let K : ℕ := k' - 2
  have hK : K + 2 = k' := by omega
  let Cminus : Finset {x : Fin (m + 1) // x ∈ C} :=
    Finset.univ.filter fun x => det2 b₀ (s'.steps x.val) < 0 ∧ det2 b₁ (s'.steps x.val) < 0
  let Cplus : Finset {x : Fin (m + 1) // x ∈ C} :=
    Finset.univ.filter fun x => 0 < det2 b₀ (s'.steps x.val) ∧ 0 < det2 b₁ (s'.steps x.val)
  let F : Finset (Fin (m + 1)) := flaggedCoreSet s' b₀ b₁ Cminus Cplus h
  have hsplit :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) +
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π ∧
        ¬ (∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨
          s'.IsFlaggedOutgoingCorner u π)).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π) ⊆
        (Finset.univ.filter fun π =>
          ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π) ∪
        (Finset.univ.filter fun π =>
          s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π ∧
          ¬ (∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π)) := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
      by_cases hf : ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hf⟩)
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hflag_le :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) ≤ 32 * ((h : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    have hfl := s'.card_flaggedFlank_le (by omega : 2 ≤ m) hgp F
    have hF_le : (F.card : ℝ) ≤ 4 * (h : ℝ) := by
      exact_mod_cast card_flaggedCoreSet_le s' b₀ b₁ Cminus Cplus h
    have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ge : (((m + 1 : ℕ) : ℝ)) / 2 ≤ (m : ℝ) := by
      have : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn4
      push_cast at this ⊢; linarith
    calc ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            ∃ u ∈ F, s'.IsFlaggedIncomingCorner u π ∨ s'.IsFlaggedOutgoingCorner u π).card : ℝ) /
            (((m + 1).factorial : ℕ) : ℝ)
        ≤ (4 * (F.card : ℝ) * (((m + 1).factorial : ℕ) : ℝ) / (m : ℝ)) /
            (((m + 1).factorial : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hfl hfac_pos.le
      _ = 4 * (F.card : ℝ) / (m : ℝ) := by field_simp [hfac_pos.ne', hm_pos.ne']
      _ ≤ 4 * (4 * (h : ℝ)) / ((((m + 1 : ℕ) : ℝ)) / 2) := by
          refine div_le_div₀ (by positivity) (by linarith) (by positivity) hm_ge
      _ = 32 * ((h : ℝ) / ((m + 1 : ℕ) : ℝ)) := by ring
  have htail_cone : ∀ z : Fin (m + 1), z ∉ C →
      0 ≤ det2 b₀ (-s'.steps z) ∧ 0 ≤ det2 (-s'.steps z) b₁ := by
    intro z hz
    have hz_tail : z ∈ s'.tailSet d' t := by
      dsimp only [C, StepList.coreSet] at hz
      rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at hz
      rcases hz with ⟨⟨hnp, hnb⟩, hnt⟩
      have hge_d : d' ≤ z.val := by
        by_contra hlt; apply hnp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hzN : z ∈ Finset.univ.filter (fun i : Fin (m + 1) => d' ≤ i.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_d⟩
      have hge_t : t ≤ s'.negRank d' z := by
        by_contra hlt; apply hnb; exact Finset.mem_filter.mpr ⟨hzN, by omega⟩
      have hlt_top : s'.negRank d' z < m + 1 - d' - t := by
        by_contra hge; apply hnt; exact Finset.mem_filter.mpr ⟨hzN, by omega⟩
      exact Finset.mem_filter.mpr ⟨hzN, hge_t, hlt_top⟩
    exact htail_c z hz_tail
  have hCm_ge : (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cminus.card : ℝ) := by
    have hsub : (s'.topTrim d' t).card ≤ Cminus.card := by
      have hcard_emb : (s'.topTrim d' t).card =
          ((s'.topTrim d' t).attach.image fun x =>
            (⟨x.val, Finset.mem_union_right _ x.property⟩ : {y : Fin (m + 1) // y ∈ C})).card := by
        rw [Finset.card_image_of_injective]
        · exact (Finset.card_attach).symm
        · intro a b hab
          exact Subtype.ext (congrArg (fun z : {y : Fin (m + 1) // y ∈ C} => z.val) hab)
      rw [hcard_emb]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop a.val a.property⟩
    have htop_card : (s'.topTrim d' t).card = t :=
      s'.card_topTrim (by omega) hd'_lt.le (by omega) hgp hdown
    have hK_le : (K : ℝ) ≤ 3 * (t : ℝ) - 2 := by
      have : K + 2 ≤ 3 * t := by rw [hK, hk'_eq]; omega
      have hcast : (K : ℝ) + 2 ≤ 3 * (t : ℝ) := by exact_mod_cast this
      linarith
    have ht_r : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    have hCm_r : (t : ℝ) ≤ (Cminus.card : ℝ) := by rw [← htop_card]; exact_mod_cast hsub
    linarith
  have hCp_ge : (1 / 4 : ℝ) * (K : ℝ) + 1 ≤ (Cplus.card : ℝ) := by
    have hsub : (s'.botTrim d' t).card ≤ Cplus.card := by
      have hcard_emb : (s'.botTrim d' t).card =
          ((s'.botTrim d' t).attach.image fun x =>
            (⟨x.val, Finset.mem_union_left _ (Finset.mem_union_right _ x.property)⟩ :
              {y : Fin (m + 1) // y ∈ C})).card := by
        rw [Finset.card_image_of_injective]
        · exact (Finset.card_attach).symm
        · intro a b hab
          exact Subtype.ext (congrArg (fun z : {y : Fin (m + 1) // y ∈ C} => z.val) hab)
      rw [hcard_emb]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot a.val a.property⟩
    have hbot_card : (s'.botTrim d' t).card = t :=
      s'.card_botTrim (by omega) hd'_lt.le (by omega) hgp hdown
    have hK_le : (K : ℝ) ≤ 3 * (t : ℝ) - 2 := by
      have : K + 2 ≤ 3 * t := by rw [hK, hk'_eq]; omega
      have hcast : (K : ℝ) + 2 ≤ 3 * (t : ℝ) := by exact_mod_cast this
      linarith
    have ht_r : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    have hCp_r : (t : ℝ) ≤ (Cplus.card : ℝ) := by rw [← hbot_card]; exact_mod_cast hsub
    linarith
  let j₀ : ℕ := Nat.ceil (6 * (k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) + 6 * L)
  have hunflag_le := prob_unflaggedProtected_le hC_ret_pos hret hK hk'4 hk'm hh1 hC_card s'
    b₀ b₁ hD htail_cone (Nat.le_ceil _) hCm_ge hCp_ge
  have hj₀_ratio : (j₀ : ℝ) / (k' : ℝ) ≤ 7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
    have h2t_le_k' : ((2 * t : ℕ) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ k')
    have h7L' : 7 * L ≤ (k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) :=
      le_trans h7L (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h2t_le_k' 2) hn_pos.le)
    have hj₀_lt : (j₀ : ℝ) < 6 * (k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) + 6 * L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hj₀_le : (j₀ : ℝ) ≤ 7 * ((k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc] at hj₀_lt; linarith [hL_ge]
    have hk'_le_ref : (k' : ℝ) ≤ (k_ref : ℝ) := by exact_mod_cast (by omega : k' ≤ k_ref)
    calc (j₀ : ℝ) / (k' : ℝ)
        ≤ (7 * ((k' : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ))) / (k' : ℝ) :=
          div_le_div_of_nonneg_right hj₀_le hk'_pos.le
      _ = 7 * ((k' : ℝ) / ((m + 1 : ℕ) : ℝ)) := by field_simp [hk'_pos.ne', hn_pos.ne']
      _ ≤ 7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          nlinarith [div_le_div_of_nonneg_right hk'_le_ref hn_pos.le]
  have h1sq_le : 2 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * ((m + 1 : ℕ) : ℝ)⁻¹ := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have : 2 * ((m + 1 : ℕ) : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ) ^ 2 = 2 * ((m + 1 : ℕ) : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hterm_ret :
      C_ret * (((j₀ : ℝ) / (k' : ℝ)) ^ 2 * L ^ 5 +
        ((j₀ : ℝ) / (k' : ℝ)) * (16 * L) * L ^ 4 / (h : ℝ)) ≤
      C_ret * (49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 5 +
        112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 5 / (h : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ hC_ret_pos.le
    refine add_le_add ?_ ?_
    · have hsq := pow_le_pow_left₀ (by positivity) hj₀_ratio 2
      have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ L ^ 5 by positivity)
      linarith [show (7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ 2 * L ^ 5 =
        49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 5 by ring]
    · have hmul := mul_le_mul_of_nonneg_right hj₀_ratio
        (show 0 ≤ (16 * L) * L ^ 4 / (h : ℝ) by positivity)
      have hrew1 : ((j₀ : ℝ) / (k' : ℝ)) * ((16 * L) * L ^ 4 / (h : ℝ)) =
          ((j₀ : ℝ) / (k' : ℝ)) * (16 * L) * L ^ 4 / (h : ℝ) := by ring
      have hrew2 : 7 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((16 * L) * L ^ 4 / (h : ℝ)) =
          112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 5 / (h : ℝ)) := by ring
      linarith
  have hC0_300 : (300 : ℝ) ≤ C₀ := le_max_left _ _
  have hC0_ret : 300 * C_ret ≤ C₀ := le_max_right _ _
  have htot :
      s'.treatProb ≤
        216 * (L ^ 2 / (k_ref : ℝ)) +
        2 * (32 * ((h : ℝ) / ((m + 1 : ℕ) : ℝ)) + 2 * ((m + 1 : ℕ) : ℝ)⁻¹ +
          C_ret * (49 * ((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 2 * L ^ 5 +
            112 * (((k_ref : ℝ) / ((m + 1 : ℕ) : ℝ)) * L ^ 5 / (h : ℝ)))) := by
    have h2split : 2 * ((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ) =
      2 * (((Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
        s'.IsSimpleWalk π ∧ s'.IsProtectedExposedCorner b₀ b₁ π).card : ℝ) /
        (((m + 1).factorial : ℕ) : ℝ)) := by ring
    dsimp only [J] at hchord_le
    linarith
  nlinarith [hfive_nn.1, hfive_nn.2.1, hfive_nn.2.2.1, hfive_nn.2.2.2.1, hfive_nn.2.2.2.2]

/-- **Unconditional `O(n^(-2/3) (1 + log n)^3)` upper bound on `maxTreatProb n`**:
there exists an absolute constant `C > 0` such that for all `n ≥ 3`,
`p*(n) ≤ C * n^(-2/3) * (1 + Real.log n)^3`. -/
theorem maxTreatProb_le_two_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      maxTreatProb n ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) * (1 + Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨C₀, hC₀_pos, hfive⟩ := maxTreatProb_five_term
  let d : ℕ → ℕ := fun n => Nat.floor (4 * Real.sqrt ((n : ℝ) * (1 + Real.log (n : ℝ))))
  refine five_term_to_log_cube (f := maxTreatProb) (d := d) (C₀ := C₀) (C_d := 4) (N₀ := 2 ^ 120)
    hC₀_pos (by norm_num) ?_ ?_ hfive
  · intro n
    unfold maxTreatProb
    by_cases hne : (Set.range (StepList.treatProb (n := n))).Nonempty
    · exact csSup_le hne fun _ ⟨s, hs⟩ => hs ▸ s.treatProb_le_one
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num
  · intro n _
    exact Nat.floor_le (by positivity)

/-- **Unconditional `O(n^(-2/3) (1 + log n)^3)` upper bound for every admissible step list**:
there exists an absolute constant `C > 0` such that for every `n ≥ 3` and every `s : StepList n`,
`s.treatProb ≤ C * n^(-2/3) * (1 + Real.log n)^3`. -/
theorem StepList.treatProb_le_two_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n → ∀ s : StepList n,
      s.treatProb ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) * (1 + Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨C, hC_pos, hmax⟩ := maxTreatProb_le_two_thirds
  exact ⟨C, hC_pos, fun hn s => le_trans ((isGreatest_maxTreatProb hn).2 ⟨s, rfl⟩) (hmax _ hn)⟩

end Rwd

end
