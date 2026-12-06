/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HighDepth

/-!
# Perturbed Bad-Triple Self-Intersection Lemma for Heavy-Core + Dust Walks

Generalizes the 3-step self-intersection lemma (`Rwd.StepList.not_isSimpleWalk_of_isBadTripleOrder`)
to arbitrary cyclically non-adjacent edges `i, j` separated by an intermediate displacement
`w = waypoint(j) - waypoint(i + 1)`:

1. `not_isSimpleWalk_of_nonAdj_cross`: if `i + 1 < j < n` and `(i, j) ≠ (0, n - 1)`, and there
   exist `lam, mu ∈ [0, 1]` with `(1 - lam) • v_i + w + mu • v_j = 0`, then `¬ s.IsSimpleWalk π`.
2. `not_isSimpleWalk_of_nonAdj_det2_pos` and `not_isSimpleWalk_of_nonAdj_det2_neg`: exact
   determinant-inequality criteria via `det2_plucker`, showing that whenever `0 < det2 v_i v_j`
   and `det2 v_j w, det2 w v_i ∈ [0, det2 v_i v_j]` (or the reversed-sign analogue), edges `i`
   and `j` intersect and `¬ s.IsSimpleWalk π`.
3. `not_isSimpleWalk_of_perturbed_badTriple`: for any three core steps `(v_i, v_mid, v_j)` with
   dust perturbation `Δ` (`w = v_mid + Δ`), if `det2 v_j (v_mid + Δ)` and `det2 (v_mid + Δ) v_i`
   lie in `[0, det2 v_i v_j]`, then `¬ s.IsSimpleWalk π`.
-/

@[expose] public section

namespace Rwd

namespace HeavyCoreTightGap

open StepList

/-- **Universal Non-Adjacent Edge Crossing Lemma**:
If `i + 1 < j < n` and `¬ (i = 0 ∧ j = n - 1)`, and `(1 - lam) • v_i + w + mu • v_j = 0` for
some `lam, mu ∈ [0, 1]` where `w = waypoint π j - waypoint π (i + 1)`, then `¬ s.IsSimpleWalk π`. -/
theorem not_isSimpleWalk_of_nonAdj_cross {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) (hnotwrap : ¬ (i = 0 ∧ j = n - 1))
    {lam mu : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (heq : (1 - lam) • s.steps (π ⟨i, by omega⟩) +
      (s.waypoint π j - s.waypoint π (i + 1)) +
      mu • s.steps (π ⟨j, hjn⟩) = 0) :
    ¬ s.IsSimpleWalk π := by
  intro hsimp
  let fi : Fin n := ⟨i, by omega⟩
  let fj : Fin n := ⟨j, hjn⟩
  have hlt : fi < fj := show i < j by omega
  have hinter := (s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp fi fj hlt
  have hnot_adj : fj.val ≠ fi.val + 1 := by dsimp only [fi, fj]; omega
  have hnot_wrap' : ¬ (fi.val = 0 ∧ fj.val + 1 = n) := by dsimp only [fi, fj]; omega
  simp only [hnot_adj, hnot_wrap', ↓reduceIte] at hinter
  let x : Plane := s.waypoint π i + lam • s.steps (π fi)
  have hxi : x ∈ s.closedStepSeg π fi :=
    ⟨lam, ⟨hlam0, hlam1⟩, by dsimp only [x]; rw [s.waypoint_succ_sub π fi]⟩
  have hxj : x ∈ s.closedStepSeg π fj := by
    refine ⟨mu, ⟨hmu0, hmu1⟩, ?_⟩
    rw [s.waypoint_succ_sub π fj]
    have hwp : s.waypoint π (i + 1) = s.waypoint π i + s.steps (π fi) := s.waypoint_succ π fi
    have hdiff : x - (s.waypoint π j + mu • s.steps (π fj)) = 0 := by
      have h1 : x - (s.waypoint π j + mu • s.steps (π fj)) =
          -((1 - lam) • s.steps (π fi) +
            (s.waypoint π j - s.waypoint π (i + 1)) +
            mu • s.steps (π fj)) := by
        dsimp only [x]
        rw [hwp]
        ext <;> simp <;> ring
      rw [h1, heq, neg_zero]
    exact (sub_eq_zero.mp hdiff).symm
  have hmem : x ∈ (∅ : Set Plane) := hinter ▸ ⟨hxi, hxj⟩
  exact hmem

/-- **Positive-Determinant Non-Adjacent Crossing Criterion**:
If `i + 1 < j < n`, `(i, j) ≠ (0, n - 1)`, `0 < det2 v_i v_j`, `0 ≤ det2 v_j w ≤ det2 v_i v_j`,
and `0 ≤ det2 w v_i ≤ det2 v_i v_j` (where `w = waypoint π j - waypoint π (i + 1)`), then
`¬ s.IsSimpleWalk π`. -/
theorem not_isSimpleWalk_of_nonAdj_det2_pos {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) (hnotwrap : ¬ (i = 0 ∧ j = n - 1))
    (hD : 0 < det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩)))
    (h1_lo : 0 ≤ det2 (s.steps (π ⟨j, hjn⟩)) (s.waypoint π j - s.waypoint π (i + 1)))
    (h1_hi : det2 (s.steps (π ⟨j, hjn⟩)) (s.waypoint π j - s.waypoint π (i + 1)) ≤
      det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩)))
    (h2_lo : 0 ≤ det2 (s.waypoint π j - s.waypoint π (i + 1)) (s.steps (π ⟨i, by omega⟩)))
    (h2_hi : det2 (s.waypoint π j - s.waypoint π (i + 1)) (s.steps (π ⟨i, by omega⟩)) ≤
      det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩))) :
    ¬ s.IsSimpleWalk π := by
  let vi := s.steps (π ⟨i, by omega⟩)
  let vj := s.steps (π ⟨j, hjn⟩)
  let w := s.waypoint π j - s.waypoint π (i + 1)
  let lam : ℝ := 1 - det2 vj w / det2 vi vj
  let mu : ℝ := det2 w vi / det2 vi vj
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; rw [sub_nonneg, div_le_one hD]; exact h1_hi
  have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith [div_nonneg h1_lo hD.le]
  have hmu0 : 0 ≤ mu := div_nonneg h2_lo hD.le
  have hmu1 : mu ≤ 1 := by dsimp only [mu]; rw [div_le_one hD]; exact h2_hi
  apply not_isSimpleWalk_of_nonAdj_cross s π hij hjn hnotwrap hlam0 hlam1 hmu0 hmu1
  have hpl := det2_plucker vi w vj
  have hs1 : det2 w vj = -det2 vj w := det2_swap vj w
  have hs2 : det2 vj vi = -det2 vi vj := det2_swap vi vj
  have hs3 : det2 vi w = -det2 w vi := det2_swap w vi
  have hsum0 : det2 vj w • vi + det2 vi vj • w + det2 w vi • vj = 0 := by
    rw [hs1, hs2, hs3] at hpl
    ext
    · have hx := congrArg Prod.fst hpl
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at hx ⊢; linarith
    · have hy := congrArg Prod.snd hpl
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at hy ⊢; linarith
  have hdiv := congrArg (fun p : Plane => (det2 vi vj)⁻¹ • p) hsum0
  simp only [smul_add, smul_smul, smul_zero] at hdiv
  have hc1 : (det2 vi vj)⁻¹ * det2 vj w = 1 - lam := by
    dsimp only [lam]; field_simp [hD.ne']; ring
  have hc2 : (det2 vi vj)⁻¹ * det2 vi vj = 1 := inv_mul_cancel₀ hD.ne'
  have hc3 : (det2 vi vj)⁻¹ * det2 w vi = mu := by
    dsimp only [mu]; field_simp [hD.ne']
  rw [hc1, hc2, hc3, one_smul] at hdiv
  exact hdiv

/-- **Negative-Determinant Non-Adjacent Crossing Criterion**:
Symmetric counterpart to `not_isSimpleWalk_of_nonAdj_det2_pos` when `0 < det2 v_j v_i`. -/
theorem not_isSimpleWalk_of_nonAdj_det2_neg {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) (hnotwrap : ¬ (i = 0 ∧ j = n - 1))
    (hD : 0 < det2 (s.steps (π ⟨j, hjn⟩)) (s.steps (π ⟨i, by omega⟩)))
    (h1_lo : 0 ≤ det2 (s.waypoint π j - s.waypoint π (i + 1)) (s.steps (π ⟨j, hjn⟩)))
    (h1_hi : det2 (s.waypoint π j - s.waypoint π (i + 1)) (s.steps (π ⟨j, hjn⟩)) ≤
      det2 (s.steps (π ⟨j, hjn⟩)) (s.steps (π ⟨i, by omega⟩)))
    (h2_lo : 0 ≤ det2 (s.steps (π ⟨i, by omega⟩)) (s.waypoint π j - s.waypoint π (i + 1)))
    (h2_hi : det2 (s.steps (π ⟨i, by omega⟩)) (s.waypoint π j - s.waypoint π (i + 1)) ≤
      det2 (s.steps (π ⟨j, hjn⟩)) (s.steps (π ⟨i, by omega⟩))) :
    ¬ s.IsSimpleWalk π := by
  let vi := s.steps (π ⟨i, by omega⟩)
  let vj := s.steps (π ⟨j, hjn⟩)
  let w := s.waypoint π j - s.waypoint π (i + 1)
  let lam : ℝ := 1 - det2 w vj / det2 vj vi
  let mu : ℝ := det2 vi w / det2 vj vi
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; rw [sub_nonneg, div_le_one hD]; exact h1_hi
  have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith [div_nonneg h1_lo hD.le]
  have hmu0 : 0 ≤ mu := div_nonneg h2_lo hD.le
  have hmu1 : mu ≤ 1 := by dsimp only [mu]; rw [div_le_one hD]; exact h2_hi
  apply not_isSimpleWalk_of_nonAdj_cross s π hij hjn hnotwrap hlam0 hlam1 hmu0 hmu1
  have hpl := det2_plucker vi w vj
  have hdiv := congrArg (fun p : Plane => (det2 vj vi)⁻¹ • p) hpl
  simp only [smul_add, smul_smul, smul_zero] at hdiv
  have hc1 : (det2 vj vi)⁻¹ * det2 w vj = 1 - lam := by
    dsimp only [lam]; field_simp [hD.ne']; ring
  have hc2 : (det2 vj vi)⁻¹ * det2 vj vi = 1 := inv_mul_cancel₀ hD.ne'
  have hc3 : (det2 vj vi)⁻¹ * det2 vi w = mu := by
    dsimp only [mu]; field_simp [hD.ne']
  rw [hc1, hc2, hc3, one_smul] at hdiv
  exact hdiv

/-- **Perturbed Bad-Triple Self-Intersection Lemma**:
If `i + 1 < j < n`, `(i, j) ≠ (0, n - 1)`, and `waypoint π j - waypoint π (i + 1) = v_mid + Δ`
where `v_i = s.steps (π i)`, `v_j = s.steps (π j)` satisfy `0 < det2 v_i v_j` and the dust
perturbation `Δ` preserves `det2 v_j (v_mid + Δ), det2 (v_mid + Δ) v_i ∈ [0, det2 v_i v_j]`,
then `¬ s.IsSimpleWalk π`. -/
theorem not_isSimpleWalk_of_perturbed_badTriple {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) (hnotwrap : ¬ (i = 0 ∧ j = n - 1))
    (v_mid Δ : Plane) (hw : s.waypoint π j - s.waypoint π (i + 1) = v_mid + Δ)
    (hD : 0 < det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩)))
    (h1_lo : 0 ≤ det2 (s.steps (π ⟨j, hjn⟩)) v_mid + det2 (s.steps (π ⟨j, hjn⟩)) Δ)
    (h1_hi : det2 (s.steps (π ⟨j, hjn⟩)) v_mid + det2 (s.steps (π ⟨j, hjn⟩)) Δ ≤
      det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩)))
    (h2_lo : 0 ≤ det2 v_mid (s.steps (π ⟨i, by omega⟩)) + det2 Δ (s.steps (π ⟨i, by omega⟩)))
    (h2_hi : det2 v_mid (s.steps (π ⟨i, by omega⟩)) + det2 Δ (s.steps (π ⟨i, by omega⟩)) ≤
      det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩))) :
    ¬ s.IsSimpleWalk π := by
  have hlin1 : det2 (s.steps (π ⟨j, hjn⟩)) (v_mid + Δ) =
      det2 (s.steps (π ⟨j, hjn⟩)) v_mid + det2 (s.steps (π ⟨j, hjn⟩)) Δ := by
    simp [det2]; ring
  have hlin2 : det2 (v_mid + Δ) (s.steps (π ⟨i, by omega⟩)) =
      det2 v_mid (s.steps (π ⟨i, by omega⟩)) + det2 Δ (s.steps (π ⟨i, by omega⟩)) := by
    simp [det2]; ring
  exact not_isSimpleWalk_of_nonAdj_det2_pos s π hij hjn hnotwrap hD
    (by rw [hw, hlin1]; exact h1_lo) (by rw [hw, hlin1]; exact h1_hi)
    (by rw [hw, hlin2]; exact h2_lo) (by rw [hw, hlin2]; exact h2_hi)

end HeavyCoreTightGap

end Rwd
