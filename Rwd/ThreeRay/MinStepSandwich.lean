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
# Minimum-Step Sandwich Lemma

For any admissible planar step list `s : StepList n` (`n ≥ 3`), if three cyclically consecutive
steps `k, k + 1, k + 2` have displacements `w₁ • u₁`, `wₓ • (-(u₁ + u₂))`, and `w₂ • u₂` with
`0 < wₓ < w₁` and `0 < wₓ < w₂`, then the first and third half-open step segments intersect at
`waypoint π k + (w₁ - wₓ) • u₁`, so `¬ s.IsSimpleWalk π`.

Specializing to any three-ray step list (with `u_A + u_B + u_C = 0`), the globally smallest step
`x_min` can never be sandwiched between two steps on the other two rays (neither `(B, x_min, C)`
nor `(C, x_min, B)`), so in every simple polygon `x_min` must be adjacent either to a same-ray
sibling or sit inside a same-ray gap `(B, B)` or `(C, C)`.
-/

@[expose] public section

namespace Rwd

namespace ThreeRay

/-- **Core Non-Wrapping Minimum-Step Sandwich Lemma**: if steps `0, 1, 2` of a walk `π` have
displacements `w₁ • u₁`, `wₓ • (-(u₁ + u₂))`, and `w₂ • u₂` with `0 < wₓ < w₁` and `0 < wₓ < w₂`,
then `halfOpenStepSeg π 0` and `halfOpenStepSeg π 2` intersect, so `¬ s.IsSimpleWalk π`. -/
lemma not_isSimpleWalk_of_sandwich_zero {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (u₁ u₂ : Plane) {w₁ wₓ w₂ : ℝ}
    (hwₓ : 0 < wₓ) (hw₁ : wₓ < w₁) (hw₂ : wₓ < w₂)
    (h0 : s.steps (π ⟨0, by omega⟩) = w₁ • u₁)
    (h1 : s.steps (π ⟨1, by omega⟩) = wₓ • (-(u₁ + u₂)))
    (h2 : s.steps (π ⟨2, by omega⟩) = w₂ • u₂) :
    ¬ s.IsSimpleWalk π := by
  rw [s.isSimpleWalk_iff_pairwise_disjoint_halfOpen (by omega : 0 < n) π]
  intro hdisj
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hd : Disjoint (s.halfOpenStepSeg π ⟨0, by omega⟩) (s.halfOpenStepSeg π ⟨2, by omega⟩) :=
    hdisj hne
  have hw₁_pos : 0 < w₁ := lt_trans hwₓ hw₁
  have hw₂_pos : 0 < w₂ := lt_trans hwₓ hw₂
  have hw10 : s.waypoint π 1 - s.waypoint π 0 = w₁ • u₁ := by
    simpa [h0] using s.waypoint_succ_sub π ⟨0, by omega⟩
  have hw32 : s.waypoint π 3 - s.waypoint π 2 = w₂ • u₂ := by
    simpa [h2] using s.waypoint_succ_sub π ⟨2, by omega⟩
  set q : Plane := (w₁ - wₓ) • u₁
  have hq0 : q ∈ s.halfOpenStepSeg π ⟨0, by omega⟩ := by
    refine ⟨(w₁ - wₓ) / w₁, ⟨div_nonneg (by linarith) hw₁_pos.le, ?_⟩, ?_⟩
    · rw [div_lt_one hw₁_pos]; linarith
    · change s.waypoint π 0 + ((w₁ - wₓ) / w₁) • (s.waypoint π 1 - s.waypoint π 0) = q
      rw [hw10, s.waypoint_zero, zero_add, smul_smul, div_mul_cancel₀ _ hw₁_pos.ne']
  have hwp1 : s.waypoint π 1 = w₁ • u₁ := by
    have hws := s.waypoint_succ π ⟨0, by omega⟩
    simpa [h0] using hws
  have hwp2 : s.waypoint π 2 = (w₁ - wₓ) • u₁ + (-wₓ) • u₂ := by
    have hws := s.waypoint_succ π ⟨1, by omega⟩
    rw [hws, hwp1, h1, smul_neg, smul_add, neg_add, sub_smul, neg_smul]
    abel
  have hq2 : q ∈ s.halfOpenStepSeg π ⟨2, by omega⟩ := by
    refine ⟨wₓ / w₂, ⟨div_nonneg hwₓ.le hw₂_pos.le, ?_⟩, ?_⟩
    · rw [div_lt_one hw₂_pos]; exact hw₂
    · change s.waypoint π 2 + (wₓ / w₂) • (s.waypoint π 3 - s.waypoint π 2) = q
      rw [hw32, hwp2, smul_smul, div_mul_cancel₀ _ hw₂_pos.ne', neg_smul, add_assoc,
        neg_add_cancel, add_zero]
  exact Set.disjoint_left.mp hd hq0 hq2

/-- **Cyclic Minimum-Step Sandwich Lemma**: for any `n ≥ 3`, any admissible `s : StepList n`,
any permutation `π`, and any cyclic position `k : Fin n`, if the three cyclically consecutive
steps `k`, `k + 1`, `k + 2` have displacements `w₁ • u₁`, `wₓ • (-(u₁ + u₂))`, and `w₂ • u₂`
with `0 < wₓ < w₁` and `0 < wₓ < w₂`, then `¬ s.IsSimpleWalk π`. -/
theorem not_isSimpleWalk_of_sandwich {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (k : Fin n) (u₁ u₂ : Plane) {w₁ wₓ w₂ : ℝ}
    (hwₓ : 0 < wₓ) (hw₁ : wₓ < w₁) (hw₂ : wₓ < w₂)
    (h0 : s.steps (π k) = w₁ • u₁)
    (h1 : s.steps (π (cyclicShift n k)) = wₓ • (-(u₁ + u₂)))
    (h2 : s.steps (π (cyclicShift n (cyclicShift n k))) = w₂ • u₂) :
    ¬ s.IsSimpleWalk π := by
  have : NeZero n := ⟨by omega⟩
  have hpow : ∀ (d : ℕ) (x : Fin n),
      (cyclicShift n ^ d) x = x + Fin.ofNat n d := by
    intro d
    induction d with
    | zero => intro x; simp
    | succ d ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih x, cyclicShift_apply]
      ext; simp [Fin.val_add, Nat.add_assoc]
  have hrot_simp : ∀ (d : ℕ) (σ : Equiv.Perm (Fin n)),
      s.IsSimpleWalk (σ * cyclicShift n ^ d) ↔ s.IsSimpleWalk σ := by
    intro d
    induction d with
    | zero => intro σ; simp
    | succ d ih =>
      intro σ
      rw [pow_succ, ← mul_assoc, s.isSimpleWalk_comp_cyclicShift, ih]
  have h1m : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  set π' : Equiv.Perm (Fin n) := π * cyclicShift n ^ k.val
  have hk0 : (cyclicShift n ^ k.val) ⟨0, by omega⟩ = k := by
    rw [hpow]
    ext
    simp only [Fin.val_add, Fin.val_ofNat, zero_add, Nat.mod_eq_of_lt k.isLt]
  have hk1 : (cyclicShift n ^ k.val) ⟨1, by omega⟩ = cyclicShift n k := by
    rw [hpow, cyclicShift_apply]
    ext
    simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt k.isLt, h1m, add_comm]
  have hk2 : (cyclicShift n ^ k.val) ⟨2, by omega⟩ = cyclicShift n (cyclicShift n k) := by
    rw [hpow, cyclicShift_apply, cyclicShift_apply]
    ext
    simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt k.isLt, h1m]
    have hmod : (k.val + 1) % n + 1 ≡ 2 + k.val [MOD n] := by
      calc
        (k.val + 1) % n + 1 ≡ (k.val + 1) + 1 [MOD n] :=
          Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
        _ = 2 + k.val := by omega
    exact hmod.symm
  have h0' : s.steps (π' ⟨0, by omega⟩) = w₁ • u₁ := by
    change s.steps (π ((cyclicShift n ^ k.val) ⟨0, by omega⟩)) = w₁ • u₁
    rw [hk0]; exact h0
  have h1' : s.steps (π' ⟨1, by omega⟩) = wₓ • (-(u₁ + u₂)) := by
    change s.steps (π ((cyclicShift n ^ k.val) ⟨1, by omega⟩)) = wₓ • (-(u₁ + u₂))
    rw [hk1]; exact h1
  have h2' : s.steps (π' ⟨2, by omega⟩) = w₂ • u₂ := by
    change s.steps (π ((cyclicShift n ^ k.val) ⟨2, by omega⟩)) = w₂ • u₂
    rw [hk2]; exact h2
  have hnot : ¬ s.IsSimpleWalk π' :=
    not_isSimpleWalk_of_sandwich_zero hn s π' u₁ u₂ hwₓ hw₁ hw₂ h0' h1' h2'
  rwa [hrot_simp k.val π] at hnot

end ThreeRay

end Rwd
