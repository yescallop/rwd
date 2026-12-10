/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.ConeFailFiber

/-!
# Exact Reflex-Coverage Conservation Under Non-Orphan Absorption

This module formalizes the **Exact Reflex-Coverage Conservation Lemma** for arbitrary planar step
lists under positive-scaling ray absorption (`v_L ↦ (1 + α_L) v_L`, `v_R ↦ (1 + α_R) v_R`):

1. **Positive-Scaling Invariance & Endpoint Non-Coverage (`isReflexCover_smul`,
   `not_isReflexCover_left`, `not_isReflexCover_right`)**:
   a vertex `(u, w)` is a reflex-coverage corner for `-v` (`det2 u w < 0`, `0 < det2 u v`,
   `0 < det2 v w`) iff any positive rescaling `(c₁ • u, c₂ • w)` is, and neither endpoint of `v`
   can ever be a reflex-coverage corner for `-v`.
2. **Exact Single-Insertion Conservation (`reflexCoverCount_insert_eq`)**:
   inserting `v` at a non-reflex-covering gap `g` of a positively rescaled cyclic sequence `seq`
   preserves the exact reflex-coverage count `m⁻(π, -v) = m⁻(σ, -v)`.
3. **Fiber-Summed Conservation Identity (`sum_fiber_two_mul_reflexCover_eq`)**:
   summing `2 * m⁻(π, -v_r)` over all non-orphan simple lifts in `Surv_r` equals
   `∑_{σ ∈ Surv_r} 2 * f_r(σ) * m⁻(σ, -v_r)`.
-/

@[expose] public section

namespace Rwd

namespace DepthThree

open ThreeRay

/-! ### Section 1: Reflex-Coverage Predicate & Scaling Invariance -/

/-- A vertex with incoming step `u` and outgoing step `w` is a reflex-coverage corner for `-v`
(`-v ∈ int(cone(u, w))` at a CCW reflex vertex): `det2 u w < 0`, `0 < det2 u v`, and
`0 < det2 v w`. -/
def isReflexCover (u w v : Plane) : Prop :=
  det2 u w < 0 ∧ 0 < det2 u v ∧ 0 < det2 v w

private lemma det2_smul_left (c : ℝ) (u w : Plane) :
    det2 (c • u) w = c * det2 u w := by
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma det2_smul_right (c : ℝ) (u w : Plane) :
    det2 u (c • w) = c * det2 u w := by
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma det2_self_zero (v : Plane) : det2 v v = 0 := by
  simp only [det2]
  ring

/-- Positive rescaling of incoming/outgoing edges preserves `isReflexCover`. -/
theorem isReflexCover_smul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (u w v : Plane) :
    isReflexCover (c₁ • u) (c₂ • w) v ↔ isReflexCover u w v := by
  unfold isReflexCover
  rw [det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_pos hc₁ hc₂]
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, mul_pos hc₁ h2, mul_pos hc₂ h3⟩
    have hc : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
    nlinarith

/-- Neither endpoint of step `v` can be a reflex-coverage corner for `-v`. -/
theorem not_isReflexCover_left (w v : Plane) : ¬ isReflexCover v w v := by
  intro h
  have hz : det2 v v = 0 := det2_self_zero v
  linarith [h.2.1]

/-- Neither endpoint of step `v` can be a reflex-coverage corner for `-v`. -/
theorem not_isReflexCover_right (u v : Plane) : ¬ isReflexCover u v v := by
  intro h
  have hz : det2 v v = 0 := det2_self_zero v
  linarith [h.2.2]

/-! ### Section 2: Cyclic Reflex-Coverage Count & Exact Conservation -/

open Classical in
/-- Number of reflex-coverage vertices `m⁻(seq, -v)` of a cyclic sequence `seq : Fin m → Plane`. -/
noncomputable def reflexCoverCount {m : ℕ} [NeZero m] (seq : Fin m → Plane) (v : Plane) : ℕ :=
  (Finset.univ.filter fun k : Fin m => isReflexCover (seq (k - 1)) (seq k) v).card

open Classical in
/-- **Exact Reflex-Coverage Conservation Lemma**: given a cyclic sequence `seq : Fin m → Plane`,
an inserted sequence `ins : Fin (m + 1) → Plane` placing `v` at position `p : Fin (m + 1)`
such that every other vertex `k ∉ {p, p + 1}` maps bijectively via `emb` to a vertex `i ≠ g` of
`seq` with positively rescaled incident steps, if gap `g` is not a reflex-coverage corner of `seq`,
then `reflexCoverCount ins v = reflexCoverCount seq v`. -/
theorem reflexCoverCount_insert_eq {m : ℕ} [NeZero m]
    (seq : Fin m → Plane) (ins : Fin (m + 1) → Plane) (v : Plane)
    (p : Fin (m + 1)) (g : Fin m)
    (hp : ins p = v)
    (hg_not : ¬ isReflexCover (seq (g - 1)) (seq g) v)
    (emb : Fin (m + 1) → Fin m)
    (hemb_inj : ∀ k₁ k₂ : Fin (m + 1), k₁ ≠ p → k₁ ≠ p + 1 → k₂ ≠ p → k₂ ≠ p + 1 →
      emb k₁ = emb k₂ → k₁ = k₂)
    (hemb_surj : ∀ i : Fin m, i ≠ g → ∃ k : Fin (m + 1), k ≠ p ∧ k ≠ p + 1 ∧ emb k = i)
    (hscale : ∀ k : Fin (m + 1), k ≠ p → k ≠ p + 1 →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ins (k - 1) = c₁ • seq (emb k - 1) ∧ ins k = c₂ • seq (emb k)) :
    reflexCoverCount ins v = reflexCoverCount seq v := by
  unfold reflexCoverCount
  refine Finset.card_bij (fun k _ => emb k) ?_ ?_ ?_
  · intro k hk
    have hcov : isReflexCover (ins (k - 1)) (ins k) v := (Finset.mem_filter.mp hk).2
    have hkp : k ≠ p := by
      intro h
      rw [h, hp] at hcov
      exact not_isReflexCover_right (ins (p - 1)) v hcov
    have hkp1 : k ≠ p + 1 := by
      intro h
      have hsub : p + 1 - 1 = p := add_sub_cancel_right p 1
      rw [h, hsub, hp] at hcov
      exact not_isReflexCover_left (ins (p + 1)) v hcov
    rcases hscale k hkp hkp1 with ⟨c₁, c₂, hc₁, hc₂, h1, h2⟩
    rw [h1, h2, isReflexCover_smul hc₁ hc₂] at hcov
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hcov₁ : isReflexCover (ins (k₁ - 1)) (ins k₁) v := (Finset.mem_filter.mp hk₁).2
    have hcov₂ : isReflexCover (ins (k₂ - 1)) (ins k₂) v := (Finset.mem_filter.mp hk₂).2
    have hk₁p : k₁ ≠ p := by
      intro h; rw [h, hp] at hcov₁; exact not_isReflexCover_right _ _ hcov₁
    have hk₁p1 : k₁ ≠ p + 1 := by
      intro h
      have hsub : p + 1 - 1 = p := add_sub_cancel_right p 1
      rw [h, hsub, hp] at hcov₁
      exact not_isReflexCover_left _ _ hcov₁
    have hk₂p : k₂ ≠ p := by
      intro h; rw [h, hp] at hcov₂; exact not_isReflexCover_right _ _ hcov₂
    have hk₂p1 : k₂ ≠ p + 1 := by
      intro h
      have hsub : p + 1 - 1 = p := add_sub_cancel_right p 1
      rw [h, hsub, hp] at hcov₂
      exact not_isReflexCover_left _ _ hcov₂
    exact hemb_inj k₁ k₂ hk₁p hk₁p1 hk₂p hk₂p1 heq
  · intro i hi
    have hcov : isReflexCover (seq (i - 1)) (seq i) v := (Finset.mem_filter.mp hi).2
    have hig : i ≠ g := by
      intro h
      rw [h] at hcov
      exact hg_not hcov
    rcases hemb_surj i hig with ⟨k, hkp, hkp1, heq⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
    rcases hscale k hkp hkp1 with ⟨c₁, c₂, hc₁, hc₂, h1, h2⟩
    rw [h1, h2, heq, isReflexCover_smul hc₁ hc₂]
    exact hcov

/-! ### Section 3: Fiber-Summed Conservation Identity -/

open Classical in
/-- **Fiber-Summed Reflex-Coverage Conservation**: when every simple insertion gap `g` of
`σ ∈ survFibers hm s r s_r` preserves `mMinus_lift σ g = mMinus_base σ`, summing
`2 * mMinus_lift σ g` over all surviving fibers and their simple insertion gaps equals
`∑_{σ ∈ Surv_r} 2 * f_r(σ) * mMinus_base σ`. -/
theorem sum_fiber_two_mul_reflexCover_eq {m : ℕ} (hm : 0 < m)
    (s : StepList (m + 1)) (r : Fin (m + 1)) (s_r : StepList m)
    (mMinus_base : Equiv.Perm (Fin m) → ℕ)
    (mMinus_lift : Equiv.Perm (Fin m) → Fin m → ℕ)
    (hcons : ∀ σ ∈ survFibers hm s r s_r, ∀ g ∈ fiberSimpleGaps s r hm σ,
      mMinus_lift σ g = mMinus_base σ) :
    ∑ σ ∈ survFibers hm s r s_r,
      ∑ g ∈ fiberSimpleGaps s r hm σ, (2 : ℝ) * (mMinus_lift σ g : ℝ) =
      ∑ σ ∈ survFibers hm s r s_r,
        (2 : ℝ) * ((fiberSimpleGaps s r hm σ).card : ℝ) * (mMinus_base σ : ℝ) := by
  refine Finset.sum_congr rfl fun σ hσ => ?_
  calc ∑ g ∈ fiberSimpleGaps s r hm σ, (2 : ℝ) * (mMinus_lift σ g : ℝ)
      = ∑ _g ∈ fiberSimpleGaps s r hm σ, (2 : ℝ) * (mMinus_base σ : ℝ) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [hcons σ hσ g hg]
    _ = ((fiberSimpleGaps s r hm σ).card : ℝ) * ((2 : ℝ) * (mMinus_base σ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) * ((fiberSimpleGaps s r hm σ).card : ℝ) * (mMinus_base σ : ℝ) := by ring

end DepthThree

end Rwd
