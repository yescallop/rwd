/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.DepthThree.MarkedRayFiber

/-!
# Real-Weighted Fiber-Slack Reduction & 2D Plücker Adjacent-Absorption Reciprocity

This module extends `Rwd.DepthThree.MarkedRayFiber` with:
1. **Real-Weighted Absorption Reduction (`treatProb_le_of_real_weighted_fiber_delta`)**:
   generalizes the integer-weighted fiber-delta reduction to arbitrary nonnegative real weights
   `wt : Fin (m + 1) → ℝ` (such as `w_1(r) = m(r) / (1 + α_L(r) + α_R(r))` and
   `w_4(r) = 1 / (1 + α_L(r) + α_R(r))`), plus the pure fiber-slack corollary
   `treatProb_le_of_real_weighted_fiberSlack` (dropping `bornFibers` completely).
2. **2D Plücker Adjacent-Absorption Reciprocity**:
   for any four planar vectors `a, b, c, d : Plane`, proves the exact Plücker identity
   `det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c` and deduces
   $$\alpha_R(a, b, c)\,\alpha_L(b, c, d)
     = 1 - \frac{\det(a, d)\,\det(b, c)}{\det(a, c)\,\det(b, d)} < 1$$
   whenever the four consecutive CCW rays satisfy the depth-`≥ 3` triple-positivity conditions.
3. **Cyclic Product Reciprocity**:
   for any cyclic planar ray list `v : Fin n → Plane` (`NeZero n`) satisfying consecutive
   triple positivity, proves
   $$\prod_{r} \alpha_L(r) = \prod_{r} \alpha_R(r) < 1.$$
-/

@[expose] public section

namespace Rwd

namespace DepthThree

open ThreeRay

/-! ### Section 1: Real-Weighted Fiber-Delta and Pure Fiber-Slack Reduction -/

open Classical in
/-- Real-valued surviving fiber slack `∑_{σ ∈ Surv_r} (m - 1 - f_r(σ))`. -/
noncomputable def fiberSlack {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (r : Fin (m + 1))
    (s_r : StepList m) : ℝ :=
  ∑ σ ∈ survFibers hm s r s_r, (((m - 1 : ℕ) : ℝ) - ((fiberSimpleGaps s r hm σ).card : ℝ))

open Classical in
/-- Real-valued orphan fiber loss `∑_{σ ∈ Orph_r} f_r(σ)`. -/
noncomputable def orphLoss {m : ℕ} (hm : 0 < m) (s : StepList (m + 1)) (r : Fin (m + 1))
    (s_r : StepList m) : ℝ :=
  ∑ σ ∈ orphFibers hm s r s_r, ((fiberSimpleGaps s r hm σ).card : ℝ)

open Classical in
lemma fiberSlack_sub_orphLoss_le_fiberDelta {m : ℕ} (hm : 0 < m) (s : StepList (m + 1))
    (r : Fin (m + 1)) (s_r : StepList m) :
    fiberSlack hm s r s_r - orphLoss hm s r s_r ≤ (fiberDelta hm s r s_r : ℝ) := by
  unfold fiberSlack orphLoss fiberDelta
  push_cast
  have hborn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * ((bornFibers hm s r s_r).card : ℝ) := by positivity
  linarith

open Classical in
/-- **Real-Weighted Absorption Reduction**: given nonnegative real weights `wt : Fin (m + 1) → ℝ`
with `0 < ∑ r, wt r` and reduced `m`-step lists `s_red r : StepList m` satisfying
`(s_red r).treatProb ≤ 2 / (m - 1)` whenever `0 < wt r`, if
`0 ≤ ∑ r, wt r * (fiberDelta hm s r (s_red r) : ℝ)`, then `s.treatProb ≤ 2 / m`. -/
theorem treatProb_le_of_real_weighted_fiber_delta {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 1))
    (wt : Fin (m + 1) → ℝ) (hwt_nn : ∀ r : Fin (m + 1), 0 ≤ wt r)
    (hwt_pos : 0 < ∑ r : Fin (m + 1), wt r)
    (s_red : Fin (m + 1) → StepList m)
    (hIH : ∀ r : Fin (m + 1), 0 < wt r → (s_red r).treatProb ≤ 2 / ((m : ℝ) - 1))
    (hdelta : 0 ≤ ∑ r : Fin (m + 1),
      wt r * (fiberDelta (by omega : 0 < m) s r (s_red r) : ℝ)) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_fac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hm1_fac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hR_raw :
      0 ≤ ∑ r : Fin (m + 1),
        wt r * (((m : ℝ) + 1) * (((m : ℝ) - 1) * (simpleCount (s_red r) : ℝ)) -
          (m : ℝ) * (simpleCount s : ℝ)) := by
    have hmul : (0 : ℝ) ≤ ((m : ℝ) + 1) *
        ∑ r : Fin (m + 1), wt r * (fiberDelta hm0 s r (s_red r) : ℝ) :=
      mul_nonneg (by positivity) hdelta
    rw [Finset.mul_sum] at hmul
    refine le_trans hmul (le_of_eq ?_)
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfd : (((m + 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) * (simpleCount (s_red r) : ℝ)) -
        (m : ℝ) * (simpleCount s : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * (fiberDelta hm0 s r (s_red r) : ℝ) := by
      exact_mod_cast fiber_delta_eq hm0 s r (s_red r)
    push_cast at hfd
    rw [hm1_cast] at hfd
    linarith [congrArg (wt r * ·) hfd]
  have hexpand :
      ∑ r : Fin (m + 1),
        wt r * (((m : ℝ) + 1) * (((m : ℝ) - 1) * (simpleCount (s_red r) : ℝ)) -
          (m : ℝ) * (simpleCount s : ℝ)) =
      ((m : ℝ) + 1) * (((m : ℝ) - 1) *
        ∑ r : Fin (m + 1), wt r * (simpleCount (s_red r) : ℝ)) -
      (∑ r : Fin (m + 1), wt r) * ((m : ℝ) * (simpleCount s : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hR :
      (∑ r : Fin (m + 1), wt r) * ((m : ℝ) * (simpleCount s : ℝ)) ≤
        ((m : ℝ) + 1) * (((m : ℝ) - 1) *
          ∑ r : Fin (m + 1), wt r * (simpleCount (s_red r) : ℝ)) := by
    linarith [hR_raw, hexpand]
  have hIH_sum :
      ∑ r : Fin (m + 1), wt r * (simpleCount (s_red r) : ℝ) ≤
        (∑ r : Fin (m + 1), wt r) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    rcases eq_or_lt_of_le (hwt_nn r) with hwr | hwr
    · simp [← hwr]
    · have htp := hIH r hwr
      unfold StepList.treatProb at htp
      rw [div_le_iff₀ hm_fac_pos, ← simpleCount_eq_natCard] at htp
      exact mul_le_mul_of_nonneg_left htp (hwt_nn r)
  have hfac : ((m : ℝ) + 1) * (Nat.factorial m : ℝ) = (Nat.factorial (m + 1) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hbound :
      (∑ r : Fin (m + 1), wt r) * ((m : ℝ) * (simpleCount s : ℝ)) ≤
        (∑ r : Fin (m + 1), wt r) * (2 * (Nat.factorial (m + 1) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hIH_sum hm1_pos.le) (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)
    have h2 :
        ((m : ℝ) + 1) * (((m : ℝ) - 1) *
          ((∑ r : Fin (m + 1), wt r) * (2 / ((m : ℝ) - 1) * (Nat.factorial m : ℝ)))) =
        (∑ r : Fin (m + 1), wt r) * (2 * (Nat.factorial (m + 1) : ℝ)) := by
      rw [← hfac]
      field_simp [hm1_pos.ne']
    linarith
  have hsimple : (m : ℝ) * (simpleCount s : ℝ) ≤ 2 * (Nat.factorial (m + 1) : ℝ) := by
    nlinarith
  unfold StepList.treatProb
  rw [div_le_div_iff₀ hm1_fac_pos hm_pos, ← simpleCount_eq_natCard]
  linarith

open Classical in
/-- **Pure Fiber-Slack Reduction (Dropping `bornFibers`)**: if the `wt`-weighted surviving fiber
slack dominates the `wt`-weighted orphan loss, then `s.treatProb ≤ 2 / m`. -/
theorem treatProb_le_of_real_weighted_fiberSlack {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 1))
    (wt : Fin (m + 1) → ℝ) (hwt_nn : ∀ r : Fin (m + 1), 0 ≤ wt r)
    (hwt_pos : 0 < ∑ r : Fin (m + 1), wt r)
    (s_red : Fin (m + 1) → StepList m)
    (hIH : ∀ r : Fin (m + 1), 0 < wt r → (s_red r).treatProb ≤ 2 / ((m : ℝ) - 1))
    (hslack : ∑ r : Fin (m + 1), wt r * orphLoss (by omega : 0 < m) s r (s_red r) ≤
      ∑ r : Fin (m + 1), wt r * fiberSlack (by omega : 0 < m) s r (s_red r)) :
    s.treatProb ≤ 2 / (m : ℝ) := by
  refine treatProb_le_of_real_weighted_fiber_delta hm s wt hwt_nn hwt_pos s_red hIH ?_
  have hsub : 0 ≤ ∑ r : Fin (m + 1),
      wt r * (fiberSlack (by omega : 0 < m) s r (s_red r) -
        orphLoss (by omega : 0 < m) s r (s_red r)) := by
    have hrewrite :
        ∑ r : Fin (m + 1),
          wt r * (fiberSlack (by omega : 0 < m) s r (s_red r) -
            orphLoss (by omega : 0 < m) s r (s_red r)) =
        (∑ r : Fin (m + 1), wt r * fiberSlack (by omega : 0 < m) s r (s_red r)) -
          (∑ r : Fin (m + 1), wt r * orphLoss (by omega : 0 < m) s r (s_red r)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  refine le_trans hsub (Finset.sum_le_sum fun r _ => ?_)
  exact mul_le_mul_of_nonneg_left
    (fiberSlack_sub_orphLoss_le_fiberDelta (by omega : 0 < m) s r (s_red r)) (hwt_nn r)

/-! ### Section 2: 2D Plücker Identity & Adjacent-Absorption Reciprocity -/

/-- Left absorption coefficient `α_L(u, v, w) = det(v, w) / det(u, w)`. -/
noncomputable def alphaL (u v w : Plane) : ℝ := det2 v w / det2 u w

/-- Right absorption coefficient `α_R(u, v, w) = det(u, v) / det(u, w)`. -/
noncomputable def alphaR (u v w : Plane) : ℝ := det2 u v / det2 u w

/-- Bounded inverse-absorption weight `1 / (1 + α_L(u, v, w) + α_R(u, v, w))`. -/
noncomputable def invAbsorbWeight (u v w : Plane) : ℝ := 1 / (1 + alphaL u v w + alphaR u v w)

/-- Exact planar absorption reconstruction: `v = α_L(u, v, w) • u + α_R(u, v, w) • w`. -/
theorem absorption_reconstruct {u v w : Plane} (hD : det2 u w ≠ 0) :
    v = alphaL u v w • u + alphaR u v w • w := by
  have hD' : u.1 * w.2 - u.2 * w.1 ≠ 0 := by simpa [det2] using hD
  have hD'' : w.2 * u.1 - w.1 * u.2 ≠ 0 := fun h => hD' (by linarith)
  ext
  · simp only [alphaL, alphaR, Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]
    field_simp [hD'']
    ring
  · simp only [alphaL, alphaR, Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2]
    field_simp [hD'']
    ring

/-- **2D Plücker–Grassmann 3-Term Identity** for any four planar vectors `a, b, c, d`. -/
theorem plucker_det2_identity (a b c d : Plane) :
    det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c := by
  simp only [det2]
  ring

lemma alphaL_pos {u v w : Plane} (hvw : 0 < det2 v w) (huw : 0 < det2 u w) :
    0 < alphaL u v w :=
  div_pos hvw huw

lemma alphaR_pos {u v w : Plane} (huv : 0 < det2 u v) (huw : 0 < det2 u w) :
    0 < alphaR u v w :=
  div_pos huv huw

lemma invAbsorbWeight_pos {u v w : Plane}
    (huv : 0 < det2 u v) (hvw : 0 < det2 v w) (huw : 0 < det2 u w) :
    0 < invAbsorbWeight u v w := by
  unfold invAbsorbWeight
  have hL := alphaL_pos hvw huw
  have hR := alphaR_pos huv huw
  positivity

lemma invAbsorbWeight_lt_one {u v w : Plane}
    (huv : 0 < det2 u v) (hvw : 0 < det2 v w) (huw : 0 < det2 u w) :
    invAbsorbWeight u v w < 1 := by
  unfold invAbsorbWeight
  have hL := alphaL_pos hvw huw
  have hR := alphaR_pos huv huw
  rw [div_lt_one (by linarith)]
  linarith

/-- **Exact Plücker Adjacent-Absorption Reciprocity**:
`α_R(a, b, c) * α_L(b, c, d) = 1 - (det(a, d) * det(b, c)) / (det(a, c) * det(b, d))`. -/
theorem plucker_adjacent_absorption_eq {a b c d : Plane}
    (hac : det2 a c ≠ 0) (hbd : det2 b d ≠ 0) :
    alphaR a b c * alphaL b c d = 1 - (det2 a d * det2 b c) / (det2 a c * det2 b d) := by
  unfold alphaR alphaL
  have hpl := plucker_det2_identity a b c d
  field_simp [hac, hbd]
  linarith

/-- **Strict Adjacent-Absorption Contraction**: for four consecutive CCW rays `a, b, c, d`
satisfying the depth-`≥ 3` triple-positivity condition `det(a, d) > 0`,
`α_R(a, b, c) * α_L(b, c, d) < 1`. -/
theorem plucker_adjacent_absorption_lt_one {a b c d : Plane}
    (hac : 0 < det2 a c) (hbd : 0 < det2 b d)
    (had : 0 < det2 a d) (hbc : 0 < det2 b c) :
    alphaR a b c * alphaL b c d < 1 := by
  rw [plucker_adjacent_absorption_eq hac.ne' hbd.ne']
  have hpos : 0 < (det2 a d * det2 b c) / (det2 a c * det2 b d) := by positivity
  linarith

/-! ### Section 3: Cyclic Product Reciprocity for Planar Ray Lists -/

/-- Cyclic left absorption coefficient `α_L(r)` for a CCW-ordered ray list `v : Fin n → Plane`. -/
noncomputable def alphaL_cyc {n : ℕ} [NeZero n] (v : Fin n → Plane) (r : Fin n) : ℝ :=
  alphaL (v (r - 1)) (v r) (v (r + 1))

/-- Cyclic right absorption coefficient `α_R(r)` for a CCW-ordered ray list `v : Fin n → Plane`. -/
noncomputable def alphaR_cyc {n : ℕ} [NeZero n] (v : Fin n → Plane) (r : Fin n) : ℝ :=
  alphaR (v (r - 1)) (v r) (v (r + 1))

/-- **Cyclic Product Equality**: `∏ r, α_L(r) = ∏ r, α_R(r)` for any cyclic planar ray list. -/
theorem prod_alphaL_cyc_eq_prod_alphaR_cyc {n : ℕ} [NeZero n] (v : Fin n → Plane) :
    ∏ r : Fin n, alphaL_cyc v r = ∏ r : Fin n, alphaR_cyc v r := by
  unfold alphaL_cyc alphaR_cyc alphaL alphaR
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  congr 1
  have hshift :
      ∏ r : Fin n, det2 (v (r - 1)) (v r) =
        ∏ r : Fin n, det2 (v ((r + 1) - 1)) (v (r + 1)) :=
    (Equiv.prod_comp (Equiv.addRight (1 : Fin n)) (fun r => det2 (v (r - 1)) (v r))).symm
  rw [hshift]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp

/-- **Cyclic Squared Product Identity**:
`(∏ r, α_L(r))^2 = ∏ r, α_R(r) * α_L(r + 1)`. -/
theorem prod_alphaL_cyc_sq_eq {n : ℕ} [NeZero n] (v : Fin n → Plane) :
    (∏ r : Fin n, alphaL_cyc v r) ^ 2 =
      ∏ r : Fin n, (alphaR_cyc v r * alphaL_cyc v (r + 1)) := by
  rw [sq, prod_alphaL_cyc_eq_prod_alphaR_cyc v, Finset.prod_mul_distrib]
  congr 1
  rw [← prod_alphaL_cyc_eq_prod_alphaR_cyc v]
  exact (Equiv.prod_comp (Equiv.addRight (1 : Fin n)) (fun r => alphaL_cyc v r)).symm

/-- **Cyclic Absorption Product Contraction**: for any cyclic planar ray list `v : Fin n → Plane`
(`NeZero n`) satisfying consecutive triple positivity (`det(v_r, v_{r+1}) > 0`,
`det(v_{r-1}, v_{r+1}) > 0`, and `det(v_{r-1}, v_{r+2}) > 0` for all `r`),
`∏ r, α_L(r) = ∏ r, α_R(r) < 1`. -/
theorem prod_alphaL_cyc_lt_one {n : ℕ} [NeZero n] (v : Fin n → Plane)
    (h1 : ∀ r : Fin n, 0 < det2 (v r) (v (r + 1)))
    (h2 : ∀ r : Fin n, 0 < det2 (v (r - 1)) (v (r + 1)))
    (h3 : ∀ r : Fin n, 0 < det2 (v (r - 1)) (v (r + 2))) :
    ∏ r : Fin n, alphaL_cyc v r < 1 := by
  have hprod_pos : 0 < ∏ r : Fin n, alphaL_cyc v r := by
    refine Finset.prod_pos fun r _ => ?_
    exact alphaL_pos (h1 r) (h2 r)
  have h12 : ∀ r : Fin n, (r + 1) + 1 = r + 2 := fun r => by
    rw [add_assoc]
    congr 1
    apply Fin.ext
    change ((1 % n) + (1 % n)) % n = 2 % n
    rw [← Nat.add_mod]
  have hpair_lt : ∀ r : Fin n, alphaR_cyc v r * alphaL_cyc v (r + 1) < 1 := by
    intro r
    unfold alphaR_cyc alphaL_cyc
    have hr1 : (r + 1) - 1 = r := add_sub_cancel_right r 1
    have hr2 : (r + 1) + 1 = r + 2 := h12 r
    rw [hr1, hr2]
    have hbd : 0 < det2 (v r) (v (r + 2)) := by
      have h := h2 (r + 1)
      rwa [hr1, hr2] at h
    exact plucker_adjacent_absorption_lt_one (h2 r) hbd (h3 r) (h1 r)
  have hpair_nn : ∀ r : Fin n, 0 ≤ alphaR_cyc v r * alphaL_cyc v (r + 1) := by
    intro r
    unfold alphaR_cyc alphaL_cyc
    have hr1 : (r + 1) - 1 = r := add_sub_cancel_right r 1
    have hr2 : (r + 1) + 1 = r + 2 := h12 r
    rw [hr1, hr2]
    have hR : 0 < alphaR (v (r - 1)) (v r) (v (r + 1)) := by
      have huv : 0 < det2 (v (r - 1)) (v r) := by
        have h := h1 (r - 1)
        simpa [sub_add_cancel] using h
      exact alphaR_pos huv (h2 r)
    have hL : 0 < alphaL (v r) (v (r + 1)) (v (r + 2)) := by
      have hvw : 0 < det2 (v (r + 1)) (v (r + 2)) := by
        have h := h1 (r + 1)
        rwa [hr2] at h
      have huw : 0 < det2 (v r) (v (r + 2)) := by
        have h := h2 (r + 1)
        rwa [hr1, hr2] at h
      exact alphaL_pos hvw huw
    exact (mul_pos hR hL).le
  have hsq_lt : (∏ r : Fin n, alphaL_cyc v r) ^ 2 < 1 := by
    rw [prod_alphaL_cyc_sq_eq]
    have h0_lt : alphaR_cyc v 0 * alphaL_cyc v (0 + 1) < 1 := hpair_lt 0
    have hsub_le : ∀ t : Finset (Fin n),
        ∏ r ∈ t, (alphaR_cyc v r * alphaL_cyc v (r + 1)) ≤ 1 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hs_nn : 0 ≤ ∏ r ∈ s, (alphaR_cyc v r * alphaL_cyc v (r + 1)) :=
          Finset.prod_nonneg fun r _ => hpair_nn r
        nlinarith [hpair_nn a, hpair_lt a]
    have herase_le := hsub_le (Finset.univ.erase (0 : Fin n))
    have herase_nn : 0 ≤ ∏ r ∈ Finset.univ.erase (0 : Fin n),
        (alphaR_cyc v r * alphaL_cyc v (r + 1)) :=
      Finset.prod_nonneg fun r _ => hpair_nn r
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    nlinarith [hpair_nn 0]
  nlinarith

theorem prod_alphaR_cyc_lt_one {n : ℕ} [NeZero n] (v : Fin n → Plane)
    (h1 : ∀ r : Fin n, 0 < det2 (v r) (v (r + 1)))
    (h2 : ∀ r : Fin n, 0 < det2 (v (r - 1)) (v (r + 1)))
    (h3 : ∀ r : Fin n, 0 < det2 (v (r - 1)) (v (r + 2))) :
    ∏ r : Fin n, alphaR_cyc v r < 1 := by
  rw [← prod_alphaL_cyc_eq_prod_alphaR_cyc]
  exact prod_alphaL_cyc_lt_one v h1 h2 h3

end DepthThree

end Rwd
