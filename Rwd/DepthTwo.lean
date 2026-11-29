/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HalfPlane

/-!
# Openness of Walk Simplicity and Closed Tukey-Depth-2 Upper Bound

This file establishes two general structural theorems valid for all `n ≥ 3`:
* **Openness of walk simplicity and lower semicontinuity of `treatProb`**
  (`StepList.exists_pos_isSimpleWalk_of_close`, `StepList.exists_pos_treatProb_le_of_close`):
  if `s.IsSimpleWalk π`, then `s'.IsSimpleWalk π` for every admissible `s'` sufficiently close
  to `s` coordinate-wise; hence `s.treatProb ≤ s'.treatProb` on a neighborhood of `s`.
* **Closed Tukey-Depth-2 Upper Bound** (`StepList.treatProb_le_of_closedDepthTwo`):
  if `s ∈ 𝒜_n` satisfies `s.HasClosedDepthTwo` (there exist `a, b : Fin n` and a linear functional
  `ℓ : ℝ² →ₗ[ℝ] ℝ` with `ℓ(s_a) > 0` and `ℓ(s_j) ≤ 0` for all `j ∉ {a, b}`), then
  `s.treatProb ≤ 2 / (n - 1)`. This extends `StepList.treatProb_le_of_closedHalfPlane` from
  Tukey depth `1` to Tukey depth `≤ 2`, reduces `MainConjecture` to `n ≥ 3` with Tukey depth `≥ 3`
  (`mainConjecture_iff_not_hasClosedDepthTwo`), and yields an immediate confirmation for `n = 6`
  in `Rwd.SmallCases`.
-/

@[expose] public section

namespace Rwd

namespace StepList

/-! ### Openness of walk simplicity and lower semicontinuity of `treatProb` -/

/-- Two consecutive closed segments `[v - a, v]` and `[v, v + b]` meet only at `v` whenever
`a` and `b` are either linearly independent (`det2 a b ≠ 0`) or have positive dot product. -/
private lemma closedSeg_inter_adj_eq_singleton {v a b : Plane}
    (h : det2 a b ≠ 0 ∨ 0 < a.1 * b.1 + a.2 * b.2) :
    closedSeg (v - a) v ∩ closedSeg v (v + b) = {v} := by
  ext x
  constructor
  · rintro ⟨⟨t, ht, hxt⟩, ⟨u, hu, hxu⟩⟩
    rw [Set.mem_singleton_iff]
    have hsub1 : v - (v - a) = a := sub_sub_cancel v a
    have hsub2 : v + b - v = b := add_sub_cancel_left v b
    rw [hsub1] at hxt
    rw [hsub2] at hxu
    have hlin : (1 - t) • a + u • b = 0 := by
      have heq : (v - a) + t • a = v + u • b := hxt.trans hxu.symm
      ext
      · have h1 := congrArg Prod.fst heq
        simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1 ⊢
        linarith
      · have h2 := congrArg Prod.snd heq
        simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2 ⊢
        linarith
    have hu0 : u = 0 := by
      rcases h with hdet | hdot
      · have h0 : u * det2 a b = 0 := by
          have := congrArg (det2 a) hlin
          rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add,
            det2_zero_right] at this
          exact this
        exact (mul_eq_zero.mp h0).resolve_right hdet
      · by_contra hune
        have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hune)
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hdot0 : (1 - t) * (a.1 ^ 2 + a.2 ^ 2) + u * (a.1 * b.1 + a.2 * b.2) = 0 := by
          have h1 := congrArg Prod.fst hlin
          have h2 := congrArg Prod.snd hlin
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Prod.fst_zero, Prod.snd_zero] at h1 h2
          linear_combination a.1 * h1 + a.2 * h2
        have hsq : 0 ≤ (1 - t) * (a.1 ^ 2 + a.2 ^ 2) := mul_nonneg h1t (by positivity)
        have hpos : 0 < u * (a.1 * b.1 + a.2 * b.2) := mul_pos hupos hdot
        linarith
    dsimp only at hxu
    rw [← hxu, hu0, zero_smul, add_zero]
  · rintro rfl
    exact ⟨right_mem_closedSeg _ _, left_mem_closedSeg _ _⟩

/-- If `a` and `b` are nonzero vectors not pointing in opposite directions, then either
`det2 a b ≠ 0` or `a · b > 0`. -/
private lemma det2_ne_zero_or_dot_pos {a b : Plane} (ha : a ≠ 0) (hb : b ≠ 0)
    (hnopp : ∀ c : ℝ, 0 < c → b ≠ (-c) • a) :
    det2 a b ≠ 0 ∨ 0 < a.1 * b.1 + a.2 * b.2 := by
  by_cases hdet : det2 a b = 0
  · right
    obtain ⟨r, hr⟩ := exists_smul_of_det2_eq_zero ha hdet
    have hrne : r ≠ 0 := fun h0 => hb (by rw [hr, h0, zero_smul])
    have hrpos : 0 < r := by
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · exfalso
        exact hnopp (-r) (neg_pos.mpr hlt) (by rw [neg_neg]; exact hr)
      · exact hgt
    have hsq : 0 < a.1 ^ 2 + a.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : a.1 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2]
      have h2 : a.2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2]
      exact ha (Prod.ext h1 h2)
    have hdot : a.1 * b.1 + a.2 * b.2 = r * (a.1 ^ 2 + a.2 ^ 2) := by
      rw [hr]; simp; ring
    rw [hdot]
    exact mul_pos hrpos hsq
  · exact Or.inl hdet

/-- Openness of the condition `det2 a b ≠ 0 ∨ 0 < a · b` in coordinate-wise proximity. -/
private lemma exists_pos_det2_or_dot_of_close {a b : Plane}
    (h : det2 a b ≠ 0 ∨ 0 < a.1 * b.1 + a.2 * b.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a' b' : Plane,
      |a'.1 - a.1| < δ → |a'.2 - a.2| < δ → |b'.1 - b.1| < δ → |b'.2 - b.2| < δ →
      det2 a' b' ≠ 0 ∨ 0 < a'.1 * b'.1 + a'.2 * b'.2 := by
  let M : ℝ := |a.1| + |a.2| + |b.1| + |b.2| + 1
  have hM : 0 < M := by positivity
  rcases h with hdet | hdot
  · refine ⟨min 1 (|det2 a b| / (4 * M)), lt_min zero_lt_one (by positivity), ?_⟩
    intro a' b' ha1 ha2 hb1 hb2
    left
    have hδ1 : min 1 (|det2 a b| / (4 * M)) ≤ 1 := min_le_left _ _
    have hδ2 : min 1 (|det2 a b| / (4 * M)) ≤ |det2 a b| / (4 * M) := min_le_right _ _
    set δ := min 1 (|det2 a b| / (4 * M))
    have hbound : |det2 a' b' - det2 a b| ≤ 2 * δ * M := by
      have hdiff : det2 a' b' - det2 a b =
          (a'.1 - a.1) * b'.2 + a.1 * (b'.2 - b.2) -
          (a'.2 - a.2) * b'.1 - a.2 * (b'.1 - b.1) := by
        simp only [det2]; ring
      have hb1' : |b'.1| ≤ |b.1| + 1 := by
        calc |b'.1| = |(b'.1 - b.1) + b.1| := by ring_nf
          _ ≤ |b'.1 - b.1| + |b.1| := abs_add_le _ _
          _ ≤ 1 + |b.1| := by linarith
          _ = |b.1| + 1 := add_comm _ _
      have hb2' : |b'.2| ≤ |b.2| + 1 := by
        calc |b'.2| = |(b'.2 - b.2) + b.2| := by ring_nf
          _ ≤ |b'.2 - b.2| + |b.2| := abs_add_le _ _
          _ ≤ 1 + |b.2| := by linarith
          _ = |b.2| + 1 := add_comm _ _
      rw [hdiff]
      have htri : |(a'.1 - a.1) * b'.2 + a.1 * (b'.2 - b.2) -
          (a'.2 - a.2) * b'.1 - a.2 * (b'.1 - b.1)| ≤
          |a'.1 - a.1| * |b'.2| + |a.1| * |b'.2 - b.2| +
          |a'.2 - a.2| * |b'.1| + |a.2| * |b'.1 - b.1| := by
        have ht1 := abs_sub ((a'.1 - a.1) * b'.2 + a.1 * (b'.2 - b.2) - (a'.2 - a.2) * b'.1)
          (a.2 * (b'.1 - b.1))
        have ht2 := abs_sub ((a'.1 - a.1) * b'.2 + a.1 * (b'.2 - b.2)) ((a'.2 - a.2) * b'.1)
        have ht3 := abs_add_le ((a'.1 - a.1) * b'.2) (a.1 * (b'.2 - b.2))
        simp only [abs_mul] at ht1 ht2 ht3
        linarith
      have h1 : |a'.1 - a.1| * |b'.2| ≤ δ * (|b.2| + 1) :=
        mul_le_mul ha1.le hb2' (abs_nonneg _) (by positivity)
      have h2 : |a.1| * |b'.2 - b.2| ≤ |a.1| * δ :=
        mul_le_mul_of_nonneg_left hb2.le (abs_nonneg _)
      have h3 : |a'.2 - a.2| * |b'.1| ≤ δ * (|b.1| + 1) :=
        mul_le_mul ha2.le hb1' (abs_nonneg _) (by positivity)
      have h4 : |a.2| * |b'.1 - b.1| ≤ |a.2| * δ :=
        mul_le_mul_of_nonneg_left hb1.le (abs_nonneg _)
      have hδnn : 0 ≤ δ := by positivity
      have hMle : |b.2| + 1 + |a.1| + (|b.1| + 1) + |a.2| ≤ 2 * M := by
        dsimp only [M]; linarith [abs_nonneg a.1, abs_nonneg a.2, abs_nonneg b.1, abs_nonneg b.2]
      nlinarith
    have hhalf : 2 * δ * M ≤ |det2 a b| / 2 := by
      have : 4 * M * δ ≤ |det2 a b| := by
        calc 4 * M * δ ≤ 4 * M * (|det2 a b| / (4 * M)) :=
              mul_le_mul_of_nonneg_left hδ2 (by positivity)
          _ = |det2 a b| := mul_div_cancel₀ _ (by positivity)
      linarith
    intro h0
    rw [h0, zero_sub, abs_neg] at hbound
    have hpos : 0 < |det2 a b| := abs_pos.mpr hdet
    linarith
  · refine ⟨min 1 ((a.1 * b.1 + a.2 * b.2) / (4 * M)), lt_min zero_lt_one (by positivity), ?_⟩
    intro a' b' ha1 ha2 hb1 hb2
    right
    set δ := min 1 ((a.1 * b.1 + a.2 * b.2) / (4 * M))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ (a.1 * b.1 + a.2 * b.2) / (4 * M) := min_le_right _ _
    have hbound : |(a'.1 * b'.1 + a'.2 * b'.2) - (a.1 * b.1 + a.2 * b.2)| ≤ 2 * δ * M := by
      have hdiff : (a'.1 * b'.1 + a'.2 * b'.2) - (a.1 * b.1 + a.2 * b.2) =
          (a'.1 - a.1) * b'.1 + a.1 * (b'.1 - b.1) +
          (a'.2 - a.2) * b'.2 + a.2 * (b'.2 - b.2) := by ring
      have hb1' : |b'.1| ≤ |b.1| + 1 := by
        calc |b'.1| = |(b'.1 - b.1) + b.1| := by ring_nf
          _ ≤ |b'.1 - b.1| + |b.1| := abs_add_le _ _
          _ ≤ 1 + |b.1| := by linarith
          _ = |b.1| + 1 := add_comm _ _
      have hb2' : |b'.2| ≤ |b.2| + 1 := by
        calc |b'.2| = |(b'.2 - b.2) + b.2| := by ring_nf
          _ ≤ |b'.2 - b.2| + |b.2| := abs_add_le _ _
          _ ≤ 1 + |b.2| := by linarith
          _ = |b.2| + 1 := add_comm _ _
      rw [hdiff]
      have htri : |(a'.1 - a.1) * b'.1 + a.1 * (b'.1 - b.1) +
          (a'.2 - a.2) * b'.2 + a.2 * (b'.2 - b.2)| ≤
          |a'.1 - a.1| * |b'.1| + |a.1| * |b'.1 - b.1| +
          |a'.2 - a.2| * |b'.2| + |a.2| * |b'.2 - b.2| := by
        have ht1 := abs_add_le ((a'.1 - a.1) * b'.1 + a.1 * (b'.1 - b.1) + (a'.2 - a.2) * b'.2)
          (a.2 * (b'.2 - b.2))
        have ht2 := abs_add_le ((a'.1 - a.1) * b'.1 + a.1 * (b'.1 - b.1)) ((a'.2 - a.2) * b'.2)
        have ht3 := abs_add_le ((a'.1 - a.1) * b'.1) (a.1 * (b'.1 - b.1))
        simp only [abs_mul] at ht1 ht2 ht3
        linarith
      have h1 : |a'.1 - a.1| * |b'.1| ≤ δ * (|b.1| + 1) :=
        mul_le_mul ha1.le hb1' (abs_nonneg _) (by positivity)
      have h2 : |a.1| * |b'.1 - b.1| ≤ |a.1| * δ :=
        mul_le_mul_of_nonneg_left hb1.le (abs_nonneg _)
      have h3 : |a'.2 - a.2| * |b'.2| ≤ δ * (|b.2| + 1) :=
        mul_le_mul ha2.le hb2' (abs_nonneg _) (by positivity)
      have h4 : |a.2| * |b'.2 - b.2| ≤ |a.2| * δ :=
        mul_le_mul_of_nonneg_left hb2.le (abs_nonneg _)
      have hδnn : 0 ≤ δ := by positivity
      have hMle : |b.1| + 1 + |a.1| + (|b.2| + 1) + |a.2| ≤ 2 * M := by
        dsimp only [M]; linarith [abs_nonneg a.1, abs_nonneg a.2, abs_nonneg b.1, abs_nonneg b.2]
      nlinarith
    have hhalf : 2 * δ * M ≤ (a.1 * b.1 + a.2 * b.2) / 2 := by
      have : 4 * M * δ ≤ a.1 * b.1 + a.2 * b.2 := by
        calc 4 * M * δ ≤ 4 * M * ((a.1 * b.1 + a.2 * b.2) / (4 * M)) :=
              mul_le_mul_of_nonneg_left hδ2 (by positivity)
          _ = a.1 * b.1 + a.2 * b.2 := mul_div_cancel₀ _ (by positivity)
      linarith
    linarith [(abs_le.mp hbound).1]

/-- Coordinate-wise waypoint deviation bound from coordinate-wise step deviation. -/
private lemma waypoint_close_of_steps_close {n : ℕ} (s s' : StepList n)
    (π : Equiv.Perm (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ i : Fin n, |(s'.steps i).1 - (s.steps i).1| < δ ∧
      |(s'.steps i).2 - (s.steps i).2| < δ) (k : ℕ) :
    |(s'.waypoint π k).1 - (s.waypoint π k).1| ≤ (n : ℝ) * δ ∧
    |(s'.waypoint π k).2 - (s.waypoint π k).2| ≤ (n : ℝ) * δ := by
  have h1 : (s'.waypoint π k).1 - (s.waypoint π k).1 =
      ∑ i : Fin n with i.val < k, ((s'.steps (π i)).1 - (s.steps (π i)).1) := by
    simp only [waypoint, Prod.fst_sum, Finset.sum_sub_distrib]
  have h2 : (s'.waypoint π k).2 - (s.waypoint π k).2 =
      ∑ i : Fin n with i.val < k, ((s'.steps (π i)).2 - (s.steps (π i)).2) := by
    simp only [waypoint, Prod.snd_sum, Finset.sum_sub_distrib]
  have hcard : ((Finset.univ.filter fun i : Fin n => i.val < k).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  constructor
  · rw [h1]
    calc |∑ i : Fin n with i.val < k, ((s'.steps (π i)).1 - (s.steps (π i)).1)|
        ≤ ∑ i : Fin n with i.val < k, |(s'.steps (π i)).1 - (s.steps (π i)).1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n with _i.val < k, δ :=
          Finset.sum_le_sum fun i _ => (hclose (π i)).1.le
      _ = ((Finset.univ.filter fun i : Fin n => i.val < k).card : ℝ) * δ := by simp
      _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hcard hδ
  · rw [h2]
    calc |∑ i : Fin n with i.val < k, ((s'.steps (π i)).2 - (s.steps (π i)).2)|
        ≤ ∑ i : Fin n with i.val < k, |(s'.steps (π i)).2 - (s.steps (π i)).2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n with _i.val < k, δ :=
          Finset.sum_le_sum fun i _ => (hclose (π i)).2.le
      _ = ((Finset.univ.filter fun i : Fin n => i.val < k).card : ℝ) * δ := by simp
      _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hcard hδ

/-- **Openness of walk simplicity**: if `s.IsSimpleWalk π` (`n ≥ 3`), then there exists `δ > 0`
such that every `s' : StepList n` within `δ` of `s` in every coordinate also satisfies
`s'.IsSimpleWalk π`. -/
theorem exists_pos_isSimpleWalk_of_close {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (hsimp : s.IsSimpleWalk π) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s' : StepList n,
      (∀ i : Fin n, |(s'.steps i).1 - (s.steps i).1| < δ ∧
        |(s'.steps i).2 - (s.steps i).2| < δ) →
      s'.IsSimpleWalk π := by
  have hinter := (s.isSimpleWalk_iff_closedStepSeg_inter hn π).mp hsimp
  have : NeZero n := ⟨by omega⟩
  have hpair : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
      ∃ δ : ℝ, 0 < δ ∧ ∀ s' : StepList n,
        (∀ i : Fin n, |(s'.steps i).1 - (s.steps i).1| < δ ∧
          |(s'.steps i).2 - (s.steps i).2| < δ) →
        s'.closedStepSeg π p.val.1 ∩ s'.closedStepSeg π p.val.2 =
          if p.val.2.val = p.val.1.val + 1 then {s'.waypoint π p.val.2.val}
          else if p.val.1.val = 0 ∧ p.val.2.val + 1 = n then {0}
          else ∅ := by
    rintro ⟨⟨j, k⟩, hjk⟩
    have hp := hinter j k hjk
    dsimp only
    split_ifs with hadj hwrap
    · -- Consecutive pair `k = j + 1`.
      have hkj : k = finRotate n j := by
        apply Fin.ext
        rw [finRotate_apply, Fin.val_add, Fin.val_one',
          Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : j.val + 1 < n)]
        exact hadj
      have hnopp : ∀ c : ℝ, 0 < c → s.steps (π k) ≠ (-c) • s.steps (π j) := by
        intro c hc heq
        exact s.not_isSimpleWalk_of_opposite_adj π j hc (hkj ▸ heq) hsimp
      have hcond := det2_ne_zero_or_dot_pos (s.nonzero (π j)) (s.nonzero (π k)) hnopp
      obtain ⟨δ, hδ, hδ_prop⟩ := exists_pos_det2_or_dot_of_close hcond
      refine ⟨δ, hδ, fun s' hclose => ?_⟩
      have hcond' := hδ_prop (s'.steps (π j)) (s'.steps (π k))
        (hclose (π j)).1 (hclose (π j)).2 (hclose (π k)).1 (hclose (π k)).2
      have hseg1 : s'.closedStepSeg π j =
          closedSeg (s'.waypoint π k.val - s'.steps (π j)) (s'.waypoint π k.val) := by
        unfold closedStepSeg
        rw [hadj, s'.waypoint_succ π j, add_sub_cancel_right]
      have hseg2 : s'.closedStepSeg π k =
          closedSeg (s'.waypoint π k.val) (s'.waypoint π k.val + s'.steps (π k)) := by
        unfold closedStepSeg
        rw [s'.waypoint_succ π k]
      rw [hseg1, hseg2]
      exact closedSeg_inter_adj_eq_singleton hcond'
    · -- Wrap-around pair `j = 0`, `k = n - 1`.
      have hjk_rot : j = finRotate n k := by
        apply Fin.ext
        rw [finRotate_apply, Fin.val_add, Fin.val_one',
          Nat.mod_eq_of_lt (by omega : 1 < n), hwrap.2, Nat.mod_self, hwrap.1]
      have hnopp : ∀ c : ℝ, 0 < c → s.steps (π j) ≠ (-c) • s.steps (π k) := by
        intro c hc heq
        exact s.not_isSimpleWalk_of_opposite_adj π k hc (hjk_rot ▸ heq) hsimp
      have hcond := det2_ne_zero_or_dot_pos (s.nonzero (π k)) (s.nonzero (π j)) hnopp
      obtain ⟨δ, hδ, hδ_prop⟩ := exists_pos_det2_or_dot_of_close hcond
      refine ⟨δ, hδ, fun s' hclose => ?_⟩
      have hcond' := hδ_prop (s'.steps (π k)) (s'.steps (π j))
        (hclose (π k)).1 (hclose (π k)).2 (hclose (π j)).1 (hclose (π j)).2
      have hseg_k : s'.closedStepSeg π k = closedSeg (0 - s'.steps (π k)) 0 := by
        unfold closedStepSeg
        have hsucc := s'.waypoint_succ π k
        rw [hwrap.2, s'.waypoint_self] at hsucc
        have hw : s'.waypoint π k.val = 0 - s'.steps (π k) := by
          rw [zero_sub]; exact eq_neg_of_add_eq_zero_left hsucc.symm
        rw [hwrap.2, s'.waypoint_self, hw]
      have hseg_j : s'.closedStepSeg π j = closedSeg 0 (0 + s'.steps (π j)) := by
        unfold closedStepSeg
        rw [hwrap.1, s'.waypoint_zero]
        have h1 : s'.waypoint π (0 + 1) = 0 + s'.steps (π j) := by
          have := s'.waypoint_succ π j
          rw [hwrap.1, s'.waypoint_zero] at this
          exact this
        rw [h1]
      rw [Set.inter_comm, hseg_k, hseg_j]
      exact closedSeg_inter_adj_eq_singleton hcond'
    · -- Non-adjacent pair: disjoint compact segments have strictly positive L¹ separation.
      simp only [hadj, ↓reduceIte, hwrap] at hp
      let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      let F : ℝ × ℝ → ℝ := fun q =>
        |((s.waypoint π j.val).1 + q.1 * (s.steps (π j)).1) -
          ((s.waypoint π k.val).1 + q.2 * (s.steps (π k)).1)| +
        |((s.waypoint π j.val).2 + q.1 * (s.steps (π j)).2) -
          ((s.waypoint π k.val).2 + q.2 * (s.steps (π k)).2)|
      have hKcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hKne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
      have hFcont : ContinuousOn F K := by fun_prop
      obtain ⟨q₀, hq₀K, hq₀min⟩ := hKcomp.exists_isMinOn hKne hFcont
      have hFpos : 0 < F q₀ := by
        by_contra hle
        push Not at hle
        have ha1 : 0 ≤ |((s.waypoint π j.val).1 + q₀.1 * (s.steps (π j)).1) -
            ((s.waypoint π k.val).1 + q₀.2 * (s.steps (π k)).1)| := abs_nonneg _
        have ha2 : 0 ≤ |((s.waypoint π j.val).2 + q₀.1 * (s.steps (π j)).2) -
            ((s.waypoint π k.val).2 + q₀.2 * (s.steps (π k)).2)| := abs_nonneg _
        have h1 : (s.waypoint π j.val).1 + q₀.1 * (s.steps (π j)).1 =
            (s.waypoint π k.val).1 + q₀.2 * (s.steps (π k)).1 :=
          sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
        have h2 : (s.waypoint π j.val).2 + q₀.1 * (s.steps (π j)).2 =
            (s.waypoint π k.val).2 + q₀.2 * (s.steps (π k)).2 :=
          sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
        have heq : s.waypoint π j.val + q₀.1 • s.steps (π j) =
            s.waypoint π k.val + q₀.2 • s.steps (π k) := Prod.ext h1 h2
        have hmem_j : s.waypoint π j.val + q₀.1 • s.steps (π j) ∈ s.closedStepSeg π j :=
          ⟨q₀.1, hq₀K.1, by rw [s.waypoint_succ_sub π j]⟩
        have hmem_k : s.waypoint π j.val + q₀.1 • s.steps (π j) ∈ s.closedStepSeg π k :=
          ⟨q₀.2, hq₀K.2, by dsimp only; rw [s.waypoint_succ_sub π k, ← heq]⟩
        have hmem : s.waypoint π j.val + q₀.1 • s.steps (π j) ∈ (∅ : Set Plane) :=
          hp ▸ ⟨hmem_j, hmem_k⟩
        exact hmem
      let δ : ℝ := F q₀ / (5 * ((n : ℝ) + 1))
      have hδpos : 0 < δ := by positivity
      refine ⟨δ, hδpos, fun s' hclose => ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨t, ht, hxt⟩, ⟨u, hu, hxu⟩⟩
      rw [s'.waypoint_succ_sub π j] at hxt
      rw [s'.waypoint_succ_sub π k] at hxu
      have heq : s'.waypoint π j.val + t • s'.steps (π j) =
          s'.waypoint π k.val + u • s'.steps (π k) := hxt.trans hxu.symm
      have hwj := waypoint_close_of_steps_close s s' π hδpos.le hclose j.val
      have hwk := waypoint_close_of_steps_close s s' π hδpos.le hclose k.val
      have hmin : F q₀ ≤ F (t, u) := hq₀min ⟨ht, hu⟩
      have h1 : |((s.waypoint π j.val).1 + t * (s.steps (π j)).1) -
          ((s.waypoint π k.val).1 + u * (s.steps (π k)).1)| ≤ 2 * ((n : ℝ) + 1) * δ := by
        have hzero : ((s'.waypoint π j.val).1 + t * (s'.steps (π j)).1) -
            ((s'.waypoint π k.val).1 + u * (s'.steps (π k)).1) = 0 := by
          have := congrArg Prod.fst heq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
          linarith
        have hrew : ((s.waypoint π j.val).1 + t * (s.steps (π j)).1) -
            ((s.waypoint π k.val).1 + u * (s.steps (π k)).1) =
            -((s'.waypoint π j.val).1 - (s.waypoint π j.val).1) -
            t * ((s'.steps (π j)).1 - (s.steps (π j)).1) +
            ((s'.waypoint π k.val).1 - (s.waypoint π k.val).1) +
            u * ((s'.steps (π k)).1 - (s.steps (π k)).1) := by linarith
        rw [hrew]
        have htri : |-((s'.waypoint π j.val).1 - (s.waypoint π j.val).1) -
            t * ((s'.steps (π j)).1 - (s.steps (π j)).1) +
            ((s'.waypoint π k.val).1 - (s.waypoint π k.val).1) +
            u * ((s'.steps (π k)).1 - (s.steps (π k)).1)| ≤
            |(s'.waypoint π j.val).1 - (s.waypoint π j.val).1| +
            |t| * |(s'.steps (π j)).1 - (s.steps (π j)).1| +
            |(s'.waypoint π k.val).1 - (s.waypoint π k.val).1| +
            |u| * |(s'.steps (π k)).1 - (s.steps (π k)).1| := by
          calc |-((s'.waypoint π j.val).1 - (s.waypoint π j.val).1) -
                t * ((s'.steps (π j)).1 - (s.steps (π j)).1) +
                ((s'.waypoint π k.val).1 - (s.waypoint π k.val).1) +
                u * ((s'.steps (π k)).1 - (s.steps (π k)).1)|
              ≤ |-((s'.waypoint π j.val).1 - (s.waypoint π j.val).1) -
                  t * ((s'.steps (π j)).1 - (s.steps (π j)).1) +
                  ((s'.waypoint π k.val).1 - (s.waypoint π k.val).1)| +
                |u * ((s'.steps (π k)).1 - (s.steps (π k)).1)| := abs_add_le _ _
            _ ≤ |-((s'.waypoint π j.val).1 - (s.waypoint π j.val).1) -
                  t * ((s'.steps (π j)).1 - (s.steps (π j)).1)| +
                |(s'.waypoint π k.val).1 - (s.waypoint π k.val).1| +
                |u * ((s'.steps (π k)).1 - (s.steps (π k)).1)| := by
                linarith [abs_add_le (-((s'.waypoint π j.val).1 - (s.waypoint π j.val).1) -
                  t * ((s'.steps (π j)).1 - (s.steps (π j)).1))
                  ((s'.waypoint π k.val).1 - (s.waypoint π k.val).1)]
            _ ≤ |-((s'.waypoint π j.val).1 - (s.waypoint π j.val).1)| +
                |t * ((s'.steps (π j)).1 - (s.steps (π j)).1)| +
                |(s'.waypoint π k.val).1 - (s.waypoint π k.val).1| +
                |u * ((s'.steps (π k)).1 - (s.steps (π k)).1)| := by
                linarith [abs_sub (-((s'.waypoint π j.val).1 - (s.waypoint π j.val).1))
                  (t * ((s'.steps (π j)).1 - (s.steps (π j)).1))]
            _ = _ := by simp only [abs_neg, abs_mul]
        have ht1 : |t| * |(s'.steps (π j)).1 - (s.steps (π j)).1| ≤ δ := by
          rw [abs_of_nonneg ht.1]
          nlinarith [abs_nonneg ((s'.steps (π j)).1 - (s.steps (π j)).1), (hclose (π j)).1, ht.1,
            ht.2]
        have hu1 : |u| * |(s'.steps (π k)).1 - (s.steps (π k)).1| ≤ δ := by
          rw [abs_of_nonneg hu.1]
          nlinarith [abs_nonneg ((s'.steps (π k)).1 - (s.steps (π k)).1), (hclose (π k)).1, hu.1,
            hu.2]
        linarith [hwj.1, hwk.1]
      have h2 : |((s.waypoint π j.val).2 + t * (s.steps (π j)).2) -
          ((s.waypoint π k.val).2 + u * (s.steps (π k)).2)| ≤ 2 * ((n : ℝ) + 1) * δ := by
        have hzero : ((s'.waypoint π j.val).2 + t * (s'.steps (π j)).2) -
            ((s'.waypoint π k.val).2 + u * (s'.steps (π k)).2) = 0 := by
          have := congrArg Prod.snd heq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
          linarith
        have hrew : ((s.waypoint π j.val).2 + t * (s.steps (π j)).2) -
            ((s.waypoint π k.val).2 + u * (s.steps (π k)).2) =
            -((s'.waypoint π j.val).2 - (s.waypoint π j.val).2) -
            t * ((s'.steps (π j)).2 - (s.steps (π j)).2) +
            ((s'.waypoint π k.val).2 - (s.waypoint π k.val).2) +
            u * ((s'.steps (π k)).2 - (s.steps (π k)).2) := by linarith
        rw [hrew]
        have htri : |-((s'.waypoint π j.val).2 - (s.waypoint π j.val).2) -
            t * ((s'.steps (π j)).2 - (s.steps (π j)).2) +
            ((s'.waypoint π k.val).2 - (s.waypoint π k.val).2) +
            u * ((s'.steps (π k)).2 - (s.steps (π k)).2)| ≤
            |(s'.waypoint π j.val).2 - (s.waypoint π j.val).2| +
            |t| * |(s'.steps (π j)).2 - (s.steps (π j)).2| +
            |(s'.waypoint π k.val).2 - (s.waypoint π k.val).2| +
            |u| * |(s'.steps (π k)).2 - (s.steps (π k)).2| := by
          have ht1 := abs_add_le (-((s'.waypoint π j.val).2 - (s.waypoint π j.val).2) -
              t * ((s'.steps (π j)).2 - (s.steps (π j)).2) +
              ((s'.waypoint π k.val).2 - (s.waypoint π k.val).2))
            (u * ((s'.steps (π k)).2 - (s.steps (π k)).2))
          have ht2 := abs_add_le (-((s'.waypoint π j.val).2 - (s.waypoint π j.val).2) -
              t * ((s'.steps (π j)).2 - (s.steps (π j)).2))
            ((s'.waypoint π k.val).2 - (s.waypoint π k.val).2)
          have ht3 := abs_sub (-((s'.waypoint π j.val).2 - (s.waypoint π j.val).2))
            (t * ((s'.steps (π j)).2 - (s.steps (π j)).2))
          simp only [abs_neg, abs_mul] at ht1 ht2 ht3
          linarith
        have ht2 : |t| * |(s'.steps (π j)).2 - (s.steps (π j)).2| ≤ δ := by
          rw [abs_of_nonneg ht.1]
          nlinarith [abs_nonneg ((s'.steps (π j)).2 - (s.steps (π j)).2), (hclose (π j)).2, ht.1,
            ht.2]
        have hu2 : |u| * |(s'.steps (π k)).2 - (s.steps (π k)).2| ≤ δ := by
          rw [abs_of_nonneg hu.1]
          nlinarith [abs_nonneg ((s'.steps (π k)).2 - (s.steps (π k)).2), (hclose (π k)).2, hu.1,
            hu.2]
        linarith [hwj.2, hwk.2]
      have hFtu : F (t, u) ≤ 4 * ((n : ℝ) + 1) * δ := by
        dsimp only [F]; linarith
      have h4 : 4 * ((n : ℝ) + 1) * δ = 4 / 5 * F q₀ := by
        dsimp only [δ]
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1]
      linarith
  choose δf hδf_pos hδf_prop using hpair
  let S : Finset {p : Fin n × Fin n // p.1 < p.2} := Finset.univ
  have hSne : S.Nonempty :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), show (0 : ℕ) < 1 by omega⟩, Finset.mem_univ _⟩
  refine ⟨S.inf' hSne δf, (Finset.lt_inf'_iff hSne).mpr fun p _ => hδf_pos p, fun s' hclose => ?_⟩
  rw [s'.isSimpleWalk_iff_closedStepSeg_inter hn π]
  intro j k hjk
  let p : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j, k), hjk⟩
  have hle : S.inf' hSne δf ≤ δf p := Finset.inf'_le δf (Finset.mem_univ p)
  exact hδf_prop p s' fun i =>
    ⟨lt_of_lt_of_le (hclose i).1 hle, lt_of_lt_of_le (hclose i).2 hle⟩

/-- **Lower semicontinuity of `treatProb`**: for every `s : StepList n` (`n ≥ 3`), there exists
`δ > 0` such that `s.treatProb ≤ s'.treatProb` for every `s' : StepList n` within `δ` of `s`
in every coordinate. -/
theorem exists_pos_treatProb_le_of_close {n : ℕ} (hn : 3 ≤ n) (s : StepList n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s' : StepList n,
      (∀ i : Fin n, |(s'.steps i).1 - (s.steps i).1| < δ ∧
        |(s'.steps i).2 - (s.steps i).2| < δ) →
      s.treatProb ≤ s'.treatProb := by
  classical
  let T : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => s.IsSimpleWalk π
  by_cases hT : T.Nonempty
  · have hex : ∀ π : {π : Equiv.Perm (Fin n) // π ∈ T}, ∃ δ : ℝ, 0 < δ ∧
        ∀ s' : StepList n,
          (∀ i : Fin n, |(s'.steps i).1 - (s.steps i).1| < δ ∧
            |(s'.steps i).2 - (s.steps i).2| < δ) →
          s'.IsSimpleWalk π.val := fun π =>
      s.exists_pos_isSimpleWalk_of_close hn π.val (Finset.mem_filter.mp π.property).2
    choose δf hδf_pos hδf_prop using hex
    let U : Finset {π : Equiv.Perm (Fin n) // π ∈ T} := Finset.univ
    obtain ⟨π₀, hπ₀⟩ := hT
    have hUne : U.Nonempty := ⟨⟨π₀, hπ₀⟩, Finset.mem_univ _⟩
    refine ⟨U.inf' hUne δf, (Finset.lt_inf'_iff hUne).mpr fun π _ => hδf_pos π,
      fun s' hclose => ?_⟩
    unfold treatProb
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcard : Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} ≤
        Nat.card {π : Equiv.Perm (Fin n) // s'.IsSimpleWalk π} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      apply Finset.card_le_card
      intro π hπ
      have hπT : π ∈ T := hπ
      have hle : U.inf' hUne δf ≤ δf ⟨π, hπT⟩ := Finset.inf'_le δf (Finset.mem_univ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδf_prop ⟨π, hπT⟩ s' fun i =>
        ⟨lt_of_lt_of_le (hclose i).1 hle, lt_of_lt_of_le (hclose i).2 hle⟩⟩
    exact_mod_cast hcard
  · refine ⟨1, zero_lt_one, fun s' _ => ?_⟩
    have hzero : s.treatProb = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty] at hT
      unfold treatProb
      have hcard : Nat.card {π : Equiv.Perm (Fin n) // s.IsSimpleWalk π} = 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        change T.card = 0
        rw [hT, Finset.card_empty]
      rw [hcard, Nat.cast_zero, zero_div]
    rw [hzero]
    exact s'.treatProb_nonneg

/-! ### Closed Tukey depth `≤ 2` and perturbation to normalized open depth `2` -/

/-- A step list `s` has *closed Tukey depth at most `2`* if some closed half-plane through the
origin contains at least `n - 2` steps while strictly excluding at least one step (`ℓ(s_a) > 0`
and `ℓ(s_j) ≤ 0` for all `j ∉ {a, b}`). -/
def HasClosedDepthTwo {n : ℕ} (s : StepList n) : Prop :=
  ∃ (a b : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ),
    0 < ℓ (s.steps a) ∧ ∀ j : Fin n, j ≠ a → j ≠ b → ℓ (s.steps j) ≤ 0

lemma HasClosedHalfPlane.hasClosedDepthTwo {n : ℕ} {s : StepList n} (h : s.HasClosedHalfPlane) :
    s.HasClosedDepthTwo :=
  let ⟨a, ℓ, ha, hj⟩ := h
  ⟨a, a, ℓ, ha, fun j hja _ => hj j hja⟩

lemma hasClosedDepthTwo_relabel {n : ℕ} (s : StepList n) (σ : Equiv.Perm (Fin n)) :
    (s.relabel σ).HasClosedDepthTwo ↔ s.HasClosedDepthTwo := by
  constructor
  · rintro ⟨a, b, ℓ, ha, hj⟩
    refine ⟨σ a, σ b, ℓ, ha, fun j hja hjb => ?_⟩
    have h1 : σ⁻¹ j ≠ a := fun h => hja (by rw [← h]; simp)
    have h2 : σ⁻¹ j ≠ b := fun h => hjb (by rw [← h]; simp)
    simpa [relabel] using hj (σ⁻¹ j) h1 h2
  · rintro ⟨a, b, ℓ, ha, hj⟩
    refine ⟨σ⁻¹ a, σ⁻¹ b, ℓ, by simpa [relabel] using ha, fun j hja hjb => ?_⟩
    have h1 : σ j ≠ a := fun h => hja (by rw [← h]; simp)
    have h2 : σ j ≠ b := fun h => hjb (by rw [← h]; simp)
    exact hj (σ j) h1 h2

lemma hasClosedDepthTwo_mapLinear {n : ℕ} (s : StepList n) (A : Plane ≃ₗ[ℝ] Plane) :
    (s.mapLinear A).HasClosedDepthTwo ↔ s.HasClosedDepthTwo := by
  constructor
  · rintro ⟨a, b, ℓ, ha, hj⟩
    exact ⟨a, b, ℓ.comp A.toLinearMap, ha, hj⟩
  · rintro ⟨a, b, ℓ, ha, hj⟩
    refine ⟨a, b, ℓ.comp A.symm.toLinearMap, ?_, ?_⟩
    · simpa [mapLinear] using ha
    · intro j hja hjb; simpa [mapLinear] using hj j hja hjb

/-- Every linear functional on `Plane = ℝ × ℝ` expands in the standard basis. -/
private lemma linearMap_plane_apply (ℓ : Plane →ₗ[ℝ] ℝ) (x : Plane) :
    ℓ x = x.1 * ℓ (1, 0) + x.2 * ℓ (0, 1) := by
  have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Perturb a closed depth-2 step list (with `0 < ℓ(s_0)`, `0 < ℓ(s_1)`, and `ℓ(s_{r+2}) ≤ 0`)
within any `δ > 0` to a strict open depth-2 step list whose first two steps are linearly
independent (`det2 (s'.steps 0) (s'.steps 1) ≠ 0`). -/
private lemma exists_perturb_openDepthTwo {m : ℕ} (hm : 2 ≤ m) (s : StepList (m + 2))
    (ℓ : Plane →ₗ[ℝ] ℝ) (h0 : 0 < ℓ (s.steps 0)) (h1 : 0 < ℓ (s.steps 1))
    (hdown : ∀ r : Fin m, ℓ (s.steps r.succ.succ) ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s' : StepList (m + 2),
      (∀ i : Fin (m + 2), |(s'.steps i).1 - (s.steps i).1| < δ ∧
        |(s'.steps i).2 - (s.steps i).2| < δ) ∧
      0 < ℓ (s'.steps 0) ∧ 0 < ℓ (s'.steps 1) ∧
      (∀ r : Fin m, ℓ (s'.steps r.succ.succ) < 0) ∧
      det2 (s'.steps 0) (s'.steps 1) ≠ 0 := by
  let w : Plane := s.steps 0 + s.steps 1
  have hℓw : 0 < ℓ w := by rw [map_add]; linarith
  let p : Plane := (-ℓ (0, 1), ℓ (1, 0))
  have hℓp : ℓ p = 0 := by
    rw [linearMap_plane_apply]; dsimp only [p]; ring
  have hdet_pw : det2 p w = -ℓ w := by
    rw [linearMap_plane_apply]; dsimp only [det2, p]; ring
  let ε : ℝ := δ / (2 * ((m : ℝ) + 1) * (|w.1| + |w.2| + 1))
  have hε : 0 < ε := by positivity
  let η : ℝ := if det2 (s.steps 0) (s.steps 1) = 0 then
    δ / (2 * (|p.1| + |p.2| + 1)) else 0
  have hη_nn : 0 ≤ η := by
    dsimp only [η]; split_ifs <;> positivity
  let c : ℝ := (m : ℝ) * ε / 2
  let f : Fin (m + 2) → Plane :=
    Fin.cases (s.steps 0 + c • w + η • p)
      (Fin.cases (s.steps 1 + c • w - η • p)
        (fun r : Fin m => s.steps r.succ.succ - ε • w))
  have hf0 : f 0 = s.steps 0 + c • w + η • p := rfl
  have hf1 : f 1 = s.steps 1 + c • w - η • p := rfl
  have hf1' : f (Fin.succ 0) = s.steps 1 + c • w - η • p := rfl
  have hfr : ∀ r : Fin m, f r.succ.succ = s.steps r.succ.succ - ε • w := fun _ => rfl
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hℓ0 : 0 < ℓ (f 0) := by
    rw [hf0, map_add, map_add, map_smul, map_smul, hℓp, smul_zero, add_zero, smul_eq_mul]
    linarith [mul_pos hc_pos hℓw]
  have hℓ1 : 0 < ℓ (f 1) := by
    rw [hf1, map_sub, map_add, map_smul, map_smul, hℓp, smul_zero, sub_zero, smul_eq_mul]
    linarith [mul_pos hc_pos hℓw]
  have hℓr : ∀ r : Fin m, ℓ (f r.succ.succ) < 0 := fun r => by
    rw [hfr, map_sub, map_smul, smul_eq_mul]
    linarith [hdown r, mul_pos hε hℓw]
  have hnz : ∀ i : Fin (m + 2), f i ≠ 0 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun r => ?_)
    · intro h; rw [h, map_zero] at hℓ0; exact lt_irrefl 0 hℓ0
    · intro h; change f 1 = 0 at h; rw [h, map_zero] at hℓ1; exact lt_irrefl 0 hℓ1
    · intro h; have hr := hℓr r; rw [h, map_zero] at hr; exact lt_irrefl 0 hr
  have hsum : ∑ i : Fin (m + 2), f i = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [hf0, hf1', hfr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hs0 := s.sum_eq_zero
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs0
    have h1eq : s.steps (Fin.succ 0) = s.steps 1 := rfl
    rw [h1eq] at hs0
    ext
    · have h0x := congrArg Prod.fst hs0
      simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero,
        Prod.fst_sum] at h0x ⊢
      change (s.steps 0).1 + c * w.1 + η * p.1 +
        ((s.steps 1).1 + c * w.1 - η * p.1 +
        ((∑ r : Fin m, (s.steps r.succ.succ).1) - (m : ℝ) * (ε * w.1))) = 0
      dsimp only [c]; linarith
    · have h0y := congrArg Prod.snd hs0
      simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero,
        Prod.snd_sum] at h0y ⊢
      change (s.steps 0).2 + c * w.2 + η * p.2 +
        ((s.steps 1).2 + c * w.2 - η * p.2 +
        ((∑ r : Fin m, (s.steps r.succ.succ).2) - (m : ℝ) * (ε * w.2))) = 0
      dsimp only [c]; linarith
  let s' : StepList (m + 2) := ⟨f, hnz, hsum⟩
  have hcw1 : |c * w.1| < δ / 2 := by
    rw [abs_mul, abs_of_pos (by dsimp only [c]; positivity)]
    have h1 : c * |w.1| < ((m : ℝ) + 1) * ε * (|w.1| + |w.2| + 1) := by
      have hlt1 : c < ((m : ℝ) + 1) * ε := by dsimp only [c]; nlinarith
      have hlt2 : |w.1| < |w.1| + |w.2| + 1 := by linarith [abs_nonneg w.2]
      have hnn1 : 0 ≤ c := by dsimp only [c]; positivity
      have hnn2 : 0 ≤ |w.1| := abs_nonneg _
      nlinarith
    have h2 : ((m : ℝ) + 1) * ε * (|w.1| + |w.2| + 1) = δ / 2 := by
      dsimp only [ε]
      have hden1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hden2 : |w.1| + |w.2| + 1 ≠ 0 := by positivity
      field_simp [hden1, hden2]
    linarith
  have hcw2 : |c * w.2| < δ / 2 := by
    rw [abs_mul, abs_of_pos (by dsimp only [c]; positivity)]
    have h1 : c * |w.2| < ((m : ℝ) + 1) * ε * (|w.1| + |w.2| + 1) := by
      have hlt1 : c < ((m : ℝ) + 1) * ε := by dsimp only [c]; nlinarith
      have hlt2 : |w.2| < |w.1| + |w.2| + 1 := by linarith [abs_nonneg w.1]
      have hnn1 : 0 ≤ c := by dsimp only [c]; positivity
      have hnn2 : 0 ≤ |w.2| := abs_nonneg _
      nlinarith
    have h2 : ((m : ℝ) + 1) * ε * (|w.1| + |w.2| + 1) = δ / 2 := by
      dsimp only [ε]
      have hden1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hden2 : |w.1| + |w.2| + 1 ≠ 0 := by positivity
      field_simp [hden1, hden2]
    linarith
  have hηp1 : |η * p.1| < δ / 2 := by
    dsimp only [η]
    split_ifs
    · rw [abs_mul, abs_of_pos (by positivity)]
      have hlt : |p.1| < |p.1| + |p.2| + 1 := by linarith [abs_nonneg p.2]
      have hpos : 0 < δ / (2 * (|p.1| + |p.2| + 1)) := by positivity
      calc δ / (2 * (|p.1| + |p.2| + 1)) * |p.1|
          < δ / (2 * (|p.1| + |p.2| + 1)) * (|p.1| + |p.2| + 1) :=
            mul_lt_mul_of_pos_left hlt hpos
        _ = δ / 2 := by
            have hden : |p.1| + |p.2| + 1 ≠ 0 := by positivity
            field_simp [hden]
    · simp; linarith
  have hηp2 : |η * p.2| < δ / 2 := by
    dsimp only [η]
    split_ifs
    · rw [abs_mul, abs_of_pos (by positivity)]
      have hlt : |p.2| < |p.1| + |p.2| + 1 := by linarith [abs_nonneg p.1]
      have hpos : 0 < δ / (2 * (|p.1| + |p.2| + 1)) := by positivity
      calc δ / (2 * (|p.1| + |p.2| + 1)) * |p.2|
          < δ / (2 * (|p.1| + |p.2| + 1)) * (|p.1| + |p.2| + 1) :=
            mul_lt_mul_of_pos_left hlt hpos
        _ = δ / 2 := by
            have hden : |p.1| + |p.2| + 1 ≠ 0 := by positivity
            field_simp [hden]
    · simp; linarith
  have hεw1 : |ε * w.1| < δ := by
    have h1 : ε ≤ c := by
      dsimp only [c]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hle : |ε * w.1| ≤ |c * w.1| := by
      rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    linarith
  have hεw2 : |ε * w.2| < δ := by
    have h1 : ε ≤ c := by
      dsimp only [c]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hle : |ε * w.2| ≤ |c * w.2| := by
      rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    linarith
  have hclose : ∀ i : Fin (m + 2), |(s'.steps i).1 - (s.steps i).1| < δ ∧
      |(s'.steps i).2 - (s.steps i).2| < δ := by
    refine Fin.cases ?_ (Fin.cases ?_ fun r => ?_)
    · change |(s.steps 0 + c • w + η • p).1 - (s.steps 0).1| < δ ∧
        |(s.steps 0 + c • w + η • p).2 - (s.steps 0).2| < δ
      constructor
      · have : (s.steps 0 + c • w + η • p).1 - (s.steps 0).1 = c * w.1 + η * p.1 := by
          simp; ring
        rw [this]
        linarith [abs_add_le (c * w.1) (η * p.1)]
      · have : (s.steps 0 + c • w + η • p).2 - (s.steps 0).2 = c * w.2 + η * p.2 := by
          simp; ring
        rw [this]
        linarith [abs_add_le (c * w.2) (η * p.2)]
    · change |(s.steps 1 + c • w - η • p).1 - (s.steps 1).1| < δ ∧
        |(s.steps 1 + c • w - η • p).2 - (s.steps 1).2| < δ
      constructor
      · have : (s.steps 1 + c • w - η • p).1 - (s.steps 1).1 = c * w.1 - η * p.1 := by
          simp; ring
        rw [this]
        linarith [abs_sub (c * w.1) (η * p.1)]
      · have : (s.steps 1 + c • w - η • p).2 - (s.steps 1).2 = c * w.2 - η * p.2 := by
          simp; ring
        rw [this]
        linarith [abs_sub (c * w.2) (η * p.2)]
    · change |(s.steps r.succ.succ - ε • w).1 - (s.steps r.succ.succ).1| < δ ∧
        |(s.steps r.succ.succ - ε • w).2 - (s.steps r.succ.succ).2| < δ
      constructor
      · have : (s.steps r.succ.succ - ε • w).1 - (s.steps r.succ.succ).1 = -(ε * w.1) := by
          simp
        rw [this, abs_neg]; exact hεw1
      · have : (s.steps r.succ.succ - ε • w).2 - (s.steps r.succ.succ).2 = -(ε * w.2) := by
          simp
        rw [this, abs_neg]; exact hεw2
  have hdet_ne : det2 (s'.steps 0) (s'.steps 1) ≠ 0 := by
    have hdet_eq : det2 (s'.steps 0) (s'.steps 1) =
        (1 + 2 * c) * (det2 (s.steps 0) (s.steps 1) - η * ℓ w) := by
      change det2 (s.steps 0 + c • w + η • p) (s.steps 1 + c • w - η • p) = _
      rw [linearMap_plane_apply ℓ w]
      simp only [det2, w, p, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hdet_eq]
    have h1c : 0 < 1 + 2 * c := by dsimp only [c]; positivity
    apply mul_ne_zero h1c.ne'
    dsimp only [η]
    split_ifs with h0det
    · rw [h0det, zero_sub]
      have hpos : 0 < δ / (2 * (|p.1| + |p.2| + 1)) * ℓ w := by positivity
      linarith
    · simpa using h0det
  exact ⟨s', hclose, hℓ0, hℓ1, hℓr, hdet_ne⟩

/-- Normalize a strict open depth-2 step list with `det2 (s.steps 0) (s.steps 1) ≠ 0` via
`GL₂(ℝ)` (and an optional swap of steps `0, 1`) to a step list `s''` with the same `treatProb`
satisfying `s''.steps 0 = (α, 0)`, `s''.steps 1 = (0, β)` (`α > 0`, `β > 0`), and
`(s''.steps r.succ.succ).1 + (s''.steps r.succ.succ).2 < 0` for all `r : Fin m`. -/
private lemma exists_normalized_openDepthTwo {m : ℕ} (s : StepList (m + 2))
    (ℓ : Plane →ₗ[ℝ] ℝ) (h0 : 0 < ℓ (s.steps 0)) (h1 : 0 < ℓ (s.steps 1))
    (hdown : ∀ r : Fin m, ℓ (s.steps r.succ.succ) < 0)
    (hdet : det2 (s.steps 0) (s.steps 1) ≠ 0) :
    ∃ (α β : ℝ) (s'' : StepList (m + 2)),
      0 < α ∧ 0 < β ∧ s''.treatProb = s.treatProb ∧
      s''.steps 0 = (α, 0) ∧ s''.steps 1 = (0, β) ∧
      ∀ r : Fin m, (s''.steps r.succ.succ).1 + (s''.steps r.succ.succ).2 < 0 := by
  let α : ℝ := ℓ (s.steps 0)
  let β : ℝ := ℓ (s.steps 1)
  have hα : 0 < α := h0
  have hβ : 0 < β := h1
  have hdet' : det2 (α⁻¹ • s.steps 0) (β⁻¹ • s.steps 1) ≠ 0 := by
    rw [det2_smul_left, det2_smul_right]
    exact mul_ne_zero (inv_ne_zero hα.ne') (mul_ne_zero (inv_ne_zero hβ.ne') hdet)
  let A : Plane ≃ₗ[ℝ] Plane := linearEquivOfDet2 (α⁻¹ • s.steps 0) (β⁻¹ • s.steps 1) hdet'
  let s'' : StepList (m + 2) := s.mapLinear A.symm
  have hA0 : A (α, 0) = s.steps 0 := by
    change α • (α⁻¹ • s.steps 0) + (0 : ℝ) • (β⁻¹ • s.steps 1) = s.steps 0
    rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  have hA1 : A (0, β) = s.steps 1 := by
    change (0 : ℝ) • (α⁻¹ • s.steps 0) + β • (β⁻¹ • s.steps 1) = s.steps 1
    rw [zero_smul, zero_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
  have hℓA : ∀ p : Plane, ℓ (A p) = p.1 + p.2 := fun p => by
    change ℓ (p.1 • (α⁻¹ • s.steps 0) + p.2 • (β⁻¹ • s.steps 1)) = p.1 + p.2
    rw [map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    change p.1 * (α⁻¹ * α) + p.2 * (β⁻¹ * β) = p.1 + p.2
    rw [inv_mul_cancel₀ hα.ne', inv_mul_cancel₀ hβ.ne', mul_one, mul_one]
  refine ⟨α, β, s'', hα, hβ, s.treatProb_mapLinear A.symm, ?_, ?_, ?_⟩
  · change A.symm (s.steps 0) = (α, 0)
    rw [← hA0, LinearEquiv.symm_apply_apply]
  · change A.symm (s.steps 1) = (0, β)
    rw [← hA1, LinearEquiv.symm_apply_apply]
  · intro r
    rw [← hℓA (s''.steps r.succ.succ)]
    change ℓ (A (A.symm (s.steps r.succ.succ))) < 0
    rw [LinearEquiv.apply_symm_apply]
    exact hdown r

/-! ### Abstract 1D `H`-periodic model and per-vertex charging bound -/

/-- A continuous nonvanishing function on a preconnected real interval has constant strict sign. -/
private lemma const_sign_of_ne {g : ℝ → ℝ} {I : Set ℝ} (hg : ContinuousOn g I)
    (hI : IsPreconnected I) (hne : ∀ x ∈ I, g x ≠ 0) :
    (∀ x ∈ I, 0 < g x) ∨ (∀ x ∈ I, g x < 0) := by
  by_cases hpos : ∃ x ∈ I, 0 < g x
  · left
    obtain ⟨a, ha, hga⟩ := hpos
    intro b hb
    rcases lt_or_gt_of_ne (hne b hb) with hgb | hgb
    · exfalso
      obtain ⟨c, hcI, hgc⟩ := hI.intermediate_value hb ha hg ⟨hgb.le, hga.le⟩
      exact hne c hcI hgc
    · exact hgb
  · right
    push Not at hpos
    intro b hb
    exact lt_of_le_of_ne (hpos b hb) (hne b hb)

/-- Abstract 1D `(α + β)`-periodic continuous graph model of the downward chain in `(u, v)`
coordinates. -/
private structure PeriodicModel where
  α : ℝ
  β : ℝ
  hα : 0 < α
  hβ : 0 < β
  f : ℝ → ℝ
  hf_cont : Continuous f
  hf_per : ∀ w : ℝ, f (w + (α + β)) = f w

namespace PeriodicModel

private def H (M : PeriodicModel) : ℝ := M.α + M.β

private lemma hH (M : PeriodicModel) : 0 < M.H := add_pos M.hα M.hβ

private lemma f_add_H (M : PeriodicModel) (w : ℝ) : M.f (w + M.H) = M.f w := M.hf_per w

private lemma f_sub_H (M : PeriodicModel) (w : ℝ) : M.f (w - M.H) = M.f w := by
  rw [← M.f_add_H (w - M.H), sub_add_cancel]

/-- The V-shaped wedge `W⁻_u` for adjacent `u₀, u₁` walks (`01`). -/
private noncomputable def wedge01 (M : PeriodicModel) (u w : ℝ) : ℝ :=
  if w ≤ u + M.α then M.f u - M.β * (w - u) else M.f u + M.α * (w - (u + M.H))

/-- The Λ-shaped wedge `W⁺_u` for adjacent `u₁, u₀` walks (`10`). -/
private noncomputable def wedge10 (M : PeriodicModel) (u w : ℝ) : ℝ :=
  if w ≤ u + M.β then M.f u + M.α * (w - u) else M.f u - M.β * (w - (u + M.H))

private lemma continuous_wedge01 (M : PeriodicModel) (u : ℝ) : Continuous (M.wedge01 u) := by
  unfold wedge01
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro w hw
  rw [hw]; dsimp only [H]; ring

private lemma continuous_wedge10 (M : PeriodicModel) (u : ℝ) : Continuous (M.wedge10 u) := by
  unfold wedge10
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro w hw
  rw [hw]; dsimp only [H]; ring

/-- The line `H_u(w) = f(u) - β(w - u)` traced by step `u₀ = (α, 0)`. -/
private def lineH (M : PeriodicModel) (u w : ℝ) : ℝ := M.f u - M.β * (w - u)

/-- The line `V_u(w) = f(u) + α(w - (u + H))` traced by step `u₁ = (0, β)`. -/
private def lineV (M : PeriodicModel) (u w : ℝ) : ℝ := M.f u + M.α * (w - (u + M.H))

/-- The upper/unshifted downward arc `A₀(w) = f(w)`. -/
private def arc0 (M : PeriodicModel) (w : ℝ) : ℝ := M.f w

/-- The shifted downward arc `A₁(w) = f(w - α) - αβ`. -/
private def arc1 (M : PeriodicModel) (w : ℝ) : ℝ := M.f (w - M.α) - M.α * M.β

/-- Overlap interval endpoints `[L, R] = [max u_i (u_j + α), min (u_i + α) (u_j + H)]`. -/
private noncomputable def L (M : PeriodicModel) (u_i u_j : ℝ) : ℝ := max u_i (u_j + M.α)
private noncomputable def R (M : PeriodicModel) (u_i u_j : ℝ) : ℝ := min (u_i + M.α) (u_j + M.H)

private lemma L_lt_R (M : PeriodicModel) {u_i u_j : ℝ}
    (hpos : 0 < u_i - u_j) (hlt : u_i - u_j < M.H) :
    M.L u_i u_j < M.R u_i u_j := by
  unfold L R H at *
  exact max_lt (lt_min (by linarith [M.hα]) (by linarith))
    (lt_min (by linarith) (by linarith [M.hβ]))

/-- The four adjacent walk types at coordinate `u`. -/
private def Is01Pos (M : PeriodicModel) (u : ℝ) : Prop :=
  ∀ w ∈ Set.Ioo u (u + M.H), M.wedge01 u w < M.f w

private def Is01Neg (M : PeriodicModel) (u : ℝ) : Prop :=
  ∀ w ∈ Set.Ioo u (u + M.H), M.f w < M.wedge01 u w

private def Is10Pos (M : PeriodicModel) (u : ℝ) : Prop :=
  ∀ w ∈ Set.Ioo u (u + M.H), M.wedge10 u w < M.f w

private def Is10Neg (M : PeriodicModel) (u : ℝ) : Prop :=
  ∀ w ∈ Set.Ioo u (u + M.H), M.f w < M.wedge10 u w

/-- The six 1D non-intersection conditions forced by simplicity of a separated walk `(u_i, u_j)`. -/
private def SepDisj (M : PeriodicModel) (u_i u_j : ℝ) : Prop :=
  0 < u_i - u_j ∧ u_i - u_j < M.H ∧
  (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w ≠ M.lineH u_i w) ∧
  (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w ≠ M.lineV u_j w) ∧
  (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.arc1 w ≠ M.lineH u_i w) ∧
  (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w ≠ M.lineV u_j w) ∧
  (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineH u_i w ≠ M.lineV u_j w) ∧
  (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.arc0 w ≠ M.arc1 w)

/-- The four separated walk types `(A0+, A1-, B1+, B0-)`. -/
private def IsA0Pos (M : PeriodicModel) (u_i u_j : ℝ) : Prop :=
  0 < u_i - u_j ∧ u_i - u_j < M.H ∧
  (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineV u_j w < M.lineH u_i w) ∧
  (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.lineV u_j w < M.arc0 w) ∧
  (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.lineV u_j w < M.arc1 w) ∧
  (((∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.lineH u_i w < M.arc0 w) ∧
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.arc1 w < M.lineH u_i w)) ∨
    ((∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w < M.lineH u_i w) ∧
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.lineH u_i w < M.arc1 w)))

private def IsA1Neg (M : PeriodicModel) (u_i u_j : ℝ) : Prop :=
  0 < u_i - u_j ∧ u_i - u_j < M.H ∧
  (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineV u_j w < M.lineH u_i w) ∧
  (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w < M.lineH u_i w) ∧
  (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.arc1 w < M.lineH u_i w) ∧
  (((∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.lineV u_j w < M.arc0 w) ∧
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w < M.lineV u_j w)) ∨
    ((∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w < M.lineV u_j w) ∧
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.lineV u_j w < M.arc1 w)))

private def IsB1Pos (M : PeriodicModel) (u_i u_j : ℝ) : Prop :=
  0 < u_i - u_j ∧ u_i - u_j < M.H ∧
  (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineH u_i w < M.lineV u_j w) ∧
  (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.lineH u_i w < M.arc0 w) ∧
  (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.lineH u_i w < M.arc1 w) ∧
  (((∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.lineV u_j w < M.arc0 w) ∧
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w < M.lineV u_j w)) ∨
    ((∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w < M.lineV u_j w) ∧
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.lineV u_j w < M.arc1 w)))

private def IsB0Neg (M : PeriodicModel) (u_i u_j : ℝ) : Prop :=
  0 < u_i - u_j ∧ u_i - u_j < M.H ∧
  (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineH u_i w < M.lineV u_j w) ∧
  (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w < M.lineV u_j w) ∧
  (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w < M.lineV u_j w) ∧
  (((∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.lineH u_i w < M.arc0 w) ∧
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.arc1 w < M.lineH u_i w)) ∨
    ((∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w < M.lineH u_i w) ∧
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.lineH u_i w < M.arc1 w)))

/-- Vertical reflection `(α, β, f) ↦ (β, α, -f)`. -/
private def reflectV (M : PeriodicModel) : PeriodicModel where
  α := M.β
  β := M.α
  hα := M.hβ
  hβ := M.hα
  f := fun w => -M.f w
  hf_cont := M.hf_cont.neg
  hf_per := fun w => by rw [add_comm M.β M.α, M.hf_per]

/-- Horizontal reflection `(α, β, f) ↦ (β, α, fun w => f (-w))`. -/
private def reflectH (M : PeriodicModel) : PeriodicModel where
  α := M.β
  β := M.α
  hα := M.hβ
  hβ := M.hα
  f := fun w => M.f (-w)
  hf_cont := M.hf_cont.comp continuous_neg
  hf_per := fun w => by
    rw [show -(w + (M.β + M.α)) = -w - M.H by dsimp only [H]; ring, M.f_sub_H]

private lemma reflectV_H (M : PeriodicModel) : M.reflectV.H = M.H := add_comm M.β M.α
private lemma reflectH_H (M : PeriodicModel) : M.reflectH.H = M.H := add_comm M.β M.α

private lemma reflectH_L (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectH.L (-u_j) (-u_i) = M.H - M.R u_i u_j := by
  unfold L R reflectH H
  rcases le_total (u_i + M.α) (u_j + (M.α + M.β)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

private lemma reflectH_R (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectH.R (-u_j) (-u_i) = M.H - M.L u_i u_j := by
  unfold L R reflectH H
  rcases le_total u_i (u_j + M.α) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]; ring
  · rw [max_eq_left h, min_eq_right (by linarith)]; ring

private lemma reflectH_lineH (M : PeriodicModel) (u_j w : ℝ) :
    M.reflectH.lineH (-u_j) (M.H - w) = M.lineV u_j w := by
  unfold lineH lineV reflectH H; simp only [neg_neg]; ring

private lemma reflectH_lineV (M : PeriodicModel) (u_i w : ℝ) :
    M.reflectH.lineV (-u_i) (M.H - w) = M.lineH u_i w := by
  unfold lineH lineV reflectH H; simp only [neg_neg]; ring

private lemma reflectH_arc0 (M : PeriodicModel) (w : ℝ) :
    M.reflectH.arc0 (M.H - w) = M.arc0 w := by
  unfold arc0 reflectH
  change M.f (-(M.H - w)) = M.f w
  rw [show -(M.H - w) = w - M.H by ring, M.f_sub_H]

private lemma reflectH_arc1 (M : PeriodicModel) (w : ℝ) :
    M.reflectH.arc1 (M.H - w) = M.arc1 w := by
  unfold arc1 reflectH
  change M.f (-(M.H - w - M.β)) - M.β * M.α = M.f (w - M.α) - M.α * M.β
  rw [show -(M.H - w - M.β) = w - M.α by dsimp only [H]; ring, mul_comm]

private lemma reflectH_wedge01 (M : PeriodicModel) (u w : ℝ) :
    M.reflectH.wedge01 (-u) (M.H - w) = M.wedge01 u w := by
  unfold wedge01 reflectH
  change (if M.H - w ≤ -u + M.β then M.f (-(-u)) - M.α * (M.H - w - -u)
    else M.f (-(-u)) + M.β * (M.H - w - (-u + (M.β + M.α)))) =
    if w ≤ u + M.α then M.f u - M.β * (w - u) else M.f u + M.α * (w - (u + M.H))
  simp only [neg_neg]
  split_ifs with h1 h2 h2
  · have hw : w = u + M.α := by dsimp only [H] at *; linarith
    rw [hw]; dsimp only [H]; ring
  · dsimp only [H] at *; ring
  · dsimp only [H] at *; ring
  · dsimp only [H] at *; linarith

private lemma reflectH_wedge10 (M : PeriodicModel) (u w : ℝ) :
    M.reflectH.wedge10 (-u) (M.H - w) = M.wedge10 u w := by
  unfold wedge10 reflectH
  change (if M.H - w ≤ -u + M.α then M.f (-(-u)) + M.β * (M.H - w - -u)
    else M.f (-(-u)) - M.α * (M.H - w - (-u + (M.β + M.α)))) =
    if w ≤ u + M.β then M.f u + M.α * (w - u) else M.f u - M.β * (w - (u + M.H))
  simp only [neg_neg]
  split_ifs with h1 h2 h2
  · have hw : w = u + M.β := by dsimp only [H] at *; linarith
    rw [hw]; dsimp only [H]; ring
  · dsimp only [H] at *; ring
  · dsimp only [H] at *; ring
  · dsimp only [H] at *; linarith

private lemma reflectH_is01Pos (M : PeriodicModel) (u : ℝ) :
    M.reflectH.Is01Pos (-u) ↔ M.Is01Pos u := by
  constructor
  · intro h w hw
    have hw' : M.H - w ∈ Set.Ioo (-u) (-u + M.reflectH.H) := by
      rw [reflectH_H]; constructor <;> linarith [hw.1, hw.2]
    have hlt := h (M.H - w) hw'
    rw [reflectH_wedge01] at hlt
    have hf : M.reflectH.f (M.H - w) = M.f w := M.reflectH_arc0 w
    rwa [hf] at hlt
  · intro h w' hw'
    rw [reflectH_H] at hw'
    have hw : M.H - w' ∈ Set.Ioo u (u + M.H) := ⟨by linarith [hw'.2], by linarith [hw'.1]⟩
    have hlt := h (M.H - w') hw
    have hrew : M.H - (M.H - w') = w' := sub_sub_cancel M.H w'
    rw [← reflectH_wedge01, hrew] at hlt
    have hf : M.f (M.H - w') = M.reflectH.f w' := by
      have := M.reflectH_arc0 (M.H - w')
      change M.reflectH.f (M.H - (M.H - w')) = M.f (M.H - w') at this
      rw [hrew] at this; exact this.symm
    rwa [hf] at hlt

private lemma reflectH_is01Neg (M : PeriodicModel) (u : ℝ) :
    M.reflectH.Is01Neg (-u) ↔ M.Is01Neg u := by
  constructor
  · intro h w hw
    have hw' : M.H - w ∈ Set.Ioo (-u) (-u + M.reflectH.H) := by
      rw [reflectH_H]; constructor <;> linarith [hw.1, hw.2]
    have hlt := h (M.H - w) hw'
    rw [reflectH_wedge01] at hlt
    have hf : M.reflectH.f (M.H - w) = M.f w := M.reflectH_arc0 w
    rwa [hf] at hlt
  · intro h w' hw'
    rw [reflectH_H] at hw'
    have hw : M.H - w' ∈ Set.Ioo u (u + M.H) := ⟨by linarith [hw'.2], by linarith [hw'.1]⟩
    have hlt := h (M.H - w') hw
    have hrew : M.H - (M.H - w') = w' := sub_sub_cancel M.H w'
    rw [← reflectH_wedge01, hrew] at hlt
    have hf : M.f (M.H - w') = M.reflectH.f w' := by
      have := M.reflectH_arc0 (M.H - w')
      change M.reflectH.f (M.H - (M.H - w')) = M.f (M.H - w') at this
      rw [hrew] at this; exact this.symm
    rwa [hf] at hlt

private lemma reflectH_is10Pos (M : PeriodicModel) (u : ℝ) :
    M.reflectH.Is10Pos (-u) ↔ M.Is10Pos u := by
  constructor
  · intro h w hw
    have hw' : M.H - w ∈ Set.Ioo (-u) (-u + M.reflectH.H) := by
      rw [reflectH_H]; constructor <;> linarith [hw.1, hw.2]
    have hlt := h (M.H - w) hw'
    rw [reflectH_wedge10] at hlt
    have hf : M.reflectH.f (M.H - w) = M.f w := M.reflectH_arc0 w
    rwa [hf] at hlt
  · intro h w' hw'
    rw [reflectH_H] at hw'
    have hw : M.H - w' ∈ Set.Ioo u (u + M.H) := ⟨by linarith [hw'.2], by linarith [hw'.1]⟩
    have hlt := h (M.H - w') hw
    have hrew : M.H - (M.H - w') = w' := sub_sub_cancel M.H w'
    rw [← reflectH_wedge10, hrew] at hlt
    have hf : M.f (M.H - w') = M.reflectH.f w' := by
      have := M.reflectH_arc0 (M.H - w')
      change M.reflectH.f (M.H - (M.H - w')) = M.f (M.H - w') at this
      rw [hrew] at this; exact this.symm
    rwa [hf] at hlt

private lemma reflectH_is10Neg (M : PeriodicModel) (u : ℝ) :
    M.reflectH.Is10Neg (-u) ↔ M.Is10Neg u := by
  constructor
  · intro h w hw
    have hw' : M.H - w ∈ Set.Ioo (-u) (-u + M.reflectH.H) := by
      rw [reflectH_H]; constructor <;> linarith [hw.1, hw.2]
    have hlt := h (M.H - w) hw'
    rw [reflectH_wedge10] at hlt
    have hf : M.reflectH.f (M.H - w) = M.f w := M.reflectH_arc0 w
    rwa [hf] at hlt
  · intro h w' hw'
    rw [reflectH_H] at hw'
    have hw : M.H - w' ∈ Set.Ioo u (u + M.H) := ⟨by linarith [hw'.2], by linarith [hw'.1]⟩
    have hlt := h (M.H - w') hw
    have hrew : M.H - (M.H - w') = w' := sub_sub_cancel M.H w'
    rw [← reflectH_wedge10, hrew] at hlt
    have hf : M.f (M.H - w') = M.reflectH.f w' := by
      have := M.reflectH_arc0 (M.H - w')
      change M.reflectH.f (M.H - (M.H - w')) = M.f (M.H - w') at this
      rw [hrew] at this; exact this.symm
    rwa [hf] at hlt

private lemma reflectH_sepDisj (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectH.SepDisj (-u_j) (-u_i) ↔ M.SepDisj u_i u_j := by
  have hsub : ∀ {P Q : ℝ → Prop},
      (∀ w, P (M.H - w) ↔ Q w) → ((∀ w', P w') ↔ (∀ w, Q w)) := fun h =>
    ⟨fun hp w => (h w).mp (hp (M.H - w)), fun hq w' => by
      have := (h (M.H - w')).mpr (hq (M.H - w'))
      rwa [sub_sub_cancel] at this⟩
  unfold SepDisj
  rw [reflectH_H, reflectH_L, reflectH_R]
  have hd : (-u_j) - (-u_i) = u_i - u_j := by ring
  rw [hd]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have h1 : (∀ w' ∈ Set.Ioc (-u_j) (M.H - M.L u_i u_j),
      M.reflectH.arc0 w' ≠ M.reflectH.lineH (-u_j) w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w ≠ M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_arc0, reflectH_lineH]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h2 : (∀ w' ∈ Set.Ico (M.H - M.R u_i u_j) (-u_i + M.H),
      M.reflectH.arc0 w' ≠ M.reflectH.lineV (-u_i) w') ↔
      (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w ≠ M.lineH u_i w) :=
    hsub fun w => by
      rw [reflectH_arc0, reflectH_lineV]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h3 : (∀ w' ∈ Set.Ico (M.H - M.R u_i u_j) (-u_j + M.reflectH.α),
      M.reflectH.arc1 w' ≠ M.reflectH.lineH (-u_j) w') ↔
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w ≠ M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_arc1, reflectH_lineH]
      change (M.H - w ∈ Set.Ico (M.H - M.R u_i u_j) (-u_j + M.β) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by dsimp only [H] at *; linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by dsimp only [H] at *; linarith [h.1]⟩⟩ Iff.rfl
  have h4 : (∀ w' ∈ Set.Ioc (-u_i + M.reflectH.α) (M.H - M.L u_i u_j),
      M.reflectH.arc1 w' ≠ M.reflectH.lineV (-u_i) w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.arc1 w ≠ M.lineH u_i w) :=
    hsub fun w => by
      rw [reflectH_arc1, reflectH_lineV]
      change (M.H - w ∈ Set.Ioc (-u_i + M.β) (M.H - M.L u_i u_j) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by dsimp only [H] at *; linarith [h.1]⟩,
        fun h => ⟨by dsimp only [H] at *; linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h5 : (∀ w' ∈ Set.Icc (M.H - M.R u_i u_j) (M.H - M.L u_i u_j),
      M.reflectH.lineH (-u_j) w' ≠ M.reflectH.lineV (-u_i) w') ↔
      (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineH u_i w ≠ M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_lineH, reflectH_lineV]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ ne_comm
  have h6 : (∀ w' ∈ Set.Icc (M.H - M.R u_i u_j) (M.H - M.L u_i u_j),
      M.reflectH.arc0 w' ≠ M.reflectH.arc1 w') ↔
      (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.arc0 w ≠ M.arc1 w) :=
    hsub fun w => by
      rw [reflectH_arc0, reflectH_arc1]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  rw [h1, h2, h3, h4, h5, h6]
  tauto

private lemma reflectH_isA0Pos (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectH.IsA0Pos (-u_j) (-u_i) ↔ M.IsB1Pos u_i u_j := by
  have hsub : ∀ {P Q : ℝ → Prop},
      (∀ w, P (M.H - w) ↔ Q w) → ((∀ w', P w') ↔ (∀ w, Q w)) := fun h =>
    ⟨fun hp w => (h w).mp (hp (M.H - w)), fun hq w' => by
      have := (h (M.H - w')).mpr (hq (M.H - w'))
      rwa [sub_sub_cancel] at this⟩
  unfold IsA0Pos IsB1Pos
  rw [reflectH_H, reflectH_L, reflectH_R]
  have hd : (-u_j) - (-u_i) = u_i - u_j := by ring
  rw [hd]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hHV : (∀ w' ∈ Set.Icc (M.H - M.R u_i u_j) (M.H - M.L u_i u_j),
      M.reflectH.lineV (-u_i) w' < M.reflectH.lineH (-u_j) w') ↔
      (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineH u_i w < M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_lineV, reflectH_lineH]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h0H : (∀ w' ∈ Set.Ico (M.H - M.R u_i u_j) (-u_i + M.H),
      M.reflectH.lineV (-u_i) w' < M.reflectH.arc0 w') ↔
      (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.lineH u_i w < M.arc0 w) :=
    hsub fun w => by
      rw [reflectH_lineV, reflectH_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h1H : (∀ w' ∈ Set.Ioc (-u_i + M.reflectH.α) (M.H - M.L u_i u_j),
      M.reflectH.lineV (-u_i) w' < M.reflectH.arc1 w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.lineH u_i w < M.arc1 w) :=
    hsub fun w => by
      rw [reflectH_lineV, reflectH_arc1]
      change (M.H - w ∈ Set.Ioc (-u_i + M.β) (M.H - M.L u_i u_j) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by dsimp only [H] at *; linarith [h.1]⟩,
        fun h => ⟨by dsimp only [H] at *; linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h0V_gt : (∀ w' ∈ Set.Ioc (-u_j) (M.H - M.L u_i u_j),
      M.reflectH.lineH (-u_j) w' < M.reflectH.arc0 w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.lineV u_j w < M.arc0 w) :=
    hsub fun w => by
      rw [reflectH_lineH, reflectH_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h0V_lt : (∀ w' ∈ Set.Ioc (-u_j) (M.H - M.L u_i u_j),
      M.reflectH.arc0 w' < M.reflectH.lineH (-u_j) w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w < M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_lineH, reflectH_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h1V_lt : (∀ w' ∈ Set.Ico (M.H - M.R u_i u_j) (-u_j + M.reflectH.α),
      M.reflectH.arc1 w' < M.reflectH.lineH (-u_j) w') ↔
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w < M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_lineH, reflectH_arc1]
      change (M.H - w ∈ Set.Ico (M.H - M.R u_i u_j) (-u_j + M.β) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by dsimp only [H] at *; linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by dsimp only [H] at *; linarith [h.1]⟩⟩ Iff.rfl
  have h1V_gt : (∀ w' ∈ Set.Ico (M.H - M.R u_i u_j) (-u_j + M.reflectH.α),
      M.reflectH.lineH (-u_j) w' < M.reflectH.arc1 w') ↔
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.lineV u_j w < M.arc1 w) :=
    hsub fun w => by
      rw [reflectH_lineH, reflectH_arc1]
      change (M.H - w ∈ Set.Ico (M.H - M.R u_i u_j) (-u_j + M.β) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by dsimp only [H] at *; linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by dsimp only [H] at *; linarith [h.1]⟩⟩ Iff.rfl
  rw [hHV, h0H, h1H, h0V_gt, h0V_lt, h1V_lt, h1V_gt]

private lemma reflectH_isA1Neg (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectH.IsA1Neg (-u_j) (-u_i) ↔ M.IsB0Neg u_i u_j := by
  have hsub : ∀ {P Q : ℝ → Prop},
      (∀ w, P (M.H - w) ↔ Q w) → ((∀ w', P w') ↔ (∀ w, Q w)) := fun h =>
    ⟨fun hp w => (h w).mp (hp (M.H - w)), fun hq w' => by
      have := (h (M.H - w')).mpr (hq (M.H - w'))
      rwa [sub_sub_cancel] at this⟩
  unfold IsA1Neg IsB0Neg
  rw [reflectH_H, reflectH_L, reflectH_R]
  have hd : (-u_j) - (-u_i) = u_i - u_j := by ring
  rw [hd]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hHV : (∀ w' ∈ Set.Icc (M.H - M.R u_i u_j) (M.H - M.L u_i u_j),
      M.reflectH.lineV (-u_i) w' < M.reflectH.lineH (-u_j) w') ↔
      (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineH u_i w < M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_lineV, reflectH_lineH]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h0V : (∀ w' ∈ Set.Ioc (-u_j) (M.H - M.L u_i u_j),
      M.reflectH.arc0 w' < M.reflectH.lineH (-u_j) w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w < M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_lineH, reflectH_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h1V : (∀ w' ∈ Set.Ico (M.H - M.R u_i u_j) (-u_j + M.reflectH.α),
      M.reflectH.arc1 w' < M.reflectH.lineH (-u_j) w') ↔
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w < M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectH_lineH, reflectH_arc1]
      change (M.H - w ∈ Set.Ico (M.H - M.R u_i u_j) (-u_j + M.β) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by dsimp only [H] at *; linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by dsimp only [H] at *; linarith [h.1]⟩⟩ Iff.rfl
  have h0H_gt : (∀ w' ∈ Set.Ico (M.H - M.R u_i u_j) (-u_i + M.H),
      M.reflectH.lineV (-u_i) w' < M.reflectH.arc0 w') ↔
      (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.lineH u_i w < M.arc0 w) :=
    hsub fun w => by
      rw [reflectH_lineV, reflectH_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h0H_lt : (∀ w' ∈ Set.Ico (M.H - M.R u_i u_j) (-u_i + M.H),
      M.reflectH.arc0 w' < M.reflectH.lineV (-u_i) w') ↔
      (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w < M.lineH u_i w) :=
    hsub fun w => by
      rw [reflectH_lineV, reflectH_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h1H_lt : (∀ w' ∈ Set.Ioc (-u_i + M.reflectH.α) (M.H - M.L u_i u_j),
      M.reflectH.arc1 w' < M.reflectH.lineV (-u_i) w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.arc1 w < M.lineH u_i w) :=
    hsub fun w => by
      rw [reflectH_lineV, reflectH_arc1]
      change (M.H - w ∈ Set.Ioc (-u_i + M.β) (M.H - M.L u_i u_j) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by dsimp only [H] at *; linarith [h.1]⟩,
        fun h => ⟨by dsimp only [H] at *; linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  have h1H_gt : (∀ w' ∈ Set.Ioc (-u_i + M.reflectH.α) (M.H - M.L u_i u_j),
      M.reflectH.lineV (-u_i) w' < M.reflectH.arc1 w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.lineH u_i w < M.arc1 w) :=
    hsub fun w => by
      rw [reflectH_lineV, reflectH_arc1]
      change (M.H - w ∈ Set.Ioc (-u_i + M.β) (M.H - M.L u_i u_j) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by linarith [h.2], by dsimp only [H] at *; linarith [h.1]⟩,
        fun h => ⟨by dsimp only [H] at *; linarith [h.2], by linarith [h.1]⟩⟩ Iff.rfl
  rw [hHV, h0V, h1V, h0H_gt, h0H_lt, h1H_lt, h1H_gt]

private lemma reflectV_L (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectV.L u_j (u_i - M.H) = M.L u_i u_j - M.α := by
  unfold L reflectV H
  rcases le_total u_i (u_j + M.α) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

private lemma reflectV_R (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectV.R u_j (u_i - M.H) = M.R u_i u_j - M.α := by
  unfold R reflectV H
  rcases le_total (u_i + M.α) (u_j + (M.α + M.β)) with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]; ring
  · rw [min_eq_right h, min_eq_left (by linarith)]; ring

private lemma reflectV_lineH (M : PeriodicModel) (u_j w : ℝ) :
    M.reflectV.lineH u_j (w - M.α) = -M.lineV u_j w - M.α * M.β := by
  unfold lineH lineV reflectV H; ring

private lemma reflectV_lineV (M : PeriodicModel) (u_i w : ℝ) :
    M.reflectV.lineV (u_i - M.H) (w - M.α) = -M.lineH u_i w - M.α * M.β := by
  unfold lineH lineV reflectV H
  change -M.f (u_i - M.H) + M.β * (w - M.α - (u_i - M.H + (M.β + M.α))) = _
  rw [M.f_sub_H]; dsimp only [H]; ring

private lemma reflectV_arc0 (M : PeriodicModel) (w : ℝ) :
    M.reflectV.arc0 (w - M.α) = -M.arc1 w - M.α * M.β := by
  unfold arc0 arc1 reflectV; ring

private lemma reflectV_arc1 (M : PeriodicModel) (w : ℝ) :
    M.reflectV.arc1 (w - M.α) = -M.arc0 w - M.α * M.β := by
  unfold arc0 arc1 reflectV
  change -M.f (w - M.α - M.β) - M.β * M.α = -M.f w - M.α * M.β
  rw [show w - M.α - M.β = w - M.H by dsimp only [H]; ring, M.f_sub_H]; ring

private lemma reflectV_wedge01 (M : PeriodicModel) (u w : ℝ) :
    M.reflectV.wedge01 u w = -M.wedge10 u w := by
  unfold wedge01 wedge10 reflectV
  change (if w ≤ u + M.β then -M.f u - M.α * (w - u)
    else -M.f u + M.β * (w - (u + (M.β + M.α)))) = _
  split_ifs
  · ring
  · dsimp only [H]; ring

private lemma reflectV_wedge10 (M : PeriodicModel) (u w : ℝ) :
    M.reflectV.wedge10 u w = -M.wedge01 u w := by
  unfold wedge01 wedge10 reflectV
  change (if w ≤ u + M.α then -M.f u + M.β * (w - u)
    else -M.f u - M.α * (w - (u + (M.β + M.α)))) = _
  split_ifs
  · ring
  · dsimp only [H]; ring

private lemma reflectV_is01Pos (M : PeriodicModel) (u : ℝ) :
    M.reflectV.Is01Pos u ↔ M.Is10Neg u := by
  unfold Is01Pos Is10Neg
  rw [reflectV_H]
  refine forall₂_congr fun w _ => ?_
  rw [reflectV_wedge01]
  change -M.wedge10 u w < -M.f w ↔ M.f w < M.wedge10 u w
  exact neg_lt_neg_iff

private lemma reflectV_is01Neg (M : PeriodicModel) (u : ℝ) :
    M.reflectV.Is01Neg u ↔ M.Is10Pos u := by
  unfold Is01Neg Is10Pos
  rw [reflectV_H]
  refine forall₂_congr fun w _ => ?_
  rw [reflectV_wedge01]
  change -M.f w < -M.wedge10 u w ↔ M.wedge10 u w < M.f w
  exact neg_lt_neg_iff

private lemma reflectV_is10Pos (M : PeriodicModel) (u : ℝ) :
    M.reflectV.Is10Pos u ↔ M.Is01Neg u := by
  unfold Is10Pos Is01Neg
  rw [reflectV_H]
  refine forall₂_congr fun w _ => ?_
  rw [reflectV_wedge10]
  change -M.wedge01 u w < -M.f w ↔ M.f w < M.wedge01 u w
  exact neg_lt_neg_iff

private lemma reflectV_is10Neg (M : PeriodicModel) (u : ℝ) :
    M.reflectV.Is10Neg u ↔ M.Is01Pos u := by
  unfold Is10Neg Is01Pos
  rw [reflectV_H]
  refine forall₂_congr fun w _ => ?_
  rw [reflectV_wedge10]
  change -M.f w < -M.wedge01 u w ↔ M.wedge01 u w < M.f w
  exact neg_lt_neg_iff

private lemma isA0Pos_add_H (M : PeriodicModel) (u_i u_j : ℝ) :
    M.IsA0Pos (u_i + M.H) (u_j + M.H) ↔ M.IsA0Pos u_i u_j := by
  have hsub : ∀ {P Q : ℝ → Prop},
      (∀ w, P (w + M.H) ↔ Q w) → ((∀ w', P w') ↔ (∀ w, Q w)) := fun h =>
    ⟨fun hp w => (h w).mp (hp (w + M.H)), fun hq w' => by
      have := (h (w' - M.H)).mpr (hq (w' - M.H))
      rwa [sub_add_cancel] at this⟩
  unfold IsA0Pos
  have hL : M.L (u_i + M.H) (u_j + M.H) = M.L u_i u_j + M.H := by
    unfold L
    rcases le_total u_i (u_j + M.α) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hR : M.R (u_i + M.H) (u_j + M.H) = M.R u_i u_j + M.H := by
    unfold R
    rcases le_total (u_i + M.α) (u_j + M.H) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]
  have hLH : ∀ w, M.lineH (u_i + M.H) (w + M.H) = M.lineH u_i w := fun w => by
    unfold lineH; rw [M.f_add_H]; ring
  have hLV : ∀ w, M.lineV (u_j + M.H) (w + M.H) = M.lineV u_j w := fun w => by
    unfold lineV; rw [M.f_add_H]; ring
  have hA0 : ∀ w, M.arc0 (w + M.H) = M.arc0 w := fun w => M.f_add_H w
  have hA1 : ∀ w, M.arc1 (w + M.H) = M.arc1 w := fun w => by
    unfold arc1; rw [show w + M.H - M.α = (w - M.α) + M.H by ring, M.f_add_H]
  rw [hL, hR, show (u_i + M.H) - (u_j + M.H) = u_i - u_j by ring]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have c1 := hsub (P := fun w' => w' ∈ Set.Icc (M.L u_i u_j + M.H) (M.R u_i u_j + M.H) →
      M.lineV (u_j + M.H) w' < M.lineH (u_i + M.H) w')
    (Q := fun w => w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j) → M.lineV u_j w < M.lineH u_i w)
    fun w => by rw [hLH, hLV]; exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ Iff.rfl
  have c2 := hsub (P := fun w' => w' ∈ Set.Ico (M.L u_i u_j + M.H) (u_j + M.H + M.H) →
      M.lineV (u_j + M.H) w' < M.arc0 w')
    (Q := fun w => w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H) → M.lineV u_j w < M.arc0 w)
    fun w => by rw [hLV, hA0]; exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ Iff.rfl
  have c3 := hsub (P := fun w' => w' ∈ Set.Ioc (u_j + M.H + M.α) (M.R u_i u_j + M.H) →
      M.lineV (u_j + M.H) w' < M.arc1 w')
    (Q := fun w => w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j) → M.lineV u_j w < M.arc1 w)
    fun w => by rw [hLV, hA1]; exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ Iff.rfl
  have c4 := hsub (P := fun w' => w' ∈ Set.Ioc (u_i + M.H) (M.R u_i u_j + M.H) →
      M.lineH (u_i + M.H) w' < M.arc0 w')
    (Q := fun w => w ∈ Set.Ioc u_i (M.R u_i u_j) → M.lineH u_i w < M.arc0 w)
    fun w => by rw [hLH, hA0]; exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ Iff.rfl
  have c5 := hsub (P := fun w' => w' ∈ Set.Ico (M.L u_i u_j + M.H) (u_i + M.H + M.α) →
      M.arc1 w' < M.lineH (u_i + M.H) w')
    (Q := fun w => w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α) → M.arc1 w < M.lineH u_i w)
    fun w => by rw [hLH, hA1]; exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ Iff.rfl
  have c6 := hsub (P := fun w' => w' ∈ Set.Ioc (u_i + M.H) (M.R u_i u_j + M.H) →
      M.arc0 w' < M.lineH (u_i + M.H) w')
    (Q := fun w => w ∈ Set.Ioc u_i (M.R u_i u_j) → M.arc0 w < M.lineH u_i w)
    fun w => by rw [hLH, hA0]; exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ Iff.rfl
  have c7 := hsub (P := fun w' => w' ∈ Set.Ico (M.L u_i u_j + M.H) (u_i + M.H + M.α) →
      M.lineH (u_i + M.H) w' < M.arc1 w')
    (Q := fun w => w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α) → M.lineH u_i w < M.arc1 w)
    fun w => by rw [hLH, hA1]; exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ Iff.rfl
  rw [c1, c2, c3, c4, c5, c6, c7]

private lemma reflectV_isA0Pos (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectV.IsA0Pos u_j (u_i - M.H) ↔ M.IsA1Neg u_i u_j := by
  have hsub : ∀ {P Q : ℝ → Prop},
      (∀ w, P (w - M.α) ↔ Q w) → ((∀ w', P w') ↔ (∀ w, Q w)) := fun h =>
    ⟨fun hp w => (h w).mp (hp (w - M.α)), fun hq w' => by
      have := (h (w' + M.α)).mpr (hq (w' + M.α))
      rwa [add_sub_cancel_right] at this⟩
  unfold IsA0Pos IsA1Neg
  rw [reflectV_H, reflectV_L, reflectV_R]
  have hd : (0 < u_j - (u_i - M.H) ∧ u_j - (u_i - M.H) < M.H) ↔
      (0 < u_i - u_j ∧ u_i - u_j < M.H) := by constructor <;> intro h <;> constructor <;> linarith
  have hHV : (∀ w' ∈ Set.Icc (M.L u_i u_j - M.α) (M.R u_i u_j - M.α),
      M.reflectV.lineV (u_i - M.H) w' < M.reflectV.lineH u_j w') ↔
      (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineV u_j w < M.lineH u_i w) :=
    hsub fun w => by
      rw [reflectV_lineV, reflectV_lineH]
      exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ (by constructor <;> intro h <;> linarith)
  have h1H : (∀ w' ∈ Set.Ico (M.L u_i u_j - M.α) (u_i - M.H + M.H),
      M.reflectV.lineV (u_i - M.H) w' < M.reflectV.arc0 w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.arc1 w < M.lineH u_i w) :=
    hsub fun w => by
      rw [reflectV_lineV, reflectV_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ (by constructor <;> intro h <;> linarith)
  have h0H : (∀ w' ∈ Set.Ioc (u_i - M.H + M.reflectV.α) (M.R u_i u_j - M.α),
      M.reflectV.lineV (u_i - M.H) w' < M.reflectV.arc1 w') ↔
      (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w < M.lineH u_i w) :=
    hsub fun w => by
      rw [reflectV_lineV, reflectV_arc1]
      change (w - M.α ∈ Set.Ioc (u_i - M.H + M.β) (M.R u_i u_j - M.α) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by dsimp only [H] at *; linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by dsimp only [H] at *; linarith [h.1], by linarith [h.2]⟩⟩
        (by constructor <;> intro h <;> linarith)
  have h1V_lt : (∀ w' ∈ Set.Ioc u_j (M.R u_i u_j - M.α),
      M.reflectV.lineH u_j w' < M.reflectV.arc0 w') ↔
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w < M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectV_lineH, reflectV_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ (by constructor <;> intro h <;> linarith)
  have h1V_gt : (∀ w' ∈ Set.Ioc u_j (M.R u_i u_j - M.α),
      M.reflectV.arc0 w' < M.reflectV.lineH u_j w') ↔
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.lineV u_j w < M.arc1 w) :=
    hsub fun w => by
      rw [reflectV_lineH, reflectV_arc0]
      exact imp_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ (by constructor <;> intro h <;> linarith)
  have h0V_gt : (∀ w' ∈ Set.Ico (M.L u_i u_j - M.α) (u_j + M.reflectV.α),
      M.reflectV.arc1 w' < M.reflectV.lineH u_j w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.lineV u_j w < M.arc0 w) :=
    hsub fun w => by
      rw [reflectV_lineH, reflectV_arc1]
      change (w - M.α ∈ Set.Ico (M.L u_i u_j - M.α) (u_j + M.β) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by linarith [h.1], by dsimp only [H] at *; linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by dsimp only [H] at *; linarith [h.2]⟩⟩
        (by constructor <;> intro h <;> linarith)
  have h0V_lt : (∀ w' ∈ Set.Ico (M.L u_i u_j - M.α) (u_j + M.reflectV.α),
      M.reflectV.lineH u_j w' < M.reflectV.arc1 w') ↔
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w < M.lineV u_j w) :=
    hsub fun w => by
      rw [reflectV_lineH, reflectV_arc1]
      change (w - M.α ∈ Set.Ico (M.L u_i u_j - M.α) (u_j + M.β) → _) ↔ _
      exact imp_congr ⟨fun h => ⟨by linarith [h.1], by dsimp only [H] at *; linarith [h.2]⟩,
        fun h => ⟨by linarith [h.1], by dsimp only [H] at *; linarith [h.2]⟩⟩
        (by constructor <;> intro h <;> linarith)
  rw [hHV, h1H, h0H, h1V_lt, h1V_gt, h0V_gt, h0V_lt]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨(hd.mp ⟨h1, h2⟩).1, (hd.mp ⟨h1, h2⟩).2, h3, h5, h4, h6.imp And.symm And.symm⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨(hd.mpr ⟨h1, h2⟩).1, (hd.mpr ⟨h1, h2⟩).2, h3, h5, h4, h6.imp And.symm And.symm⟩⟩

private lemma reflectV_isB1Pos (M : PeriodicModel) (u_i u_j : ℝ) :
    M.reflectV.IsB1Pos u_j (u_i - M.H) ↔ M.IsB0Neg u_i u_j := by
  have h1 := M.reflectV.reflectH_isA0Pos u_j (u_i - M.H)
  have heq : M.reflectV.reflectH = M.reflectH.reflectV := rfl
  rw [← h1, heq]
  have hH_eq : M.reflectH.reflectV.H = M.H := by rw [reflectV_H, reflectH_H]
  have hshift := M.reflectH.reflectV.isA0Pos_add_H (-u_i) (-u_j - M.H)
  rw [hH_eq, sub_add_cancel] at hshift
  rw [show -(u_i - M.H) = -u_i + M.H by ring, hshift, ← M.reflectH_H,
    M.reflectH.reflectV_isA0Pos (-u_j) (-u_i), M.reflectH_isA1Neg]

/-- 1D IVT dichotomy in the `lineV < lineH` half of `SepDisj`. -/
private lemma isA0Pos_or_isA1Neg_of_sepDisj (M : PeriodicModel) {u_i u_j : ℝ}
    (hsep : M.SepDisj u_i u_j)
    (hVH : ∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineV u_j w < M.lineH u_i w) :
    M.IsA0Pos u_i u_j ∨ M.IsA1Neg u_i u_j := by
  obtain ⟨hpos, hlt, h0H_ne, h0V_ne, h1H_ne, h1V_ne, _, h01_ne⟩ := hsep
  have hLR : M.L u_i u_j < M.R u_i u_j := M.L_lt_R hpos hlt
  have hcont_a0 : Continuous M.arc0 := M.hf_cont
  have hcont_a1 : Continuous M.arc1 :=
    (M.hf_cont.comp (continuous_id.sub continuous_const)).sub continuous_const
  have hcont_H : Continuous (M.lineH u_i) := by unfold lineH; fun_prop
  have hcont_V : Continuous (M.lineV u_j) := by unfold lineV; fun_prop
  have hs0H := const_sign_of_ne (hcont_a0.sub hcont_H).continuousOn isPreconnected_Ioc
    fun w hw => sub_ne_zero.mpr (h0H_ne w hw)
  have hs0V := const_sign_of_ne (hcont_a0.sub hcont_V).continuousOn isPreconnected_Ico
    fun w hw => sub_ne_zero.mpr (h0V_ne w hw)
  have hs1H := const_sign_of_ne (hcont_a1.sub hcont_H).continuousOn isPreconnected_Ico
    fun w hw => sub_ne_zero.mpr (h1H_ne w hw)
  have hs1V := const_sign_of_ne (hcont_a1.sub hcont_V).continuousOn isPreconnected_Ioc
    fun w hw => sub_ne_zero.mpr (h1V_ne w hw)
  have hs01 := const_sign_of_ne (hcont_a0.sub hcont_a1).continuousOn isPreconnected_Icc
    fun w hw => sub_ne_zero.mpr (h01_ne w hw)
  have hLmem : M.L u_i u_j ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j) := ⟨le_rfl, hLR.le⟩
  have hRmem : M.R u_i u_j ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j) := ⟨hLR.le, le_rfl⟩
  have hVHL : M.lineV u_j (M.L u_i u_j) < M.lineH u_i (M.L u_i u_j) := hVH _ hLmem
  have hVHR : M.lineV u_j (M.R u_i u_j) < M.lineH u_i (M.R u_i u_j) := hVH _ hRmem
  have hL_lt_jH : M.L u_i u_j < u_j + M.H := lt_of_lt_of_le hLR (min_le_right _ _)
  have hL_lt_ia : M.L u_i u_j < u_i + M.α := lt_of_lt_of_le hLR (min_le_left _ _)
  have hui_lt_R : u_i < M.R u_i u_j := lt_of_le_of_lt (le_max_left _ _) hLR
  have huja_lt_R : u_j + M.α < M.R u_i u_j := lt_of_le_of_lt (le_max_right _ _) hLR
  have ha0_ui : M.arc0 u_i = M.lineH u_i u_i := by unfold arc0 lineH; ring
  have ha0_ujH : M.arc0 (u_j + M.H) = M.lineV u_j (u_j + M.H) := by
    unfold arc0 lineV; rw [M.f_add_H]; ring
  have ha1_uia : M.arc1 (u_i + M.α) = M.lineH u_i (u_i + M.α) := by
    unfold arc1 lineH; simp only [add_sub_cancel_right]; ring
  have ha1_uja : M.arc1 (u_j + M.α) = M.lineV u_j (u_j + M.α) := by
    unfold arc1 lineV H; simp only [add_sub_cancel_right]; ring
  -- Convert sub-inequalities cleanly.
  have h0H' : (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.lineH u_i w < M.arc0 w) ∨
      (∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w < M.lineH u_i w) := by
    rcases hs0H with h | h
    · exact Or.inl fun w hw => sub_pos.mp (h w hw)
    · exact Or.inr fun w hw => sub_neg.mp (h w hw)
  have h0V' : (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.lineV u_j w < M.arc0 w) ∨
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_j + M.H), M.arc0 w < M.lineV u_j w) := by
    rcases hs0V with h | h
    · exact Or.inl fun w hw => sub_pos.mp (h w hw)
    · exact Or.inr fun w hw => sub_neg.mp (h w hw)
  have h1H' : (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.lineH u_i w < M.arc1 w) ∨
      (∀ w ∈ Set.Ico (M.L u_i u_j) (u_i + M.α), M.arc1 w < M.lineH u_i w) := by
    rcases hs1H with h | h
    · exact Or.inl fun w hw => sub_pos.mp (h w hw)
    · exact Or.inr fun w hw => sub_neg.mp (h w hw)
  have h1V' : (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.lineV u_j w < M.arc1 w) ∨
      (∀ w ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j), M.arc1 w < M.lineV u_j w) := by
    rcases hs1V with h | h
    · exact Or.inl fun w hw => sub_pos.mp (h w hw)
    · exact Or.inr fun w hw => sub_neg.mp (h w hw)
  have h01' : (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.arc1 w < M.arc0 w) ∨
      (∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.arc0 w < M.arc1 w) := by
    rcases hs01 with h | h
    · exact Or.inl fun w hw => sub_pos.mp (h w hw)
    · exact Or.inr fun w hw => sub_neg.mp (h w hw)
  -- Endpoint consistency at `L` and `R` rules out every combination outside `IsA0Pos ∨ IsA1Neg`.
  have hL_cons :
      (M.L u_i u_j = u_i →
        M.lineV u_j (M.L u_i u_j) < M.arc0 (M.L u_i u_j) ∧
        (M.lineH u_i (M.L u_i u_j) < M.arc1 (M.L u_i u_j) →
          M.arc0 (M.L u_i u_j) < M.arc1 (M.L u_i u_j) ∧
          M.lineV u_j (M.L u_i u_j) < M.arc1 (M.L u_i u_j)) ∧
        (M.arc1 (M.L u_i u_j) < M.lineH u_i (M.L u_i u_j) →
          M.arc1 (M.L u_i u_j) < M.arc0 (M.L u_i u_j))) ∧
      (M.L u_i u_j = u_j + M.α →
        M.arc1 (M.L u_i u_j) < M.lineH u_i (M.L u_i u_j) ∧
        (M.lineV u_j (M.L u_i u_j) < M.arc0 (M.L u_i u_j) →
          M.arc1 (M.L u_i u_j) < M.arc0 (M.L u_i u_j)) ∧
        (M.arc0 (M.L u_i u_j) < M.lineV u_j (M.L u_i u_j) →
          M.arc0 (M.L u_i u_j) < M.arc1 (M.L u_i u_j) ∧
          M.arc0 (M.L u_i u_j) < M.lineH u_i (M.L u_i u_j))) := by
    constructor <;> intro hL
    · rw [hL] at hVHL ⊢; rw [ha0_ui]
      refine ⟨hVHL, fun h => ⟨h, hVHL.trans h⟩, fun h => h⟩
    · rw [hL] at hVHL ⊢; rw [ha1_uja]
      refine ⟨hVHL, fun h => h, fun h => ⟨h, h.trans hVHL⟩⟩
  have hR_cons :
      (M.R u_i u_j = u_j + M.H →
        M.arc0 (M.R u_i u_j) < M.lineH u_i (M.R u_i u_j) ∧
        (M.lineV u_j (M.R u_i u_j) < M.arc1 (M.R u_i u_j) →
          M.arc0 (M.R u_i u_j) < M.arc1 (M.R u_i u_j)) ∧
        (M.arc1 (M.R u_i u_j) < M.lineV u_j (M.R u_i u_j) →
          M.arc1 (M.R u_i u_j) < M.arc0 (M.R u_i u_j) ∧
          M.arc1 (M.R u_i u_j) < M.lineH u_i (M.R u_i u_j))) ∧
      (M.R u_i u_j = u_i + M.α →
        M.lineV u_j (M.R u_i u_j) < M.arc1 (M.R u_i u_j) ∧
        (M.lineH u_i (M.R u_i u_j) < M.arc0 (M.R u_i u_j) →
          M.arc1 (M.R u_i u_j) < M.arc0 (M.R u_i u_j) ∧
          M.lineV u_j (M.R u_i u_j) < M.arc0 (M.R u_i u_j)) ∧
        (M.arc0 (M.R u_i u_j) < M.lineH u_i (M.R u_i u_j) →
          M.arc0 (M.R u_i u_j) < M.arc1 (M.R u_i u_j))) := by
    constructor <;> intro hR
    · rw [hR] at hVHR ⊢; rw [ha0_ujH]
      refine ⟨hVHR, fun h => h, fun h => ⟨h, h.trans hVHR⟩⟩
    · rw [hR] at hVHR ⊢; rw [ha1_uia]
      refine ⟨hVHR, fun h => ⟨h, hVHR.trans h⟩, fun h => h⟩
  -- Pick the midpoint `mid ∈ (L, R)` to compare all 4 curves in the interior too!
  let mid : ℝ := (M.L u_i u_j + M.R u_i u_j) / 2
  have hmid_L : M.L u_i u_j < mid := by dsimp only [mid]; linarith
  have hmid_R : mid < M.R u_i u_j := by dsimp only [mid]; linarith
  have hmid_Ioc_i : mid ∈ Set.Ioc u_i (M.R u_i u_j) :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hmid_L, hmid_R.le⟩
  have hmid_Ico_j : mid ∈ Set.Ico (M.L u_i u_j) (u_j + M.H) :=
    ⟨hmid_L.le, lt_of_lt_of_le hmid_R (min_le_right _ _)⟩
  have hmid_Ico_i : mid ∈ Set.Ico (M.L u_i u_j) (u_i + M.α) :=
    ⟨hmid_L.le, lt_of_lt_of_le hmid_R (min_le_left _ _)⟩
  have hmid_Ioc_j : mid ∈ Set.Ioc (u_j + M.α) (M.R u_i u_j) :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hmid_L, hmid_R.le⟩
  have hmid_Icc : mid ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j) := ⟨hmid_L.le, hmid_R.le⟩
  have hVH_mid : M.lineV u_j mid < M.lineH u_i mid := hVH mid hmid_Icc
  have hL_cases : M.L u_i u_j = u_i ∨ M.L u_i u_j = u_j + M.α := max_choice _ _
  have hR_cases : M.R u_i u_j = u_i + M.α ∨ M.R u_i u_j = u_j + M.H := min_choice _ _
  -- Check all 32 sign combinations automatically via endpoint + midpoint contradictions!
  rcases h0H' with h0H | h0H <;> rcases h0V' with h0V | h0V <;>
    rcases h1H' with h1H | h1H <;> rcases h1V' with h1V | h1V
  · -- (+, +, +, +): impossible!
    exfalso
    rcases h01' with h01 | h01
    · rcases hL_cases with hL | hL
      · linarith [h01 _ hLmem, (hL_cons.1 hL).2.1 (h1H _ ⟨le_rfl, hL_lt_ia⟩)]
      · linarith [h1H _ ⟨le_rfl, hL_lt_ia⟩, (hL_cons.2 hL).1]
    · rcases hR_cases with hR | hR
      · linarith [h01 _ hRmem, (hR_cons.2 hR).2.1 (h0H _ ⟨hui_lt_R, le_rfl⟩)]
      · linarith [h0H _ ⟨hui_lt_R, le_rfl⟩, (hR_cons.1 hR).1]
  · -- (+, +, +, -): impossible at `mid`!
    exfalso; linarith [hVH_mid, h1H mid hmid_Ico_i, h1V mid hmid_Ioc_j]
  · -- (+, +, -, +): `IsA0Pos`!
    exact Or.inl ⟨hpos, hlt, hVH, h0V, h1V, Or.inl ⟨h0H, h1H⟩⟩
  · -- (+, +, -, -): impossible!
    exfalso
    rcases hR_cases with hR | hR
    · linarith [h1V _ ⟨huja_lt_R, le_rfl⟩, (hR_cons.2 hR).1]
    · linarith [h0H _ ⟨hui_lt_R, le_rfl⟩, (hR_cons.1 hR).1]
  · -- (+, -, +, +): impossible at `mid`!
    exfalso; linarith [hVH_mid, h0H mid hmid_Ioc_i, h0V mid hmid_Ico_j]
  · -- (+, -, +, -): impossible at `mid`!
    exfalso; linarith [hVH_mid, h0H mid hmid_Ioc_i, h0V mid hmid_Ico_j]
  · -- (+, -, -, +): impossible at `mid`!
    exfalso; linarith [hVH_mid, h0H mid hmid_Ioc_i, h0V mid hmid_Ico_j]
  · -- (+, -, -, -): impossible at `mid`!
    exfalso; linarith [hVH_mid, h0H mid hmid_Ioc_i, h0V mid hmid_Ico_j]
  · -- (-, +, +, +): `IsA0Pos`!
    exact Or.inl ⟨hpos, hlt, hVH, h0V, h1V, Or.inr ⟨h0H, h1H⟩⟩
  · -- (-, +, +, -): impossible at `mid`!
    exfalso; linarith [hVH_mid, h1H mid hmid_Ico_i, h1V mid hmid_Ioc_j]
  · -- (-, +, -, +): impossible!
    exfalso
    rcases h01' with h01 | h01
    · rcases hR_cases with hR | hR
      · linarith [h01 _ hRmem, (hR_cons.2 hR).2.2 (h0H _ ⟨hui_lt_R, le_rfl⟩)]
      · linarith [h01 _ hRmem, (hR_cons.1 hR).2.1 (h1V _ ⟨huja_lt_R, le_rfl⟩)]
    · rcases hL_cases with hL | hL
      · linarith [h01 _ hLmem, (hL_cons.1 hL).2.2 (h1H _ ⟨le_rfl, hL_lt_ia⟩)]
      · linarith [h01 _ hLmem, (hL_cons.2 hL).2.1 (h0V _ ⟨le_rfl, hL_lt_jH⟩)]
  · -- (-, +, -, -): `IsA1Neg`!
    exact Or.inr ⟨hpos, hlt, hVH, h0H, h1H, Or.inl ⟨h0V, h1V⟩⟩
  · -- (-, -, +, +): impossible!
    exfalso
    rcases hL_cases with hL | hL
    · linarith [h0V _ ⟨le_rfl, hL_lt_jH⟩, (hL_cons.1 hL).1]
    · linarith [h1H _ ⟨le_rfl, hL_lt_ia⟩, (hL_cons.2 hL).1]
  · -- (-, -, +, -): impossible at `mid`!
    exfalso; linarith [hVH_mid, h1H mid hmid_Ico_i, h1V mid hmid_Ioc_j]
  · -- (-, -, -, +): `IsA1Neg`!
    exact Or.inr ⟨hpos, hlt, hVH, h0H, h1H, Or.inr ⟨h0V, h1V⟩⟩
  · -- (-, -, -, -): impossible!
    exfalso
    rcases h01' with h01 | h01
    · rcases hL_cases with hL | hL
      · linarith [h0V _ ⟨le_rfl, hL_lt_jH⟩, (hL_cons.1 hL).1]
      · linarith [h01 _ hLmem, (hL_cons.2 hL).2.2 (h0V _ ⟨le_rfl, hL_lt_jH⟩)]
    · rcases hR_cases with hR | hR
      · linarith [h1V _ ⟨huja_lt_R, le_rfl⟩, (hR_cons.2 hR).1]
      · linarith [h01 _ hRmem, (hR_cons.1 hR).2.2 (h1V _ ⟨huja_lt_R, le_rfl⟩)]

/-- Full 4-way 1D IVT classification of separated simple walks. -/
private lemma classify_sepDisj (M : PeriodicModel) {u_i u_j : ℝ} (hsep : M.SepDisj u_i u_j) :
    M.IsA0Pos u_i u_j ∨ M.IsA1Neg u_i u_j ∨ M.IsB1Pos u_i u_j ∨ M.IsB0Neg u_i u_j := by
  have hcont_H : Continuous (M.lineH u_i) := by unfold lineH; fun_prop
  have hcont_V : Continuous (M.lineV u_j) := by unfold lineV; fun_prop
  have hHV := const_sign_of_ne (hcont_H.sub hcont_V).continuousOn isPreconnected_Icc
    fun w hw => sub_ne_zero.mpr (hsep.2.2.2.2.2.2.1 w hw)
  rcases hHV with hVH | hHV'
  · rcases M.isA0Pos_or_isA1Neg_of_sepDisj hsep (fun w hw => sub_pos.mp (hVH w hw)) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hsep' : M.reflectH.SepDisj (-u_j) (-u_i) := (M.reflectH_sepDisj u_i u_j).mpr hsep
    have hVH' : ∀ w' ∈ Set.Icc (M.reflectH.L (-u_j) (-u_i)) (M.reflectH.R (-u_j) (-u_i)),
        M.reflectH.lineV (-u_i) w' < M.reflectH.lineH (-u_j) w' := by
      intro w' hw'
      rw [reflectH_L, reflectH_R] at hw'
      have hw : M.H - w' ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j) :=
        ⟨by linarith [hw'.2], by linarith [hw'.1]⟩
      have hlt : M.lineH u_i (M.H - w') < M.lineV u_j (M.H - w') := sub_neg.mp (hHV' _ hw)
      have hrew : M.H - (M.H - w') = w' := sub_sub_cancel M.H w'
      rw [← M.reflectH_lineV u_i (M.H - w'), ← M.reflectH_lineH u_j (M.H - w'), hrew] at hlt
      exact hlt
    rcases M.reflectH.isA0Pos_or_isA1Neg_of_sepDisj hsep' hVH' with h | h
    · exact Or.inr (Or.inr (Or.inl ((M.reflectH_isA0Pos u_i u_j).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((M.reflectH_isA1Neg u_i u_j).mp h)))

/-! #### The Six Core Local Exclusion Lemmas at Vertex `u_k` -/

/-- Endpoint bound forced by `lineV u_j < lineH u_i` on `[L, R]`:
`f(u_j) < wedge01 u_i (u_j + H)`. -/
private lemma f_lt_wedge01_of_lineV_lt_lineH (M : PeriodicModel) {u_i u_j : ℝ}
    (hpos : 0 < u_i - u_j) (hlt : u_i - u_j < M.H)
    (hVH : ∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineV u_j w < M.lineH u_i w) :
    M.f u_j < M.wedge01 u_i (u_j + M.H) := by
  have hLR := M.L_lt_R hpos hlt
  have hR := hVH (M.R u_i u_j) ⟨hLR.le, le_rfl⟩
  unfold wedge01
  split_ifs with hle
  · have hReq : M.R u_i u_j = u_j + M.H := min_eq_right hle
    rw [hReq] at hR
    unfold lineV lineH at hR
    linarith
  · have hReq : M.R u_i u_j = u_i + M.α := min_eq_left (le_of_not_ge hle)
    rw [hReq] at hR
    unfold lineV lineH H at hR
    dsimp only [H]
    linarith

private lemma f_lt_of_lineV_lt_lineH (M : PeriodicModel) {u_i u_j : ℝ}
    (hpos : 0 < u_i - u_j) (hlt : u_i - u_j < M.H)
    (hVH : ∀ w ∈ Set.Icc (M.L u_i u_j) (M.R u_i u_j), M.lineV u_j w < M.lineH u_i w) :
    M.f u_j < M.f u_i := by
  have h1 := M.f_lt_wedge01_of_lineV_lt_lineH hpos hlt hVH
  unfold wedge01 at h1
  split_ifs at h1 with hle
  · have : 0 < M.β * (u_j + M.H - u_i) := mul_pos M.hβ (by linarith)
    linarith
  · have : 0 < M.α * (u_i - u_j) := mul_pos M.hα hpos
    linarith

/-- Structure of the two sub-types of `IsA0Pos u_i u_j`:
- sub-type `(+)` forces `u_i - u_j < β`, `R = u_i + α`, and `f(u_i + α) > f(u_i) - αβ`;
- sub-type `(-)` forces `u_i - u_j > α`, `L = u_i`, and `f(u_i + β) > f(u_i) + αβ`. -/
private lemma isA0Pos_subtypes (M : PeriodicModel) {u_i u_j : ℝ} (h : M.IsA0Pos u_i u_j) :
    (u_i - u_j < M.β ∧ M.f u_i - M.α * M.β < M.f (u_i + M.α) ∧
      ∀ w ∈ Set.Ioc u_i (u_i + M.α), M.lineH u_i w < M.arc0 w) ∨
    (M.α < u_i - u_j ∧ M.f u_i + M.α * M.β < M.f (u_i + M.β) ∧
      ∀ w ∈ Set.Ioc u_i (M.R u_i u_j), M.arc0 w < M.lineH u_i w) := by
  obtain ⟨hpos, hlt, hVH, _, _, hsep⟩ := h
  have hLR := M.L_lt_R hpos hlt
  have hVHL := hVH (M.L u_i u_j) ⟨le_rfl, hLR.le⟩
  have hVHR := hVH (M.R u_i u_j) ⟨hLR.le, le_rfl⟩
  rcases hsep with ⟨h0H, _⟩ | ⟨h0H, h1H⟩
  · left
    have hlt_β : u_i - u_j < M.β := by
      by_contra hge
      push Not at hge
      have hReq : M.R u_i u_j = u_j + M.H := min_eq_right (by dsimp only [H]; linarith)
      have hR := h0H (M.R u_i u_j) ⟨lt_of_le_of_lt (le_max_left _ _) hLR, le_rfl⟩
      rw [hReq] at hR hVHR
      have ha0 : M.arc0 (u_j + M.H) = M.lineV u_j (u_j + M.H) := by
        unfold arc0 lineV; rw [M.f_add_H]; ring
      linarith
    have hReq : M.R u_i u_j = u_i + M.α := min_eq_left (by dsimp only [H]; linarith)
    rw [hReq] at h0H
    have hfa := h0H (u_i + M.α) ⟨by linarith [M.hα], le_rfl⟩
    unfold arc0 lineH at hfa
    exact ⟨hlt_β, by linarith, h0H⟩
  · right
    have hgt_α : M.α < u_i - u_j := by
      by_contra hle
      push Not at hle
      have hLeq : M.L u_i u_j = u_j + M.α := max_eq_right (by linarith)
      have hL := h1H (M.L u_i u_j) ⟨le_rfl, lt_of_lt_of_le hLR (min_le_left _ _)⟩
      rw [hLeq] at hL hVHL
      have ha1 : M.arc1 (u_j + M.α) = M.lineV u_j (u_j + M.α) := by
        unfold arc1 lineV H; simp only [add_sub_cancel_right]; ring
      linarith
    have hLeq : M.L u_i u_j = u_i := max_eq_left (by linarith)
    have hL := h1H (M.L u_i u_j) ⟨le_rfl, lt_of_lt_of_le hLR (min_le_left _ _)⟩
    rw [hLeq] at hL
    unfold arc1 lineH at hL
    have hfb : M.f (u_i - M.α) = M.f (u_i + M.β) := by
      rw [← M.f_add_H (u_i - M.α)]; congr 1; dsimp only [H]; ring
    rw [hfb] at hL
    exact ⟨hgt_α, by linarith, h0H⟩

/-- **Lemma 1 (`not_A0Pos_of_quad1`)**: `IsA0Pos u_i u_j` cannot hold when both
`f(u_i + α) ≤ f(u_i) - αβ` and `f(u_i + β) ≤ f(u_i) + αβ`. -/
private lemma not_isA0Pos_of_quad1 (M : PeriodicModel) {u_i u_j : ℝ} (h : M.IsA0Pos u_i u_j)
    (hfa : M.f (u_i + M.α) ≤ M.f u_i - M.α * M.β)
    (hfb : M.f (u_i + M.β) ≤ M.f u_i + M.α * M.β) : False := by
  rcases M.isA0Pos_subtypes h with ⟨_, hlt, _⟩ | ⟨_, hlt, _⟩ <;> linarith

/-- **Lemma 2 (`isA0Pos_unique`)**: at a fixed first vertex `u_i`, at most one `u_j` gives
`IsA0Pos u_i u_j`. -/
private lemma isA0Pos_unique (M : PeriodicModel) {u_i u_j₁ u_j₂ : ℝ}
    (h1 : M.IsA0Pos u_i u_j₁) (h2 : M.IsA0Pos u_i u_j₂) : u_j₁ = u_j₂ := by
  have haux : ∀ {a b : ℝ}, M.IsA0Pos u_i a → M.IsA0Pos u_i b → b < a → False := by
    intro a b ha hb hba
    have hgap : a - b < M.β := by
      rcases M.isA0Pos_subtypes ha with ⟨haβ, _, haH⟩ | ⟨haα, _, haH⟩
      · rcases M.isA0Pos_subtypes hb with ⟨hbβ, _, _⟩ | ⟨_, _, hbH⟩
        · linarith [ha.1, hbβ]
        · -- Contradiction between `haH` (`arc0 > lineH`) and `hbH` (`arc0 < lineH`) near `u_i`.
          have hLRb := M.L_lt_R hb.1 hb.2.1
          have hui_lt_Rb : u_i < M.R u_i b := lt_of_le_of_lt (le_max_left _ _) hLRb
          have hRle : M.R u_i b ≤ u_i + M.α := min_le_left _ _
          let w := (u_i + M.R u_i b) / 2
          have hw1 : w ∈ Set.Ioc u_i (u_i + M.α) :=
            ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
          have hw2 : w ∈ Set.Ioc u_i (M.R u_i b) :=
            ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
          linarith [haH w hw1, hbH w hw2]
      · rcases M.isA0Pos_subtypes hb with ⟨_, _, hbH⟩ | ⟨_, _, _⟩
        · have hLRa := M.L_lt_R ha.1 ha.2.1
          have hui_lt_Ra : u_i < M.R u_i a := lt_of_le_of_lt (le_max_left _ _) hLRa
          have hRle : M.R u_i a ≤ u_i + M.α := min_le_left _ _
          let w := (u_i + M.R u_i a) / 2
          have hw1 : w ∈ Set.Ioc u_i (M.R u_i a) :=
            ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
          have hw2 : w ∈ Set.Ioc u_i (u_i + M.α) :=
            ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
          linarith [haH w hw1, hbH w hw2]
        · have hblt : u_i - b < M.α + M.β := hb.2.1
          linarith [haα, hblt]
    -- Evaluate `ha`'s `lineV a < arc0` at `b + H` and `hb`'s `lineV b < arc1` at `a + α`.
    have hmem1 : b + M.H ∈ Set.Ico (M.L u_i a) (a + M.H) := by
      refine ⟨max_le (by linarith [hb.2.1]) (by dsimp only [H]; linarith), by linarith⟩
    have hineq1 := ha.2.2.2.1 (b + M.H) hmem1
    unfold lineV arc0 at hineq1
    rw [M.f_add_H] at hineq1
    have hmem2 : a + M.α ∈ Set.Ioc (b + M.α) (M.R u_i b) := by
      refine ⟨by linarith, le_min (by linarith [ha.1]) (by dsimp only [H]; linarith)⟩
    have hineq2 := hb.2.2.2.2.1 (a + M.α) hmem2
    unfold lineV arc1 H at hineq2
    simp only [add_sub_cancel_right] at hineq2
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux h2 h1 hlt
  · exact haux h1 h2 hgt

/-- **Lemma 3 (`not_isA0Pos_and_isA1Neg`)**: at a fixed vertex `u_k`, `IsA0Pos u_k u_j` and
`IsA1Neg u_i u_k` cannot both hold. -/
private lemma not_isA0Pos_and_isA1Neg (M : PeriodicModel) {u_k u_j u_i : ℝ}
    (hA0 : M.IsA0Pos u_k u_j) (hA1 : M.IsA1Neg u_i u_k) : False := by
  have hA1' : M.reflectV.IsA0Pos u_k (u_i - M.H) := (M.reflectV_isA0Pos u_i u_k).mpr hA1
  have hsub0 := M.isA0Pos_subtypes hA0
  have hsub1 := M.reflectV.isA0Pos_subtypes hA1'
  -- Translate the two `reflectV` sub-types back into direct inequalities on `M`.
  have hfb_lt_of_plus : u_k - (u_i - M.H) < M.α → M.f (u_k + M.β) < M.f u_k + M.α * M.β →
      u_i - u_k > M.β := by
    intro h1 _; dsimp only [H] at h1; linarith
  rcases hsub0 with ⟨hδ1β, hfa_gt, h0H_gt⟩ | ⟨hδ1α, hfb_gt, h0H_lt⟩
  · -- `hA0` is `A0+(+)`: `u_k - u_j < β`, `f(u_k + α) > f(u_k) - αβ`.
    rcases hsub1 with ⟨h1_gap, hfb_lt, _⟩ | ⟨_, hfa_lt, _⟩
    · -- `hA1` is `A1-(+)`: `u_i - u_k > β`.
      have hδ2β : M.β < u_i - u_k := by dsimp only [H, reflectV] at h1_gap; linarith
      have hfj_lt : M.f u_j < M.f u_k - M.α * (u_k - u_j) := by
        have h1 := M.f_lt_wedge01_of_lineV_lt_lineH hA0.1 hA0.2.1 hA0.2.2.1
        unfold wedge01 H at h1
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by linarith))] at h1
        linarith
      have hfi_gt : M.f u_k + M.β * (M.H - (u_i - u_k)) < M.f u_i := by
        have h1 := M.f_lt_wedge01_of_lineV_lt_lineH hA1.1 hA1.2.1 hA1.2.2.1
        unfold wedge01 H at h1
        rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith) h)] at h1
        dsimp only [H]; linarith
      -- Extract `lineV u_k < arc0` on `[L₂, u_k + H)` from `hA1`'s `A1-(+)` sub-type.
      have h0V_A1 : ∀ w ∈ Set.Ico (M.L u_i u_k) (u_k + M.H), M.lineV u_k w < M.arc0 w := by
        rcases hA1.2.2.2.2.2 with ⟨hpos, _⟩ | ⟨_, h1V_gt⟩
        · exact hpos
        · exfalso
          have hR2 : M.R u_i u_k = u_k + M.H := min_eq_right (by dsimp only [H]; linarith)
          have hRmem : u_k + M.H ∈ Set.Ioc (u_k + M.α) (M.R u_i u_k) := by
            rw [hR2]; exact ⟨by dsimp only [H]; linarith [M.hβ], le_rfl⟩
          have hat := h1V_gt (u_k + M.H) hRmem
          unfold lineV arc1 H at hat
          rw [show u_k + (M.α + M.β) - M.α = u_k + M.β by ring] at hat
          change -M.f u_k - M.β * M.α < -M.f (u_k + M.β) at hfb_lt
          linarith
      -- Extract `arc1 < lineH u_k` on `[L₁, u_k + α)` from `hA0`'s `A0+(+)` sub-type.
      have h1H_A0 : ∀ w ∈ Set.Ico (M.L u_k u_j) (u_k + M.α), M.arc1 w < M.lineH u_k w := by
        rcases hA0.2.2.2.2.2 with ⟨_, hlt⟩ | ⟨hneg, _⟩
        · exact hlt
        · exfalso
          have hLR1 := M.L_lt_R hA0.1 hA0.2.1
          have hRle : M.R u_k u_j ≤ u_k + M.α := min_le_left _ _
          have hLge : u_k ≤ M.L u_k u_j := le_max_left _ _
          have hmid1 : (M.L u_k u_j + M.R u_k u_j) / 2 ∈ Set.Ioc u_k (M.R u_k u_j) :=
            ⟨by linarith, by linarith⟩
          have hmid2 : (M.L u_k u_j + M.R u_k u_j) / 2 ∈ Set.Ioc u_k (u_k + M.α) :=
            ⟨by linarith, by linarith⟩
          linarith [h0H_gt _ hmid2, hneg _ hmid1]
      rcases lt_or_ge (u_j + M.H) u_i with hlt_sum | hge_sum
      · -- `u_j + H < u_i`: evaluate `h1H_A0` at `w' = u_i - β`.
        have hlt_a1 : u_i - u_k < M.α + M.β := hA1.2.1
        have hw' : u_i - M.β ∈ Set.Ico (M.L u_k u_j) (u_k + M.α) := by
          refine ⟨max_le (by linarith) (by dsimp only [H] at hlt_sum; linarith),
            by linarith⟩
        have hat := h1H_A0 (u_i - M.β) hw'
        unfold arc1 lineH at hat
        rw [show u_i - M.β - M.α = u_i - M.H by dsimp only [H]; ring, M.f_sub_H] at hat
        have hfi' : M.f u_k + M.β * (M.α + M.β - (u_i - u_k)) < M.f u_i := hfi_gt
        linarith
      · -- `u_i ≤ u_j + H`: evaluate `h0V_A1` at `w = u_j + H`.
        have hw : u_j + M.H ∈ Set.Ico (M.L u_i u_k) (u_k + M.H) := by
          refine ⟨max_le hge_sum (by dsimp only [H]; linarith), by linarith [hA0.1]⟩
        have hat := h0V_A1 (u_j + M.H) hw
        unfold lineV arc0 at hat
        rw [M.f_add_H] at hat
        linarith
    · -- `hA1` is `A1-(-)`: `f(u_k + α) < f(u_k) - αβ` contradicts `hfa_gt`!
      change -M.f u_k + M.β * M.α < -M.f (u_k + M.α) at hfa_lt
      linarith
  · -- `hA0` is `A0+(-)`: `u_k - u_j > α`, `f(u_k + β) > f(u_k) + αβ`.
    rcases hsub1 with ⟨_, hfb_lt, _⟩ | ⟨h1_gap, hfa_lt, _⟩
    · -- `hA1` is `A1-(+)`: `f(u_k + β) < f(u_k) + αβ` contradicts `hfb_gt`!
      change -M.f u_k - M.β * M.α < -M.f (u_k + M.β) at hfb_lt
      linarith
    · -- `hA1` is `A1-(-)`: `u_i - u_k < α`.
      have hδ2α : u_i - u_k < M.α := by dsimp only [H, reflectV] at h1_gap; linarith
      have hfj_lt : M.f u_j < M.f u_k := M.f_lt_of_lineV_lt_lineH hA0.1 hA0.2.1 hA0.2.2.1
      have hfi_gt : M.f u_k < M.f u_i := M.f_lt_of_lineV_lt_lineH hA1.1 hA1.2.1 hA1.2.2.1
      -- Extract `lineV u_k < arc1` on `(u_k + α, R₂]` from `hA1`'s `A1-(-)` sub-type.
      have h1V_A1 : ∀ w ∈ Set.Ioc (u_k + M.α) (M.R u_i u_k), M.lineV u_k w < M.arc1 w := by
        rcases hA1.2.2.2.2.2 with ⟨hpos, _⟩ | ⟨_, hpos⟩
        · exfalso
          have hL2 : M.L u_i u_k = u_k + M.α := max_eq_right (by linarith)
          have hLmem : u_k + M.α ∈ Set.Ico (M.L u_i u_k) (u_k + M.H) := by
            rw [hL2]; exact ⟨le_rfl, by dsimp only [H]; linarith [M.hβ]⟩
          have hat := hpos (u_k + M.α) hLmem
          unfold lineV arc0 H at hat
          change -M.f u_k + M.β * M.α < -M.f (u_k + M.α) at hfa_lt
          linarith
        · exact hpos
      rcases lt_or_ge u_i (u_j + M.H) with hlt_sum | hge_sum
      · -- `u_i < u_j + H`: evaluate `h0H_lt` (`arc0 < lineH u_k`) at `u_i`.
        have hmem : u_i ∈ Set.Ioc u_k (M.R u_k u_j) :=
          ⟨by linarith [hA1.1], le_min (by linarith) hlt_sum.le⟩
        have hat := h0H_lt u_i hmem
        unfold arc0 lineH at hat
        have : 0 < M.β * (u_i - u_k) := mul_pos M.hβ hA1.1
        linarith
      · -- `u_j + H ≤ u_i`: evaluate `h1V_A1` at `w = u_j + H + α`.
        have hne : u_j + M.H ≠ u_i := fun heq => by
          have : M.f u_i = M.f u_j := by rw [← heq, M.f_add_H]
          linarith
        have hlt_ij : u_j + M.H < u_i := lt_of_le_of_ne hge_sum hne
        have hmem : u_j + M.H + M.α ∈ Set.Ioc (u_k + M.α) (M.R u_i u_k) := by
          refine ⟨by linarith [hA0.2.1], le_min (by linarith) (by dsimp only [H]; linarith)⟩
        have hat := h1V_A1 (u_j + M.H + M.α) hmem
        unfold lineV arc1 at hat
        rw [add_sub_cancel_right, M.f_add_H] at hat
        have hpos_m : 0 < M.α * (u_j + M.H - u_k) := mul_pos M.hα (by linarith [hA0.2.1])
        have hmul : M.α * (u_j + M.H - u_k) =
            M.α * (u_j + M.H + M.α - (u_k + M.H)) + M.α * M.β := by dsimp only [H]; ring
        linarith

/-- **Lemma 4 (`not_is01Pos_and_isA0Pos`)**: `Is01Pos u_k` and `IsA0Pos u_k u_j` are disjoint. -/
private lemma not_is01Pos_and_isA0Pos (M : PeriodicModel) {u_k u_j : ℝ}
    (h01 : M.Is01Pos u_k) (hA0 : M.IsA0Pos u_k u_j) : False := by
  have h1 := M.f_lt_wedge01_of_lineV_lt_lineH hA0.1 hA0.2.1 hA0.2.2.1
  have h2 := h01 (u_j + M.H) ⟨by linarith [hA0.2.1], by linarith [hA0.1]⟩
  rw [M.f_add_H] at h2
  linarith

/-- **Lemma 5 (`not_is10Pos_and_isA0Pos`)**: `Is10Pos u_k` and `IsA0Pos u_k u_j` are disjoint. -/
private lemma not_is10Pos_and_isA0Pos (M : PeriodicModel) {u_k u_j : ℝ}
    (h10 : M.Is10Pos u_k) (hA0 : M.IsA0Pos u_k u_j) : False := by
  have h1 := M.f_lt_of_lineV_lt_lineH hA0.1 hA0.2.1 hA0.2.2.1
  have h2 := h10 (u_j + M.H) ⟨by linarith [hA0.2.1], by linarith [hA0.1]⟩
  rw [M.f_add_H] at h2
  unfold wedge10 at h2
  split_ifs at h2 with hle
  · have : 0 < M.α * (u_j + M.H - u_k) := mul_pos M.hα (by linarith [hA0.2.1])
    linarith
  · have : 0 < M.β * (u_k - u_j) := mul_pos M.hβ hA0.1
    linarith

/-- **Lemma 6 (`not_isA0Pos_and_isB1Pos_of_fbeta_lt`)**: when `f(u_k + β) < f(u_k) + αβ`,
`IsA0Pos u_k u_j` and `IsB1Pos u_i u_k` cannot both hold. -/
private lemma not_isA0Pos_and_isB1Pos_of_fbeta_lt (M : PeriodicModel) {u_k u_j u_i : ℝ}
    (hfb : M.f (u_k + M.β) < M.f u_k + M.α * M.β)
    (hA0 : M.IsA0Pos u_k u_j) (hB1 : M.IsB1Pos u_i u_k) : False := by
  have hB1' : M.reflectH.IsA0Pos (-u_k) (-u_i) := (M.reflectH_isA0Pos u_i u_k).mpr hB1
  -- Both `hA0` and `hB1'` must be in their `(+)` sub-types because `f(u_k + β) < f(u_k) + αβ`.
  rcases M.isA0Pos_subtypes hA0 with ⟨_, _, h0H_gt⟩ | ⟨_, hfb_gt, _⟩
  · rcases M.reflectH.isA0Pos_subtypes hB1' with ⟨hδ2α, _, _⟩ | ⟨_, hfb_gt', _⟩
    · have hlt_α : u_i - u_k < M.α := by dsimp only [reflectH] at hδ2α; linarith
      have hat1 := h0H_gt u_i ⟨by linarith [hB1.1], by linarith⟩
      unfold arc0 lineH at hat1
      have hfi_lt := M.reflectH.f_lt_wedge01_of_lineV_lt_lineH hB1'.1 hB1'.2.1 hB1'.2.2.1
      unfold wedge01 reflectH H at hfi_lt
      simp only [neg_neg] at hfi_lt
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by linarith))] at hfi_lt
      linarith
    · change M.f (-(-u_k)) + M.β * M.α < M.f (-(-u_k + M.α)) at hfb_gt'
      rw [neg_neg, show -(-u_k + M.α) = (u_k + M.β) - M.H by dsimp only [H]; ring, M.f_sub_H]
        at hfb_gt'
      linarith
  · linarith

/-! #### Symmetry Corollaries & 4-Quadrant Per-Vertex Charging Bound (`≤ 2`) -/

/-- Lift any `u_j ∈ (u₀ - H, u₀]` relative to `u_i ∈ (u₀ - H, u₀]` (`u_i ≠ u_j`) into
`(u_i - H, u_i)`. -/
private noncomputable def liftCoord (M : PeriodicModel) (u_i u_j : ℝ) : ℝ :=
  if u_j < u_i then u_j else u_j - M.H

private lemma liftCoord_bounds (M : PeriodicModel) {u₀ u_i u_j : ℝ}
    (hi : u_i ∈ Set.Ioc (u₀ - M.H) u₀) (hj : u_j ∈ Set.Ioc (u₀ - M.H) u₀) (hne : u_i ≠ u_j) :
    0 < u_i - M.liftCoord u_i u_j ∧ u_i - M.liftCoord u_i u_j < M.H := by
  unfold liftCoord
  split_ifs with hlt
  · exact ⟨by linarith, by linarith [hi.2, hj.1]⟩
  · have hgt : u_i < u_j := lt_of_le_of_ne (not_lt.mp hlt) hne
    exact ⟨by linarith [hi.1, hj.2], by linarith⟩

private lemma liftCoord_inj (M : PeriodicModel) {u₀ u_i u_j₁ u_j₂ : ℝ}
    (hj₁ : u_j₁ ∈ Set.Ioc (u₀ - M.H) u₀) (hj₂ : u_j₂ ∈ Set.Ioc (u₀ - M.H) u₀)
    (heq : M.liftCoord u_i u_j₁ = M.liftCoord u_i u_j₂) : u_j₁ = u_j₂ := by
  unfold liftCoord at heq
  split_ifs at heq with h1 h2 h2
  · exact heq
  · linarith [hj₁.1, hj₂.2]
  · linarith [hj₁.2, hj₂.1]
  · linarith

private lemma isA1Neg_add_H (M : PeriodicModel) (u_i u_j : ℝ) :
    M.IsA1Neg (u_i + M.H) (u_j + M.H) ↔ M.IsA1Neg u_i u_j := by
  rw [← M.reflectV_isA0Pos, ← M.reflectV_isA0Pos, add_sub_right_comm, ← M.reflectV_H,
    M.reflectV.isA0Pos_add_H]

private lemma isB1Pos_add_H (M : PeriodicModel) (u_i u_j : ℝ) :
    M.IsB1Pos (u_i + M.H) (u_j + M.H) ↔ M.IsB1Pos u_i u_j := by
  rw [← M.reflectH_isA0Pos, ← M.reflectH_isA0Pos]
  have h1 := M.reflectH.isA0Pos_add_H (-(u_j + M.H)) (-(u_i + M.H))
  rw [reflectH_H] at h1
  simpa [neg_add, add_neg_cancel_right] using h1.symm

private lemma isB0Neg_add_H (M : PeriodicModel) (u_i u_j : ℝ) :
    M.IsB0Neg (u_i + M.H) (u_j + M.H) ↔ M.IsB0Neg u_i u_j := by
  rw [← M.reflectV_isB1Pos, ← M.reflectV_isB1Pos, add_sub_right_comm, ← M.reflectV_H,
    M.reflectV.isB1Pos_add_H]

/-- Helper: `reflectV` on `IsB0Neg` with `u_k` aligned in the second slot. -/
private lemma reflectV_isB1Pos_shift (M : PeriodicModel) (u_k u_j : ℝ) :
    M.reflectV.IsB1Pos (u_j + M.H) u_k ↔ M.IsB0Neg u_k u_j := by
  rw [← M.reflectV_isB1Pos u_k u_j]
  have h := M.reflectV.isB1Pos_add_H u_j (u_k - M.H)
  rw [reflectV_H, sub_add_cancel] at h
  exact h

open Classical in
/-- **Per-Vertex Charging Bound (`≤ 2` per vertex `k`)**: for any finite set of `m` coordinates
`u : Fin m → ℝ` in a single half-open period `(u₀ - H, u₀]`, the total number of walks charged to
any fixed vertex `k : Fin m` is at most `2`:
- adjacent `01+` / `01-` at `k`,
- adjacent `10+` / `10-` at `k`,
- separated `A0+` (`k, j`), `A1-` (`i, k`), `B1+` (`i, k`), `B0-` (`k, j`). -/
private lemma vertex_charge_le_two (M : PeriodicModel) {m : ℕ} (u : Fin m → ℝ) (u₀ : ℝ)
    (hu_range : ∀ i : Fin m, u i ∈ Set.Ioc (u₀ - M.H) u₀) (hu_inj : Function.Injective u)
    (k : Fin m) :
    (if M.Is01Pos (u k) then 1 else 0) + (if M.Is01Neg (u k) then 1 else 0) +
    (if M.Is10Pos (u k) then 1 else 0) + (if M.Is10Neg (u k) then 1 else 0) +
    (Finset.univ.filter fun j : Fin m => j ≠ k ∧ M.IsA0Pos (u k) (M.liftCoord (u k) (u j))).card +
    (Finset.univ.filter fun i : Fin m => i ≠ k ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u k))).card +
    (Finset.univ.filter fun i : Fin m => i ≠ k ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u k))).card +
    (Finset.univ.filter fun j : Fin m => j ≠ k ∧ M.IsB0Neg (u k) (M.liftCoord (u k) (u j))).card
      ≤ 2 := by
  -- Helper: rewrite `liftCoord (u i) (u k)` so `u k` sits directly in the second slot!
  have hlift_swap : ∀ (i : Fin m), i ≠ k →
      ∃ u_i' : ℝ, (u_i' = u i ∨ u_i' = u i + M.H) ∧
        (M.IsA1Neg (u i) (M.liftCoord (u i) (u k)) ↔ M.IsA1Neg u_i' (u k)) ∧
        (M.IsB1Pos (u i) (M.liftCoord (u i) (u k)) ↔ M.IsB1Pos u_i' (u k)) := by
    intro i hik
    unfold liftCoord
    split_ifs with hlt
    · exact ⟨u i, Or.inl rfl, Iff.rfl, Iff.rfl⟩
    · refine ⟨u i + M.H, Or.inr rfl, ?_, ?_⟩
      · have := M.isA1Neg_add_H (u i) (u k - M.H)
        simpa [sub_add_cancel] using this.symm
      · have := M.isB1Pos_add_H (u i) (u k - M.H)
        simpa [sub_add_cancel] using this.symm
  set c01p := if M.Is01Pos (u k) then 1 else 0
  set c01n := if M.Is01Neg (u k) then 1 else 0
  set c10p := if M.Is10Pos (u k) then 1 else 0
  set c10n := if M.Is10Neg (u k) then 1 else 0
  set SA0 := Finset.univ.filter fun j : Fin m => j ≠ k ∧ M.IsA0Pos (u k) (M.liftCoord (u k) (u j))
  set SA1 := Finset.univ.filter fun i : Fin m => i ≠ k ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u k))
  set SB1 := Finset.univ.filter fun i : Fin m => i ≠ k ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u k))
  set SB0 := Finset.univ.filter fun j : Fin m => j ≠ k ∧ M.IsB0Neg (u k) (M.liftCoord (u k) (u j))
  -- 1. Each of the 4 separated sets has cardinality ≤ 1 (Lemma 2 + Klein four-group!).
  have hSA0_le : SA0.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
    have h1 := (Finset.mem_filter.mp hj₁).2.2
    have h2 := (Finset.mem_filter.mp hj₂).2.2
    exact hu_inj (M.liftCoord_inj (hu_range j₁) (hu_range j₂) (M.isA0Pos_unique h1 h2))
  have hSA1_le : SA1.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => by
    obtain ⟨h1ne, h1⟩ := (Finset.mem_filter.mp hi₁).2
    obtain ⟨h2ne, h2⟩ := (Finset.mem_filter.mp hi₂).2
    obtain ⟨ui₁', hui₁', h1', _⟩ := hlift_swap i₁ h1ne
    obtain ⟨ui₂', hui₂', h2', _⟩ := hlift_swap i₂ h2ne
    have hp1 := (M.reflectV_isA0Pos ui₁' (u k)).mpr (h1'.mp h1)
    have hp2 := (M.reflectV_isA0Pos ui₂' (u k)).mpr (h2'.mp h2)
    have heq : ui₁' - M.H = ui₂' - M.H := M.reflectV.isA0Pos_unique hp1 hp2
    have heq' : ui₁' = ui₂' := by linarith
    rcases hui₁' with rfl | rfl <;> rcases hui₂' with rfl | rfl
    · exact hu_inj heq'
    · exfalso; linarith [(hu_range i₁).2, (hu_range i₂).1]
    · exfalso; linarith [(hu_range i₁).1, (hu_range i₂).2]
    · exact hu_inj (by linarith)
  have hSB1_le : SB1.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => by
    obtain ⟨h1ne, h1⟩ := (Finset.mem_filter.mp hi₁).2
    obtain ⟨h2ne, h2⟩ := (Finset.mem_filter.mp hi₂).2
    obtain ⟨ui₁', hui₁', _, h1'⟩ := hlift_swap i₁ h1ne
    obtain ⟨ui₂', hui₂', _, h2'⟩ := hlift_swap i₂ h2ne
    have hp1 := (M.reflectH_isA0Pos ui₁' (u k)).mpr (h1'.mp h1)
    have hp2 := (M.reflectH_isA0Pos ui₂' (u k)).mpr (h2'.mp h2)
    have heq' : ui₁' = ui₂' := neg_injective (M.reflectH.isA0Pos_unique hp1 hp2)
    rcases hui₁' with rfl | rfl <;> rcases hui₂' with rfl | rfl
    · exact hu_inj heq'
    · exfalso; linarith [(hu_range i₁).2, (hu_range i₂).1]
    · exfalso; linarith [(hu_range i₁).1, (hu_range i₂).2]
    · exact hu_inj (by linarith)
  have hSB0_le : SB0.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
    have h1 := (M.reflectV_isB1Pos_shift (u k) (M.liftCoord (u k) (u j₁))).mpr
      (Finset.mem_filter.mp hj₁).2.2
    have h2 := (M.reflectV_isB1Pos_shift (u k) (M.liftCoord (u k) (u j₂))).mpr
      (Finset.mem_filter.mp hj₂).2.2
    have h1' := (M.reflectV.reflectH_isA0Pos _ (u k)).mpr h1
    have h2' := (M.reflectV.reflectH_isA0Pos _ (u k)).mpr h2
    have heq : M.liftCoord (u k) (u j₁) + M.H = M.liftCoord (u k) (u j₂) + M.H :=
      neg_injective (M.reflectV.reflectH.isA0Pos_unique h1' h2')
    exact hu_inj (M.liftCoord_inj (hu_range j₁) (hu_range j₂) (by linarith))
  -- 2. Slot exclusivity (Lemma 3 + `reflectH`):
  -- `SA0.card + SA1.card ≤ 1`, `SB1.card + SB0.card ≤ 1`.
  have hslotA : SA0.card + SA1.card ≤ 1 := by
    by_cases hA0ne : SA0.Nonempty
    · obtain ⟨j, hj⟩ := hA0ne
      have hA1e : SA1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        obtain ⟨hine, hA1⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨ui', _, hA1', _⟩ := hlift_swap i hine
        exact M.not_isA0Pos_and_isA1Neg (Finset.mem_filter.mp hj).2.2 (hA1'.mp hA1)
      rw [hA1e, Finset.card_empty, add_zero]; exact hSA0_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA0ne, Finset.card_empty, zero_add]; exact hSA1_le
  have hslotB : SB1.card + SB0.card ≤ 1 := by
    by_cases hB1ne : SB1.Nonempty
    · obtain ⟨i, hi⟩ := hB1ne
      obtain ⟨hine, hB1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨ui', _, _, hB1'⟩ := hlift_swap i hine
      have hB0e : SB0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        have h1 := (M.reflectH_isA0Pos ui' (u k)).mpr (hB1'.mp hB1)
        have h2 := (M.reflectH_isA1Neg (u k) (M.liftCoord (u k) (u j))).mpr
          (Finset.mem_filter.mp hj).2.2
        exact M.reflectH.not_isA0Pos_and_isA1Neg h1 h2
      rw [hB0e, Finset.card_empty, add_zero]; exact hSB1_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB1ne, Finset.card_empty, zero_add]; exact hSB0_le
  -- 3. Adjacent vs separated exclusions (Lemmas 4 & 5 + Klein four-group).
  have h01p_vs_sep : M.Is01Pos (u k) → SA0.card = 0 ∧ SB1.card = 0 := fun h01 => by
    constructor
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; exact M.not_is01Pos_and_isA0Pos h01 (Finset.mem_filter.mp hj).2.2
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hine, hB1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨ui', _, _, hB1'⟩ := hlift_swap i hine
      exact M.reflectH.not_is01Pos_and_isA0Pos ((M.reflectH_is01Pos (u k)).mpr h01)
        ((M.reflectH_isA0Pos ui' (u k)).mpr (hB1'.mp hB1))
  have h10p_vs_sep : M.Is10Pos (u k) → SA0.card = 0 ∧ SB1.card = 0 := fun h10 => by
    constructor
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; exact M.not_is10Pos_and_isA0Pos h10 (Finset.mem_filter.mp hj).2.2
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hine, hB1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨ui', _, _, hB1'⟩ := hlift_swap i hine
      exact M.reflectH.not_is10Pos_and_isA0Pos ((M.reflectH_is10Pos (u k)).mpr h10)
        ((M.reflectH_isA0Pos ui' (u k)).mpr (hB1'.mp hB1))
  have h01n_vs_sep : M.Is01Neg (u k) → SA1.card = 0 ∧ SB0.card = 0 := fun h01 => by
    constructor
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hine, hA1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨ui', _, hA1', _⟩ := hlift_swap i hine
      exact M.reflectV.not_is10Pos_and_isA0Pos ((M.reflectV_is10Pos (u k)).mpr h01)
        ((M.reflectV_isA0Pos ui' (u k)).mpr (hA1'.mp hA1))
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have h1 := (M.reflectV_isB1Pos_shift (u k) (M.liftCoord (u k) (u j))).mpr
        (Finset.mem_filter.mp hj).2.2
      exact M.reflectV.reflectH.not_is10Pos_and_isA0Pos
        ((M.reflectV.reflectH_is10Pos (u k)).mpr ((M.reflectV_is10Pos (u k)).mpr h01))
        ((M.reflectV.reflectH_isA0Pos _ (u k)).mpr h1)
  have h10n_vs_sep : M.Is10Neg (u k) → SA1.card = 0 ∧ SB0.card = 0 := fun h10 => by
    constructor
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hine, hA1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨ui', _, hA1', _⟩ := hlift_swap i hine
      exact M.reflectV.not_is01Pos_and_isA0Pos ((M.reflectV_is01Pos (u k)).mpr h10)
        ((M.reflectV_isA0Pos ui' (u k)).mpr (hA1'.mp hA1))
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have h1 := (M.reflectV_isB1Pos_shift (u k) (M.liftCoord (u k) (u j))).mpr
        (Finset.mem_filter.mp hj).2.2
      exact M.reflectV.reflectH.not_is01Pos_and_isA0Pos
        ((M.reflectV.reflectH_is01Pos (u k)).mpr ((M.reflectV_is01Pos (u k)).mpr h10))
        ((M.reflectV.reflectH_isA0Pos _ (u k)).mpr h1)
  -- Helper evaluations of wedges at `u k + α` and `u k + β`.
  have hw01_α : M.wedge01 (u k) (u k + M.α) = M.f (u k) - M.α * M.β := by
    unfold wedge01; rw [ite_eq_left_iff.mpr (fun h => absurd le_rfl h)]; ring
  have hw10_β : M.wedge10 (u k) (u k + M.β) = M.f (u k) + M.α * M.β := by
    unfold wedge10; rw [ite_eq_left_iff.mpr (fun h => absurd le_rfl h)]; ring
  have hw01_β_lt : M.wedge01 (u k) (u k + M.β) < M.f (u k) := by
    unfold wedge01 H
    split_ifs <;> [have := mul_pos M.hβ M.hβ; have := mul_pos M.hα M.hα] <;> linarith
  have hw10_α_gt : M.f (u k) < M.wedge10 (u k) (u k + M.α) := by
    unfold wedge10 H
    split_ifs <;> [have := mul_pos M.hα M.hα; have := mul_pos M.hβ M.hβ] <;> linarith
  have hmem_α : u k + M.α ∈ Set.Ioo (u k) (u k + M.H) :=
    ⟨by linarith [M.hα], by dsimp only [H]; linarith [M.hβ]⟩
  have hmem_β : u k + M.β ∈ Set.Ioo (u k) (u k + M.H) :=
    ⟨by linarith [M.hβ], by dsimp only [H]; linarith [M.hα]⟩
  have hite_le : ∀ (P : Prop), (if P then 1 else 0) ≤ 1 := fun P => by
    by_cases h : P
    · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]; omega
  -- 4. Exhaustive 4-quadrant case split on `(f(u k + α), f(u k + β))`.
  by_cases hfa : M.f (u k + M.α) ≤ M.f (u k) - M.α * M.β
  · by_cases hfb : M.f (u k + M.β) ≤ M.f (u k) + M.α * M.β
    · -- Quadrant 1: `f(u k + α) ≤ f(u k) - αβ ∧ f(u k + β) ≤ f(u k) + αβ`. Zero `+` walks!
      have hc01p : c01p = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_α, hw01_α]
      have hc10p : c10p = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_β, hw10_β]
      have hSA0 : SA0.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj; exact M.not_isA0Pos_of_quad1 (Finset.mem_filter.mp hj).2.2 hfa hfb
      have hSB1 : SB1.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨hine, hB1⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨ui', _, _, hB1'⟩ := hlift_swap i hine
        have hfa' : M.reflectH.f (-u k + M.reflectH.α) ≤
            M.reflectH.f (-u k) - M.reflectH.α * M.reflectH.β := by
          change M.f (-(-u k + M.β)) ≤ M.f (-(-u k)) - M.β * M.α
          rw [neg_neg, show -(-u k + M.β) = (u k + M.α) - M.H by dsimp only [H]; ring, M.f_sub_H]
          linarith
        have hfb' : M.reflectH.f (-u k + M.reflectH.β) ≤
            M.reflectH.f (-u k) + M.reflectH.α * M.reflectH.β := by
          change M.f (-(-u k + M.α)) ≤ M.f (-(-u k)) + M.β * M.α
          rw [neg_neg, show -(-u k + M.α) = (u k + M.β) - M.H by dsimp only [H]; ring, M.f_sub_H]
          linarith
        exact M.reflectH.not_isA0Pos_of_quad1 ((M.reflectH_isA0Pos ui' (u k)).mpr (hB1'.mp hB1))
          hfa' hfb'
      rw [hc01p, hc10p, hSA0, hSB1]
      by_cases h01n : M.Is01Neg (u k)
      · obtain ⟨h1, h2⟩ := h01n_vs_sep h01n
        have : c01n ≤ 1 := hite_le _
        have : c10n ≤ 1 := hite_le _
        omega
      · by_cases h10n : M.Is10Neg (u k)
        · obtain ⟨h1, h2⟩ := h10n_vs_sep h10n
          have : c01n ≤ 1 := hite_le _
          have : c10n ≤ 1 := hite_le _
          omega
        · have hc01n : c01n = 0 := ite_eq_right_iff.mpr fun h => absurd h h01n
          have hc10n : c10n = 0 := ite_eq_right_iff.mpr fun h => absurd h h10n
          omega
    · -- Quadrant 4: `f(u k + α) ≤ f(u k) - αβ` and `f(u k + β) > f(u k) + αβ`. Zero adjacent walks!
      push Not at hfb
      have hαβ : 0 < M.α * M.β := mul_pos M.hα M.hβ
      have hc01p : c01p = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_α, hw01_α]
      have hc01n : c01n = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_β, hw01_β_lt]
      have hc10p : c10p = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_α, hw10_α_gt]
      have hc10n : c10n = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_β, hw10_β]
      rw [hc01p, hc01n, hc10p, hc10n]
      omega
  · push Not at hfa
    by_cases hfb : M.f (u k + M.β) < M.f (u k) + M.α * M.β
    · -- Quadrant 3: `f(u k + α) > f(u k) - αβ` and `f(u k + β) < f(u k) + αβ`.
      have hc10p : c10p = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_β, hw10_β]
      have hc01n : c01n = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_α, hw01_α]
      have hplus : c01p + SA0.card + SB1.card ≤ 1 := by
        by_cases h01p : M.Is01Pos (u k)
        · obtain ⟨h1, h2⟩ := h01p_vs_sep h01p
          have : c01p ≤ 1 := hite_le _
          omega
        · have hc01p : c01p = 0 := ite_eq_right_iff.mpr fun h => absurd h h01p
          by_cases hA0ne : SA0.Nonempty
          · obtain ⟨j, hj⟩ := hA0ne
            have hSB1 : SB1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
              obtain ⟨hine, hB1⟩ := (Finset.mem_filter.mp hi).2
              obtain ⟨ui', _, _, hB1'⟩ := hlift_swap i hine
              exact M.not_isA0Pos_and_isB1Pos_of_fbeta_lt hfb (Finset.mem_filter.mp hj).2.2
                (hB1'.mp hB1)
            rw [hc01p, hSB1, Finset.card_empty]; omega
          · rw [hc01p, Finset.not_nonempty_iff_eq_empty.mp hA0ne, Finset.card_empty]; omega
      have hminus : c10n + SA1.card + SB0.card ≤ 1 := by
        by_cases h10n : M.Is10Neg (u k)
        · obtain ⟨h1, h2⟩ := h10n_vs_sep h10n
          have : c10n ≤ 1 := hite_le _
          omega
        · have hc10n : c10n = 0 := ite_eq_right_iff.mpr fun h => absurd h h10n
          by_cases hA1ne : SA1.Nonempty
          · obtain ⟨i, hi⟩ := hA1ne
            obtain ⟨hine, hA1⟩ := (Finset.mem_filter.mp hi).2
            obtain ⟨ui', _, hA1', _⟩ := hlift_swap i hine
            have hSB0 : SB0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
              have hfb' : M.reflectV.f (u k + M.reflectV.β) <
                  M.reflectV.f (u k) + M.reflectV.α * M.reflectV.β := by
                change -M.f (u k + M.α) < -M.f (u k) + M.β * M.α; linarith
              exact M.reflectV.not_isA0Pos_and_isB1Pos_of_fbeta_lt hfb'
                ((M.reflectV_isA0Pos ui' (u k)).mpr (hA1'.mp hA1))
                ((M.reflectV_isB1Pos_shift (u k) (M.liftCoord (u k) (u j))).mpr
                  (Finset.mem_filter.mp hj).2.2)
            rw [hc10n, hSB0, Finset.card_empty]; omega
          · rw [hc10n, Finset.not_nonempty_iff_eq_empty.mp hA1ne, Finset.card_empty]; omega
      rw [hc10p, hc01n]
      omega
    · -- Quadrant 2: `f(u k + α) > f(u k) - αβ` and `f(u k + β) ≥ f(u k) + αβ`. Zero `-` walks!
      push Not at hfb
      have hc01n : c01n = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_α, hw01_α]
      have hc10n : c10n = 0 := ite_eq_right_iff.mpr fun h => by linarith [h _ hmem_β, hw10_β]
      have hfa' : M.reflectV.f (u k + M.reflectV.α) ≤
          M.reflectV.f (u k) - M.reflectV.α * M.reflectV.β := by
        change -M.f (u k + M.β) ≤ -M.f (u k) - M.β * M.α; linarith
      have hfb' : M.reflectV.f (u k + M.reflectV.β) ≤
          M.reflectV.f (u k) + M.reflectV.α * M.reflectV.β := by
        change -M.f (u k + M.α) ≤ -M.f (u k) + M.β * M.α; linarith
      have hSA1 : SA1.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨hine, hA1⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨ui', _, hA1', _⟩ := hlift_swap i hine
        exact M.reflectV.not_isA0Pos_of_quad1 ((M.reflectV_isA0Pos ui' (u k)).mpr (hA1'.mp hA1))
          hfa' hfb'
      have hSB0 : SB0.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hB1 := (M.reflectV_isB1Pos_shift (u k) (M.liftCoord (u k) (u j))).mpr
          (Finset.mem_filter.mp hj).2.2
        have hfa'' : M.reflectV.reflectH.f (-u k + M.reflectV.reflectH.α) ≤
            M.reflectV.reflectH.f (-u k) - M.reflectV.reflectH.α * M.reflectV.reflectH.β := by
          change -M.f (-(-u k + M.α)) ≤ -M.f (-(-u k)) - M.α * M.β
          rw [neg_neg, show -(-u k + M.α) = (u k + M.β) - M.H by dsimp only [H]; ring, M.f_sub_H]
          linarith
        have hfb'' : M.reflectV.reflectH.f (-u k + M.reflectV.reflectH.β) ≤
            M.reflectV.reflectH.f (-u k) + M.reflectV.reflectH.α * M.reflectV.reflectH.β := by
          change -M.f (-(-u k + M.β)) ≤ -M.f (-(-u k)) + M.α * M.β
          rw [neg_neg, show -(-u k + M.β) = (u k + M.α) - M.H by dsimp only [H]; ring, M.f_sub_H]
          linarith
        exact M.reflectV.reflectH.not_isA0Pos_of_quad1
          ((M.reflectV.reflectH_isA0Pos _ (u k)).mpr hB1) hfa'' hfb''
      rw [hc01n, hc10n, hSA1, hSB0]
      by_cases h01p : M.Is01Pos (u k)
      · obtain ⟨h1, h2⟩ := h01p_vs_sep h01p
        have : c01p ≤ 1 := hite_le _
        have : c10p ≤ 1 := hite_le _
        omega
      · by_cases h10p : M.Is10Pos (u k)
        · obtain ⟨h1, h2⟩ := h10p_vs_sep h10p
          have : c01p ≤ 1 := hite_le _
          have : c10p ≤ 1 := hite_le _
          omega
        · have hc01p : c01p = 0 := ite_eq_right_iff.mpr fun h => absurd h h01p
          have hc10p : c10p = 0 := ite_eq_right_iff.mpr fun h => absurd h h10p
          omega

end PeriodicModel

/-! ### Orbit double counting and 2D-to-1D reduction for normalized open depth 2 -/

/-- Linear coordinate transform `(x, y) ↦ (x + y, α y - β x)`. -/
private def uvMap (α β : ℝ) (p : Plane) : Plane :=
  (p.1 + p.2, α * p.2 - β * p.1)

private lemma uvMap_add (α β : ℝ) (p q : Plane) :
    uvMap α β (p + q) = uvMap α β p + uvMap α β q := by
  ext <;> simp [uvMap] <;> ring

private lemma uvMap_sub (α β : ℝ) (p q : Plane) :
    uvMap α β (p - q) = uvMap α β p - uvMap α β q := by
  ext <;> simp [uvMap] <;> ring

private lemma uvMap_smul (α β t : ℝ) (p : Plane) :
    uvMap α β (t • p) = t • uvMap α β p := by
  ext <;> simp [uvMap] <;> ring

private lemma uvMap_injective {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Function.Injective (uvMap α β) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [uvMap] at h1 h2
  have hH : 0 < α + β := add_pos hα hβ
  have hx : (α + β) * (p.1 - q.1) = 0 := by linear_combination α * h1 - h2
  have hy : (α + β) * (p.2 - q.2) = 0 := by linear_combination β * h1 + h2
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hH.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hH.ne'))

/-- Embed `Equiv.Perm (Fin m)` into `Equiv.Perm (Fin (m + 1))` fixing `0`. -/
private def embedZero {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

@[simp]
private lemma embedZero_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : embedZero σ 0 = 0 := rfl

@[simp]
private lemma embedZero_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    embedZero σ i.succ = (σ i).succ := rfl

/-- Extract the tail permutation on `Fin m` from any `π : Equiv.Perm (Fin (m + 1))` fixing `0`. -/
private def tailZero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = 0) :
    Equiv.Perm (Fin m) where
  toFun i := (π i.succ).pred (fun h => Fin.succ_ne_zero i (π.injective (h.trans h0.symm)))
  invFun i := (π⁻¹ i.succ).pred (fun h =>
    have hinv0 : π⁻¹ 0 = 0 := (Equiv.symm_apply_eq π).mpr h0.symm
    Fin.succ_ne_zero i (π⁻¹.injective (h.trans hinv0.symm)))
  left_inv i := Fin.succ_injective _ (by simp)
  right_inv i := Fin.succ_injective _ (by simp)

private lemma embedZero_tailZero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = 0) :
    embedZero (tailZero π h0) = π := by
  ext x
  refine Fin.cases (by simp [h0]) (fun i => by simp [tailZero]) x

private lemma dihedralHom_r_mul_neg' {m : ℕ} (r : Fin (m + 1)) :
    dihedralHom m (.r r) * dihedralHom m (.r (-r)) = 1 :=
  Equiv.ext fun i => by change (i + (-r)) + r = i; abel

private lemma dihedralHom_r_neg_mul' {m : ℕ} (r : Fin (m + 1)) :
    dihedralHom m (.r (-r)) * dihedralHom m (.r r) = 1 :=
  Equiv.ext fun i => by change (i + r) + (-r) = i; abel

/-- Reduction of `treatProb` to permutations fixing `0` (`embedZero σ`). -/
private lemma treatProb_eq_embedZero {m : ℕ} (s : StepList (m + 1)) :
    s.treatProb =
      (Nat.card {σ : Equiv.Perm (Fin m) // s.IsSimpleWalk (embedZero σ)} : ℝ) /
        (Nat.factorial m : ℝ) := by
  have hfix0 : ∀ π : Equiv.Perm (Fin (m + 1)),
      (π * dihedralHom m (.r (π⁻¹ 0))) 0 = 0 := fun π => by
    change π ((0 : Fin (m + 1)) + π⁻¹ 0) = 0
    rw [zero_add]; simp [Equiv.Perm.inv_def]
  let e : Equiv.Perm (Fin m) × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun ⟨σ, r⟩ => embedZero σ * dihedralHom m (.r (-r))
      invFun := fun π => (tailZero (π * dihedralHom m (.r (π⁻¹ 0))) (hfix0 π), π⁻¹ 0)
      left_inv := fun ⟨σ, r⟩ => by
        have hinv0 : (embedZero σ * dihedralHom m (.r (-r)))⁻¹ 0 = r := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
          symm
          change embedZero σ (r + (-r)) = 0
          rw [add_neg_cancel, embedZero_zero]
        have hmul : (embedZero σ * dihedralHom m (.r (-r))) * dihedralHom m (.r r) =
            embedZero σ := by
          rw [mul_assoc, dihedralHom_r_neg_mul', mul_one]
        apply Prod.ext
        · ext i
          simp only [tailZero, hinv0, hmul, Equiv.coe_fn_mk, embedZero_succ, Fin.pred_succ]
        · exact hinv0
      right_inv := fun π => by
        dsimp only
        rw [embedZero_tailZero, mul_assoc, dihedralHom_r_mul_neg', mul_one] }
  have he_simp : ∀ p : Equiv.Perm (Fin m) × Fin (m + 1),
      s.IsSimpleWalk (e p) ↔ s.IsSimpleWalk (embedZero p.1) := fun ⟨σ, r⟩ => by
    have hg : dihedralHom m (.r (-r)) ∈ dihedralSubgroup (m + 1) := by
      rw [← range_dihedralHom m]; exact ⟨.r (-r), rfl⟩
    exact s.isSimpleWalk_comp_dihedral (embedZero σ) hg
  have hcard : Nat.card {π : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk π} =
      Nat.card {σ : Equiv.Perm (Fin m) // s.IsSimpleWalk (embedZero σ)} * (m + 1) := by
    let eS : {σ : Equiv.Perm (Fin m) // s.IsSimpleWalk (embedZero σ)} × Fin (m + 1) ≃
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

/-- Permutation on `Fin (m + 1)` sending `r ↦ 0` and `r.succAbove a ↦ a.succ`. -/
private def insertZero {m : ℕ} (r : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun x :=
    if h1 : x.val < r.val then ⟨x.val + 1, by omega⟩
    else if h2 : x.val = r.val then 0
    else ⟨x.val, by omega⟩
  invFun := Fin.cases r r.succAbove
  left_inv x := by
    dsimp only
    split_ifs with h1 h2
    · have ha : (⟨x.val + 1, by omega⟩ : Fin (m + 1)) = (⟨x.val, by omega⟩ : Fin m).succ := rfl
      rw [ha, Fin.cases_succ]
      apply Fin.ext
      rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨x.val, by omega⟩ : Fin m).castSucc < r from h1)]
      rfl
    · rw [Fin.cases_zero]; exact Fin.ext h2.symm
    · have ha : (⟨x.val, by omega⟩ : Fin (m + 1)) = (⟨x.val - 1, by omega⟩ : Fin m).succ := by
        apply Fin.ext; simp; omega
      rw [ha, Fin.cases_succ]
      apply Fin.ext
      have hle : r ≤ (⟨x.val - 1, by omega⟩ : Fin m).castSucc := by
        change r.val ≤ x.val - 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      simp; omega
  right_inv y := by
    refine Fin.cases ?_ (fun a => ?_) y
    · dsimp only
      rw [Fin.cases_zero]
      simp only [lt_irrefl, ↓reduceDIte]
    · dsimp only
      rw [Fin.cases_succ]
      by_cases ha : a.castSucc < r
      · have hval : (r.succAbove a).val = a.val := by
          rw [Fin.succAbove_of_castSucc_lt _ _ ha]; rfl
        have hlt : (r.succAbove a).val < r.val := by rw [hval]; exact ha
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        apply Fin.ext; simp [hval]
      · have hval : (r.succAbove a).val = a.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ha)]; rfl
        have hgt : r.val < (r.succAbove a).val := by
          have : r.val ≤ a.val := le_of_not_gt ha
          omega
        rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr hgt.le)),
          dite_eq_right_of_eq_false (eq_false hgt.ne')]
        apply Fin.ext; simp [hval]

private lemma insertZero_self {m : ℕ} (r : Fin (m + 1)) : insertZero r r = 0 := by
  change (if h1 : r.val < r.val then _ else if h2 : r.val = r.val then 0 else _) = 0
  simp

private lemma insertZero_succAbove {m : ℕ} (r : Fin (m + 1)) (a : Fin m) :
    insertZero r (r.succAbove a) = a.succ := by
  have := (insertZero r).apply_symm_apply a.succ
  simpa [insertZero] using this

private lemma insertZero_symm_zero {m : ℕ} (r : Fin (m + 1)) : (insertZero r)⁻¹ 0 = r := rfl

/-- Orbit tail permutation on `Fin (m + 1)` placing `0` (`u₁`) at slot `r` and the `m` shifted
downward steps `τ (a + i)` in the remaining slots. -/
private def orbitTail {m : ℕ} [NeZero m] (τ : Equiv.Perm (Fin m)) (i : Fin m) (r : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) :=
  embedZero (τ * finCycle i) * insertZero r

/-- Full orbit permutation on `Fin (m + 2)` placing `0` (`u₀`) at index `0`, `1` (`u₁`) at
index `r.succ`, and `(τ (a + i)).succ.succ` in the remaining `m` slots. -/
private def orbitPerm {m : ℕ} [NeZero m] (τ : Equiv.Perm (Fin m)) (i : Fin m) (r : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 2)) :=
  embedZero (orbitTail τ i r)

private lemma orbitPerm_zero {m : ℕ} [NeZero m] (τ : Equiv.Perm (Fin m)) (i : Fin m)
    (r : Fin (m + 1)) : orbitPerm τ i r 0 = 0 := rfl

private lemma orbitPerm_r_succ {m : ℕ} [NeZero m] (τ : Equiv.Perm (Fin m)) (i : Fin m)
    (r : Fin (m + 1)) : orbitPerm τ i r r.succ = 1 := by
  unfold orbitPerm orbitTail
  rw [embedZero_succ, Equiv.Perm.mul_apply, insertZero_self, embedZero_zero]
  rfl

private lemma orbitPerm_succAbove_succ {m : ℕ} [NeZero m] (τ : Equiv.Perm (Fin m)) (i : Fin m)
    (r : Fin (m + 1)) (a : Fin m) :
    orbitPerm τ i r (r.succAbove a).succ = (τ (a + i)).succ.succ := by
  unfold orbitPerm orbitTail
  rw [embedZero_succ, Equiv.Perm.mul_apply, insertZero_succAbove, embedZero_succ]
  rfl

private lemma orbitPerm_of_le_r {m : ℕ} [NeZero m] (τ : Equiv.Perm (Fin m)) (i : Fin m)
    (r : Fin (m + 1)) (k : Fin (m + 2)) (hk1 : 1 ≤ k.val) (hkr : k.val ≤ r.val) :
    orbitPerm τ i r k = (τ (⟨k.val - 1, by omega⟩ + i)).succ.succ := by
  let a : Fin m := ⟨k.val - 1, by omega⟩
  have hka : k = (r.succAbove a).succ := by
    apply Fin.ext
    rw [Fin.val_succ, Fin.succAbove_of_castSucc_lt _ _
      (show a.castSucc < r from (by omega : k.val - 1 < r.val))]
    dsimp only [a]; simp; omega
  conv_lhs => rw [hka]
  exact orbitPerm_succAbove_succ τ i r a

private lemma orbitPerm_of_ge_r_add_two {m : ℕ} [NeZero m] (τ : Equiv.Perm (Fin m)) (i : Fin m)
    (r : Fin (m + 1)) (k : Fin (m + 2)) (hkr : r.val + 2 ≤ k.val) :
    orbitPerm τ i r k = (τ (⟨k.val - 2, by omega⟩ + i)).succ.succ := by
  let a : Fin m := ⟨k.val - 2, by omega⟩
  have hka : k = (r.succAbove a).succ := by
    apply Fin.ext
    rw [Fin.val_succ, Fin.succAbove_of_le_castSucc _ _
      (show r ≤ a.castSucc from (by omega : r.val ≤ k.val - 2))]
    dsimp only [a]; simp; omega
  conv_lhs => rw [hka]
  exact orbitPerm_succAbove_succ τ i r a

open Classical in
/-- Double-counting identity over the depth-2 orbits `S_m × Fin m × Fin (m + 1)`. -/
private lemma mul_card_embedZero_eq_sum_orbit {m : ℕ} [NeZero m] (s : StepList (m + 2)) :
    m * Nat.card {σ : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk (embedZero σ)} =
      ∑ τ : Equiv.Perm (Fin m), ∑ i : Fin m,
        (Finset.univ.filter fun r : Fin (m + 1) => s.IsSimpleWalk (orbitPerm τ i r)).card := by
  have hsum_comm :
      (∑ τ : Equiv.Perm (Fin m), ∑ i : Fin m,
        (Finset.univ.filter fun r : Fin (m + 1) => s.IsSimpleWalk (orbitPerm τ i r)).card) =
      ∑ i : Fin m, ∑ p : Equiv.Perm (Fin m) × Fin (m + 1),
        if s.IsSimpleWalk (orbitPerm p.1 i p.2) then 1 else 0 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hsum_comm]
  have hinner : ∀ i : Fin m,
      (∑ p : Equiv.Perm (Fin m) × Fin (m + 1),
          if s.IsSimpleWalk (orbitPerm p.1 i p.2) then 1 else 0) =
        Nat.card {σ : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk (embedZero σ)} := by
    intro i
    have hfix0 : ∀ σ : Equiv.Perm (Fin (m + 1)), (σ * (insertZero (σ⁻¹ 0))⁻¹) 0 = 0 := fun σ => by
      rw [Equiv.Perm.mul_apply, insertZero_symm_zero, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    let e : Equiv.Perm (Fin m) × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun ⟨τ, r⟩ => orbitTail τ i r
        invFun := fun σ =>
          (tailZero (σ * (insertZero (σ⁻¹ 0))⁻¹) (hfix0 σ) * (finCycle i)⁻¹, σ⁻¹ 0)
        left_inv := fun ⟨τ, r⟩ => by
          have hr : (orbitTail τ i r)⁻¹ 0 = r := by
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
            symm
            unfold orbitTail
            rw [Equiv.Perm.mul_apply, insertZero_self, embedZero_zero]
          have hmul : orbitTail τ i r * (insertZero r)⁻¹ = embedZero (τ * finCycle i) := by
            unfold orbitTail; rw [mul_assoc, mul_inv_cancel, mul_one]
          apply Prod.ext
          · ext a
            have hsucc : ((tailZero (orbitTail τ i r * (insertZero ((orbitTail τ i r)⁻¹ 0))⁻¹)
                (hfix0 (orbitTail τ i r)) * (finCycle i)⁻¹) a).succ = (τ a).succ := by
              rw [Equiv.Perm.mul_apply, ← embedZero_succ, embedZero_tailZero, hr, hmul,
                embedZero_succ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
            exact congrArg Fin.val (Fin.succ_injective _ hsucc)
          · exact hr
        right_inv := fun σ => by
          dsimp only
          unfold orbitTail
          rw [mul_assoc, inv_mul_cancel, mul_one, embedZero_tailZero, mul_assoc, inv_mul_cancel,
            mul_one] }
    have hcomp := Equiv.sum_comp e
      (fun σ : Equiv.Perm (Fin (m + 1)) => if s.IsSimpleWalk (embedZero σ) then 1 else 0)
    change (∑ p : Equiv.Perm (Fin m) × Fin (m + 1),
      if s.IsSimpleWalk (embedZero (e p)) then 1 else 0) = _
    rw [hcomp, ← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

open Classical in
/-- Abstract summation of the per-vertex charging bound over a `PeriodicModel`. -/
private lemma sum_orbit_le_two_mul_of_periodic {m : ℕ} [NeZero m]
    (P : Fin m → Fin (m + 1) → Prop) (M : PeriodicModel) (u : Fin m → ℝ) (u₀ : ℝ)
    (hu_range : ∀ i : Fin m, u i ∈ Set.Ioc (u₀ - M.H) u₀) (hu_inj : Function.Injective u)
    (hcase_zero : ∀ i : Fin m, P i 0 → M.Is01Pos (u i) ∨ M.Is01Neg (u i))
    (hcase_last : ∀ i : Fin m, P i (Fin.last m) → M.Is10Pos (u i) ∨ M.Is10Neg (u i))
    (hcase_mid : ∀ (i : Fin m) (r : Fin (m + 1)) (_ : 1 ≤ r.val) (hrm : r.val < m),
      P i r → M.SepDisj (u i) (M.liftCoord (u i) (u (i + ⟨r.val, hrm⟩)))) :
    ∑ i : Fin m, (Finset.univ.filter fun r : Fin (m + 1) => P i r).card ≤ 2 * m := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hrow : ∀ i : Fin m,
      (Finset.univ.filter fun r : Fin (m + 1) => P i r).card ≤
        (if M.Is01Pos (u i) then 1 else 0) + (if M.Is01Neg (u i) then 1 else 0) +
        (if M.Is10Pos (u i) then 1 else 0) + (if M.Is10Neg (u i) then 1 else 0) +
        (Finset.univ.filter fun j : Fin m =>
          j ≠ i ∧ M.IsA0Pos (u i) (M.liftCoord (u i) (u j))).card +
        (Finset.univ.filter fun j : Fin m =>
          j ≠ i ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u j))).card +
        (Finset.univ.filter fun j : Fin m =>
          j ≠ i ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u j))).card +
        (Finset.univ.filter fun j : Fin m =>
          j ≠ i ∧ M.IsB0Neg (u i) (M.liftCoord (u i) (u j))).card := by
    intro i
    rw [Finset.card_filter]
    have hsplit : (∑ r : Fin (m + 1), if P i r then 1 else 0) =
        (if P i 0 then 1 else 0) + (if P i (Fin.last m) then 1 else 0) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => 1 ≤ r.val ∧ r.val < m),
          if P i r then 1 else 0 := by
      have h0_ne_last : (0 : Fin (m + 1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have huniv : (Finset.univ : Finset (Fin (m + 1))) =
          insert 0 (insert (Fin.last m)
            (Finset.univ.filter fun r : Fin (m + 1) => 1 ≤ r.val ∧ r.val < m)) := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, Fin.val_zero, Fin.val_last]
        omega
      conv_lhs => rw [huniv]
      rw [Finset.sum_insert (by simp [h0_ne_last]), Finset.sum_insert (by simp), add_assoc]
    rw [hsplit]
    have h0_le : (if P i 0 then 1 else 0) ≤
        (if M.Is01Pos (u i) then 1 else 0) + (if M.Is01Neg (u i) then 1 else 0) := by
      by_cases hs : P i 0
      · rw [ite_eq_left_iff.mpr fun h => absurd hs h]
        rcases hcase_zero i hs with h1 | h2
        · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]; omega
        · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]; omega
      · rw [ite_eq_right_iff.mpr fun h => absurd h hs]; exact Nat.zero_le _
    have hlast_le : (if P i (Fin.last m) then 1 else 0) ≤
        (if M.Is10Pos (u i) then 1 else 0) + (if M.Is10Neg (u i) then 1 else 0) := by
      by_cases hs : P i (Fin.last m)
      · rw [ite_eq_left_iff.mpr fun h => absurd hs h]
        rcases hcase_last i hs with h1 | h2
        · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]; omega
        · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]; omega
      · rw [ite_eq_right_iff.mpr fun h => absurd h hs]; exact Nat.zero_le _
    have hmid_le :
        (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => 1 ≤ r.val ∧ r.val < m),
            if P i r then 1 else 0) ≤
        (Finset.univ.filter fun j : Fin m =>
            j ≠ i ∧ M.IsA0Pos (u i) (M.liftCoord (u i) (u j))).card +
        (Finset.univ.filter fun j : Fin m =>
            j ≠ i ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u j))).card +
        (Finset.univ.filter fun j : Fin m =>
            j ≠ i ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u j))).card +
        (Finset.univ.filter fun j : Fin m =>
            j ≠ i ∧ M.IsB0Neg (u i) (M.liftCoord (u i) (u j))).card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      let S_mid := Finset.univ.filter fun r : Fin (m + 1) => 1 ≤ r.val ∧ r.val < m
      let S_j := Finset.univ.filter fun j : Fin m => j ≠ i
      let g : Fin m → ℕ := fun j =>
        (if j ≠ i ∧ M.IsA0Pos (u i) (M.liftCoord (u i) (u j)) then 1 else 0) +
        (if j ≠ i ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u j)) then 1 else 0) +
        (if j ≠ i ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u j)) then 1 else 0) +
        (if j ≠ i ∧ M.IsB0Neg (u i) (M.liftCoord (u i) (u j)) then 1 else 0)
      have hterm : ∀ r (hr : r ∈ S_mid),
          (if P i r then 1 else 0) ≤
            g (i + ⟨r.val, (Finset.mem_filter.mp hr).2.2⟩) := by
        intro r hr
        obtain ⟨hr1, hrm⟩ := (Finset.mem_filter.mp hr).2
        let j : Fin m := i + ⟨r.val, hrm⟩
        have hji : j ≠ i := fun h => by
          have h0 : (⟨r.val, hrm⟩ : Fin m) = 0 := by
            have := congrArg (fun x => x - i) h; simpa [j] using this
          have hv := congrArg Fin.val h0
          simp only [Fin.val_zero] at hv
          omega
        by_cases hsimp : P i r
        · rw [ite_eq_left_iff.mpr (fun h => absurd hsimp h)]
          change 1 ≤ g j
          have hsep := hcase_mid i r hr1 hrm hsimp
          rcases M.classify_sepDisj hsep with h1 | h2 | h3 | h4
          · have : (if j ≠ i ∧ M.IsA0Pos (u i) (M.liftCoord (u i) (u j)) then 1 else 0) = 1 :=
              ite_eq_left_iff.mpr fun h => absurd ⟨hji, h1⟩ h
            dsimp only [g]; omega
          · have : (if j ≠ i ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u j)) then 1 else 0) = 1 :=
              ite_eq_left_iff.mpr fun h => absurd ⟨hji, h2⟩ h
            dsimp only [g]; omega
          · have : (if j ≠ i ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u j)) then 1 else 0) = 1 :=
              ite_eq_left_iff.mpr fun h => absurd ⟨hji, h3⟩ h
            dsimp only [g]; omega
          · have : (if j ≠ i ∧ M.IsB0Neg (u i) (M.liftCoord (u i) (u j)) then 1 else 0) = 1 :=
              ite_eq_left_iff.mpr fun h => absurd ⟨hji, h4⟩ h
            dsimp only [g]; omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hsimp)]; exact Nat.zero_le _
      have hbij :
          (∑ r ∈ S_mid.attach, g (i + ⟨r.val.val, (Finset.mem_filter.mp r.property).2.2⟩)) =
            ∑ j ∈ S_j, g j := by
        refine Finset.sum_bij
          (fun r _ => i + ⟨r.val.val, (Finset.mem_filter.mp r.property).2.2⟩) ?_ ?_ ?_ ?_
        · intro r _
          obtain ⟨hr1, hrm⟩ := (Finset.mem_filter.mp r.property).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
          have h0 : (⟨r.val.val, hrm⟩ : Fin m) = 0 := by
            have := congrArg (fun x => x - i) h; simpa using this
          have hv := congrArg Fin.val h0
          simp only [Fin.val_zero] at hv
          omega
        · intro r₁ _ r₂ _ heq
          have h1 : (⟨r₁.val.val, (Finset.mem_filter.mp r₁.property).2.2⟩ : Fin m) =
              ⟨r₂.val.val, (Finset.mem_filter.mp r₂.property).2.2⟩ := add_left_cancel heq
          have hv : r₁.val.val = r₂.val.val := congrArg (Fin.val : Fin m → ℕ) h1
          exact Subtype.ext (Fin.ext hv)
        · intro j hj
          have hji : j ≠ i := (Finset.mem_filter.mp hj).2
          let d : Fin m := j - i
          have hd0 : 1 ≤ d.val := Nat.pos_of_ne_zero fun h0 =>
            hji (sub_eq_zero.mp (Fin.ext h0))
          let r : Fin (m + 1) := ⟨d.val, by omega⟩
          have hr_mem : r ∈ S_mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, d.isLt⟩
          refine ⟨⟨r, hr_mem⟩, Finset.mem_attach _ _, ?_⟩
          have : (⟨r.val, (Finset.mem_filter.mp hr_mem).2.2⟩ : Fin m) = d := Fin.ext rfl
          rw [this]; dsimp only [d]; abel
        · intro _ _; rfl
      calc
        (∑ r ∈ S_mid, if P i r then 1 else 0)
            = ∑ r ∈ S_mid.attach, if P i r.val then 1 else 0 := (Finset.sum_attach S_mid _).symm
        _ ≤ ∑ r ∈ S_mid.attach, g (i + ⟨r.val.val, (Finset.mem_filter.mp r.property).2.2⟩) :=
              Finset.sum_le_sum fun r _ => hterm r.val r.property
        _ = ∑ j ∈ S_j, g j := hbij
        _ ≤ ∑ j : Fin m, g j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hswapA1 :
      (∑ i : Fin m,
        (Finset.univ.filter fun j : Fin m =>
          j ≠ i ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u j))).card) =
      ∑ k : Fin m,
        (Finset.univ.filter fun i : Fin m =>
          i ≠ k ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u k))).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [ne_comm]
  have hswapB1 :
      (∑ i : Fin m,
        (Finset.univ.filter fun j : Fin m =>
          j ≠ i ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u j))).card) =
      ∑ k : Fin m,
        (Finset.univ.filter fun i : Fin m =>
          i ≠ k ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u k))).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [ne_comm]
  calc
    ∑ i : Fin m, (Finset.univ.filter fun r : Fin (m + 1) => P i r).card
        ≤ ∑ i : Fin m,
            ((if M.Is01Pos (u i) then 1 else 0) + (if M.Is01Neg (u i) then 1 else 0) +
             (if M.Is10Pos (u i) then 1 else 0) + (if M.Is10Neg (u i) then 1 else 0) +
             (Finset.univ.filter fun j : Fin m =>
               j ≠ i ∧ M.IsA0Pos (u i) (M.liftCoord (u i) (u j))).card +
             (Finset.univ.filter fun j : Fin m =>
               j ≠ i ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u j))).card +
             (Finset.univ.filter fun j : Fin m =>
               j ≠ i ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u j))).card +
             (Finset.univ.filter fun j : Fin m =>
               j ≠ i ∧ M.IsB0Neg (u i) (M.liftCoord (u i) (u j))).card) :=
          Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ k : Fin m,
          ((if M.Is01Pos (u k) then 1 else 0) + (if M.Is01Neg (u k) then 1 else 0) +
           (if M.Is10Pos (u k) then 1 else 0) + (if M.Is10Neg (u k) then 1 else 0) +
           (Finset.univ.filter fun j : Fin m =>
             j ≠ k ∧ M.IsA0Pos (u k) (M.liftCoord (u k) (u j))).card +
           (Finset.univ.filter fun i : Fin m =>
             i ≠ k ∧ M.IsA1Neg (u i) (M.liftCoord (u i) (u k))).card +
           (Finset.univ.filter fun i : Fin m =>
             i ≠ k ∧ M.IsB1Pos (u i) (M.liftCoord (u i) (u k))).card +
           (Finset.univ.filter fun j : Fin m =>
             j ≠ k ∧ M.IsB0Neg (u k) (M.liftCoord (u k) (u j))).card) := by
          simp only [Finset.sum_add_distrib]
          rw [hswapA1, hswapB1]
    _ ≤ ∑ _k : Fin m, 2 :=
          Finset.sum_le_sum fun k _ => M.vertex_charge_le_two u u₀ hu_range hu_inj k
    _ = 2 * m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

open Classical in
/-- **Core Orbit Bound**: for a normalized open depth-2 list `s : StepList (m + 2)` (`m ≥ 2`)
with `s.steps 0 = (α, 0)`, `s.steps 1 = (0, β)`, and
`(s.steps r.succ.succ).1 + (s.steps r.succ.succ).2 < 0`, every downward ordering
`τ : Equiv.Perm (Fin m)` yields at most `2m` simple walks across all
`(i, r) : Fin m × Fin (m + 1)`. -/
private lemma orbit_card_le_two_mul {m : ℕ} (hm : 2 ≤ m) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (s : StepList (m + 2)) (hs0 : s.steps 0 = (α, 0)) (hs1 : s.steps 1 = (0, β))
    (hsdown : ∀ r : Fin m, (s.steps r.succ.succ).1 + (s.steps r.succ.succ).2 < 0)
    (τ : Equiv.Perm (Fin m)) :
    have : NeZero m := ⟨by omega⟩
    ∑ i : Fin m,
      (Finset.univ.filter fun r : Fin (m + 1) => s.IsSimpleWalk (orbitPerm τ i r)).card ≤
        2 * m := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
  let e : Fin m → Plane := fun a => s.steps (τ a).succ.succ
  have he_neg : ∀ a : Fin m, (e a).1 + (e a).2 < 0 := fun a => hsdown (τ a)
  have he_sum : ∑ a : Fin m, e a = -(α, β) := by
    have h0 := s.sum_eq_zero
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
    have h1eq : s.steps (Fin.succ 0) = s.steps 1 := rfl
    rw [h1eq, hs0, hs1] at h0
    have hperm : ∑ a : Fin m, e a = ∑ a : Fin m, s.steps a.succ.succ :=
      Equiv.sum_comp τ (fun a : Fin m => s.steps a.succ.succ)
    rw [hperm]
    ext
    · have := congrArg Prod.fst h0; simp only [Prod.fst_add, Prod.fst_zero, Prod.fst_neg] at this ⊢
      linarith
    · have := congrArg Prod.snd h0; simp only [Prod.snd_add, Prod.snd_zero, Prod.snd_neg] at this ⊢
      linarith
  -- Index helper `modFin : ℤ → Fin m`.
  let modFin : ℤ → Fin m := fun k =>
    ⟨(k % (m : ℤ)).toNat, by
      have hnn := Int.emod_nonneg k hm_pos.ne'
      have hlt := Int.emod_lt_of_pos k hm_pos
      omega⟩
  have hmodFin_nat : ∀ a : Fin m, modFin (a.val : ℤ) = a := fun a => by
    apply Fin.ext
    dsimp only [modFin]
    have hlt : (a.val : ℤ) < (m : ℤ) := by exact_mod_cast a.isLt
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
    simp
  have hmodFin_add_m : ∀ k : ℤ, modFin (k + (m : ℤ)) = modFin k := fun k => by
    apply Fin.ext; simp [modFin, Int.add_emod_right]
  have hmodFin_sub_m : ∀ k : ℤ, modFin (k - (m : ℤ)) = modFin k := fun k => by
    apply Fin.ext; simp [modFin, Int.sub_emod_right]
  have hmodFin_finAdd : ∀ a b : Fin m, modFin ((a.val : ℤ) + (b.val : ℤ)) = a + b := fun a b => by
    apply Fin.ext
    dsimp only [modFin]
    rw [Fin.val_add]
    have h1 : ((a.val : ℤ) + (b.val : ℤ)) % (m : ℤ) = (((a.val + b.val) % m : ℕ) : ℤ) := by
      push_cast; rfl
    rw [h1, Int.toNat_natCast]
  -- Infinite periodic waypoint sequence `P : ℤ → Plane`.
  let P : ℤ → Plane := fun k =>
    (∑ a : Fin m with a.val < (modFin k).val, e a) - ((k / (m : ℤ) : ℤ) : ℝ) • (α, β)
  have hP_add_m : ∀ k : ℤ, P (k + (m : ℤ)) = P k - (α, β) := fun k => by
    dsimp only [P]
    rw [hmodFin_add_m, Int.add_ediv_of_dvd_right (dvd_refl (m : ℤ)), Int.ediv_self hm_pos.ne']
    push_cast
    rw [add_smul, one_smul]
    ext <;> simp <;> ring
  have hP_sub_m : ∀ k : ℤ, P (k - (m : ℤ)) = P k + (α, β) := fun k => by
    have := hP_add_m (k - (m : ℤ))
    rw [sub_add_cancel] at this
    ext
    · have := congrArg Prod.fst this; simp only [Prod.fst_sub, Prod.fst_add] at this ⊢; linarith
    · have := congrArg Prod.snd this; simp only [Prod.snd_sub, Prod.snd_add] at this ⊢; linarith
  have hP_add_one : ∀ k : ℤ, P (k + 1) = P k + e (modFin k) := fun k => by
    have hnn := Int.emod_nonneg k hm_pos.ne'
    have hlt := Int.emod_lt_of_pos k hm_pos
    set rem := (modFin k).val
    have hrem_eq : (rem : ℤ) = k % (m : ℤ) := by
      dsimp only [rem, modFin]; exact Int.toNat_of_nonneg hnn
    have hdiv_mod : k = (m : ℤ) * (k / (m : ℤ)) + (rem : ℤ) := by
      rw [hrem_eq]; exact (Int.mul_ediv_add_emod k (m : ℤ)).symm
    by_cases hlast : rem + 1 < m
    · have hk1_div : (k + 1) / (m : ℤ) = k / (m : ℤ) := by
        have hrew : k + 1 = ((rem + 1 : ℕ) : ℤ) + (m : ℤ) * (k / (m : ℤ)) := by
          push_cast; linarith
        rw [hrew, Int.add_mul_ediv_left _ _ hm_pos.ne',
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlast), zero_add]
      have hk1_rem : (modFin (k + 1)).val = rem + 1 := by
        dsimp only [modFin]
        have hrew : k + 1 = ((rem + 1 : ℕ) : ℤ) + (m : ℤ) * (k / (m : ℤ)) := by
          push_cast; linarith
        rw [hrew, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlast)]
        simp
      have hfilter : (Finset.univ.filter fun a : Fin m => a.val < rem + 1) =
          insert (modFin k) (Finset.univ.filter fun a : Fin m => a.val < rem) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, or_comm]
        rfl
      dsimp only [P]
      rw [hk1_div, hk1_rem, hfilter, Finset.sum_insert (by simp [rem])]
      ext <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub] <;> ring
    · have hrem_last : rem + 1 = m := by omega
      have hk1_div : (k + 1) / (m : ℤ) = k / (m : ℤ) + 1 := by
        have hrew : k + 1 = (m : ℤ) * (k / (m : ℤ) + 1) := by
          have : (rem : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hrem_last
          linarith
        rw [hrew, Int.mul_ediv_cancel_left _ hm_pos.ne']
      have hk1_rem : (modFin (k + 1)).val = 0 := by
        dsimp only [modFin]
        have hrew : k + 1 = (m : ℤ) * (k / (m : ℤ) + 1) := by
          have : (rem : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hrem_last
          linarith
        rw [hrew, Int.mul_emod_right]; simp
      have hfilter : (Finset.univ : Finset (Fin m)) =
          insert (modFin k) (Finset.univ.filter fun a : Fin m => a.val < rem) := by
        ext a
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff]
        have := a.isLt
        dsimp only [rem] at hrem_last ⊢
        omega
      have hsum_split : e (modFin k) + ∑ a : Fin m with a.val < rem, e a = -(α, β) := by
        rw [← Finset.sum_insert (by simp [rem]), ← hfilter, he_sum]
      dsimp only [P]
      rw [hk1_div, hk1_rem]
      have hzero : (Finset.univ.filter fun a : Fin m => a.val < 0) = ∅ := by
        ext a; simp
      rw [hzero, Finset.sum_empty]
      push_cast
      rw [add_smul, one_smul]
      ext
      · have := congrArg Prod.fst hsum_split
        simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
          Prod.fst_zero] at this ⊢
        linarith
      · have := congrArg Prod.snd hsum_split
        simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_sub, Prod.smul_snd, smul_eq_mul,
          Prod.snd_zero] at this ⊢
        linarith
  -- Continuous piecewise-affine infinite periodic curve `D : ℝ → Plane`.
  let D : ℝ → Plane := fun t => P ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • (P (⌊t⌋ + 1) - P ⌊t⌋)
  have hD_eq_on_Ico : ∀ (k : ℤ) {t : ℝ}, t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) →
      D t = P k + (t - (k : ℝ)) • e (modFin k) := fun k t ht => by
    have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ht
    dsimp only [D]
    rw [hfl, hP_add_one, add_sub_cancel_left]
  have hD_int : ∀ k : ℤ, D (k : ℝ) = P k := fun k => by
    simpa using hD_eq_on_Ico k ⟨le_rfl, by linarith⟩
  have hD_eq_on_Icc : ∀ (k : ℤ) {t : ℝ}, t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) →
      D t = P k + (t - (k : ℝ)) • e (modFin k) := fun k t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [← hk1, hD_int, hP_add_one, hk1]; simp
    · exact hD_eq_on_Ico k ⟨ht.1, hlt⟩
  have hD_cont : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let k : ℤ := ⌊t₀⌋ - 1
    let g : ℝ → Plane := fun t =>
      if t ≤ (k : ℝ) + 1 then P k + (t - (k : ℝ)) • e (modFin k)
      else if t ≤ (k : ℝ) + 2 then P (k + 1) + (t - ((k : ℝ) + 1)) • e (modFin (k + 1))
      else P (k + 2) + (t - ((k : ℝ) + 2)) • e (modFin (k + 2))
    have hg_cont : Continuous g := by
      unfold g
      refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
        intro t ht
        have hteq : t = (k : ℝ) + 2 := ht
        rw [hteq]
        simp only [show (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 by ring, sub_self, zero_smul, add_zero,
          one_smul, show k + 2 = (k + 1) + 1 by ring, hP_add_one]
      · intro t ht
        have hteq : t = (k : ℝ) + 1 := ht
        rw [hteq, ite_eq_left_iff.mpr (fun h => absurd (by linarith) h)]
        simp only [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, sub_self, zero_smul, add_zero,
          one_smul, hP_add_one]
    have hmem : Set.Ioo (k : ℝ) ((k : ℝ) + 3) ∈ nhds t₀ := by
      refine IsOpen.mem_nhds isOpen_Ioo ⟨?_, ?_⟩
      · have := Int.floor_le t₀; dsimp only [k]; push_cast; linarith
      · have := Int.lt_floor_add_one t₀; dsimp only [k]; push_cast; linarith
    have heq : D =ᶠ[nhds t₀] g := Filter.mem_of_superset hmem fun t ht => by
      change D t = g t
      dsimp only [g]
      split_ifs with h1 h2
      · exact hD_eq_on_Icc k ⟨ht.1.le, h1⟩
      · have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        have h := hD_eq_on_Icc (k + 1) (t := t)
          ⟨by rw [hk1]; linarith [not_le.mp h1], by rw [hk1]; linarith⟩
        rwa [hk1] at h
      · have hk2 : ((k + 2 : ℤ) : ℝ) = (k : ℝ) + 2 := by push_cast; rfl
        have h := hD_eq_on_Icc (k + 2) (t := t)
          ⟨by rw [hk2]; linarith [not_le.mp h2], by rw [hk2]; linarith [ht.2]⟩
        rwa [hk2] at h
    exact hg_cont.continuousAt.congr heq.symm
  have hD_add_m : ∀ t : ℝ, D (t + (m : ℝ)) = D t - (α, β) := fun t => by
    have hfl : ⌊t + (m : ℝ)⌋ = ⌊t⌋ + (m : ℤ) := by simp
    dsimp only [D]
    rw [hfl, hP_add_m, show ⌊t⌋ + (m : ℤ) + 1 = (⌊t⌋ + 1) + (m : ℤ) by ring, hP_add_m]
    push_cast
    ext <;> simp <;> ring
  -- `(U, V) = uvMap α β ∘ D`.
  let U : ℝ → ℝ := fun t => (uvMap α β (D t)).1
  let V : ℝ → ℝ := fun t => (uvMap α β (D t)).2
  have hU_cont : Continuous U :=
    (continuous_fst.comp hD_cont).add (continuous_snd.comp hD_cont)
  have hV_cont : Continuous V :=
    (continuous_const.mul (continuous_snd.comp hD_cont)).sub
      (continuous_const.mul (continuous_fst.comp hD_cont))
  have hU_add_m : ∀ t : ℝ, U (t + (m : ℝ)) = U t - (α + β) := fun t => by
    dsimp only [U]; rw [hD_add_m, uvMap_sub]; simp [uvMap]
  have hV_add_m : ∀ t : ℝ, V (t + (m : ℝ)) = V t := fun t => by
    dsimp only [V]; rw [hD_add_m, uvMap_sub]; simp [uvMap]; ring
  have hU_strictAnti : StrictAnti U := by
    have hstep_int : ∀ k : ℤ, U ((k + 1 : ℤ) : ℝ) < U (k : ℝ) := fun k => by
      dsimp only [U]
      rw [hD_int, hD_int, hP_add_one, uvMap_add]
      have hneg := he_neg (modFin k)
      simp only [uvMap, Prod.fst_add] at hneg ⊢
      linarith
    have hint_le : ∀ {k₁ k₂ : ℤ}, k₁ ≤ k₂ → U (k₂ : ℝ) ≤ U (k₁ : ℝ) := by
      intro k₁ k₂ hle
      obtain ⟨n, rfl⟩ := Int.exists_add_of_le hle
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hstep_int (k₁ + (n : ℤ))
        rw [show k₁ + (n : ℤ) + 1 = k₁ + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
        exact le_trans h1.le (ih (by omega))
    intro t₁ t₂ hlt
    have hfl_le : ⌊t₁⌋ ≤ ⌊t₂⌋ := Int.floor_mono hlt.le
    rcases eq_or_lt_of_le hfl_le with hfl_eq | hfl_lt
    · have ht1 := hD_eq_on_Ico ⌊t₁⌋ ⟨Int.floor_le t₁, Int.lt_floor_add_one t₁⟩
      have ht2 := hD_eq_on_Ico ⌊t₁⌋ ⟨hfl_eq ▸ Int.floor_le t₂, hfl_eq ▸ Int.lt_floor_add_one t₂⟩
      dsimp only [U]
      rw [ht1, ht2, uvMap_add, uvMap_add, uvMap_smul, uvMap_smul]
      have hneg := he_neg (modFin ⌊t₁⌋)
      simp only [uvMap, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith
    · have h1 : U ((⌊t₁⌋ + 1 : ℤ) : ℝ) < U t₁ := by
        have ht1 := hD_eq_on_Ico ⌊t₁⌋ ⟨Int.floor_le t₁, Int.lt_floor_add_one t₁⟩
        dsimp only [U]
        rw [hD_int, hP_add_one, ht1, uvMap_add, uvMap_add, uvMap_smul]
        have hneg := he_neg (modFin ⌊t₁⌋)
        have hlt1 := Int.lt_floor_add_one t₁
        simp only [uvMap, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        nlinarith
      have h2 : U (⌊t₂⌋ : ℝ) ≤ U ((⌊t₁⌋ + 1 : ℤ) : ℝ) := hint_le (by omega)
      have h3 : U t₂ ≤ U (⌊t₂⌋ : ℝ) := by
        have ht2 := hD_eq_on_Ico ⌊t₂⌋ ⟨Int.floor_le t₂, Int.lt_floor_add_one t₂⟩
        dsimp only [U]
        rw [hD_int, ht2, uvMap_add, uvMap_smul]
        have hneg := he_neg (modFin ⌊t₂⌋)
        have hge := Int.floor_le t₂
        simp only [uvMap, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        nlinarith
      linarith
  have hnegU_surj : Function.Surjective (fun t => -U t) := by
    intro y
    have hH : 0 < α + β := add_pos hα hβ
    have hshift : ∀ n : ℕ, -U ((n : ℝ) * (m : ℝ)) = -U 0 + (n : ℝ) * (α + β) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (((n + 1 : ℕ) : ℝ) * (m : ℝ)) = (n : ℝ) * (m : ℝ) + (m : ℝ) by push_cast; ring,
          hU_add_m]
        push_cast; linarith
    have hshift_neg : ∀ n : ℕ, -U (-((n : ℝ) * (m : ℝ))) = -U 0 - (n : ℝ) * (α + β) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hU_add_m (-(((n + 1 : ℕ) : ℝ) * (m : ℝ)))
        rw [show -(((n + 1 : ℕ) : ℝ) * (m : ℝ)) + (m : ℝ) = -((n : ℝ) * (m : ℝ)) by
          push_cast; ring] at h1
        push_cast at h1 ⊢; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((|y| + |U 0|) / (α + β))
    have hN_mul : |y| + |U 0| < (N : ℝ) * (α + β) := by
      have := (div_lt_iff₀ hH).mp hN; linarith
    have hlo : -U (-((N : ℝ) * (m : ℝ))) ≤ y := by
      rw [hshift_neg]
      linarith [neg_abs_le y, neg_le_abs (U 0)]
    have hhi : y ≤ -U ((N : ℝ) * (m : ℝ)) := by
      rw [hshift]
      linarith [le_abs_self y, le_abs_self (U 0)]
    have hle_dom : -((N : ℝ) * (m : ℝ)) ≤ (N : ℝ) * (m : ℝ) := by
      have hnn : 0 ≤ (N : ℝ) * (m : ℝ) := by positivity
      linarith
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle_dom hU_cont.neg.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  let eU : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun t => -U t) hU_strictAnti.neg hnegU_surj
  let Uinv : ℝ → ℝ := fun w => eU.symm (-w)
  have hUinv_cont : Continuous Uinv := eU.symm.continuous.comp continuous_neg
  have hU_Uinv : ∀ w : ℝ, U (Uinv w) = w := fun w => by
    have h1 : eU (eU.symm (-w)) = -w := eU.apply_symm_apply (-w)
    change -U (Uinv w) = -w at h1
    linarith
  have hUinv_U : ∀ t : ℝ, Uinv (U t) = t := fun t => by
    dsimp only [Uinv]
    exact eU.symm_apply_apply t
  have hUinv_add_H : ∀ w : ℝ, Uinv (w + (α + β)) = Uinv w - (m : ℝ) := fun w => by
    apply hU_strictAnti.injective
    have h1 := hU_add_m (Uinv w - (m : ℝ))
    rw [sub_add_cancel, hU_Uinv] at h1
    rw [hU_Uinv]; linarith
  -- Construct the abstract `PeriodicModel` `M` and the `m` vertex coordinates `u : Fin m → ℝ`.
  let M : PeriodicModel :=
    { α := α
      β := β
      hα := hα
      hβ := hβ
      f := fun w => V (Uinv w)
      hf_cont := hV_cont.comp hUinv_cont
      hf_per := fun w => by
        rw [hUinv_add_H]
        have := hV_add_m (Uinv w - (m : ℝ))
        rw [sub_add_cancel] at this
        exact this.symm }
  let u : Fin m → ℝ := fun a => U (a.val : ℝ)
  have hu_inj : Function.Injective u := fun a b hab => by
    have hval : (a.val : ℝ) = (b.val : ℝ) := hU_strictAnti.injective hab
    exact Fin.ext (by exact_mod_cast hval)
  have hu_range : ∀ a : Fin m, u a ∈ Set.Ioc (u 0 - M.H) (u 0) := fun a => by
    constructor
    · have h1 : U (m : ℝ) = u 0 - M.H := by
        have := hU_add_m 0; simpa [u, M, PeriodicModel.H] using this
      rw [← h1]
      exact hU_strictAnti (by exact_mod_cast a.isLt)
    · have h0val : ((0 : Fin m).val : ℝ) = 0 := by simp
      dsimp only [u]; rw [h0val]
      exact hU_strictAnti.antitone (Nat.cast_nonneg a.val)
  have hMf_U : ∀ t : ℝ, M.f (U t) = V t := fun t => by
    change V (Uinv (U t)) = V t
    rw [hUinv_U]
  -- Connect `orbitPerm τ i r` to `PeriodicModel` predicates via injectivity on `[0, m + 2)`.
  have hwalk_wp : ∀ (i : Fin m) (r : Fin (m + 1)) (k : ℕ), k ≤ m + 2 →
      P (i.val : ℤ) + s.waypoint (orbitPerm τ i r) k =
        if k = 0 then P (i.val : ℤ)
        else if k ≤ r.val + 1 then P ((i.val : ℤ) + ((k - 1 : ℕ) : ℤ)) + (α, 0)
        else P ((i.val : ℤ) + ((k - 2 : ℕ) : ℤ) - (m : ℤ)) := by
    intro i r k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      let kf : Fin (m + 2) := ⟨k, by omega⟩
      have hsucc := s.waypoint_succ (orbitPerm τ i r) kf
      change s.waypoint (orbitPerm τ i r) (k + 1) =
        s.waypoint (orbitPerm τ i r) k + s.steps (orbitPerm τ i r kf) at hsucc
      rw [hsucc, ← add_assoc, ih']
      by_cases hk0 : k = 0
      · subst hk0
        have hkf0 : kf = 0 := rfl
        rw [hkf0, orbitPerm_zero, hs0]
        simp
      · by_cases hkr : k ≤ r.val
        · have hrl : r.val < m + 1 := r.isLt
          have hstep : s.steps (orbitPerm τ i r kf) =
              e (modFin ((i.val : ℤ) + ((k - 1 : ℕ) : ℤ))) := by
            rw [orbitPerm_of_le_r τ i r kf (by change 1 ≤ k; omega) hkr]
            have hmod : modFin ((i.val : ℤ) + ((k - 1 : ℕ) : ℤ)) = ⟨k - 1, by omega⟩ + i := by
              rw [add_comm ((i.val : ℤ)), hmodFin_finAdd ⟨k - 1, by omega⟩ i]
            rw [hmod]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hk0),
            ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
            ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k)),
            ite_eq_left_iff.mpr (fun h => absurd (by omega) h), hstep]
          have hadd := hP_add_one ((i.val : ℤ) + ((k - 1 : ℕ) : ℤ))
          have hrew : (i.val : ℤ) + ((k - 1 : ℕ) : ℤ) + 1 = (i.val : ℤ) + (k : ℤ) := by
            have : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by omega
            linarith
          rw [hrew] at hadd
          simp only [Nat.add_sub_cancel]
          rw [hadd]
          apply Prod.ext
          · dsimp; ring
          · dsimp; ring
        · by_cases hkeq : k = r.val + 1
          · have hkf_r : kf = r.succ := Fin.ext (by change k = r.succ.val; rw [Fin.val_succ]; omega)
            rw [hkf_r, orbitPerm_r_succ, hs1,
              ite_eq_right_iff.mpr (fun h => absurd h hk0),
              ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
              ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k)),
              ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
            have hsub := hP_sub_m ((i.val : ℤ) + (r.val : ℤ))
            have h1 : k - 1 = r.val := by omega
            have h2 : k + 1 - 2 = r.val := by omega
            rw [h1, h2, hsub]
            ext <;> simp
          · have hrl : r.val < m + 1 := r.isLt
            have hstep : s.steps (orbitPerm τ i r kf) =
                e (modFin ((i.val : ℤ) + ((k - 2 : ℕ) : ℤ) - (m : ℤ))) := by
              rw [orbitPerm_of_ge_r_add_two τ i r kf (by change r.val + 2 ≤ k; omega)]
              rw [hmodFin_sub_m]
              have hmod : modFin ((i.val : ℤ) + ((k - 2 : ℕ) : ℤ)) = ⟨k - 2, by omega⟩ + i := by
                rw [add_comm ((i.val : ℤ)), hmodFin_finAdd ⟨k - 2, by omega⟩ i]
              rw [hmod]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hk0),
              ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
              ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k)),
              ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hstep]
            have hadd := hP_add_one ((i.val : ℤ) + ((k - 2 : ℕ) : ℤ) - (m : ℤ))
            have hrew : (i.val : ℤ) + ((k - 2 : ℕ) : ℤ) - (m : ℤ) + 1 =
                (i.val : ℤ) + ((k + 1 - 2 : ℕ) : ℤ) - (m : ℤ) := by
              have : ((k - 2 : ℕ) : ℤ) + 1 = ((k + 1 - 2 : ℕ) : ℤ) := by omega
              linarith
            rw [hrew] at hadd
            exact hadd.symm
  -- Arc formulas for `W t = P i + s.walk (orbitPerm τ i r) t` on all 4 intervals.
  have harc_H : ∀ (i : Fin m) (r : Fin (m + 1)) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) t) =
        (u i + t * α, M.lineH (u i) (u i + t * α)) := by
    intro i r t ht
    have hw := s.walk_eq_on_Icc (orbitPerm τ i r) 0 (by simpa using ht)
    rw [hw, Fin.val_zero, s.waypoint_zero, zero_add, orbitPerm_zero, hs0, Nat.cast_zero, sub_zero,
      uvMap_add, uvMap_smul]
    have hPi : uvMap α β (P (i.val : ℤ)) = (u i, M.f (u i)) := by
      have h1 : P (i.val : ℤ) = D (i.val : ℝ) := (hD_int (i.val : ℤ)).symm
      rw [h1, hMf_U]
    rw [hPi]
    apply Prod.ext
    · simp [uvMap]
    · simp [uvMap, PeriodicModel.lineH]; ring
  have harc_A1 : ∀ (i : Fin m) (r : Fin (m + 1)) {t : ℝ}, t ∈ Set.Icc (1 : ℝ) ((r.val : ℝ) + 1) →
      P (i.val : ℤ) + s.walk (orbitPerm τ i r) t = D ((i.val : ℝ) + t - 1) + (α, 0) := by
    intro i r t ht
    by_cases ht_eq : t = (r.val : ℝ) + 1
    · subst ht_eq
      have hnat : ((r.val + 1 : ℕ) : ℝ) = (r.val : ℝ) + 1 := by push_cast; rfl
      rw [← hnat, s.walk_nat _ (by omega), hwalk_wp i r (r.val + 1) (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_refl,
        Nat.add_sub_cancel]
      have hcast : ((i.val : ℝ) + ((r.val + 1 : ℕ) : ℝ) - 1) =
          (((i.val : ℤ) + (r.val : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, hD_int]
    · have ht_lt : t < (r.val : ℝ) + 1 := lt_of_le_of_ne ht.2 ht_eq
      let k : ℕ := Nat.floor t
      have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast ht.1)
      have hkr : k ≤ r.val := by
        have : k < r.val + 1 := (Nat.floor_lt (by linarith [ht.1])).mpr (by exact_mod_cast ht_lt)
        omega
      let kf : Fin (m + 2) := ⟨k, by omega⟩
      have htk : t ∈ Set.Icc (kf.val : ℝ) ((kf.val : ℝ) + 1) :=
        ⟨Nat.floor_le (by linarith [ht.1]), le_of_lt (Nat.lt_floor_add_one t)⟩
      rw [s.walk_eq_on_Icc _ kf htk, ← add_assoc, hwalk_wp i r k (by omega)]
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
        orbitPerm_of_le_r τ i r kf hk1 hkr]
      have hmod : modFin ((i.val : ℤ) + ((k - 1 : ℕ) : ℤ)) = ⟨k - 1, by omega⟩ + i := by
        rw [add_comm ((i.val : ℤ)), hmodFin_finAdd ⟨k - 1, by omega⟩ i]
      have hD_in : (i.val : ℝ) + t - 1 ∈
          Set.Icc ((((i.val : ℤ) + ((k - 1 : ℕ) : ℤ)) : ℤ) : ℝ)
            (((((i.val : ℤ) + ((k - 1 : ℕ) : ℤ)) : ℤ) : ℝ) + 1) := by
        have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        push_cast; rw [hksub]
        exact ⟨by linarith [htk.1], by linarith [htk.2]⟩
      rw [hD_eq_on_Icc _ hD_in, hmod]
      have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      have hcoeff : (i.val : ℝ) + t - 1 - (((i.val : ℤ) + ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) =
          t - (k : ℝ) := by push_cast; rw [hksub]; ring
      rw [hcoeff]
      ext <;> simp [e] <;> ring
  have harc_V : ∀ (i : Fin m) (r : Fin (m + 1)) {t : ℝ},
      t ∈ Set.Icc ((r.val : ℝ) + 1) ((r.val : ℝ) + 2) →
      uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) t) =
        (U ((i.val : ℝ) + (r.val : ℝ)) + α + (t - ((r.val : ℝ) + 1)) * β,
          M.lineV (U ((i.val : ℝ) + (r.val : ℝ)))
            (U ((i.val : ℝ) + (r.val : ℝ)) + α + (t - ((r.val : ℝ) + 1)) * β)) := by
    intro i r t ht
    have hkf : r.succ.val = r.val + 1 := Fin.val_succ r
    have htr : t ∈ Set.Icc (r.succ.val : ℝ) ((r.succ.val : ℝ) + 1) := by
      rw [hkf]; push_cast; exact ⟨ht.1, by linarith [ht.2]⟩
    rw [s.walk_eq_on_Icc _ r.succ htr, ← add_assoc, hkf, hwalk_wp i r (r.val + 1) (by omega),
      orbitPerm_r_succ, hs1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_refl, Nat.add_sub_cancel]
    have hP_ir : uvMap α β (P ((i.val : ℤ) + (r.val : ℤ))) =
        (U ((i.val : ℝ) + (r.val : ℝ)), M.f (U ((i.val : ℝ) + (r.val : ℝ)))) := by
      have h1 : P ((i.val : ℤ) + (r.val : ℤ)) = D ((i.val : ℝ) + (r.val : ℝ)) := by
        have hc : (((i.val : ℤ) + (r.val : ℤ) : ℤ) : ℝ) = (i.val : ℝ) + (r.val : ℝ) := by
          push_cast; rfl
        rw [← hc, hD_int]
      rw [h1, hMf_U]
    rw [uvMap_add, uvMap_add, uvMap_smul, hP_ir]
    push_cast
    apply Prod.ext
    · simp [uvMap]
    · simp [uvMap, PeriodicModel.lineV, PeriodicModel.H]; ring
  have harc_A0 : ∀ (i : Fin m) (r : Fin (m + 1)) {t : ℝ},
      t ∈ Set.Icc ((r.val : ℝ) + 2) ((m : ℝ) + 2) →
      P (i.val : ℤ) + s.walk (orbitPerm τ i r) t = D ((i.val : ℝ) + t - 2 - (m : ℝ)) := by
    intro i r t ht
    by_cases ht_eq : t = (m : ℝ) + 2
    · subst ht_eq
      have hnat : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; rfl
      rw [← hnat, s.walk_n, add_zero]
      have hrew : (i.val : ℝ) + ((m + 2 : ℕ) : ℝ) - 2 - (m : ℝ) = ((i.val : ℤ) : ℝ) := by
        push_cast; ring
      rw [hrew, hD_int]
    · have ht_lt : t < (m : ℝ) + 2 := lt_of_le_of_ne ht.2 ht_eq
      let k : ℕ := Nat.floor t
      have hkr2 : r.val + 2 ≤ k := Nat.le_floor (by exact_mod_cast ht.1)
      have hkm : k < m + 2 := (Nat.floor_lt (by linarith [ht.1])).mpr (by exact_mod_cast ht_lt)
      let kf : Fin (m + 2) := ⟨k, hkm⟩
      have htk : t ∈ Set.Icc (kf.val : ℝ) ((kf.val : ℝ) + 1) :=
        ⟨Nat.floor_le (by linarith [ht.1]), le_of_lt (Nat.lt_floor_add_one t)⟩
      rw [s.walk_eq_on_Icc _ kf htk, ← add_assoc, hwalk_wp i r k (by omega)]
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
        orbitPerm_of_ge_r_add_two τ i r kf hkr2]
      have hmod : modFin ((i.val : ℤ) + ((k - 2 : ℕ) : ℤ) - (m : ℤ)) = ⟨k - 2, by omega⟩ + i := by
        rw [hmodFin_sub_m, add_comm ((i.val : ℤ)), hmodFin_finAdd ⟨k - 2, by omega⟩ i]
      have hksub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; rfl
      have hD_in : (i.val : ℝ) + t - 2 - (m : ℝ) ∈
          Set.Icc ((((i.val : ℤ) + ((k - 2 : ℕ) : ℤ) - (m : ℤ)) : ℤ) : ℝ)
            (((((i.val : ℤ) + ((k - 2 : ℕ) : ℤ) - (m : ℤ)) : ℤ) : ℝ) + 1) := by
        push_cast; rw [hksub]
        exact ⟨by linarith [htk.1], by linarith [htk.2]⟩
      rw [hD_eq_on_Icc _ hD_in, hmod]
      have hcoeff : (i.val : ℝ) + t - 2 - (m : ℝ) -
          (((i.val : ℤ) + ((k - 2 : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) = t - (k : ℝ) := by
        push_cast; rw [hksub]; ring
      rw [hcoeff]
  -- Simplicity of `orbitPerm τ i r` gives injectivity of `uvMap α β (P i + walk)` on `[0, m + 2)`.
  have hinj_uv : ∀ (i : Fin m) (r : Fin (m + 1)), s.IsSimpleWalk (orbitPerm τ i r) →
      ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Set.Ico (0 : ℝ) ((m : ℝ) + 2) → t₂ ∈ Set.Ico (0 : ℝ) ((m : ℝ) + 2) →
        uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) t₁) =
          uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) t₂) → t₁ = t₂ := by
    intro i r hsimp t₁ t₂ ht₁ ht₂ heq
    have h1 := (s.isSimpleWalk_iff_injOn_Ico (by omega) (orbitPerm τ i r)).mp hsimp
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; rfl
    rw [hcast] at h1
    exact h1 ht₁ ht₂ (add_left_cancel (uvMap_injective hα hβ heq))
  -- Case `r = 0`: `01+ ∨ 01-`.
  have hcase_zero : ∀ (i : Fin m), s.IsSimpleWalk (orbitPerm τ i 0) →
      M.Is01Pos (u i) ∨ M.Is01Neg (u i) := by
    intro i hsimp
    have hinj := hinj_uv i 0 hsimp
    have hne : ∀ w ∈ Set.Ioo (u i) (u i + M.H), M.f w - M.wedge01 (u i) w ≠ 0 := by
      intro w hw heq
      have hfw : M.f w = M.wedge01 (u i) w := sub_eq_zero.mp heq
      let t₀ : ℝ := Uinv w + 2 + (m : ℝ) - (i.val : ℝ)
      have ht₀_gt : 2 < t₀ := by
        have hlt : Uinv w > (i.val : ℝ) - (m : ℝ) := by
          have : U (Uinv w) < U ((i.val : ℝ) - (m : ℝ)) := by
            rw [hU_Uinv]
            have h1 := hU_add_m ((i.val : ℝ) - (m : ℝ))
            rw [sub_add_cancel] at h1
            have hw2 : w < u i + (α + β) := hw.2
            dsimp only [u] at hw2
            linarith
          exact hU_strictAnti.lt_iff_gt.mp this
        dsimp only [t₀]; linarith
      have ht₀_lt : t₀ < (m : ℝ) + 2 := by
        have hgt : Uinv w < (i.val : ℝ) := by
          have : U (i.val : ℝ) < U (Uinv w) := by rw [hU_Uinv]; exact hw.1
          exact hU_strictAnti.lt_iff_gt.mp this
        dsimp only [t₀]; linarith
      have hA0_t₀ : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i 0) t₀) = (w, M.f w) := by
        rw [harc_A0 i 0 ⟨by simp; linarith, ht₀_lt.le⟩]
        have harg : (i.val : ℝ) + t₀ - 2 - (m : ℝ) = Uinv w := by dsimp only [t₀]; ring
        rw [harg]
        exact Prod.ext (hU_Uinv w) rfl
      by_cases hle : w ≤ u i + α
      · let tW : ℝ := (w - u i) / α
        have htW_mem : tW ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hw.1]) hα.le, (div_le_one hα).mpr (by linarith)⟩
        have hW_eq : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i 0) tW) =
            (w, M.wedge01 (u i) w) := by
          rw [harc_H i 0 htW_mem]
          have hmul : u i + tW * α = w := by dsimp only [tW]; field_simp [hα.ne']; ring
          rw [hmul]
          unfold PeriodicModel.wedge01 PeriodicModel.lineH
          rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
        have htneq : tW ≠ t₀ := by linarith [htW_mem.2, ht₀_gt]
        exact htneq (hinj ⟨htW_mem.1, by linarith [htW_mem.2]⟩ ⟨by linarith, ht₀_lt⟩
          (by rw [hW_eq, hA0_t₀, hfw]))
      · let tW : ℝ := 1 + (w - (u i + α)) / β
        have htW_mem : tW ∈ Set.Icc (1 : ℝ) 2 :=
          ⟨by have : 0 < (w - (u i + α)) / β := div_pos (by linarith) hβ; linarith,
            by have : (w - (u i + α)) / β < 1 := (div_lt_one hβ).mpr
                (by dsimp only [M, PeriodicModel.H] at hw; linarith [hw.2]); linarith⟩
        have hW_eq : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i 0) tW) =
            (w, M.wedge01 (u i) w) := by
          have hV := harc_V i 0 (by simpa using htW_mem)
          rw [hV]
          simp only [Fin.val_zero, Nat.cast_zero, add_zero, zero_add]
          have hmul : U (i.val : ℝ) + α + (tW - 1) * β = w := by
            dsimp only [tW, u]; field_simp [hβ.ne']; ring
          rw [hmul]
          unfold PeriodicModel.wedge01 PeriodicModel.lineV
          rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
        have htneq : tW ≠ t₀ := by linarith [htW_mem.2, ht₀_gt]
        exact htneq (hinj ⟨by linarith [htW_mem.1], by linarith [htW_mem.2]⟩
          ⟨by linarith, ht₀_lt⟩ (by rw [hW_eq, hA0_t₀, hfw]))
    rcases const_sign_of_ne (M.hf_cont.sub (M.continuous_wedge01 (u i))).continuousOn
        isPreconnected_Ioo hne with hpos | hneg
    · exact Or.inl fun w hw => sub_pos.mp (hpos w hw)
    · exact Or.inr fun w hw => sub_neg.mp (hneg w hw)
  -- Case `r = Fin.last m`: `10+ ∨ 10-`.
  have hcase_last : ∀ (i : Fin m), s.IsSimpleWalk (orbitPerm τ i (Fin.last m)) →
      M.Is10Pos (u i) ∨ M.Is10Neg (u i) := by
    intro i hsimp
    have hinj := hinj_uv i (Fin.last m) hsimp
    have hne : ∀ w' ∈ Set.Ioo (u i) (u i + M.H), M.f w' - M.wedge10 (u i) w' ≠ 0 := by
      intro w' hw' heq
      have hfw : M.f w' = M.wedge10 (u i) w' := sub_eq_zero.mp heq
      let w : ℝ := w' - β
      let t₁ : ℝ := Uinv (w - α) + 1 - (i.val : ℝ)
      have hwa : w - α = w' - M.H := by dsimp only [w, M, PeriodicModel.H]; ring
      have ht₁_gt : 1 < t₁ := by
        have hgt : (i.val : ℝ) < Uinv (w - α) := by
          have : U (Uinv (w - α)) < U (i.val : ℝ) := by
            rw [hU_Uinv, hwa]; change w' - M.H < u i; linarith [hw'.2]
          exact hU_strictAnti.lt_iff_gt.mp this
        dsimp only [t₁]; linarith
      have ht₁_lt : t₁ < (m : ℝ) + 1 := by
        have hlt : Uinv (w - α) < (i.val : ℝ) + (m : ℝ) := by
          have : U ((i.val : ℝ) + (m : ℝ)) < U (Uinv (w - α)) := by
            rw [hU_Uinv, hU_add_m, hwa]; change u i - (α + β) < w' - M.H
            dsimp only [M, PeriodicModel.H]; linarith [hw'.1]
          exact hU_strictAnti.lt_iff_gt.mp this
        dsimp only [t₁]; linarith
      have hA1_t₁ : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i (Fin.last m)) t₁) =
          (w, M.f w' - α * β) := by
        have h1 := harc_A1 i (Fin.last m)
          (by simp only [Fin.val_last]; exact ⟨ht₁_gt.le, ht₁_lt.le⟩)
        rw [h1, uvMap_add]
        have harg : (i.val : ℝ) + t₁ - 1 = Uinv (w - α) := by dsimp only [t₁]; ring
        rw [harg]
        have hD_uv : uvMap α β (D (Uinv (w - α))) = (w - α, M.f (w - α)) :=
          Prod.ext (hU_Uinv (w - α)) rfl
        rw [hD_uv, hwa, M.f_sub_H]
        ext <;> simp [uvMap, w, M, PeriodicModel.H] <;> ring
      by_cases hle : w' ≤ u i + β
      · by_cases hlt : w' < u i + β
        · let tW : ℝ := (m : ℝ) + 1 + (w' - u i) / β
          have htW_mem : tW ∈ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) :=
            ⟨by have : 0 < (w' - u i) / β := div_pos (by linarith [hw'.1]) hβ; linarith,
              by have : (w' - u i) / β < 1 := (div_lt_one hβ).mpr (by linarith); linarith⟩
          have htW_lt : tW < (m : ℝ) + 2 := by
            have : (w' - u i) / β < 1 := (div_lt_one hβ).mpr (by linarith)
            dsimp only [tW]; linarith
          have hW_eq : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i (Fin.last m)) tW) =
              (w, M.wedge10 (u i) w' - α * β) := by
            have hV := harc_V i (Fin.last m) (by simpa [Fin.val_last] using htW_mem)
            rw [hV]
            have hUim : U ((i.val : ℝ) + (m : ℝ)) = u i - (α + β) := hU_add_m (i.val : ℝ)
            simp only [Fin.val_last, hUim]
            have hmul : u i - (α + β) + α + (tW - ((m : ℝ) + 1)) * β = w := by
              dsimp only [tW, w]; field_simp [hβ.ne']; ring
            rw [hmul]
            unfold PeriodicModel.wedge10 PeriodicModel.lineV
            rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
            have hf_shift : M.f (u i - (α + β)) = M.f (u i) := M.f_sub_H (u i)
            rw [hf_shift]
            dsimp only [w, M, PeriodicModel.H]; ring_nf
          have htneq : t₁ ≠ tW := by linarith [ht₁_lt, htW_mem.1]
          exact htneq (hinj ⟨by linarith [ht₁_gt], by linarith [ht₁_lt]⟩
            ⟨by linarith [htW_mem.1], htW_lt⟩ (by rw [hA1_t₁, hW_eq, hfw]))
        · -- Exact corner `w' = u i + β`, so `w = u i` and `W 0 = (u i, f(u i))`.
          have hw'_eq : w' = u i + β := le_antisymm hle (not_lt.mp hlt)
          have hW0 : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i (Fin.last m)) 0) =
              (w, M.wedge10 (u i) w' - α * β) := by
            rw [harc_H i (Fin.last m) ⟨le_rfl, zero_le_one⟩]
            unfold PeriodicModel.wedge10 PeriodicModel.lineH
            rw [hw'_eq, ite_eq_left_iff.mpr (fun h => absurd le_rfl h)]
            ext
            · dsimp only [w]; rw [hw'_eq]; ring
            · ring
          have htneq : (0 : ℝ) ≠ t₁ := by linarith [ht₁_gt]
          exact htneq (hinj ⟨le_rfl, by positivity⟩ ⟨by linarith [ht₁_gt], by linarith [ht₁_lt]⟩
            (by rw [hW0, hA1_t₁, hfw]))
      · let tW : ℝ := (w' - (u i + β)) / α
        have htW_mem : tW ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) hα.le,
            (div_le_one hα).mpr (by dsimp only [M, PeriodicModel.H] at hw'; linarith [hw'.2])⟩
        have hW_eq : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i (Fin.last m)) tW) =
            (w, M.wedge10 (u i) w' - α * β) := by
          rw [harc_H i (Fin.last m) htW_mem]
          have hmul : u i + tW * α = w := by dsimp only [tW, w]; field_simp [hα.ne']; ring
          rw [hmul]
          unfold PeriodicModel.wedge10 PeriodicModel.lineH
          rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
          dsimp only [w, M, PeriodicModel.H]; ring_nf
        have htneq : tW ≠ t₁ := by linarith [htW_mem.2, ht₁_gt]
        exact htneq (hinj ⟨htW_mem.1, by linarith [htW_mem.2]⟩
          ⟨by linarith [ht₁_gt], by linarith [ht₁_lt]⟩ (by rw [hW_eq, hA1_t₁, hfw]))
    rcases const_sign_of_ne (M.hf_cont.sub (M.continuous_wedge10 (u i))).continuousOn
        isPreconnected_Ioo hne with hpos | hneg
    · exact Or.inl fun w hw => sub_pos.mp (hpos w hw)
    · exact Or.inr fun w hw => sub_neg.mp (hneg w hw)
  -- Case `1 ≤ r.val ≤ m - 1`: `SepDisj (u i) (M.liftCoord (u i) (u j))` with `j = i + r`.
  have hcase_mid : ∀ (i : Fin m) (r : Fin (m + 1)) (hr1 : 1 ≤ r.val) (hrm : r.val < m),
      s.IsSimpleWalk (orbitPerm τ i r) →
      let j : Fin m := i + ⟨r.val, hrm⟩
      M.SepDisj (u i) (M.liftCoord (u i) (u j)) := by
    intro i r hr1 hrm hsimp j
    have hinj := hinj_uv i r hsimp
    have hji : j ≠ i := fun h => by
      have h0 : (⟨r.val, hrm⟩ : Fin m) = 0 := by
        have := congrArg (fun x => x - i) h
        simpa [j] using this
      have hv := congrArg Fin.val h0
      simp only [Fin.val_zero] at hv
      omega
    have huj_eq : U ((i.val : ℝ) + (r.val : ℝ)) = M.liftCoord (u i) (u j) := by
      unfold PeriodicModel.liftCoord
      rcases lt_or_ge (i.val + r.val) m with hlt | hge
      · have hjv : j.val = i.val + r.val := by
          dsimp only [j]; rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
        have hlt_u : u j < u i := hU_strictAnti (by exact_mod_cast (by omega : i.val < j.val))
        rw [ite_eq_left_iff.mpr (fun h => absurd hlt_u h)]
        dsimp only [u]; rw [hjv]; push_cast; rfl
      · have hjv : j.val = i.val + r.val - m := by
          dsimp only [j]; rw [Fin.val_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        have hgt_u : ¬ u j < u i := not_lt.mpr
          (hU_strictAnti.antitone (by exact_mod_cast (by omega : j.val ≤ i.val)))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hgt_u)]
        have hrew : (i.val : ℝ) + (r.val : ℝ) = (j.val : ℝ) + (m : ℝ) := by
          rw [hjv, Nat.cast_sub hge]; push_cast; ring
        rw [hrew, hU_add_m]; rfl
    set u_j := M.liftCoord (u i) (u j)
    have hbounds := M.liftCoord_bounds (hu_range i) (hu_range j) (fun h => hji (hu_inj h).symm)
    -- Helper point-construction lemmas on the 4 arcs.
    have hpt_H : ∀ w ∈ Set.Icc (u i) (u i + α), ∃ t ∈ Set.Icc (0 : ℝ) 1,
        uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) t) = (w, M.lineH (u i) w) ∧
        (u i < w → 0 < t) ∧ (w < u i + α → t < 1) := by
      intro w hw
      refine ⟨(w - u i) / α, ⟨div_nonneg (by linarith [hw.1]) hα.le,
        (div_le_one hα).mpr (by linarith [hw.2])⟩, ?_,
        fun h => div_pos (by linarith) hα, fun h => (div_lt_one hα).mpr (by linarith)⟩
      rw [harc_H i r ⟨div_nonneg (by linarith [hw.1]) hα.le,
        (div_le_one hα).mpr (by linarith [hw.2])⟩]
      have hmul : u i + (w - u i) / α * α = w := by field_simp [hα.ne']; ring
      rw [hmul]
    have hpt_V : ∀ w ∈ Set.Icc (u_j + α) (u_j + M.H),
        ∃ t ∈ Set.Icc ((r.val : ℝ) + 1) ((r.val : ℝ) + 2),
        uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) t) = (w, M.lineV u_j w) ∧
        (u_j + α < w → (r.val : ℝ) + 1 < t) ∧ (w < u_j + M.H → t < (r.val : ℝ) + 2) := by
      intro w hw
      have hdiv_nn : 0 ≤ (w - (u_j + α)) / β := div_nonneg (by linarith [hw.1]) hβ.le
      have hdiv_le : (w - (u_j + α)) / β ≤ 1 :=
        (div_le_one hβ).mpr (by dsimp only [M, PeriodicModel.H] at hw; linarith [hw.2])
      refine ⟨(r.val : ℝ) + 1 + (w - (u_j + α)) / β, ⟨by linarith, by linarith⟩, ?_,
        fun h => by have : 0 < (w - (u_j + α)) / β := div_pos (by linarith) hβ; linarith,
        fun h => by
          have : (w - (u_j + α)) / β < 1 :=
            (div_lt_one hβ).mpr (by dsimp only [M, PeriodicModel.H] at h; linarith)
          linarith⟩
      rw [harc_V i r ⟨by linarith, by linarith⟩, huj_eq]
      have hmul :
          u_j + α + ((r.val : ℝ) + 1 + (w - (u_j + α)) / β - ((r.val : ℝ) + 1)) * β = w := by
        field_simp [hβ.ne']; ring
      rw [hmul]
    have hpt_A1 : ∀ w ∈ Set.Icc (u_j + α) (u i + α), ∃ t ∈ Set.Icc (1 : ℝ) ((r.val : ℝ) + 1),
        uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) t) = (w, M.arc1 w) ∧
        (w < u i + α → 1 < t) ∧ (u_j + α < w → t < (r.val : ℝ) + 1) := by
      intro w hw
      let t := Uinv (w - α) + 1 - (i.val : ℝ)
      have h1 : (i.val : ℝ) ≤ Uinv (w - α) := by
        have : U (Uinv (w - α)) ≤ U (i.val : ℝ) := by
          rw [hU_Uinv]; change w - α ≤ u i; linarith [hw.2]
        exact hU_strictAnti.le_iff_ge.mp this
      have h2 : Uinv (w - α) ≤ (i.val : ℝ) + (r.val : ℝ) := by
        have : U ((i.val : ℝ) + (r.val : ℝ)) ≤ U (Uinv (w - α)) := by
          rw [hU_Uinv, huj_eq]; linarith [hw.1]
        exact hU_strictAnti.le_iff_ge.mp this
      refine ⟨t, ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩, ?_,
        fun hlt => by
          have : (i.val : ℝ) < Uinv (w - α) :=
            hU_strictAnti.lt_iff_gt.mp (by rw [hU_Uinv]; change w - α < u i; linarith)
          dsimp only [t]; linarith,
        fun hlt => by
          have : Uinv (w - α) < (i.val : ℝ) + (r.val : ℝ) :=
            hU_strictAnti.lt_iff_gt.mp (by rw [hU_Uinv, huj_eq]; linarith)
          dsimp only [t]; linarith⟩
      rw [harc_A1 i r ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩, uvMap_add]
      have harg : (i.val : ℝ) + t - 1 = Uinv (w - α) := by dsimp only [t]; ring
      rw [harg]
      have hD_uv : uvMap α β (D (Uinv (w - α))) = (w - α, M.f (w - α)) :=
        Prod.ext (hU_Uinv (w - α)) rfl
      rw [hD_uv]
      apply Prod.ext
      · simp [uvMap]
      · simp [uvMap, PeriodicModel.arc1]; ring
    have hpt_A0 : ∀ w ∈ Set.Icc (u i) (u_j + M.H), ∃ t ∈ Set.Icc ((r.val : ℝ) + 2) ((m : ℝ) + 2),
        uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) t) = (w, M.arc0 w) ∧
        (w < u_j + M.H → (r.val : ℝ) + 2 < t) ∧ (u i < w → t < (m : ℝ) + 2) := by
      intro w hw
      let t := Uinv w + 2 + (m : ℝ) - (i.val : ℝ)
      have h1 : (i.val : ℝ) + (r.val : ℝ) - (m : ℝ) ≤ Uinv w := by
        have : U (Uinv w) ≤ U ((i.val : ℝ) + (r.val : ℝ) - (m : ℝ)) := by
          rw [hU_Uinv]
          have hs := hU_add_m ((i.val : ℝ) + (r.val : ℝ) - (m : ℝ))
          rw [sub_add_cancel, huj_eq] at hs
          dsimp only [M, PeriodicModel.H] at hw; linarith [hw.2]
        exact hU_strictAnti.le_iff_ge.mp this
      have h2 : Uinv w ≤ (i.val : ℝ) := by
        have : U (i.val : ℝ) ≤ U (Uinv w) := by rw [hU_Uinv]; exact hw.1
        exact hU_strictAnti.le_iff_ge.mp this
      refine ⟨t, ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩, ?_,
        fun hlt => by
          have : (i.val : ℝ) + (r.val : ℝ) - (m : ℝ) < Uinv w := hU_strictAnti.lt_iff_gt.mp (by
            rw [hU_Uinv]
            have hs := hU_add_m ((i.val : ℝ) + (r.val : ℝ) - (m : ℝ))
            rw [sub_add_cancel, huj_eq] at hs
            dsimp only [M, PeriodicModel.H] at hlt; linarith)
          dsimp only [t]; linarith,
        fun hlt => by
          have : Uinv w < (i.val : ℝ) := hU_strictAnti.lt_iff_gt.mp (by rw [hU_Uinv]; exact hlt)
          dsimp only [t]; linarith⟩
      rw [harc_A0 i r ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩]
      have harg : (i.val : ℝ) + t - 2 - (m : ℝ) = Uinv w := by dsimp only [t]; ring
      rw [harg]
      exact Prod.ext (hU_Uinv w) rfl
    have hrm_r : (r.val : ℝ) + 2 < (m : ℝ) + 2 := by
      exact_mod_cast (show r.val + 2 < m + 2 by omega)
    have hr1_r : (1 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hr1
    -- Verify all 6 non-intersection conditions of `M.SepDisj (u i) u_j`.
    refine ⟨hbounds.1, hbounds.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw heq
      obtain ⟨tH, htH, hH_eq, _, _⟩ := hpt_H w ⟨hw.1.le, le_trans hw.2 (min_le_left _ _)⟩
      obtain ⟨t0, ht0, h0_eq, _, ht0_lt⟩ := hpt_A0 w ⟨hw.1.le, le_trans hw.2 (min_le_right _ _)⟩
      have hneq : tH ≠ t0 := by linarith [htH.2, ht0.1]
      exact hneq (hinj ⟨htH.1, by linarith [htH.2]⟩ ⟨by linarith [ht0.1], ht0_lt hw.1⟩
        (by rw [hH_eq, h0_eq, heq]))
    · intro w hw heq
      obtain ⟨tV, htV, hV_eq, _, htV_lt⟩ := hpt_V w ⟨le_trans (le_max_right _ _) hw.1, hw.2.le⟩
      obtain ⟨t0, ht0, h0_eq, ht0_gt, _⟩ := hpt_A0 w ⟨le_trans (le_max_left _ _) hw.1, hw.2.le⟩
      rcases eq_or_lt_of_le ht0.2 with h0m | h0lt
      · -- `t0 = m + 2`, so `walk(m + 2) = walk 0`, compare `0` with `tV ∈ [r + 1, r + 2)`.
        have h00 : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) 0) = (w, M.arc0 w) := by
          rw [s.walk_zero, ← s.walk_n (orbitPerm τ i r),
            show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; rfl, ← h0m, h0_eq]
        have hneq : (0 : ℝ) ≠ tV := by linarith [htV.1]
        exact hneq (hinj ⟨le_rfl, by positivity⟩ ⟨by linarith [htV.1], by linarith [htV_lt hw.2]⟩
          (by rw [h00, hV_eq, heq]))
      · have hneq : tV ≠ t0 := by linarith [htV_lt hw.2, ht0_gt hw.2]
        exact hneq (hinj ⟨by linarith [htV.1], by linarith [htV_lt hw.2]⟩
          ⟨by linarith [ht0.1], h0lt⟩ (by rw [hV_eq, h0_eq, heq]))
    · intro w hw heq
      obtain ⟨tH, htH, hH_eq, _, htH_lt⟩ := hpt_H w ⟨le_trans (le_max_left _ _) hw.1, hw.2.le⟩
      obtain ⟨t1, ht1, h1_eq, ht1_gt, _⟩ := hpt_A1 w ⟨le_trans (le_max_right _ _) hw.1, hw.2.le⟩
      have hneq : tH ≠ t1 := by linarith [htH_lt hw.2, ht1_gt hw.2]
      exact hneq (hinj ⟨htH.1, by linarith [htH.2]⟩ ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
        (by rw [hH_eq, h1_eq, heq]))
    · intro w hw heq
      obtain ⟨tV, htV, hV_eq, htV_gt, _⟩ := hpt_V w ⟨hw.1.le, le_trans hw.2 (min_le_right _ _)⟩
      obtain ⟨t1, ht1, h1_eq, _, ht1_lt⟩ := hpt_A1 w ⟨hw.1.le, le_trans hw.2 (min_le_left _ _)⟩
      have hneq : t1 ≠ tV := by linarith [ht1_lt hw.1, htV_gt hw.1]
      exact hneq (hinj ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
        ⟨by linarith [htV.1], by linarith [htV.2]⟩ (by rw [h1_eq, hV_eq, heq]))
    · intro w hw heq
      obtain ⟨tH, htH, hH_eq, _, _⟩ :=
        hpt_H w ⟨le_trans (le_max_left _ _) hw.1, le_trans hw.2 (min_le_left _ _)⟩
      obtain ⟨tV, htV, hV_eq, _, _⟩ :=
        hpt_V w ⟨le_trans (le_max_right _ _) hw.1, le_trans hw.2 (min_le_right _ _)⟩
      have hneq : tH ≠ tV := by linarith [htH.2, htV.1]
      exact hneq (hinj ⟨htH.1, by linarith [htH.2]⟩ ⟨by linarith [htV.1], by linarith [htV.2]⟩
        (by rw [hH_eq, hV_eq, heq]))
    · intro w hw heq
      obtain ⟨t1, ht1, h1_eq, _, _⟩ :=
        hpt_A1 w ⟨le_trans (le_max_right _ _) hw.1, le_trans hw.2 (min_le_left _ _)⟩
      obtain ⟨t0, ht0, h0_eq, _, _⟩ :=
        hpt_A0 w ⟨le_trans (le_max_left _ _) hw.1, le_trans hw.2 (min_le_right _ _)⟩
      rcases eq_or_lt_of_le ht0.2 with h0m | h0lt
      · have h00 : uvMap α β (P (i.val : ℤ) + s.walk (orbitPerm τ i r) 0) = (w, M.arc0 w) := by
          rw [s.walk_zero, ← s.walk_n (orbitPerm τ i r),
            show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; rfl, ← h0m, h0_eq]
        have hneq : (0 : ℝ) ≠ t1 := by linarith [ht1.1]
        exact hneq (hinj ⟨le_rfl, by positivity⟩ ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
          (by rw [h00, h1_eq, heq]))
      · have hneq : t1 ≠ t0 := by linarith [ht1.2, ht0.1]
        exact hneq (hinj ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
          ⟨by linarith [ht0.1], h0lt⟩ (by rw [h1_eq, h0_eq, heq]))
  exact sum_orbit_le_two_mul_of_periodic (fun i r => s.IsSimpleWalk (orbitPerm τ i r))
    M u (u 0) hu_range hu_inj hcase_zero hcase_last hcase_mid

open Classical in
/-- Normalized open depth-2 bound: `s.treatProb ≤ 2 / ((m + 2) - 1)` when `m ≥ 2`,
`s.steps 0 = (α, 0)`, `s.steps 1 = (0, β)` (`α > 0`, `β > 0`), and all remaining steps have
strictly negative coordinate sum. -/
private lemma treatProb_le_of_normalized_openDepthTwo {m : ℕ} (hm : 2 ≤ m) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (s : StepList (m + 2))
    (hs0 : s.steps 0 = (α, 0)) (hs1 : s.steps 1 = (0, β))
    (hsdown : ∀ r : Fin m, (s.steps r.succ.succ).1 + (s.steps r.succ.succ).2 < 0) :
    s.treatProb ≤ 2 / (((m + 2 : ℕ) : ℝ) - 1) := by
  have : NeZero m := ⟨by omega⟩
  have hdc := mul_card_embedZero_eq_sum_orbit s
  have hle_nat : m * Nat.card {σ : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk (embedZero σ)} ≤
      2 * m * Nat.factorial m := by
    rw [hdc]
    calc
      ∑ τ : Equiv.Perm (Fin m), ∑ i : Fin m,
          (Finset.univ.filter fun r : Fin (m + 1) => s.IsSimpleWalk (orbitPerm τ i r)).card
          ≤ ∑ _τ : Equiv.Perm (Fin m), 2 * m :=
            Finset.sum_le_sum fun τ _ => orbit_card_le_two_mul hm hα hβ s hs0 hs1 hsdown τ
      _ = 2 * m * Nat.factorial m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              smul_eq_mul, mul_comm]
  rw [treatProb_eq_embedZero s]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hfac1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hle_real : (m : ℝ) *
      (Nat.card {σ : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk (embedZero σ)} : ℝ) ≤
      2 * (m : ℝ) * (Nat.factorial m : ℝ) := by
    exact_mod_cast hle_nat
  have hcard_le :
      (Nat.card {σ : Equiv.Perm (Fin (m + 1)) // s.IsSimpleWalk (embedZero σ)} : ℝ) ≤
      2 * (Nat.factorial m : ℝ) := by
    nlinarith
  have hcast : (((m + 2 : ℕ) : ℝ) - 1) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, hfac1, div_le_div_iff₀ (mul_pos hm1_pos hfac_pos) hm1_pos]
  nlinarith

/-- **Closed Tukey-Depth-2 Upper Bound (all `n ≥ 3`)**: if `s : StepList n` satisfies
`s.HasClosedDepthTwo` (some closed half-plane through the origin contains at least `n - 2` steps
while strictly excluding at least one step), then `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_of_closedDepthTwo {n : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (h : s.HasClosedDepthTwo) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  by_cases hn3 : n = 3
  · subst hn3
    have h1 := s.treatProb_le_one
    norm_num at h1 ⊢
    exact h1
  · obtain ⟨a, b, ℓ, ha_pos, hj_le⟩ := h
    by_cases hhp : a = b ∨ ℓ (s.steps b) ≤ 0
    · apply s.treatProb_le_of_closedHalfPlane hn
      refine ⟨a, ℓ, ha_pos, fun j hja => ?_⟩
      rcases hhp with rfl | hb_le
      · exact hj_le j hja hja
      · by_cases hjb : j = b
        · exact hjb ▸ hb_le
        · exact hj_le j hja hjb
    · push Not at hhp
      obtain ⟨hab, hb_pos⟩ := hhp
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      have hm2 : 2 ≤ m := by omega
      have h01_ne : (0 : Fin (m + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      let τ : Equiv.Perm (Fin (m + 2)) := permSendingTwo h01_ne hab
      rw [← s.treatProb_relabel τ]
      let s0 : StepList (m + 2) := s.relabel τ
      have hs0_0 : 0 < ℓ (s0.steps 0) := by
        change 0 < ℓ (s.steps (τ 0))
        rw [permSendingTwo_apply_fst]; exact ha_pos
      have hs0_1 : 0 < ℓ (s0.steps 1) := by
        change 0 < ℓ (s.steps (τ 1))
        rw [permSendingTwo_apply_snd]; exact hb_pos
      have hs0_down : ∀ r : Fin m, ℓ (s0.steps r.succ.succ) ≤ 0 := fun r => by
        change ℓ (s.steps (τ r.succ.succ)) ≤ 0
        apply hj_le
        · intro heq
          have h0 : r.succ.succ = 0 := τ.injective (heq.trans (permSendingTwo_apply_fst _ _).symm)
          exact Fin.succ_ne_zero _ h0
        · intro heq
          have h1 : r.succ.succ = 1 := τ.injective (heq.trans (permSendingTwo_apply_snd _ _).symm)
          have := congrArg Fin.val h1; simp at this
      obtain ⟨δ, hδ, hclose_le⟩ := s0.exists_pos_treatProb_le_of_close (by omega)
      obtain ⟨s', hclose, h0', h1', hdown', hdet'⟩ :=
        exists_perturb_openDepthTwo hm2 s0 ℓ hs0_0 hs0_1 hs0_down hδ
      obtain ⟨α, β, s'', hα, hβ, hprob'', hs''0, hs''1, hs''down⟩ :=
        exists_normalized_openDepthTwo s' ℓ h0' h1' hdown' hdet'
      calc
        s0.treatProb ≤ s'.treatProb := hclose_le s' hclose
        _ = s''.treatProb := hprob''.symm
        _ ≤ 2 / (((m + 2 : ℕ) : ℝ) - 1) :=
          treatProb_le_of_normalized_openDepthTwo hm2 hα hβ s'' hs''0 hs''1 hs''down

end StepList

/-- Reduction of `MainConjecture` to step lists of Tukey depth `≥ 3` (`¬ s.HasClosedDepthTwo`). -/
theorem mainConjecture_iff_not_hasClosedDepthTwo :
    MainConjecture ↔
      ∀ (n : ℕ), 3 ≤ n → ∀ s : StepList n, ¬ s.HasClosedDepthTwo →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_forall_le]
  constructor
  · intro h n hn s _; exact h n hn s
  · intro h n hn s
    by_cases hd : s.HasClosedDepthTwo
    · exact s.treatProb_le_of_closedDepthTwo hn hd
    · exact h n hn s hd

end Rwd
