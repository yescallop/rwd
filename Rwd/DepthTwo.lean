/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.HalfPlane

/-!
# Openness of walk simplicity and closed depth two

A simple walk remains simple under a sufficiently small simultaneous perturbation of its steps.
Taking the common neighborhood for the finitely many simple orders gives lower semicontinuity
of the treat probability. We also retain the closed depth-two predicate for comparison with
general half-plane depth.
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

/-! ### Closed Tukey depth at most two -/

/-- A step list `s` has *closed Tukey depth at most `2`* if some closed half-plane through the
origin contains at least `n - 2` steps while strictly excluding at least one step (`ℓ(s_a) > 0`
and `ℓ(s_j) ≤ 0` for all `j ∉ {a, b}`). -/
def HasClosedDepthTwo {n : ℕ} (s : StepList n) : Prop :=
  ∃ (a b : Fin n) (ℓ : Plane →ₗ[ℝ] ℝ),
    0 < ℓ (s.steps a) ∧ ∀ j : Fin n, j ≠ a → j ≠ b → ℓ (s.steps j) ≤ 0

end StepList

end Rwd
