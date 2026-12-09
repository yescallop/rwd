/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Separation.Hausdorff
public import Rwd.Basic

/-!
# Equivalent Characterizations of Simple Walks

This file proves the four-way equivalence of Proposition 2.5 in the paper:
for `n ≥ 3`, an admissible list `s : StepList n`, and a permutation `π : Equiv.Perm (Fin n)`,
1. `s.IsSimpleWalk π` (the literal preimage-cardinality condition),
2. `Set.InjOn (s.walk π) (Set.Ico (0 : ℝ) n)`, equivalently
   `Topology.IsEmbedding (s.circleWalk hn π)`,
3. `Pairwise (Function.onFun Disjoint (s.halfOpenStepSeg π))`,
4. the closed-segment intersection condition on `s.closedStepSeg π`.

We also record the collinear-step results from Remark 2.6: consecutive same-direction steps have
disjoint half-open segments and closed segments meeting only at their shared waypoint
(`closedStepSeg_inter_of_pos_smul_adj`, `disjoint_halfOpenStepSeg_of_pos_smul_adj`), while
consecutive opposite-direction steps backtrack and fail (`not_isSimpleWalk_of_opposite_adj`).
-/

@[expose] public section

namespace Rwd

namespace StepList

variable {n : ℕ} (s : StepList n)

/-- Proposition 2.5, `(i) ↔ (ii)` (part 1): a walk is simple if and only if it is injective on
`[0, n)`. -/
theorem isSimpleWalk_iff_injOn_Ico (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔ Set.InjOn (s.walk π) (Set.Ico (0 : ℝ) n) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0mem : (0 : ℝ) ∈ s.preimageInWalk π 0 := ⟨⟨le_rfl, hnpos.le⟩, s.walk_zero π⟩
  have hnmem : (n : ℝ) ∈ s.preimageInWalk π 0 := ⟨⟨hnpos.le, le_rfl⟩, s.walk_n π⟩
  constructor
  · rintro ⟨h0card, hother⟩ t₁ ht₁ t₂ ht₂ heq
    have h0eq : s.preimageInWalk π 0 = {0, (n : ℝ)} := by
      have hsub : ({0, (n : ℝ)} : Set ℝ) ⊆ s.preimageInWalk π 0 := by
        rintro t (rfl | rfl) <;> assumption
      exact (((Set.finite_singleton _).insert _).eq_of_subset_of_encard_le hsub
        (by rw [h0card, Set.encard_pair hnpos.ne])).symm
    by_cases hx : s.walk π t₁ = 0
    · have h1 : t₁ ∈ ({0, (n : ℝ)} : Set ℝ) := h0eq ▸ ⟨Set.Ico_subset_Icc_self ht₁, hx⟩
      have h2 : t₂ ∈ ({0, (n : ℝ)} : Set ℝ) :=
        h0eq ▸ ⟨Set.Ico_subset_Icc_self ht₂, heq.symm.trans hx⟩
      rcases h1 with rfl | rfl
      · rcases h2 with rfl | rfl
        · rfl
        · exact absurd ht₂.2 (lt_irrefl _)
      · exact absurd ht₁.2 (lt_irrefl _)
    · obtain ⟨t₀, ht₀⟩ := Set.encard_eq_one.mp
        (hother _ ⟨t₁, Set.Ico_subset_Icc_self ht₁, rfl⟩ hx)
      have h1 : t₁ ∈ ({t₀} : Set ℝ) := ht₀ ▸ ⟨Set.Ico_subset_Icc_self ht₁, rfl⟩
      have h2 : t₂ ∈ ({t₀} : Set ℝ) := ht₀ ▸ ⟨Set.Ico_subset_Icc_self ht₂, heq.symm⟩
      exact h1.trans h2.symm
  · intro hinj
    constructor
    · have h0eq : s.preimageInWalk π 0 = {0, (n : ℝ)} := by
        ext t
        refine ⟨?_, fun h => h.elim (fun h => h ▸ h0mem) (fun h => h ▸ hnmem)⟩
        rintro ⟨⟨ht0, htn⟩, hwt⟩
        rcases eq_or_lt_of_le htn with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl (hinj ⟨ht0, hlt⟩ ⟨le_rfl, hnpos⟩ (hwt.trans (s.walk_zero π).symm))
      rw [h0eq, Set.encard_pair hnpos.ne]
    · rintro x ⟨t₀, ht₀, rfl⟩ hx0
      have hlt_of : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) n → s.walk π t = s.walk π t₀ → t < (n : ℝ) :=
        fun ht hwt => lt_of_le_of_ne ht.2 fun h => hx0 (by rw [← hwt, h, s.walk_n π])
      have hxeq : s.preimageInWalk π (s.walk π t₀) = {t₀} := by
        ext t
        constructor
        · rintro ⟨ht, hwt⟩
          exact hinj ⟨ht.1, hlt_of ht hwt⟩ ⟨ht₀.1, hlt_of ht₀ rfl⟩ hwt
        · rintro rfl
          exact ⟨ht₀, rfl⟩
      rw [hxeq, Set.encard_singleton]

/-- The induced continuous closed curve `γ̄_{s,π} : ℝ / nℤ → ℝ²` on the circle `AddCircle n`. -/
noncomputable def circleWalk (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    AddCircle (n : ℝ) → Plane :=
  letI : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr hn⟩
  AddCircle.liftIco (n : ℝ) 0 (s.walk π)

lemma continuous_circleWalk (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    Continuous (s.circleWalk hn π) := by
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr hn⟩
  exact AddCircle.liftIco_zero_continuous (by simp) (s.continuous_walk π).continuousOn

/-- Proposition 2.5, `(i) ↔ (ii)` (part 2): a walk is simple if and only if the induced circle
map `γ̄_{s,π} : ℝ / nℤ → ℝ²` is injective. -/
theorem isSimpleWalk_iff_injective_circleWalk (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔ Function.Injective (s.circleWalk hn π) := by
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr hn⟩
  rw [s.isSimpleWalk_iff_injOn_Ico hn π, circleWalk, AddCircle.liftIco,
    Equiv.injective_comp, ← Set.injOn_iff_injective, zero_add]

/-- Proposition 2.5, `(i) ↔ (ii)` (topological embedding / Jordan curve form): a walk is simple
if and only if `γ̄_{s,π} : ℝ / nℤ → ℝ²` is a topological embedding. -/
theorem isSimpleWalk_iff_isEmbedding_circleWalk (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔ Topology.IsEmbedding (s.circleWalk hn π) := by
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr hn⟩
  rw [s.isSimpleWalk_iff_injective_circleWalk hn π]
  exact ⟨fun hinj => ((s.continuous_circleWalk hn π).isClosedEmbedding hinj).isEmbedding,
    Topology.IsEmbedding.injective⟩

/-- Proposition 2.5, `(i) ↔ (iii)`: a walk is simple if and only if its half-open step segments
`h_k = [v_k, v_{k+1})` are pairwise disjoint. -/
theorem isSimpleWalk_iff_pairwise_disjoint_halfOpen (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔ Pairwise (Function.onFun Disjoint (s.halfOpenStepSeg π)) := by
  rw [s.isSimpleWalk_iff_injOn_Ico hn π]
  constructor
  · intro hinj j k hjk
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨hxj, hxk⟩
    rw [← s.walk_image_Ico_step π j] at hxj
    rw [← s.walk_image_Ico_step π k] at hxk
    rcases hxj with ⟨t₁, ht₁, rfl⟩
    rcases hxk with ⟨t₂, ht₂, h12⟩
    have ht₁' : t₁ ∈ Set.Ico (0 : ℝ) n :=
      ⟨le_trans (Nat.cast_nonneg _) ht₁.1, lt_of_lt_of_le ht₁.2 (by exact_mod_cast j.isLt)⟩
    have ht₂' : t₂ ∈ Set.Ico (0 : ℝ) n :=
      ⟨le_trans (Nat.cast_nonneg _) ht₂.1, lt_of_lt_of_le ht₂.2 (by exact_mod_cast k.isLt)⟩
    have heq : t₁ = t₂ := hinj ht₁' ht₂' h12.symm
    subst heq
    exact hjk (Fin.ext (((Nat.floor_eq_iff ht₁'.1).mpr ht₁).symm.trans
      ((Nat.floor_eq_iff ht₁'.1).mpr ht₂)))
  · intro hdisj t₁ ht₁ t₂ ht₂ heq
    let j : Fin n := ⟨Nat.floor t₁, by exact_mod_cast (Nat.floor_lt ht₁.1).mpr ht₁.2⟩
    let k : Fin n := ⟨Nat.floor t₂, by exact_mod_cast (Nat.floor_lt ht₂.1).mpr ht₂.2⟩
    have hmem₁ : t₁ ∈ Set.Ico (j.val : ℝ) (j.val + 1) :=
      ⟨Nat.floor_le ht₁.1, Nat.lt_floor_add_one t₁⟩
    have hmem₂ : t₂ ∈ Set.Ico (k.val : ℝ) (k.val + 1) :=
      ⟨Nat.floor_le ht₂.1, Nat.lt_floor_add_one t₂⟩
    have hjk : j = k := by
      by_contra hne
      have hx₁ : s.walk π t₁ ∈ s.halfOpenStepSeg π j :=
        s.walk_image_Ico_step π j ▸ ⟨t₁, hmem₁, rfl⟩
      have hx₂ : s.walk π t₁ ∈ s.halfOpenStepSeg π k :=
        s.walk_image_Ico_step π k ▸ ⟨t₂, hmem₂, heq.symm⟩
      exact Set.disjoint_left.mp (hdisj hne) hx₁ hx₂
    rw [hjk] at hmem₁
    exact s.walk_injOn_Icc_step π k
      (Set.Ico_subset_Icc_self hmem₁) (Set.Ico_subset_Icc_self hmem₂) heq

/-- Proposition 2.5, `(i) ↔ (iv)`: for `n ≥ 3`, a walk is simple if and only if for all `j < k`
the closed step segments `e_j` and `e_k` intersect only at `{v_{j+1}}` when `k = j + 1`,
at `{0}` when `(j, k) = (0, n - 1)`, and are disjoint otherwise. -/
theorem isSimpleWalk_iff_closedStepSeg_inter (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    s.IsSimpleWalk π ↔
      ∀ j k : Fin n, j < k →
        s.closedStepSeg π j ∩ s.closedStepSeg π k =
          if k.val = j.val + 1 then {s.waypoint π k.val}
          else if j.val = 0 ∧ k.val + 1 = n then {0}
          else ∅ := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hsimp j k hjk
    rw [s.isSimpleWalk_iff_injOn_Ico hn0 π] at hsimp
    apply Set.Subset.antisymm
    · rintro x ⟨hxj, hxk⟩
      rw [← s.walk_image_Icc_step π j] at hxj
      rw [← s.walk_image_Icc_step π k] at hxk
      rcases hxj with ⟨t₁, ht₁, rfl⟩
      rcases hxk with ⟨t₂, ht₂, h12⟩
      have hjk_le : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
      have ht₁₂ : t₁ ≤ t₂ := le_trans ht₁.2 (le_trans hjk_le ht₂.1)
      rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
      · have hkj : k.val = j.val + 1 := by
          have : (j.val : ℝ) + 1 = (k.val : ℝ) := by linarith [ht₁.2, ht₂.1]
          exact_mod_cast this.symm
        have ht_eq : t₁ = (k.val : ℝ) := by linarith [ht₁.2, ht₂.1, hjk_le]
        simp only [hkj, ↓reduceIte, Set.mem_singleton_iff]
        rw [ht_eq, s.walk_nat π k.isLt.le, hkj]
      · have ht₁0 : 0 ≤ t₁ := le_trans (Nat.cast_nonneg _) ht₁.1
        have ht₂0 : 0 ≤ t₂ := le_trans (Nat.cast_nonneg _) ht₂.1
        have ht₂_le_n : t₂ ≤ (n : ℝ) := le_trans ht₂.2 (by exact_mod_cast k.isLt)
        have ht₁n : t₁ < (n : ℝ) := lt_of_lt_of_le hlt ht₂_le_n
        have ht₂n : t₂ = (n : ℝ) := by
          by_contra hne
          exact absurd (hsimp ⟨ht₁0, ht₁n⟩ ⟨ht₂0, lt_of_le_of_ne ht₂_le_n hne⟩ h12.symm) hlt.ne
        have ht₁_zero : t₁ = 0 :=
          hsimp ⟨ht₁0, ht₁n⟩ ⟨le_rfl, Nat.cast_pos.mpr hn0⟩
            (by rw [← h12, ht₂n, s.walk_n π, s.walk_zero π])
        have hj0 : j.val = 0 :=
          Nat.eq_zero_of_le_zero
            (by exact_mod_cast (by linarith [ht₁.1, ht₁_zero] : (j.val : ℝ) ≤ 0))
        have hk_last : k.val + 1 = n :=
          le_antisymm k.isLt
            (by exact_mod_cast (by linarith [ht₂.2, ht₂n] : (n : ℝ) ≤ k.val + 1))
        have hnotadj : k.val ≠ j.val + 1 := by omega
        simp only [hnotadj, ↓reduceIte]
        simp [hj0, hk_last, ht₁_zero]
    · split_ifs with hadj hwrap
      · rintro x rfl
        exact ⟨hadj ▸ right_mem_closedSeg _ _, left_mem_closedSeg _ _⟩
      · rintro x rfl
        refine ⟨?_, ?_⟩
        · have h0 : s.waypoint π j.val = 0 := by rw [hwrap.1, s.waypoint_zero]
          exact h0 ▸ left_mem_closedSeg _ _
        · have hn_eq : s.waypoint π (k.val + 1) = 0 := by rw [hwrap.2, s.waypoint_self]
          exact hn_eq ▸ right_mem_closedSeg _ _
      · exact Set.empty_subset _
  · intro hinter
    rw [s.isSimpleWalk_iff_pairwise_disjoint_halfOpen hn0 π]
    have hdisj_lt : ∀ j k : Fin n, j < k →
        Disjoint (s.halfOpenStepSeg π j) (s.halfOpenStepSeg π k) := by
      intro j k hjk
      rw [Set.disjoint_iff]
      rintro x ⟨hxj, hxk⟩
      have hx_inter : x ∈ s.closedStepSeg π j ∩ s.closedStepSeg π k :=
        ⟨halfOpenSeg_subset_closedSeg _ _ hxj, halfOpenSeg_subset_closedSeg _ _ hxk⟩
      rw [hinter j k hjk] at hx_inter
      have hne_wp : ∀ i : Fin n, s.waypoint π i.val ≠ s.waypoint π (i.val + 1) := fun i h =>
        s.nonzero (π i) (by rw [← s.waypoint_succ_sub π i, h, sub_self])
      split_ifs at hx_inter with hadj hwrap
      · rw [Set.mem_singleton_iff] at hx_inter
        subst hx_inter
        rw [hadj] at hxj
        exact right_notMem_halfOpenSeg (hne_wp j) hxj
      · rw [Set.mem_singleton_iff] at hx_inter
        subst hx_inter
        have hn_eq : s.waypoint π (k.val + 1) = 0 := by rw [hwrap.2, s.waypoint_self]
        rw [← hn_eq] at hxk
        exact right_notMem_halfOpenSeg (hne_wp k) hxk
      · exact hx_inter
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact hdisj_lt j k hlt
    · exact (hdisj_lt k j hgt).symm

/-- Remark 2.6 (backtracking obstruction): if two cyclically consecutive steps point in opposite
directions (`s_{π(j + 1)} = -c • s_{π(j)}` modulo `n` with `c > 0`), the walk is not simple. -/
theorem not_isSimpleWalk_of_opposite_adj (π : Equiv.Perm (Fin n)) (j : Fin n)
    {c : ℝ} (hc : 0 < c) (hopp : s.steps (π (finRotate n j)) = (-c) • s.steps (π j)) :
    ¬ s.IsSimpleWalk π := by
  have hn0 : 0 < n := j.pos
  have : NeZero n := ⟨hn0.ne'⟩
  have hne : j ≠ finRotate n j := by
    intro h
    have hn1 : n = 1 := by
      rcases n with _ | _ | m
      · exact j.elim0
      · rfl
      · have hval := congrArg Fin.val h
        rw [finRotate_apply, Fin.val_add_one] at hval
        split_ifs at hval with hl
        · rw [hl, Fin.val_last] at hval; omega
        · omega
    subst hn1
    exact s.nonzero 0 (by simpa using s.sum_eq_zero)
  rw [s.isSimpleWalk_iff_pairwise_disjoint_halfOpen hn0 π]
  intro hdisj
  let k : Fin n := finRotate n j
  set δ : ℝ := min (1 / 2) (1 / (2 * c))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcδ_lt_one : c * δ < 1 := by
    have hle : c * δ ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
    have hhalf : c * (1 / (2 * c)) = 1 / 2 := by field_simp
    linarith
  have hjoin : s.waypoint π (j.val + 1) = s.waypoint π k.val := by
    rcases n with _ | m
    · exact j.elim0
    · dsimp only [k]
      rw [coe_finRotate]
      split_ifs with hlast
      · rw [hlast, Fin.val_last, s.waypoint_zero, s.waypoint_self]
      · rfl
  let q : Plane := s.waypoint π k.val + δ • s.steps (π k)
  have hqk : q ∈ s.halfOpenStepSeg π k :=
    ⟨δ, ⟨hδ_pos.le, hδ_lt_one⟩, by simp [q]⟩
  have hqj : q ∈ s.halfOpenStepSeg π j := by
    refine ⟨1 - c * δ, ⟨by linarith, by linarith [mul_pos hc hδ_pos]⟩, ?_⟩
    rw [s.waypoint_succ_sub π j]
    dsimp only [q]
    rw [← hjoin, s.waypoint_succ π j, hopp, smul_smul, sub_smul, one_smul, add_assoc]
    congr 1
    rw [mul_neg, neg_smul, sub_eq_add_neg, mul_comm]
  exact Set.disjoint_left.mp (hdisj hne) hqj hqk

/-- Remark 2.6 (same-direction consecutive steps): if two cyclically consecutive steps point in the
same direction (`s_{π(j + 1)} = c • s_{π(j)}` modulo `n` with `c > 0`), their closed segments meet
only at their shared waypoint `v_{j + 1}`. -/
theorem closedStepSeg_inter_of_pos_smul_adj (π : Equiv.Perm (Fin n)) (j : Fin n)
    {c : ℝ} (hc : 0 < c) (hsame : s.steps (π (finRotate n j)) = c • s.steps (π j)) :
    s.closedStepSeg π j ∩ s.closedStepSeg π (finRotate n j) = {s.waypoint π (j.val + 1)} := by
  let k : Fin n := finRotate n j
  have hjoin : s.waypoint π (j.val + 1) = s.waypoint π k.val := by
    rcases n with _ | m
    · exact j.elim0
    · dsimp only [k]
      rw [coe_finRotate]
      split_ifs with hlast
      · rw [hlast, Fin.val_last, s.waypoint_zero, s.waypoint_self]
      · rfl
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t₁, ht₁, hxj⟩, ⟨t₂, ht₂, hxk⟩⟩
    dsimp only at hxj hxk
    rw [s.waypoint_succ_sub π j] at hxj
    rw [s.waypoint_succ_sub π k, hsame, ← hjoin, s.waypoint_succ π j] at hxk
    have hdiff : (t₁ - (1 + t₂ * c)) • s.steps (π j) = 0 := by
      have heq : s.waypoint π j.val + t₁ • s.steps (π j) =
          s.waypoint π j.val + (1 + t₂ * c) • s.steps (π j) := by
        rw [hxj, ← hxk, add_assoc, add_smul, one_smul, mul_smul]
      have hsub := congrArg (fun p : Plane => p - (s.waypoint π j.val +
          (1 + t₂ * c) • s.steps (π j))) heq
      simpa [sub_smul, add_sub_add_left_eq_sub] using hsub
    have ht_eq : t₁ = 1 + t₂ * c := by
      have hcoeff : t₁ - (1 + t₂ * c) = 0 :=
        (smul_eq_zero.mp hdiff).resolve_right (s.nonzero (π j))
      linarith
    have ht₂0 : t₂ = 0 := by
      have hle : t₂ * c ≤ 0 := by linarith [ht₁.2]
      have hge : 0 ≤ t₂ * c := mul_nonneg ht₂.1 hc.le
      exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_right hc.ne'
    have ht₁1 : t₁ = 1 := by rw [ht_eq, ht₂0]; ring
    rw [← hxj, ht₁1, one_smul, s.waypoint_succ π j]
  · rintro rfl
    refine ⟨⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩, ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩⟩
    · dsimp only; rw [s.waypoint_succ_sub π j, one_smul, s.waypoint_succ π j]
    · dsimp only; rw [zero_smul, add_zero, hjoin]

/-- Remark 2.6 (same-direction consecutive steps): if two cyclically consecutive steps point in the
same direction (`s_{π(j + 1)} = c • s_{π(j)}` modulo `n` with `c > 0`), their half-open segments are
disjoint. -/
theorem disjoint_halfOpenStepSeg_of_pos_smul_adj (π : Equiv.Perm (Fin n)) (j : Fin n)
    {c : ℝ} (hc : 0 < c) (hsame : s.steps (π (finRotate n j)) = c • s.steps (π j)) :
    Disjoint (s.halfOpenStepSeg π j) (s.halfOpenStepSeg π (finRotate n j)) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hxj, hxk⟩
  have hmem : x ∈ s.closedStepSeg π j ∩ s.closedStepSeg π (finRotate n j) :=
    ⟨halfOpenSeg_subset_closedSeg _ _ hxj, halfOpenSeg_subset_closedSeg _ _ hxk⟩
  rw [s.closedStepSeg_inter_of_pos_smul_adj π j hc hsame, Set.mem_singleton_iff] at hmem
  subst hmem
  have hne : s.waypoint π j.val ≠ s.waypoint π (j.val + 1) := fun h =>
    s.nonzero (π j) (by rw [← s.waypoint_succ_sub π j, h, sub_self])
  exact right_notMem_halfOpenSeg hne hxj

end StepList

end Rwd
