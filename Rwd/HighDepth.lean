/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Rwd.SmallCases

/-!
# High Tukey-Depth Upper Bounds and Intermediate-Depth Reduction

This file establishes scalable all-`n` upper bounds on `StepList.treatProb` in the high
Tukey-depth regime, completely free of finite-case or depth-by-depth casework:

* **General Closed Tukey Depth (`StepList.HasClosedDepth`)**: unifies `HasClosedHalfPlane`
  (`k = 1`) and `HasClosedDepthTwo` (`k = 2`), with monotonicity, relabeling/`GL₂(ℝ)` invariance,
  and the directional-depth lower bound `card_pos_det2_ge_of_not_hasClosedDepth`.
* **Universal 3-Step Self-Intersection Lemma (`StepList.not_isSimpleWalk_of_isBadTripleOrder`)**:
  for every `n ≥ 4` and every bad triple (either containing an opposite pair or positively spanning
  `ℝ²`), at least `2` of its `6` consecutive orderings force a self-intersection via `det2_plucker`
  or backtracking, completely scale-invariantly.
* **Exact Sharp Origin-Enclosing Triple Lower Bound (`StepList.six_mul_card_badTriples_ge`)**:
  any subset `S ⊆ Fin n` of directional depth `≥ d'` contains at least `|S| d'(d' + 1) / 6` bad
  triples (sharp on regular `(2d' + 1)`-gons).
* **Stopping-Time 3-Block Factorization (`StepList.treatProb_le_of_highDepth`)**: combining an
  elementary `ℕ`-valued hypergeometric tail with `⌊n / 6⌋` disjoint 3-step blocks gives
  `p(s) ≤ 2 n / 2^(⌊d / 6⌋) + exp(-(⌊d / 6⌋ + 1)(⌊d / 6⌋ + 2)⌊n / 6⌋ / (3 n²))`
  for all `n ≥ 6` and `¬ s.HasClosedDepth (d - 1)`.
* **Linear-Depth Exponential Decay (`StepList.treatProb_le_exp_of_linearDepth`)** and
  **Full Confirmation of `MainConjecture` above `30 √(n log n)`**
  (`StepList.treatProb_le_two_div_of_highDepth`), reducing `MainConjecture` to the intermediate
  depth band `3 ≤ d ≤ ⌊30 √(n log n)⌋` (`mainConjecture_iff_intermediate_depth`).
-/

@[expose] public section

namespace Rwd

namespace StepList

/-! ### General closed Tukey depth -/

/-- A step list `s` has *closed Tukey depth at most `k`* if there exist a subset `U ⊆ Fin n` of
size at most `k` and a linear functional `ℓ : ℝ² →ₗ[ℝ] ℝ` such that `ℓ(s_a) > 0` for some `a ∈ U`
and `ℓ(s_j) ≤ 0` for all `j ∉ U`. -/
def HasClosedDepth {n : ℕ} (k : ℕ) (s : StepList n) : Prop :=
  ∃ (U : Finset (Fin n)) (ℓ : Plane →ₗ[ℝ] ℝ),
    U.card ≤ k ∧ (∃ a ∈ U, 0 < ℓ (s.steps a)) ∧ ∀ j : Fin n, j ∉ U → ℓ (s.steps j) ≤ 0

lemma HasClosedDepth.mono {n k₁ k₂ : ℕ} {s : StepList n} (hk : k₁ ≤ k₂)
    (h : s.HasClosedDepth k₁) : s.HasClosedDepth k₂ :=
  let ⟨U, ℓ, hcard, hpos, hle⟩ := h
  ⟨U, ℓ, hcard.trans hk, hpos, hle⟩

lemma not_hasClosedDepth_zero {n : ℕ} (s : StepList n) : ¬ s.HasClosedDepth 0 := by
  rintro ⟨U, _, hcard, ⟨a, ha, _⟩, _⟩
  have h0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  exact Finset.notMem_empty a (h0 ▸ ha)

lemma hasClosedDepth_one_iff {n : ℕ} (s : StepList n) :
    s.HasClosedDepth 1 ↔ s.HasClosedHalfPlane := by
  constructor
  · rintro ⟨U, ℓ, hcard, ⟨a, ha, hpos⟩, hle⟩
    refine ⟨a, ℓ, hpos, fun j hja => hle j fun hjU => hja ?_⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr ⟨a, ha⟩))
    exact (Finset.mem_singleton.mp hjU).trans (Finset.mem_singleton.mp ha).symm
  · rintro ⟨a, ℓ, hpos, hle⟩
    refine ⟨{a}, ℓ, by simp, ⟨a, Finset.mem_singleton_self a, hpos⟩, fun j hj => ?_⟩
    exact hle j (by simpa using hj)

lemma hasClosedDepth_two_iff {n : ℕ} (s : StepList n) :
    s.HasClosedDepth 2 ↔ s.HasClosedDepthTwo := by
  constructor
  · rintro ⟨U, ℓ, hcard, ⟨a, ha, hpos⟩, hle⟩
    have hcard_erase : (U.erase a).card ≤ 1 := by
      have := Finset.card_erase_of_mem ha
      omega
    by_cases hemp : (U.erase a).Nonempty
    · obtain ⟨b, hb⟩ := hemp
      have heq : U.erase a = {b} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
          (le_antisymm hcard_erase (Finset.card_pos.mpr ⟨b, hb⟩))
        rw [hx] at hb ⊢
        rw [Finset.mem_singleton.mp hb]
      refine ⟨a, b, ℓ, hpos, fun j hja hjb => hle j fun hjU => ?_⟩
      have hje : j ∈ U.erase a := Finset.mem_erase.mpr ⟨hja, hjU⟩
      rw [heq, Finset.mem_singleton] at hje
      exact hjb hje
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨a, a, ℓ, hpos, fun j hja _ => hle j fun hjU => ?_⟩
      have hje : j ∈ U.erase a := Finset.mem_erase.mpr ⟨hja, hjU⟩
      rw [hemp] at hje
      exact Finset.notMem_empty j hje
  · rintro ⟨a, b, ℓ, hpos, hle⟩
    refine ⟨{a, b}, ℓ, Finset.card_le_two, ⟨a, by simp, hpos⟩, fun j hj => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hle j hj.1 hj.2

lemma hasClosedDepth_relabel {n : ℕ} (k : ℕ) (s : StepList n) (σ : Equiv.Perm (Fin n)) :
    (s.relabel σ).HasClosedDepth k ↔ s.HasClosedDepth k := by
  constructor
  · rintro ⟨U, ℓ, hcard, ⟨a, ha, hpos⟩, hle⟩
    refine ⟨U.map σ.toEmbedding, ℓ, by simpa using hcard,
      ⟨σ a, Finset.mem_map_equiv.mpr (by simpa using ha), hpos⟩, fun j hj => ?_⟩
    have hnot : σ⁻¹ j ∉ U := fun h => hj (Finset.mem_map_equiv.mpr h)
    simpa [relabel] using hle (σ⁻¹ j) hnot
  · rintro ⟨U, ℓ, hcard, ⟨a, ha, hpos⟩, hle⟩
    refine ⟨U.map σ.symm.toEmbedding, ℓ, by simpa using hcard,
      ⟨σ⁻¹ a, Finset.mem_map_equiv.mpr (by simpa using ha), by simpa [relabel] using hpos⟩,
      fun j hj => ?_⟩
    have hnot : σ j ∉ U := fun h => hj (Finset.mem_map_equiv.mpr (by simpa using h))
    exact hle (σ j) hnot

lemma hasClosedDepth_mapLinear {n : ℕ} (k : ℕ) (s : StepList n) (A : Plane ≃ₗ[ℝ] Plane) :
    (s.mapLinear A).HasClosedDepth k ↔ s.HasClosedDepth k := by
  constructor
  · rintro ⟨U, ℓ, hcard, ⟨a, ha, hpos⟩, hle⟩
    exact ⟨U, ℓ.comp A.toLinearMap, hcard, ⟨a, ha, hpos⟩, hle⟩
  · rintro ⟨U, ℓ, hcard, ⟨a, ha, hpos⟩, hle⟩
    refine ⟨U, ℓ.comp A.symm.toLinearMap, hcard, ⟨a, ha, ?_⟩, fun j hj => ?_⟩
    · simpa [mapLinear] using hpos
    · simpa [mapLinear] using hle j hj

/-- If `s` is non-collinear and has Tukey depth `> k` (`¬ s.HasClosedDepth k`), then every step
`s_i` has at least `k + 1` steps strictly to its left (`det2 s_i s_j > 0`). -/
lemma card_pos_det2_ge_of_not_hasClosedDepth {n k : ℕ} (s : StepList n)
    (hnoncol : ¬ ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0)
    (hdepth : ¬ s.HasClosedDepth k) (i : Fin n) :
    k + 1 ≤ (Finset.univ.filter fun j : Fin n => 0 < det2 (s.steps i) (s.steps j)).card := by
  let ℓ : Plane →ₗ[ℝ] ℝ := det2Linear (s.steps i)
  have hℓ_sum : ∑ j : Fin n, ℓ (s.steps j) = 0 := by
    rw [← map_sum, s.sum_eq_zero, map_zero]
  have hne0 : ∃ m : Fin n, ℓ (s.steps m) ≠ 0 := by
    push Not at hnoncol
    obtain ⟨ia, ib, hab⟩ := hnoncol
    by_contra h
    push Not at h
    obtain ⟨ra, hra⟩ := exists_smul_of_det2_eq_zero (s.nonzero i) (h ia)
    obtain ⟨rb, hrb⟩ := exists_smul_of_det2_eq_zero (s.nonzero i) (h ib)
    apply hab
    rw [hra, hrb, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have hex_pos : ∃ a : Fin n, 0 < ℓ (s.steps a) := by
    by_contra h
    push Not at h
    obtain ⟨m, hm⟩ := hne0
    have hm_neg : ℓ (s.steps m) < 0 := lt_of_le_of_ne (h m) hm
    have hneg_sum : 0 < ∑ j : Fin n, -ℓ (s.steps j) :=
      Finset.sum_pos' (fun j _ => by linarith [h j]) ⟨m, Finset.mem_univ m, by linarith⟩
    rw [Finset.sum_neg_distrib] at hneg_sum
    linarith
  let U : Finset (Fin n) := Finset.univ.filter fun j : Fin n => 0 < ℓ (s.steps j)
  by_contra hlt
  push Not at hlt
  apply hdepth
  obtain ⟨a, ha⟩ := hex_pos
  refine ⟨U, ℓ, Nat.lt_succ_iff.mp hlt, ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, ha⟩,
    fun j hj => ?_⟩
  exact not_lt.mp fun hpos => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)

/-! ### Universal 3-step self-intersection lemma -/

/-- An unordered triple `t ⊆ Fin n` is *bad* for `s` if it either contains two distinct
opposite-direction steps or its three steps positively span `ℝ²`. -/
def IsBadTriple {n : ℕ} (s : StepList n) (t : Finset (Fin n)) : Prop :=
  t.card = 3 ∧
    ((∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ ∃ r : ℝ, 0 < r ∧ s.steps b = (-r) • s.steps a) ∨
      ∃ u ∈ t, ∃ v ∈ t, ∃ w ∈ t,
        0 < det2 (s.steps u) (s.steps v) ∧
        0 < det2 (s.steps v) (s.steps w) ∧
        0 < det2 (s.steps w) (s.steps u))

/-- Geometric criterion for an ordered triple `(a, b, c)` of steps to force a self-intersection
whenever `(a, b, c)` appear consecutively in a walk of length `n ≥ 4`. -/
def IsBadTripleOrder {n : ℕ} (s : StepList n) (a b c : Fin n) : Prop :=
  (∃ r : ℝ, 0 < r ∧ s.steps b = (-r) • s.steps a) ∨
  (∃ r : ℝ, 0 < r ∧ s.steps c = (-r) • s.steps b) ∨
  (0 < det2 (s.steps a) (s.steps c) ∧ 0 < det2 (s.steps c) (s.steps b) ∧
    0 < det2 (s.steps b) (s.steps a) ∧
    det2 (s.steps c) (s.steps b) ≤ det2 (s.steps a) (s.steps c) ∧
    det2 (s.steps b) (s.steps a) ≤ det2 (s.steps a) (s.steps c)) ∨
  (0 < det2 (s.steps c) (s.steps a) ∧ 0 < det2 (s.steps a) (s.steps b) ∧
    0 < det2 (s.steps b) (s.steps c) ∧
    det2 (s.steps a) (s.steps b) ≤ det2 (s.steps c) (s.steps a) ∧
    det2 (s.steps b) (s.steps c) ≤ det2 (s.steps c) (s.steps a))

/-- Helper: if `(1 - lam) • va + vb + mu • vc = 0` with `lam, mu ∈ [0, 1]`, then the closed step
segments at `r` and `r + 2` intersect, contradicting simplicity for `n ≥ 4`. -/
private lemma not_isSimpleWalk_of_three_step_cross {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : r + 2 < n) {lam mu : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (heq : (1 - lam) • s.steps (π ⟨r, by omega⟩) + s.steps (π ⟨r + 1, by omega⟩) +
      mu • s.steps (π ⟨r + 2, hr⟩) = 0) :
    ¬ s.IsSimpleWalk π := by
  intro hsimp
  let j : Fin n := ⟨r, by omega⟩
  let j1 : Fin n := ⟨r + 1, by omega⟩
  let k : Fin n := ⟨r + 2, hr⟩
  have hjk : j < k := show r < r + 2 by omega
  have hinter := (s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp j k hjk
  have hnotadj : k.val ≠ j.val + 1 := by dsimp only [j, k]; omega
  have hnowrap : ¬ (j.val = 0 ∧ k.val + 1 = n) := by dsimp only [j, k]; omega
  simp only [hnotadj, hnowrap, ↓reduceIte] at hinter
  let x : Plane := s.waypoint π j.val + lam • s.steps (π j)
  have hxj : x ∈ s.closedStepSeg π j :=
    ⟨lam, ⟨hlam0, hlam1⟩, by dsimp only [x]; rw [s.waypoint_succ_sub π j]⟩
  have hwk : s.waypoint π k.val = s.waypoint π j.val + s.steps (π j) + s.steps (π j1) := by
    have h1 : s.waypoint π (r + 1) = s.waypoint π r + s.steps (π j) := s.waypoint_succ π j
    have h2 : s.waypoint π (r + 2) = s.waypoint π (r + 1) + s.steps (π j1) := s.waypoint_succ π j1
    change s.waypoint π (r + 2) = s.waypoint π r + s.steps (π j) + s.steps (π j1)
    rw [h2, h1]
  have hxk : x ∈ s.closedStepSeg π k := by
    refine ⟨mu, ⟨hmu0, hmu1⟩, ?_⟩
    dsimp only [x]
    rw [s.waypoint_succ_sub π k, hwk]
    have hpt : lam • s.steps (π j) =
        s.steps (π j) + s.steps (π j1) + mu • s.steps (π k) := by
      ext
      · have hx1 := congrArg Prod.fst heq
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at hx1 ⊢
        linarith
      · have hx2 := congrArg Prod.snd heq
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at hx2 ⊢
        linarith
    rw [hpt]
    abel
  have hmem : x ∈ (∅ : Set Plane) := hinter ▸ ⟨hxj, hxk⟩
  exact hmem

/-- **Universal 3-Step Self-Intersection Lemma**: for `n ≥ 4`, if steps `π(r), π(r+1), π(r+2)`
satisfy `IsBadTripleOrder`, then the walk `π` is not simple. -/
theorem not_isSimpleWalk_of_isBadTripleOrder {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : r + 2 < n)
    (hbad : s.IsBadTripleOrder (π ⟨r, by omega⟩) (π ⟨r + 1, by omega⟩) (π ⟨r + 2, hr⟩)) :
    ¬ s.IsSimpleWalk π := by
  have hrot1 : finRotate n ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ := by
    rcases n with _ | m
    · omega
    · apply Fin.ext
      rw [coe_finRotate]
      split_ifs with hlast
      · have := congrArg Fin.val hlast; simp [Fin.val_last] at this; omega
      · rfl
  have hrot2 : finRotate n ⟨r + 1, by omega⟩ = ⟨r + 2, hr⟩ := by
    rcases n with _ | m
    · omega
    · apply Fin.ext
      rw [coe_finRotate]
      split_ifs with hlast
      · have := congrArg Fin.val hlast; simp [Fin.val_last] at this; omega
      · rfl
  rcases hbad with ⟨c, hc, hopp⟩ | ⟨c, hc, hopp⟩ | hpos | hneg
  · exact s.not_isSimpleWalk_of_opposite_adj π ⟨r, by omega⟩ hc (by rwa [hrot1])
  · exact s.not_isSimpleWalk_of_opposite_adj π ⟨r + 1, by omega⟩ hc (by rwa [hrot2])
  · rcases hpos with ⟨hac, hcb, hba, hcb_le, hba_le⟩
    let va := s.steps (π ⟨r, by omega⟩)
    let vb := s.steps (π ⟨r + 1, by omega⟩)
    let vc := s.steps (π ⟨r + 2, hr⟩)
    let lam : ℝ := 1 - det2 vc vb / det2 va vc
    let mu : ℝ := det2 vb va / det2 va vc
    have hlam0 : 0 ≤ lam := by
      dsimp only [lam]; rw [sub_nonneg, div_le_one hac]; exact hcb_le
    have hlam1 : lam ≤ 1 := by
      dsimp only [lam]; linarith [div_pos hcb hac]
    have hmu0 : 0 ≤ mu := div_nonneg hba.le hac.le
    have hmu1 : mu ≤ 1 := by dsimp only [mu]; rw [div_le_one hac]; exact hba_le
    apply not_isSimpleWalk_of_three_step_cross hn s π r hr hlam0 hlam1 hmu0 hmu1
    have hpl := det2_plucker va vb vc
    have h1 : det2 vb vc = -det2 vc vb := det2_swap vc vb
    have h2 : det2 vc va = -det2 va vc := det2_swap va vc
    have h3 : det2 va vb = -det2 vb va := det2_swap vb va
    have hsum0 : det2 vc vb • va + det2 va vc • vb + det2 vb va • vc = 0 := by
      rw [h1, h2, h3] at hpl
      ext
      · have hx := congrArg Prod.fst hpl
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at hx ⊢
        linarith
      · have hy := congrArg Prod.snd hpl
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at hy ⊢
        linarith
    have hdiv := congrArg (fun p : Plane => (det2 va vc)⁻¹ • p) hsum0
    simp only [smul_add, smul_smul, smul_zero] at hdiv
    have hc1 : (det2 va vc)⁻¹ * det2 vc vb = 1 - lam := by
      dsimp only [lam]; field_simp [hac.ne']; ring
    have hc2 : (det2 va vc)⁻¹ * det2 va vc = 1 := inv_mul_cancel₀ hac.ne'
    have hc3 : (det2 va vc)⁻¹ * det2 vb va = mu := by
      dsimp only [mu]; field_simp [hac.ne']
    rw [hc1, hc2, hc3, one_smul] at hdiv
    exact hdiv
  · rcases hneg with ⟨hca, hab, hbc, hab_le, hbc_le⟩
    let va := s.steps (π ⟨r, by omega⟩)
    let vb := s.steps (π ⟨r + 1, by omega⟩)
    let vc := s.steps (π ⟨r + 2, hr⟩)
    let lam : ℝ := 1 - det2 vb vc / det2 vc va
    let mu : ℝ := det2 va vb / det2 vc va
    have hlam0 : 0 ≤ lam := by
      dsimp only [lam]; rw [sub_nonneg, div_le_one hca]; exact hbc_le
    have hlam1 : lam ≤ 1 := by
      dsimp only [lam]; linarith [div_pos hbc hca]
    have hmu0 : 0 ≤ mu := div_nonneg hab.le hca.le
    have hmu1 : mu ≤ 1 := by dsimp only [mu]; rw [div_le_one hca]; exact hab_le
    apply not_isSimpleWalk_of_three_step_cross hn s π r hr hlam0 hlam1 hmu0 hmu1
    have hpl := det2_plucker va vb vc
    have hdiv := congrArg (fun p : Plane => (det2 vc va)⁻¹ • p) hpl
    simp only [smul_add, smul_smul, smul_zero] at hdiv
    have hc1 : (det2 vc va)⁻¹ * det2 vb vc = 1 - lam := by
      dsimp only [lam]; field_simp [hca.ne']; ring
    have hc2 : (det2 vc va)⁻¹ * det2 vc va = 1 := inv_mul_cancel₀ hca.ne'
    have hc3 : (det2 vc va)⁻¹ * det2 va vb = mu := by
      dsimp only [mu]; field_simp [hca.ne']
    rw [hc1, hc2, hc3, one_smul] at hdiv
    exact hdiv

/-- Every bad triple `t` has at least two distinct ordered triples `(a, b, c)` of distinct elements
of `t` that satisfy `IsBadTripleOrder`. -/
private lemma exists_two_badTripleOrders_of_isBadTriple {n : ℕ} (s : StepList n)
    {t : Finset (Fin n)} (ht : s.IsBadTriple t) :
    ∃ p₁ p₂ : Fin n × Fin n × Fin n, p₁ ≠ p₂ ∧
      ({p₁.1, p₁.2.1, p₁.2.2} : Finset (Fin n)) = t ∧
      ({p₂.1, p₂.2.1, p₂.2.2} : Finset (Fin n)) = t ∧
      p₁.1 ≠ p₁.2.1 ∧ p₁.1 ≠ p₁.2.2 ∧ p₁.2.1 ≠ p₁.2.2 ∧
      p₂.1 ≠ p₂.2.1 ∧ p₂.1 ≠ p₂.2.2 ∧ p₂.2.1 ≠ p₂.2.2 ∧
      s.IsBadTripleOrder p₁.1 p₁.2.1 p₁.2.2 ∧
      s.IsBadTripleOrder p₂.1 p₂.2.1 p₂.2.2 := by
  rcases ht with ⟨hcard, ⟨a, ha, b, hb, hab, r, hr, hopp⟩ | ⟨u, hu, v, hv, w, hw, huv, hvw, hwu⟩⟩
  · have hpair_sub : ({a, b} : Finset (Fin n)) ⊆ t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hrem : (t \ {a, b}).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hpair_sub, hcard, Finset.card_pair hab]
      omega
    obtain ⟨c, hc⟩ := hrem
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rcases hc with ⟨hct, hca, hcb⟩
    have hca' : c ≠ a := hca
    have hcb' : c ≠ b := hcb
    have hteq : ({a, b, c} : Finset (Fin n)) = t := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [hcb'.symm]
        · simp [hab, hca'.symm]
    have hteq2 : ({c, a, b} : Finset (Fin n)) = t := by
      rw [← hteq]; ext x; simp [or_comm, or_left_comm]
    refine ⟨(a, b, c), (c, a, b), fun h => hca' (congrArg Prod.fst h).symm, hteq, hteq2,
      hab, hca'.symm, hcb'.symm, hca', hcb', hab,
      Or.inl ⟨r, hr, hopp⟩, Or.inr (Or.inl ⟨r, hr, hopp⟩)⟩
  · have huv_ne : u ≠ v := fun h => by rw [h, det2_self] at huv; linarith
    have hvw_ne : v ≠ w := fun h => by rw [h, det2_self] at hvw; linarith
    have hwu_ne : w ≠ u := fun h => by rw [h, det2_self] at hwu; linarith
    have htri : ∀ x y z : Fin n, x ∈ t → y ∈ t → z ∈ t →
        0 < det2 (s.steps x) (s.steps y) →
        0 < det2 (s.steps y) (s.steps z) →
        0 < det2 (s.steps z) (s.steps x) →
        det2 (s.steps y) (s.steps z) ≤ det2 (s.steps x) (s.steps y) →
        det2 (s.steps z) (s.steps x) ≤ det2 (s.steps x) (s.steps y) →
        ∃ p₁ p₂ : Fin n × Fin n × Fin n, p₁ ≠ p₂ ∧
          ({p₁.1, p₁.2.1, p₁.2.2} : Finset (Fin n)) = t ∧
          ({p₂.1, p₂.2.1, p₂.2.2} : Finset (Fin n)) = t ∧
          p₁.1 ≠ p₁.2.1 ∧ p₁.1 ≠ p₁.2.2 ∧ p₁.2.1 ≠ p₁.2.2 ∧
          p₂.1 ≠ p₂.2.1 ∧ p₂.1 ≠ p₂.2.2 ∧ p₂.2.1 ≠ p₂.2.2 ∧
          s.IsBadTripleOrder p₁.1 p₁.2.1 p₁.2.2 ∧
          s.IsBadTripleOrder p₂.1 p₂.2.1 p₂.2.2 := by
      intro x y z hx hy hz hxy hyz hzx hyz_le hzx_le
      have hxy_ne : x ≠ y := fun h => by rw [h, det2_self] at hxy; linarith
      have hyz_ne : y ≠ z := fun h => by rw [h, det2_self] at hyz; linarith
      have hzx_ne : z ≠ x := fun h => by rw [h, det2_self] at hzx; linarith
      have hteq1 : ({x, z, y} : Finset (Fin n)) = t := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        · rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · simp [hyz_ne.symm]
          · simp [hzx_ne.symm, hxy_ne]
      have hteq2 : ({y, z, x} : Finset (Fin n)) = t := by
        rw [← hteq1]; ext q; simp [or_comm, or_left_comm]
      refine ⟨(x, z, y), (y, z, x), fun h => hxy_ne (congrArg Prod.fst h), hteq1, hteq2,
        hzx_ne.symm, hxy_ne, hyz_ne.symm, hyz_ne, hxy_ne.symm, hzx_ne,
        Or.inr (Or.inr (Or.inl ⟨hxy, hyz, hzx, hyz_le, hzx_le⟩)),
        Or.inr (Or.inr (Or.inr ⟨hxy, hyz, hzx, hyz_le, hzx_le⟩))⟩
    by_cases h1 : det2 (s.steps v) (s.steps w) ≤ det2 (s.steps u) (s.steps v) ∧
        det2 (s.steps w) (s.steps u) ≤ det2 (s.steps u) (s.steps v)
    · exact htri u v w hu hv hw huv hvw hwu h1.1 h1.2
    · by_cases h2 : det2 (s.steps w) (s.steps u) ≤ det2 (s.steps v) (s.steps w) ∧
          det2 (s.steps u) (s.steps v) ≤ det2 (s.steps v) (s.steps w)
      · exact htri v w u hv hw hu hvw hwu huv h2.1 h2.2
      · push Not at h1 h2
        rcases le_total (det2 (s.steps u) (s.steps v)) (det2 (s.steps v) (s.steps w)) with h | h
        · have h3b : det2 (s.steps v) (s.steps w) ≤ det2 (s.steps w) (s.steps u) :=
            not_lt.mp fun hc => not_lt.mpr h (h2 hc.le)
          exact htri w u v hw hu hv hwu huv hvw (h.trans h3b) h3b
        · have h3a : det2 (s.steps u) (s.steps v) < det2 (s.steps w) (s.steps u) := h1 h
          exact htri w u v hw hu hv hwu huv hvw h3a.le (h.trans h3a.le)

/-- The finite set of ordered triples of pairwise distinct elements of `S`. -/
private def distTriples {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
  (S ×ˢ (S ×ˢ S)).filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

private lemma card_distTriples {n : ℕ} (S : Finset (Fin n)) :
    (distTriples S).card = S.card * (S.card - 1) * (S.card - 2) := by
  have hrew : distTriples S =
      S.biUnion fun a => (S.erase a).biUnion fun b =>
        ((S.erase a).erase b).image fun c => (a, b, c) := by
    ext ⟨a, b, c⟩
    simp only [distTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
      exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hac.symm, hc⟩, rfl, rfl, rfl⟩
    · rintro ⟨a', ha', b', ⟨hba', hb'⟩, c', ⟨hcb', hca', hc'⟩, rfl, rfl, rfl⟩
      exact ⟨⟨ha', hb', hc'⟩, hba'.symm, hca'.symm, hcb'.symm⟩
  rw [hrew, Finset.card_biUnion]
  · calc
      ∑ a ∈ S, ((S.erase a).biUnion fun b => ((S.erase a).erase b).image fun c => (a, b, c)).card
          = ∑ a ∈ S, ((S.card - 1) * (S.card - 2)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.card_biUnion]
        · calc
            ∑ b ∈ S.erase a, (((S.erase a).erase b).image fun c => (a, b, c)).card
                = ∑ _b ∈ S.erase a, (S.card - 2) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
                Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
              omega
            _ = (S.erase a).card * (S.card - 2) := by
              rw [Finset.sum_const, smul_eq_mul]
            _ = (S.card - 1) * (S.card - 2) := by rw [Finset.card_erase_of_mem ha]
        · intro b₁ _ b₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      _ = S.card * ((S.card - 1) * (S.card - 2)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = S.card * (S.card - 1) * (S.card - 2) := by ring
  · intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1'
    obtain ⟨_, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2'
    exact hne (Prod.mk.inj heq).1.symm

open Classical in
/-- Every bad triple in `S` contributes at least `2` bad ordered triples in `distTriples S`. -/
private lemma two_mul_card_badTriples_le_badOrders {n : ℕ} (s : StepList n) (S : Finset (Fin n)) :
    2 * ((S.powersetCard 3).filter s.IsBadTriple).card ≤
      ((distTriples S).filter fun p => s.IsBadTripleOrder p.1 p.2.1 p.2.2).card := by
  let badT := (S.powersetCard 3).filter s.IsBadTriple
  let badO := (distTriples S).filter fun p => s.IsBadTripleOrder p.1 p.2.1 p.2.2
  have hfib : ∀ t ∈ badT,
      2 ≤ (badO.filter fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = t).card := by
    intro t ht
    have htS : t ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
    obtain ⟨p₁, p₂, hne, ht1, ht2, h1a, h1b, h1c, h2a, h2b, h2c, ho1, ho2⟩ :=
      exists_two_badTripleOrders_of_isBadTriple s (Finset.mem_filter.mp ht).2
    have hp1 : p₁ ∈ badO.filter fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = t := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ho1⟩, ht1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htS (ht1 ▸ by simp),
        Finset.mem_product.mpr ⟨htS (ht1 ▸ by simp), htS (ht1 ▸ by simp)⟩⟩, h1a, h1b, h1c⟩
    have hp2 : p₂ ∈ badO.filter fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = t := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ho2⟩, ht2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htS (ht2 ▸ by simp),
        Finset.mem_product.mpr ⟨htS (ht2 ▸ by simp), htS (ht2 ▸ by simp)⟩⟩, h2a, h2b, h2c⟩
    have hsub : ({p₁, p₂} : Finset _) ⊆
        badO.filter fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc
      2 = ({p₁, p₂} : Finset _).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  calc
    2 * badT.card = ∑ _t ∈ badT, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ badT, (badO.filter fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = t).card :=
      Finset.sum_le_sum hfib
    _ = (badT.biUnion fun t => badO.filter fun p =>
          ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = t).card := by
      rw [Finset.card_biUnion]
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    _ ≤ badO.card := Finset.card_le_card (by
      intro p hp
      obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp').1)

/-! ### Exact sharp origin-enclosing triple lower bound -/

/-- On the open half-plane `L = {j ∈ S : det2 s_i s_j > 0}`, the relation `det2 s_a s_b > 0`
is transitive. -/
private lemma det2_pos_trans_on_halfPlane {n : ℕ} (s : StepList n) {i a b c : Fin n}
    (ha : 0 < det2 (s.steps i) (s.steps a)) (hb : 0 < det2 (s.steps i) (s.steps b))
    (hc : 0 < det2 (s.steps i) (s.steps c))
    (hab : 0 < det2 (s.steps a) (s.steps b)) (hbc : 0 < det2 (s.steps b) (s.steps c)) :
    0 < det2 (s.steps a) (s.steps c) := by
  have hg := det2_grassmann (s.steps i) (s.steps a) (s.steps b) (s.steps c)
  have hprod : 0 < det2 (s.steps i) (s.steps b) * det2 (s.steps a) (s.steps c) := by
    have h1 : 0 < det2 (s.steps i) (s.steps a) * det2 (s.steps b) (s.steps c) := mul_pos ha hbc
    have h2 : 0 < det2 (s.steps i) (s.steps c) * det2 (s.steps a) (s.steps b) := mul_pos hc hab
    linarith
  exact pos_of_mul_pos_right hprod hb.le

/-- Any nonempty subset `A` of the open half-plane `L` has a maximal element under
`det2 s_a s_b > 0`. -/
private lemma exists_maximal_on_halfPlane {n : ℕ} (s : StepList n) {i : Fin n}
    {A : Finset (Fin n)} (hA : ∀ x ∈ A, 0 < det2 (s.steps i) (s.steps x)) (hne : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, ¬ (0 < det2 (s.steps m) (s.steps x)) := by
  induction A using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a A' ha ih =>
    by_cases hA' : A'.Nonempty
    · obtain ⟨m, hmA', hm_max⟩ := ih (fun x hx => hA x (Finset.mem_insert_of_mem hx)) hA'
      by_cases hma : 0 < det2 (s.steps m) (s.steps a)
      · refine ⟨a, Finset.mem_insert_self a A', fun x hx hax => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [det2_self] at hax; linarith
        · exact hm_max x hx' (det2_pos_trans_on_halfPlane s
            (hA m (Finset.mem_insert_of_mem hmA'))
            (hA a (Finset.mem_insert_self a A'))
            (hA x (Finset.mem_insert_of_mem hx')) hma hax)
      · refine ⟨m, Finset.mem_insert_of_mem hmA', fun x hx hmx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hma hmx
        · exact hm_max x hx' hmx
    · rw [Finset.not_nonempty_iff_eq_empty] at hA'
      subst hA'
      refine ⟨a, Finset.mem_singleton_self a, fun x hx hax => ?_⟩
      rw [Finset.mem_singleton.mp hx, det2_self] at hax
      linarith

/-- Peeling `k` maximal elements from `L` yields a `k`-subset `P ⊆ L` whose total out-degree
inside `L` satisfies `2 * ∑ j ∈ P, |out_L(j)| ≤ k * (k - 1)`. -/
private lemma exists_subset_sum_out_le {n : ℕ} (s : StepList n) {i : Fin n}
    {L : Finset (Fin n)} (hL : ∀ x ∈ L, 0 < det2 (s.steps i) (s.steps x))
    (k : ℕ) (hk : k ≤ L.card) :
    ∃ P ⊆ L, P.card = k ∧
      2 * (∑ j ∈ P, (L.filter fun x => 0 < det2 (s.steps j) (s.steps x)).card) ≤ k * (k - 1) := by
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset L, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨P, hPL, hPcard, hPsum⟩ := ih (Nat.le_of_succ_le hk)
    have hrem : (L \ P).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hPL, hPcard]
      omega
    obtain ⟨m, hm, hm_max⟩ := exists_maximal_on_halfPlane s
      (fun x hx => hL x (Finset.mem_sdiff.mp hx).1) hrem
    have hmL : m ∈ L := (Finset.mem_sdiff.mp hm).1
    have hmP : m ∉ P := (Finset.mem_sdiff.mp hm).2
    have hm_out : (L.filter fun x => 0 < det2 (s.steps m) (s.steps x)) ⊆ P := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_contra hxP
      exact hm_max x (Finset.mem_sdiff.mpr ⟨hx.1, hxP⟩) hx.2
    have hm_card : (L.filter fun x => 0 < det2 (s.steps m) (s.steps x)).card ≤ k := by
      calc _ ≤ P.card := Finset.card_le_card hm_out
        _ = k := hPcard
    refine ⟨insert m P, Finset.insert_subset hmL hPL,
      by rw [Finset.card_insert_of_notMem hmP, hPcard], ?_⟩
    rw [Finset.sum_insert hmP]
    have halg : 2 * k + k * (k - 1) = (k + 1) * k := by
      cases k with
      | zero => simp
      | succ t => simp; ring
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub]
    omega

/-- **Exact Sharp Origin-Enclosing Triple Lower Bound**: if every `i ∈ S` has at least `d'`
elements `j ∈ S` strictly to its left (`det2 s_i s_j > 0`), then `S` contains at least
`|S| * d' * (d' + 1) / 6` bad triples. -/
theorem six_mul_card_badTriples_ge {n : ℕ} (s : StepList n) (S : Finset (Fin n)) (d' : ℕ)
    (hdepth : ∀ i ∈ S, d' ≤ (S.filter fun j => 0 < det2 (s.steps i) (s.steps j)).card) :
    S.card * (d' * (d' + 1)) ≤
      6 * Nat.card {t : Finset (Fin n) // t ∈ S.powersetCard 3 ∧ s.IsBadTriple t} := by
  classical
  let badT := (S.powersetCard 3).filter s.IsBadTriple
  have hbadT_card : Nat.card {t : Finset (Fin n) // t ∈ S.powersetCard 3 ∧ s.IsBadTriple t} =
      badT.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext t; simp [badT]
  rw [hbadT_card]
  have hper_i : ∀ i ∈ S, d' * (d' + 1) ≤ 2 * (badT.filter fun t => i ∈ t).card := by
    intro i hi
    let L : Finset (Fin n) := S.filter fun j => 0 < det2 (s.steps i) (s.steps j)
    have hLS : L ⊆ S := Finset.filter_subset _ S
    have hdL : d' ≤ L.card := hdepth i hi
    obtain ⟨P, hPL, hPcard, hPsum⟩ := exists_subset_sum_out_le s
      (fun x hx => (Finset.mem_filter.mp hx).2) d' hdL
    let outL : Fin n → Finset (Fin n) := fun j => L.filter fun x => 0 < det2 (s.steps j) (s.steps x)
    let outSL : Fin n → Finset (Fin n) := fun j =>
      (S \ L).filter fun x => 0 < det2 (s.steps j) (s.steps x)
    have hsplit : ∀ j ∈ P, d' ≤ (outL j).card + (outSL j).card := by
      intro j hj
      have hjS : j ∈ S := hLS (hPL hj)
      have hdisj : Disjoint (outL j) (outSL j) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
      have hunion : outL j ∪ outSL j = S.filter fun x => 0 < det2 (s.steps j) (s.steps x) := by
        ext x
        simp only [outL, outSL, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hxL, hdet⟩ | ⟨⟨hxS, _⟩, hdet⟩)
          · exact ⟨hLS hxL, hdet⟩
          · exact ⟨hxS, hdet⟩
        · rintro ⟨hxS, hdet⟩
          by_cases hxL : x ∈ L
          · exact Or.inl ⟨hxL, hdet⟩
          · exact Or.inr ⟨⟨hxS, hxL⟩, hdet⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact hdepth j hjS
    have hsum_outSL : d' * (d' + 1) ≤ 2 * ∑ j ∈ P, (outSL j).card := by
      have h1 : d' * d' ≤ ∑ j ∈ P, (outL j).card + ∑ j ∈ P, (outSL j).card := by
        rw [← Finset.sum_add_distrib]
        calc
          d' * d' = ∑ _j ∈ P, d' := by rw [Finset.sum_const, hPcard, smul_eq_mul]
          _ ≤ ∑ j ∈ P, ((outL j).card + (outSL j).card) := Finset.sum_le_sum hsplit
      have h2 : d' * (d' + 1) + d' * (d' - 1) = 2 * (d' * d') := by
        cases d' with
        | zero => simp
        | succ k => simp; ring
      dsimp only [outL, L] at h1
      omega
    -- Map each pair `⟨j, x⟩ ∈ P.sigma outSL` injectively to `{i, j, x} ∈ badT.filter (i ∈ ·)`.
    let f : (j : Fin n) × Fin n → Finset (Fin n) := fun p => {i, p.1, p.2}
    have hf_mem : ∀ p ∈ P.sigma outSL, f p ∈ badT.filter fun t => i ∈ t := by
      rintro ⟨j, x⟩ hp
      rw [Finset.mem_sigma] at hp
      rcases hp with ⟨hjP, hxSL⟩
      have hjL : j ∈ L := hPL hjP
      have hjS : j ∈ S := hLS hjL
      have hij_det : 0 < det2 (s.steps i) (s.steps j) := (Finset.mem_filter.mp hjL).2
      have hxS : x ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxSL).1).1
      have hxnotL : x ∉ L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxSL).1).2
      have hjx_det : 0 < det2 (s.steps j) (s.steps x) := (Finset.mem_filter.mp hxSL).2
      have hix_le : det2 (s.steps i) (s.steps x) ≤ 0 :=
        not_lt.mp fun hlt => hxnotL (Finset.mem_filter.mpr ⟨hxS, hlt⟩)
      have hij_ne : i ≠ j := fun h => by rw [h, det2_self] at hij_det; linarith
      have hjx_ne : j ≠ x := fun h => by rw [h, det2_self] at hjx_det; linarith
      have hix_ne : i ≠ x := by
        intro h
        subst h
        rw [det2_swap] at hjx_det
        linarith
      have hcard3 : (f ⟨j, x⟩).card = 3 := by
        dsimp only [f]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hjx_ne]
        · simp [hij_ne, hix_ne]
      have hsubS : f ⟨j, x⟩ ⊆ S := by
        intro q hq
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      have hbad : s.IsBadTriple (f ⟨j, x⟩) := by
        refine ⟨hcard3, ?_⟩
        rcases lt_or_eq_of_le hix_le with hlt | heq
        · right
          refine ⟨i, by simp [f], j, by simp [f], x, by simp [f], hij_det, hjx_det, ?_⟩
          rw [det2_swap]; linarith
        · left
          obtain ⟨r, hr⟩ := exists_smul_of_det2_eq_zero (s.nonzero i) heq
          have hr_neg : r < 0 := by
            have hdet : det2 (s.steps j) (s.steps x) = -r * det2 (s.steps i) (s.steps j) := by
              rw [hr, det2_smul_right, det2_swap]; ring
            nlinarith
          refine ⟨i, by simp [f], x, by simp [f], hix_ne, -r, neg_pos.mpr hr_neg, ?_⟩
          rw [neg_neg]; exact hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsubS, hcard3⟩, hbad⟩, by simp [f]⟩
    have hf_inj : Set.InjOn f (P.sigma outSL : Set ((j : Fin n) × Fin n)) := by
      rintro ⟨j₁, x₁⟩ hp1 ⟨j₂, x₂⟩ hp2 hfeq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp1 hp2
      have hiL : i ∉ L := fun h => by
        have := (Finset.mem_filter.mp h).2; rw [det2_self] at this; linarith
      have hj1L : j₁ ∈ L := hPL hp1.1
      have hj2L : j₂ ∈ L := hPL hp2.1
      have hx1L : x₁ ∉ L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1.2).1).2
      have hx2L : x₂ ∉ L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2.2).1).2
      have hj1_in : j₁ ∈ f ⟨j₂, x₂⟩ := hfeq ▸ (by simp [f])
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hj1_in
      have hjeq : j₁ = j₂ := by
        rcases hj1_in with rfl | rfl | rfl
        · exact absurd hj1L hiL
        · rfl
        · exact absurd hj1L hx2L
      subst hjeq
      have hx1_in : x₁ ∈ f ⟨j₁, x₂⟩ := hfeq ▸ (by simp [f])
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx1_in
      have hij1_det : 0 < det2 (s.steps i) (s.steps j₁) := (Finset.mem_filter.mp hj1L).2
      have hj1x1_det : 0 < det2 (s.steps j₁) (s.steps x₁) := (Finset.mem_filter.mp hp1.2).2
      have hx1_ne_i : x₁ ≠ i := fun h => by
        subst h; rw [det2_swap] at hj1x1_det; linarith
      have hxeq : x₁ = x₂ := by
        rcases hx1_in with rfl | rfl | rfl
        · exact absurd rfl hx1_ne_i
        · exact absurd hj1L hx1L
        · rfl
      subst hxeq
      rfl
    have hcard_sigma : (∑ j ∈ P, (outSL j).card) ≤ (badT.filter fun t => i ∈ t).card := by
      calc
        ∑ j ∈ P, (outSL j).card = (P.sigma outSL).card := (Finset.card_sigma P outSL).symm
        _ = ((P.sigma outSL).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (badT.filter fun t => i ∈ t).card :=
          Finset.card_le_card fun t ht => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
            exact hf_mem p hp
    omega
  have hdouble : ∑ i ∈ S, (badT.filter fun t => i ∈ t).card = 3 * badT.card := by
    calc
      ∑ i ∈ S, (badT.filter fun t => i ∈ t).card
          = ∑ i ∈ S, ∑ t ∈ badT, if i ∈ t then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]
      _ = ∑ t ∈ badT, ∑ i ∈ S, if i ∈ t then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ badT, 3 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_sub : t ⊆ S := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
        have ht_card : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
        rw [← Finset.card_filter]
        have hfilt : S.filter (fun i => i ∈ t) = t := by
          ext i
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => ht_sub h
        rw [hfilt, ht_card]
      _ = 3 * badT.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    S.card * (d' * (d' + 1)) = ∑ _i ∈ S, d' * (d' + 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ S, 2 * (badT.filter fun t => i ∈ t).card := Finset.sum_le_sum hper_i
    _ = 2 * ∑ i ∈ S, (badT.filter fun t => i ∈ t).card := (Finset.mul_sum _ _ _).symm
    _ = 6 * badT.card := by rw [hdouble]; ring

/-! ### Elementary `ℕ`-valued hypergeometric lower tail -/

/-- Exact `ℕ` hypergeometric lower tail: for `d ≤ n`, `m ≤ n`, `n ≤ 2 * m`,
`2 ^ (d / 6) * ∑_{j ≤ d / 6} C(d, j) C(n - d, m - j) ≤ 2 * C(n, m)`. -/
private lemma hypergeom_tail_nat {n d m : ℕ} (hd : d ≤ n) (hm : m ≤ n) (h2m : n ≤ 2 * m) :
    2 ^ (d / 6) *
      (∑ j ∈ Finset.range (d / 6 + 1), Nat.choose d j * Nat.choose (n - d) (m - j)) ≤
      2 * Nat.choose n m := by
  let a : ℕ → ℕ := fun j => Nat.choose d j * Nat.choose (n - d) (m - j)
  have ht_le_m : d / 3 ≤ m := by omega
  have hstep : ∀ k : ℕ, k + 1 ≤ d / 3 → 2 * a k ≤ a (k + 1) := by
    intro k hk
    by_cases hlt : m - (k + 1) < n - d
    · have hk1_le_d : k + 1 ≤ d := by omega
      have hk1_le_m : k + 1 ≤ m := by omega
      have hmk_eq : m - k = (m - (k + 1)) + 1 := by omega
      have h1 : d.choose (k + 1) * (k + 1) = d.choose k * (d - k) :=
        Nat.choose_succ_right_eq d k
      have h2 : (n - d).choose (m - k) * (m - k) =
          (n - d).choose (m - (k + 1)) * (n - d - (m - (k + 1))) := by
        rw [hmk_eq]
        exact Nat.choose_succ_right_eq (n - d) (m - (k + 1))
      have hid : a k * ((d - k) * (m - k)) =
          a (k + 1) * ((k + 1) * (n - d - (m - (k + 1)))) := by
        dsimp only [a]
        calc
          d.choose k * (n - d).choose (m - k) * ((d - k) * (m - k))
              = (d.choose k * (d - k)) * ((n - d).choose (m - k) * (m - k)) := by ring
          _ = (d.choose (k + 1) * (k + 1)) *
                ((n - d).choose (m - (k + 1)) * (n - d - (m - (k + 1)))) := by rw [← h1, h2]
          _ = d.choose (k + 1) * (n - d).choose (m - (k + 1)) *
                ((k + 1) * (n - d - (m - (k + 1)))) := by ring
      have hc1 : 2 * (k + 1) ≤ d - k := by omega
      have hc2 : n - d - (m - (k + 1)) ≤ m - k := by omega
      have hfac_le : 2 * ((k + 1) * (n - d - (m - (k + 1)))) ≤ (d - k) * (m - k) := by
        calc
          2 * ((k + 1) * (n - d - (m - (k + 1))))
              = (2 * (k + 1)) * (n - d - (m - (k + 1))) := by ring
          _ ≤ (d - k) * (m - k) := Nat.mul_le_mul hc1 hc2
      have hpos : 0 < (k + 1) * (n - d - (m - (k + 1))) := by
        apply Nat.mul_pos (Nat.succ_pos k)
        omega
      have hmul : 2 * a k * ((k + 1) * (n - d - (m - (k + 1)))) ≤
          a (k + 1) * ((k + 1) * (n - d - (m - (k + 1)))) := by
        calc
          2 * a k * ((k + 1) * (n - d - (m - (k + 1))))
              = a k * (2 * ((k + 1) * (n - d - (m - (k + 1))))) := by ring
          _ ≤ a k * ((d - k) * (m - k)) := Nat.mul_le_mul_left (a k) hfac_le
          _ = a (k + 1) * ((k + 1) * (n - d - (m - (k + 1)))) := hid
      exact Nat.le_of_mul_le_mul_right hmul hpos
    · have hgt : n - d < m - k := by omega
      have hzero : a k = 0 := by
        dsimp only [a]
        rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
      rw [hzero, mul_zero]
      exact Nat.zero_le _
  have hsum_le : ∀ u : ℕ, u ≤ d / 3 → (∑ j ∈ Finset.range (u + 1), a j) ≤ 2 * a u := by
    intro u
    induction u with
    | zero =>
      intro _; simp; omega
    | succ u ih =>
      intro hu
      rw [Finset.sum_range_succ]
      have h1 := ih (Nat.le_of_succ_le hu)
      have h2 := hstep u hu
      omega
  have hpow_le : ∀ r : ℕ, d / 6 + r ≤ d / 3 → 2 ^ r * a (d / 6) ≤ a (d / 6 + r) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (Nat.le_of_succ_le hr)
      have h2 := hstep (d / 6 + r) (by omega)
      calc
        2 ^ (r + 1) * a (d / 6) = 2 * (2 ^ r * a (d / 6)) := by ring
        _ ≤ 2 * a (d / 6 + r) := Nat.mul_le_mul_left 2 h1
        _ ≤ a (d / 6 + (r + 1)) := by simpa [Nat.add_assoc] using h2
  have hterm_le : a (d / 3) ≤ Nat.choose n m := by
    have hvand : Nat.choose n m =
        ∑ p ∈ Finset.antidiagonal m, Nat.choose d p.1 * Nat.choose (n - d) p.2 := by
      have h := Nat.add_choose_eq d (n - d) m
      rwa [Nat.add_sub_of_le hd] at h
    rw [hvand]
    have hmem : (d / 3, m - d / 3) ∈ Finset.antidiagonal m := by
      rw [Finset.mem_antidiagonal]
      omega
    exact Finset.single_le_sum
      (f := fun p : ℕ × ℕ => Nat.choose d p.1 * Nat.choose (n - d) p.2)
      (fun _ _ => Nat.zero_le _) hmem
  have hq_le_t : d / 6 ≤ d / 3 := by omega
  have hq_add : d / 6 + d / 6 ≤ d / 3 := by omega
  have h2q : 2 ^ (d / 6) * a (d / 6) ≤ a (d / 3) := by
    calc
      2 ^ (d / 6) * a (d / 6) ≤ a (d / 6 + d / 6) := hpow_le (d / 6) hq_add
      _ ≤ a (d / 3) := by
        have : ∀ r : ℕ, d / 6 + d / 6 + r ≤ d / 3 → a (d / 6 + d / 6) ≤ a (d / 6 + d / 6 + r) := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ih =>
            intro hr
            have h1 := ih (by omega)
            have h2 := hstep (d / 6 + d / 6 + r) (by omega)
            have : a (d / 6 + d / 6 + r) ≤ a (d / 6 + d / 6 + (r + 1)) := by
              have hle : a (d / 6 + d / 6 + r) ≤ 2 * a (d / 6 + d / 6 + r) := by omega
              exact hle.trans (by simpa [Nat.add_assoc] using h2)
            exact h1.trans this
        have h := this (d / 3 - (d / 6 + d / 6)) (by omega)
        rwa [Nat.add_sub_of_le hq_add] at h
  calc
    2 ^ (d / 6) * (∑ j ∈ Finset.range (d / 6 + 1), a j)
        ≤ 2 ^ (d / 6) * (2 * a (d / 6)) := Nat.mul_le_mul_left _ (hsum_le (d / 6) hq_le_t)
    _ = 2 * (2 ^ (d / 6) * a (d / 6)) := by ring
    _ ≤ 2 * a (d / 3) := Nat.mul_le_mul_left 2 h2q
    _ ≤ 2 * Nat.choose n m := Nat.mul_le_mul_left 2 hterm_le

/-- Subset form of the hypergeometric lower tail: for any `H : Finset (Fin n)` with `d ≤ H.card`,
`m ≤ n`, and `n ≤ 2 * m`, at most `2 * C(n, m) / 2^(d / 6)` of the `m`-subsets of `Fin n` meet `H`
in at most `d / 6` elements. -/
private lemma card_small_inter_powersetCard_le {n d m : ℕ} (H : Finset (Fin n))
    (hd : d ≤ H.card) (hm : m ≤ n) (h2m : n ≤ 2 * m) :
    2 ^ (d / 6) *
      (((Finset.univ : Finset (Fin n)).powersetCard m).filter
        fun S => (S ∩ H).card ≤ d / 6).card ≤
      2 * Nat.choose n m := by
  classical
  obtain ⟨H', hH'sub, hH'card⟩ := Finset.exists_subset_card_eq hd
  have hd_le_n : d ≤ n := by
    calc d = H'.card := hH'card.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ H'
      _ = n := Fintype.card_fin n
  have hsub_filter :
      (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S => (S ∩ H).card ≤ d / 6) ⊆
      (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S => (S ∩ H').card ≤ d / 6) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨hS.1, le_trans ?_ hS.2⟩
    exact Finset.card_le_card (Finset.inter_subset_inter_left hH'sub)
  have hpart :
      (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S => (S ∩ H').card ≤ d / 6) =
      (Finset.range (d / 6 + 1)).biUnion fun j =>
        ((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S => (S ∩ H').card = j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hS, hle⟩; exact ⟨(S ∩ H').card, hle, hS, rfl⟩
    · rintro ⟨j, hj, hS, heq⟩; exact ⟨hS, heq ▸ hj⟩
  have hcard_j : ∀ j ∈ Finset.range (d / 6 + 1),
      (((Finset.univ : Finset (Fin n)).powersetCard m).filter
        fun S => (S ∩ H').card = j).card = Nat.choose d j * Nat.choose (n - d) (m - j) := by
    intro j hj
    have hj_le_m : j ≤ m := by
      have : j ≤ d / 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    let lhs := ((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S => (S ∩ H').card = j
    let rhs := H'.powersetCard j ×ˢ ((Finset.univ : Finset (Fin n)) \ H').powersetCard (m - j)
    have hbij : lhs.card = rhs.card := by
      refine Finset.card_bij (fun S _ => (S ∩ H', S \ H')) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        refine Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hS.2⟩,
          Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), ?_⟩⟩
        have hdisj : Disjoint (S ∩ H') (S \ H') := Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hunion : (S ∩ H') ∪ (S \ H') = S := by
          rw [Finset.union_comm]; exact Finset.sdiff_union_inter S H'
        have hsum : (S ∩ H').card + (S \ H').card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        dsimp only
        omega
      · intro S₁ _ S₂ _ heq
        have h1 : S₁ ∩ H' = S₂ ∩ H' := congrArg Prod.fst heq
        have h2 : S₁ \ H' = S₂ \ H' := congrArg Prod.snd heq
        rw [← Finset.sdiff_union_inter S₁ H', ← Finset.sdiff_union_inter S₂ H', h1, h2]
      · rintro ⟨A, B⟩ hAB
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
        rcases hAB with ⟨⟨hAH', hAcard⟩, ⟨hBsub, hBcard⟩⟩
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
          (Finset.mem_sdiff.mp (hBsub hxB)).2 (hAH' hxA)
        have hinter : (A ∪ B) ∩ H' = A := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxH'⟩
            · exact hxA
            · exact absurd hxH' (Finset.mem_sdiff.mp (hBsub hxB)).2
          · intro hxA; exact ⟨Or.inl hxA, hAH' hxA⟩
        have hsdiff : (A ∪ B) \ H' = B := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxH'⟩
            · exact absurd (hAH' hxA) hxH'
            · exact hxB
          · intro hxB; exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBsub hxB)).2⟩
        refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, by rw [hinter, hAcard]⟩, Prod.ext hinter hsdiff⟩
        rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
        omega
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ H'), Finset.card_univ, Fintype.card_fin,
      hH'card]
  calc
    2 ^ (d / 6) *
        (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S => (S ∩ H).card ≤ d / 6).card
        ≤ 2 ^ (d / 6) *
          (((Finset.univ : Finset (Fin n)).powersetCard m).filter
            fun S => (S ∩ H').card ≤ d / 6).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card hsub_filter)
    _ = 2 ^ (d / 6) *
          ∑ j ∈ Finset.range (d / 6 + 1), Nat.choose d j * Nat.choose (n - d) (m - j) := by
      congr 1
      rw [hpart, Finset.card_biUnion]
      · exact Finset.sum_congr rfl hcard_j
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro S h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ ≤ 2 * Nat.choose n m := hypergeom_tail_nat hd_le_n hm h2m

/-! ### Stopping-time 3-block factorization -/

/-- Helper: cardinality of equivalences between two finite types of the same cardinality `m`
is `m!`. -/
private lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {m : ℕ}
    (hα : Fintype.card α = m) (hβ : Fintype.card β = m) :
    Fintype.card (α ≃ β) = Nat.factorial m := by
  have e : (α ≃ β) ≃ Equiv.Perm (Fin m) :=
    Equiv.equivCongr (Fintype.equivFinOfCardEq hα) (Fintype.equivFinOfCardEq hβ)
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- The unordered set of steps appearing from index `k` onward in permutation `π`. -/
private def suffixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => k ≤ i.val).image π

private lemma card_suffixSet {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (suffixSet π k).card = n - k := by
  rw [suffixSet, Finset.card_image_of_injective _ π.injective]
  have hbij : (Finset.univ.filter fun i : Fin n => k ≤ i.val).card =
      (Finset.univ : Finset (Fin (n - k))).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val - k, by
        have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨k + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by simp)⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- For a fixed `m`-subset `S ⊆ Fin n` (`m = n - k`), the number of permutations `π` with
`suffixSet π k = S` is `k! * (n - k)!`. -/
private lemma card_perm_suffixSet_eq {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n))
    (hScard : S.card = n - k) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => suffixSet π k = S).card =
      Nat.factorial k * Nat.factorial (n - k) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n => k ≤ i.val
  have hAcard : A.card = k := by
    have hbij : A.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by have hv := congrArg Fin.val h; exact Fin.ext hv)
        (fun j _ => ⟨⟨j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = n - k := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : A ∪ B = Finset.univ := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.val k
    have hsum : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let Sc : Finset (Fin n) := Finset.univ \ S
  have hSccard : Sc.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hScard]
    omega
  -- Bijection between `{π : suffixSet π k = S}` and `(A ≃ Sc) × (B ≃ S)`.
  have hcard_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => suffixSet π k = S).card =
      Fintype.card (↥A ≃ ↥Sc) * Fintype.card (↥B ≃ ↥S) := by
    rw [← Fintype.card_prod, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ =>
          have hBmap : ∀ i : Fin n, i ∈ B → π i ∈ S := fun i hi =>
            hπ ▸ Finset.mem_image_of_mem π hi
          have hAmap : ∀ i : Fin n, i ∈ A → π i ∈ Sc := fun i hi => by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hS => ?_⟩
            rw [← hπ, suffixSet, Finset.mem_image] at hS
            obtain ⟨j, hj, hjπ⟩ := hS
            have hij := π.injective hjπ
            rw [← hij] at hi
            have h1 := (Finset.mem_filter.mp hi).2
            have h2 := (Finset.mem_filter.mp hj).2
            omega
          have hBinv : ∀ y : Fin n, y ∈ S → π⁻¹ y ∈ B := fun y hy => by
            rw [← hπ, suffixSet, Finset.mem_image] at hy
            obtain ⟨j, hj, rfl⟩ := hy
            simpa [B] using hj
          have hAinv : ∀ y : Fin n, y ∈ Sc → π⁻¹ y ∈ A := fun y hy => by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hge
            push Not at hge
            have hyS : y ∈ S := by
              have h1 := hBmap (π⁻¹ y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
              simpa using h1
            exact (Finset.mem_sdiff.mp hy).2 hyS
          ({ toFun := fun x => ⟨π x.val, hAmap x.val x.property⟩
             invFun := fun y => ⟨π⁻¹ y.val, hAinv y.val y.property⟩
             left_inv := fun x => Subtype.ext (by simp)
             right_inv := fun y => Subtype.ext (by simp) },
           { toFun := fun x => ⟨π x.val, hBmap x.val x.property⟩
             invFun := fun y => ⟨π⁻¹ y.val, hBinv y.val y.property⟩
             left_inv := fun x => Subtype.ext (by simp)
             right_inv := fun y => Subtype.ext (by simp) })
        invFun := fun ⟨eA, eB⟩ =>
          let toF : Fin n → Fin n := fun i =>
            if h : i ∈ A then (eA ⟨i, h⟩).val
            else (eB ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : ¬ i.val < k := fun hlt => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              omega⟩⟩).val
          let invF : Fin n → Fin n := fun y =>
            if h : y ∈ Sc then (eA.symm ⟨y, h⟩).val
            else (eB.symm ⟨y, by
              by_contra hnotS
              exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩)⟩).val
          let π : Equiv.Perm (Fin n) :=
            { toFun := toF
              invFun := invF
              left_inv := fun i => by
                dsimp only [toF, invF]
                by_cases h : i ∈ A
                · simp only [h, ↓reduceDIte, (eA ⟨i, h⟩).property]
                  exact congrArg Subtype.val (eA.symm_apply_apply ⟨i, h⟩)
                · simp only [h, ↓reduceDIte]
                  have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have : ¬ i.val < k := fun hlt =>
                      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                    omega⟩
                  have hnotSc : (eB ⟨i, hiB⟩).val ∉ Sc := fun hSc =>
                    (Finset.mem_sdiff.mp hSc).2 (eB ⟨i, hiB⟩).property
                  simp only [hnotSc, ↓reduceDIte]
                  exact congrArg Subtype.val (eB.symm_apply_apply ⟨i, hiB⟩)
              right_inv := fun y => by
                dsimp only [toF, invF]
                by_cases h : y ∈ Sc
                · simp only [h, ↓reduceDIte, (eA.symm ⟨y, h⟩).property]
                  exact congrArg Subtype.val (eA.apply_symm_apply ⟨y, h⟩)
                · simp only [h, ↓reduceDIte]
                  have hyS : y ∈ S := by
                    by_contra hnotS
                    exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩)
                  have hnotA : (eB.symm ⟨y, hyS⟩).val ∉ A := fun hA => by
                    have h1 := (Finset.mem_filter.mp hA).2
                    have h2 := (Finset.mem_filter.mp (eB.symm ⟨y, hyS⟩).property).2
                    omega
                  simp only [hnotA, ↓reduceDIte]
                  exact congrArg Subtype.val (eB.apply_symm_apply ⟨y, hyS⟩) }
          ⟨π, by
            ext y
            simp only [suffixSet, Finset.mem_image]
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hnotA : i ∉ A := fun hA => by
                have h1 := (Finset.mem_filter.mp hA).2
                have h2 := (Finset.mem_filter.mp hi).2
                omega
              change toF i ∈ S
              dsimp only [toF]
              simp only [hnotA, ↓reduceDIte]
              exact (eB ⟨i, hi⟩).property
            · intro hyS
              let i : ↥B := eB.symm ⟨y, hyS⟩
              refine ⟨i.val, i.property, ?_⟩
              have hnotA : i.val ∉ A := fun hA => by
                have h1 := (Finset.mem_filter.mp hA).2
                have h2 := (Finset.mem_filter.mp i.property).2
                omega
              change toF i.val = y
              dsimp only [toF]
              simp only [hnotA, ↓reduceDIte]
              exact congrArg Subtype.val (eB.apply_symm_apply ⟨y, hyS⟩)⟩
        left_inv := fun ⟨π, hπ⟩ => by
          apply Subtype.ext; ext i
          by_cases h : i ∈ A <;> simp
        right_inv := fun ⟨eA, eB⟩ => by
          apply Prod.ext <;> ext ⟨i, hi⟩
          · simp
          · have hnotA : i ∉ A := fun hA => by
              have h1 := (Finset.mem_filter.mp hA).2
              have h2 := (Finset.mem_filter.mp hi).2
              omega
            simp [hnotA] }
  rw [hcard_eq,
    card_equiv_of_card_eq (by rw [Fintype.card_coe, hAcard]) (by rw [Fintype.card_coe, hSccard]),
    card_equiv_of_card_eq (by rw [Fintype.card_coe, hBcard]) (by rw [Fintype.card_coe, hScard])]

/-- Permutation form of the hypergeometric lower tail: for `H ⊆ Fin n` with `d ≤ H.card`,
`k ≤ n`, and `n ≤ 2 * (n - k)`, at most `2 * n! / 2^(d / 6)` permutations have
`(suffixSet π k ∩ H).card ≤ d / 6`. -/
private lemma card_perm_small_suffix_inter_le {n d k : ℕ} (H : Finset (Fin n))
    (hd : d ≤ H.card) (hk : k ≤ n) (h2m : n ≤ 2 * (n - k)) :
    2 ^ (d / 6) *
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (suffixSet π k ∩ H).card ≤ d / 6).card ≤
      2 * Nat.factorial n := by
  classical
  let m := n - k
  let badSets := ((Finset.univ : Finset (Fin n)).powersetCard m).filter
    fun S => (S ∩ H).card ≤ d / 6
  have hpart :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (suffixSet π k ∩ H).card ≤ d / 6) =
      badSets.biUnion fun S => Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        suffixSet π k = S := by
    ext π
    simp only [badSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · intro hle
      exact ⟨suffixSet π k, ⟨⟨Finset.subset_univ _, card_suffixSet π hk⟩, hle⟩, rfl⟩
    · rintro ⟨S, ⟨_, hle⟩, rfl⟩
      exact hle
  have hcount :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (suffixSet π k ∩ H).card ≤ d / 6).card =
      badSets.card * (Nat.factorial k * Nat.factorial m) := by
    rw [hpart, Finset.card_biUnion]
    · calc
        ∑ S ∈ badSets, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => suffixSet π k = S).card
            = ∑ _S ∈ badSets, (Nat.factorial k * Nat.factorial m) :=
          Finset.sum_congr rfl fun S hS =>
            card_perm_suffixSet_eq hk S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        _ = badSets.card * (Nat.factorial k * Nat.factorial m) := by
          rw [Finset.sum_const, smul_eq_mul]
    · intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have htail := card_small_inter_powersetCard_le H hd (Nat.sub_le n k) h2m
  have hfac : Nat.choose n m * (Nat.factorial k * Nat.factorial m) = Nat.factorial n := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n k)
    have hnm : n - (n - k) = k := Nat.sub_sub_self hk
    rw [hnm] at h
    dsimp only [m]
    rw [mul_comm (Nat.factorial k), ← mul_assoc]
    exact h
  calc
    2 ^ (d / 6) *
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (suffixSet π k ∩ H).card ≤ d / 6).card
        = (2 ^ (d / 6) * badSets.card) * (Nat.factorial k * Nat.factorial m) := by
      rw [hcount]; ring
    _ ≤ (2 * Nat.choose n m) * (Nat.factorial k * Nat.factorial m) :=
      Nat.mul_le_mul_right _ htail
    _ = 2 * (Nat.choose n m * (Nat.factorial k * Nat.factorial m)) := by ring
    _ = 2 * Nat.factorial n := by rw [hfac]

/-- Prefix of length `k` of a permutation `π : Equiv.Perm (Fin n)`. -/
private def permPrefix {n k : ℕ} (hk : k ≤ n) (π : Equiv.Perm (Fin n)) : Fin k → Fin n :=
  fun i => π ⟨i.val, by omega⟩

/-- Number of permutations `π : Equiv.Perm (Fin n)` extending a given injective prefix `p` of
length `k` is `(n - k)!`. -/
private lemma card_perm_prefix_eq {n k : ℕ} (hk : k ≤ n) (p : Fin k → Fin n)
    (hp : Function.Injective p) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permPrefix hk π = p).card =
      Nat.factorial (n - k) := by
  classical
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n => k ≤ i.val
  let S : Finset (Fin n) := Finset.univ \ (Finset.univ.image p)
  have hBcard : B.card = n - k := by
    have hbij : B.card = (Finset.univ : Finset (Fin (n - k))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - k, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨k + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by simp)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hScard : S.card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hcard_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permPrefix hk π = p).card =
      Fintype.card (↥B ≃ ↥S) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ =>
          have hBmap : ∀ i : Fin n, i ∈ B → π i ∈ S := fun i hi => by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun him => ?_⟩
            obtain ⟨j, -, hj⟩ := Finset.mem_image.mp him
            have hjp : π ⟨j.val, by omega⟩ = π i := by
              have := congrFun hπ j; simpa [permPrefix] using this.trans hj
            have hij := π.injective hjp
            have h1 := congrArg Fin.val hij
            have h2 := (Finset.mem_filter.mp hi).2
            dsimp only at h1
            omega
          have hBinv : ∀ y : Fin n, y ∈ S → π⁻¹ y ∈ B := fun y hy => by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hlt
            push Not at hlt
            have hpy : p ⟨(π⁻¹ y).val, hlt⟩ = y := by
              have := congrFun hπ ⟨(π⁻¹ y).val, hlt⟩
              dsimp only [permPrefix] at this
              simpa using this.symm
            exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hpy⟩)
          { toFun := fun x => ⟨π x.val, hBmap x.val x.property⟩
            invFun := fun y => ⟨π⁻¹ y.val, hBinv y.val y.property⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun y => Subtype.ext (by simp) }
        invFun := fun eB =>
          let toF : Fin n → Fin n := fun i =>
            if h : i.val < k then p ⟨i.val, h⟩
            else (eB ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).val
          have htoF_inj : Function.Injective toF := by
            intro i₁ i₂ heq
            dsimp only [toF] at heq
            by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
            · simp only [h1, h2, ↓reduceDIte] at heq
              have hv := congrArg Fin.val (hp heq)
              exact Fin.ext hv
            · simp only [h1, h2, ↓reduceDIte] at heq
              exact absurd (Finset.mem_image.mpr ⟨⟨i₁.val, h1⟩, Finset.mem_univ _, heq⟩)
                (Finset.mem_sdiff.mp (eB ⟨i₂, _⟩).property).2
            · simp only [h1, h2, ↓reduceDIte] at heq
              exact absurd (Finset.mem_image.mpr ⟨⟨i₂.val, h2⟩, Finset.mem_univ _, heq.symm⟩)
                (Finset.mem_sdiff.mp (eB ⟨i₁, _⟩).property).2
            · simp only [h1, h2, ↓reduceDIte] at heq
              exact congrArg Subtype.val (eB.injective (Subtype.ext heq))
          let π : Equiv.Perm (Fin n) :=
            Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
          ⟨π, by
            funext j
            change toF ⟨j.val, by omega⟩ = p j
            dsimp only [toF]
            simp only [j.isLt, ↓reduceDIte]⟩
        left_inv := fun ⟨π, hπ⟩ => by
          apply Subtype.ext; ext i
          simp only [Equiv.ofBijective_apply]
          split_ifs with h
          · exact congrArg Fin.val (congrFun hπ ⟨i.val, h⟩).symm
          · rfl
        right_inv := fun eB => by
          ext ⟨i, hi⟩
          have hnot : ¬ i.val < k := by
            have := (Finset.mem_filter.mp hi).2; omega
          simp [Equiv.ofBijective_apply, hnot] }
  rw [hcard_eq,
    card_equiv_of_card_eq (by rw [Fintype.card_coe, hBcard]) (by rw [Fintype.card_coe, hScard])]

open Classical in
/-- Single-step conditioning bound on one 3-step block `r` (`3 * r + 3 ≤ n`): given any injective
prefix `p : Fin (3 * r) → Fin n` whose complement `S` has directional depth `≥ d'`, the fraction
of extensions `π` of `p` whose block `(π(3r), π(3r+1), π(3r+2))` avoids `IsBadTripleOrder` is at
most `1 - d'(d' + 1) / (3 n²)`. -/
private lemma card_block_extensions_le {n r d' : ℕ} (hn : 4 ≤ n) (hr : 3 * r + 3 ≤ n)
    (s : StepList n) (p : Fin (3 * r) → Fin n) (hp : Function.Injective p)
    (hdepth : ∀ i ∈ (Finset.univ \ Finset.univ.image p),
      d' ≤ ((Finset.univ \ Finset.univ.image p).filter
        fun j => 0 < det2 (s.steps i) (s.steps j)).card) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permPrefix (by omega : 3 * r ≤ n) π = p ∧
        ¬ s.IsBadTripleOrder (π ⟨3 * r, by omega⟩) (π ⟨3 * r + 1, by omega⟩)
          (π ⟨3 * r + 2, by omega⟩)).card : ℝ) ≤
      (1 - ((d' : ℝ) * ((d' : ℝ) + 1)) / (3 * (n : ℝ) ^ 2)) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          permPrefix (by omega : 3 * r ≤ n) π = p).card : ℝ) := by
  let S : Finset (Fin n) := Finset.univ \ Finset.univ.image p
  let m : ℕ := n - 3 * r
  have hScard : S.card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hm3 : 3 ≤ m := by omega
  let goodO := (distTriples S).filter fun q => ¬ s.IsBadTripleOrder q.1 q.2.1 q.2.2
  let badO := (distTriples S).filter fun q => s.IsBadTripleOrder q.1 q.2.1 q.2.2
  -- Partition good extensions by the triple `(π(3r), π(3r+1), π(3r+2)) ∈ goodO`.
  let extPerm (q : Fin n × Fin n × Fin n) : Fin (3 * r + 3) → Fin n := fun i =>
    if h : i.val < 3 * r then p ⟨i.val, h⟩
    else if i.val = 3 * r then q.1
    else if i.val = 3 * r + 1 then q.2.1
    else q.2.2
  have hext_inj : ∀ q ∈ distTriples S, Function.Injective (extPerm q) := by
    intro q hq i₁ i₂ heq
    rw [distTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hq
    rcases hq with ⟨⟨hq1, hq2, hq3⟩, h12, h13, h23⟩
    have hnotim : ∀ x ∈ S, ∀ j : Fin (3 * r), p j ≠ x := fun x hx j h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
    dsimp only [extPerm] at heq
    split_ifs at heq with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12'
    · have hv := congrArg Fin.val (hp heq); exact Fin.ext hv
    · exact absurd heq (hnotim _ hq1 _)
    · exact absurd heq (hnotim _ hq2 _)
    · exact absurd heq (hnotim _ hq3 _)
    · exact absurd heq.symm (hnotim _ hq1 _)
    · exact Fin.ext (by omega)
    · exact absurd heq h12
    · exact absurd heq h13
    · exact absurd heq.symm (hnotim _ hq2 _)
    · exact absurd heq.symm h12
    · exact Fin.ext (by omega)
    · exact absurd heq h23
    · exact absurd heq.symm (hnotim _ hq3 _)
    · exact absurd heq.symm h13
    · exact absurd heq.symm h23
    · exact Fin.ext (by omega)
  have hpart_good :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permPrefix (by omega : 3 * r ≤ n) π = p ∧
        ¬ s.IsBadTripleOrder (π ⟨3 * r, by omega⟩) (π ⟨3 * r + 1, by omega⟩)
          (π ⟨3 * r + 2, by omega⟩)) =
      goodO.biUnion fun q => Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permPrefix (by omega : 3 * r + 3 ≤ n) π = extPerm q := by
    ext π
    simp only [goodO, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hpre, hnotbad⟩
      let q := (π ⟨3 * r, by omega⟩, π ⟨3 * r + 1, by omega⟩, π ⟨3 * r + 2, by omega⟩)
      have hqS : ∀ t : Fin n, 3 * r ≤ t.val → π t ∈ S := fun t ht => by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun him => ?_⟩
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp him
        have hjp : π ⟨j.val, by omega⟩ = π t := (congrFun hpre j).trans hj
        have hv := congrArg Fin.val (π.injective hjp)
        dsimp only at hv
        omega
      have hqdist : q ∈ distTriples S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqS _ (by dsimp only; omega),
          Finset.mem_product.mpr ⟨hqS _ (by dsimp only; omega), hqS _ (by dsimp only; omega)⟩⟩,
          fun h => by have hv := congrArg Fin.val (π.injective h); dsimp only at hv; omega,
          fun h => by have hv := congrArg Fin.val (π.injective h); dsimp only at hv; omega,
          fun h => by have hv := congrArg Fin.val (π.injective h); dsimp only at hv; omega⟩
      refine ⟨q, ⟨hqdist, hnotbad⟩, ?_⟩
      funext i
      dsimp only [permPrefix, extPerm, q]
      split_ifs with h1 h2 h3
      · exact congrFun hpre ⟨i.val, h1⟩
      · congr 1; exact Fin.ext h2
      · congr 1; exact Fin.ext h3
      · congr 1; exact Fin.ext (by dsimp only; have := i.isLt; omega)
    · rintro ⟨q, ⟨_, hnotbad⟩, hext⟩
      have hpre : permPrefix (by omega : 3 * r ≤ n) π = p := by
        funext j
        have := congrFun hext ⟨j.val, by omega⟩
        dsimp only [permPrefix, extPerm] at this ⊢
        simpa [j.isLt] using this
      have h0 : π ⟨3 * r, by omega⟩ = q.1 := by
        have := congrFun hext ⟨3 * r, by omega⟩
        dsimp only [permPrefix, extPerm] at this
        simpa using this
      have h1 : π ⟨3 * r + 1, by omega⟩ = q.2.1 := by
        have := congrFun hext ⟨3 * r + 1, by omega⟩
        dsimp only [permPrefix, extPerm] at this
        simpa [show ¬ (3 * r + 1 < 3 * r) by omega, show 3 * r + 1 ≠ 3 * r by omega] using this
      have h2 : π ⟨3 * r + 2, by omega⟩ = q.2.2 := by
        have := congrFun hext ⟨3 * r + 2, by omega⟩
        dsimp only [permPrefix, extPerm] at this
        simpa [show ¬ (3 * r + 2 < 3 * r) by omega, show 3 * r + 2 ≠ 3 * r by omega,
          show 3 * r + 2 ≠ 3 * r + 1 by omega] using this
      rw [h0, h1, h2]
      exact ⟨hpre, hnotbad⟩
  have hgood_card :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permPrefix (by omega : 3 * r ≤ n) π = p ∧
        ¬ s.IsBadTripleOrder (π ⟨3 * r, by omega⟩) (π ⟨3 * r + 1, by omega⟩)
          (π ⟨3 * r + 2, by omega⟩)).card =
      goodO.card * Nat.factorial (m - 3) := by
    rw [hpart_good, Finset.card_biUnion]
    · calc
        ∑ q ∈ goodO, (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            permPrefix (by omega : 3 * r + 3 ≤ n) π = extPerm q).card
            = ∑ _q ∈ goodO, Nat.factorial (m - 3) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [card_perm_prefix_eq (by omega) (extPerm q) (hext_inj q (Finset.mem_filter.mp hq).1)]
          exact congrArg Nat.factorial (by dsimp only [m]; omega)
        _ = goodO.card * Nat.factorial (m - 3) := by rw [Finset.sum_const, smul_eq_mul]
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      have heq := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      have e1 := congrFun heq ⟨3 * r, by omega⟩
      have e2 := congrFun heq ⟨3 * r + 1, by omega⟩
      have e3 := congrFun heq ⟨3 * r + 2, by omega⟩
      dsimp only [extPerm] at e1 e2 e3
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte,
        show ¬ (3 * r + 1 < 3 * r) by omega, show 3 * r + 1 ≠ 3 * r by omega,
        show ¬ (3 * r + 2 < 3 * r) by omega, show 3 * r + 2 ≠ 3 * r by omega,
        show 3 * r + 2 ≠ 3 * r + 1 by omega] at e1 e2 e3
      exact hne (Prod.ext e1 (Prod.ext e2 e3))
  have htot_card :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permPrefix (by omega : 3 * r ≤ n) π = p).card = Nat.factorial m :=
    card_perm_prefix_eq (by omega) p hp
  have hfac_m : Nat.factorial m = m * (m - 1) * (m - 2) * Nat.factorial (m - 3) := by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, m = t + 3 := ⟨m - 3, by omega⟩
    rw [ht]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]
    have h1 : t + 3 - 1 = t + 2 := by omega
    have h2 : t + 3 - 2 = t + 1 := by omega
    rw [h1, h2]
    ring
  have hsum_gb : goodO.card + badO.card = m * (m - 1) * (m - 2) := by
    rw [← hScard, ← card_distTriples S]
    have hdisj : Disjoint goodO badO := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext q
    simp only [goodO, badO, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hb : s.IsBadTripleOrder q.1 q.2.1 q.2.2
      · exact Or.inr ⟨h, hb⟩
      · exact Or.inl ⟨h, hb⟩
  have hbad_ge : m * (d' * (d' + 1)) ≤ 3 * badO.card := by
    have h1 := six_mul_card_badTriples_ge s S d' hdepth
    have hnat : Nat.card {t : Finset (Fin n) // t ∈ S.powersetCard 3 ∧ s.IsBadTriple t} =
        ((S.powersetCard 3).filter s.IsBadTriple).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext t; simp
    rw [hnat, hScard] at h1
    have h2 := two_mul_card_badTriples_le_badOrders s S
    change 2 * ((S.powersetCard 3).filter s.IsBadTriple).card ≤ badO.card at h2
    omega
  rw [hgood_card, htot_card, hfac_m]
  push_cast
  have hgood_real : (goodO.card : ℝ) = ((m * (m - 1) * (m - 2) : ℕ) : ℝ) - (badO.card : ℝ) := by
    have : (goodO.card : ℝ) + (badO.card : ℝ) = ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by
      exact_mod_cast hsum_gb
    linarith
  have hbad_real : ((m : ℝ) * ((d' : ℝ) * ((d' : ℝ) + 1))) / 3 ≤ (badO.card : ℝ) := by
    have : ((m : ℝ) * ((d' : ℝ) * ((d' : ℝ) + 1))) ≤ 3 * (badO.card : ℝ) := by
      exact_mod_cast hbad_ge
    linarith
  have hprod_le : (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 := by
    have h1 : ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m - 1 ≤ n by omega)
    have h2 : ((m - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m - 2 ≤ n by omega)
    nlinarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn2_pos : (0 : ℝ) < 3 * (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hgood_bound : (goodO.card : ℝ) ≤
      (1 - ((d' : ℝ) * ((d' : ℝ) + 1)) / (3 * (n : ℝ) ^ 2)) *
        ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) := by
    have hmul_le : ((d' : ℝ) * ((d' : ℝ) + 1)) / (3 * (n : ℝ) ^ 2) *
        ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) ≤
        ((m : ℝ) * ((d' : ℝ) * ((d' : ℝ) + 1))) / 3 := by
      have hnum : ((d' : ℝ) * ((d' : ℝ) + 1)) *
          ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ))) ≤
          ((d' : ℝ) * ((d' : ℝ) + 1)) * ((m : ℝ) * (n : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hprod_le hm_nn
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hn2_pos (by positivity)]
      linarith
    have hcast_prod : ((m * (m - 1) * (m - 2) : ℕ) : ℝ) =
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hgood_real, hcast_prod]
    linarith
  have hfac_nn : (0 : ℝ) ≤ ((Nat.factorial (m - 3) : ℕ) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hgood_bound hfac_nn
  linarith

/-- **High Tukey-Depth Upper Bound (all `n ≥ 6`)**: if `s : StepList n` has Tukey depth `≥ d`
(`1 ≤ d`, `¬ s.HasClosedDepth (d - 1)`), then
`s.treatProb ≤ 2 n / 2^(d / 6) + exp(-(d/6 + 1)(d/6 + 2)(n/6) / (3 n²))`. -/
theorem treatProb_le_of_highDepth {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) (s : StepList n)
    (hdepth : ¬ s.HasClosedDepth (d - 1)) :
    s.treatProb ≤
      2 * (n : ℝ) / (2 : ℝ) ^ (d / 6) +
        Real.exp (-(((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) /
          (3 * (n : ℝ) ^ 2))) := by
  by_cases hcol : ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0
  · rw [s.treatProb_eq_zero_of_collinear (by omega) hcol]
    positivity
  · classical
    let K : ℕ := n / 6
    have hK_pos : 1 ≤ K := by dsimp only [K]; omega
    have h3K_le : 3 * K ≤ n := by dsimp only [K]; omega
    let d' : ℕ := d / 6 + 1
    let H : Fin n → Finset (Fin n) := fun i =>
      Finset.univ.filter fun j : Fin n => 0 < det2 (s.steps i) (s.steps j)
    have hH_card : ∀ i : Fin n, d ≤ (H i).card := fun i => by
      have h := card_pos_det2_ge_of_not_hasClosedDepth s hcol hdepth i
      have : d - 1 + 1 = d := Nat.sub_add_cancel hd
      rwa [this] at h
    let GoodPrefix : ℕ → Equiv.Perm (Fin n) → Prop := fun t π =>
      ∀ i : Fin n, d' ≤ (suffixSet π (3 * t) ∩ H i).card
    let GoodBlocks : ℕ → Equiv.Perm (Fin n) → Prop := fun r π =>
      ∀ t : ℕ, t < r → (ht3 : 3 * t + 2 < n) →
        ¬ s.IsBadTripleOrder (π ⟨3 * t, by omega⟩) (π ⟨3 * t + 1, by omega⟩)
          (π ⟨3 * t + 2, ht3⟩)
    let F : ℕ → Finset (Equiv.Perm (Fin n)) := fun r =>
      Finset.univ.filter fun π => GoodBlocks r π ∧ ∀ t : ℕ, t < r → GoodPrefix t π
    let q : ℝ := 1 - ((d' : ℝ) * ((d' : ℝ) + 1)) / (3 * (n : ℝ) ^ 2)
    have hF_step : ∀ r : ℕ, r < K → ((F (r + 1)).card : ℝ) ≤ q * ((F r).card : ℝ) := by
      intro r hr
      have h3r3 : 3 * r + 3 ≤ n := by omega
      have h3r : 3 * r ≤ n := by omega
      let Pset : Finset (Fin (3 * r) → Fin n) :=
        Finset.univ.filter fun p => Function.Injective p
      have hpart_r : F r = Pset.biUnion fun p =>
          (F r).filter fun π => permPrefix h3r π = p := by
        ext π
        simp only [Pset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hπ
          refine ⟨permPrefix h3r π, fun i₁ i₂ heq => ?_, hπ, rfl⟩
          have hv := congrArg Fin.val (π.injective heq)
          exact Fin.ext hv
        · rintro ⟨_, _, hπ, _⟩; exact hπ
      have hpart_r1 : F (r + 1) = Pset.biUnion fun p =>
          (F (r + 1)).filter fun π => permPrefix h3r π = p := by
        ext π
        simp only [Pset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hπ
          refine ⟨permPrefix h3r π, fun i₁ i₂ heq => ?_, hπ, rfl⟩
          have hv := congrArg Fin.val (π.injective heq)
          exact Fin.ext hv
        · rintro ⟨_, _, hπ, _⟩; exact hπ
      have hdisj_fib : ∀ (T : Finset (Equiv.Perm (Fin n))),
          (Pset.biUnion fun p => T.filter fun π => permPrefix h3r π = p).card =
          ∑ p ∈ Pset, (T.filter fun π => permPrefix h3r π = p).card := fun T => by
        rw [Finset.card_biUnion]
        intro p₁ _ p₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart_r1, hpart_r, hdisj_fib, hdisj_fib, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpinj : Function.Injective p := (Finset.mem_filter.mp hp).2
      -- `GoodBlocks r π`, `∀ t < r, GoodPrefix t π`, and `GoodPrefix r π` depend only on `p`.
      have hsuf_eq : ∀ π : Equiv.Perm (Fin n), permPrefix h3r π = p →
          ∀ t : ℕ, t ≤ r →
            suffixSet π (3 * t) =
              Finset.univ \ ((Finset.univ.filter fun j : Fin (3 * r) => j.val < 3 * t).image p) :=
        fun π hpre t ht => by
          ext x
          simp only [suffixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff]
          constructor
          · rintro ⟨i, hi, rfl⟩
            intro ⟨j, hj, hjp⟩
            have h1 : π ⟨j.val, by omega⟩ = π i := (congrFun hpre j).trans hjp
            have h2 := congrArg Fin.val (π.injective h1)
            dsimp only at h2
            omega
          · intro hnot
            refine ⟨π⁻¹ x, ?_, by simp⟩
            by_contra hlt
            push Not at hlt
            apply hnot
            refine ⟨⟨(π⁻¹ x).val, by omega⟩, hlt, ?_⟩
            have := congrFun hpre ⟨(π⁻¹ x).val, by omega⟩
            dsimp only [permPrefix] at this
            simpa using this.symm
      by_cases hfib : ((F (r + 1)).filter fun π => permPrefix h3r π = p).Nonempty
      · obtain ⟨π₀, hπ₀⟩ := hfib
        rw [Finset.mem_filter] at hπ₀
        rcases hπ₀ with ⟨hπ₀F, hπ₀p⟩
        have hπ₀' := (Finset.mem_filter.mp hπ₀F).2
        have hFr_eq : (F r).filter (fun π => permPrefix h3r π = p) =
            Finset.univ.filter (fun π => permPrefix h3r π = p) := by
          ext π
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hpre
          refine ⟨fun t ht ht3 => ?_, fun t ht => ?_⟩
          · have h0 : π ⟨3 * t, by omega⟩ = π₀ ⟨3 * t, by omega⟩ := by
              have a := congrFun hpre ⟨3 * t, by omega⟩
              have b := congrFun hπ₀p ⟨3 * t, by omega⟩
              exact a.trans b.symm
            have h1 : π ⟨3 * t + 1, by omega⟩ = π₀ ⟨3 * t + 1, by omega⟩ := by
              have a := congrFun hpre ⟨3 * t + 1, by omega⟩
              have b := congrFun hπ₀p ⟨3 * t + 1, by omega⟩
              exact a.trans b.symm
            have h2 : π ⟨3 * t + 2, ht3⟩ = π₀ ⟨3 * t + 2, ht3⟩ := by
              have a := congrFun hpre ⟨3 * t + 2, by omega⟩
              have b := congrFun hπ₀p ⟨3 * t + 2, by omega⟩
              exact a.trans b.symm
            rw [h0, h1, h2]
            exact hπ₀'.1 t (Nat.lt_succ_of_lt ht) ht3
          · intro i
            rw [hsuf_eq π hpre t (Nat.le_of_lt ht), ← hsuf_eq π₀ hπ₀p t (Nat.le_of_lt ht)]
            exact hπ₀'.2 t (Nat.lt_succ_of_lt ht) i
        have hFr1_sub : (F (r + 1)).filter (fun π => permPrefix h3r π = p) ⊆
            Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
              permPrefix h3r π = p ∧
              ¬ s.IsBadTripleOrder (π ⟨3 * r, by omega⟩) (π ⟨3 * r + 1, by omega⟩)
                (π ⟨3 * r + 2, by omega⟩) := by
          intro π hπ
          rw [Finset.mem_filter] at hπ ⊢
          refine ⟨Finset.mem_univ _, hπ.2,
            (Finset.mem_filter.mp hπ.1).2.1 r (Nat.lt_succ_self r) (by omega)⟩
        have hdepth_p : ∀ i ∈ (Finset.univ \ Finset.univ.image p),
            d' ≤ ((Finset.univ \ Finset.univ.image p).filter
              fun j => 0 < det2 (s.steps i) (s.steps j)).card := by
          intro i _
          have hsuf_r : suffixSet π₀ (3 * r) = Finset.univ \ Finset.univ.image p := by
            rw [hsuf_eq π₀ hπ₀p r le_rfl]
            congr 2
            ext j
            simp
          have hinter_eq : suffixSet π₀ (3 * r) ∩ H i =
              (Finset.univ \ Finset.univ.image p).filter
                fun j => 0 < det2 (s.steps i) (s.steps j) := by
            rw [hsuf_r]
            ext j
            simp [H]
          rw [← hinter_eq]
          exact hπ₀'.2 r (Nat.lt_succ_self r) i
        rw [hFr_eq]
        calc
          (((F (r + 1)).filter fun π => permPrefix h3r π = p).card : ℝ)
              ≤ ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                  permPrefix h3r π = p ∧
                  ¬ s.IsBadTripleOrder (π ⟨3 * r, by omega⟩) (π ⟨3 * r + 1, by omega⟩)
                    (π ⟨3 * r + 2, by omega⟩)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hFr1_sub
          _ ≤ q * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                permPrefix h3r π = p).card : ℝ) :=
            card_block_extensions_le (by omega) h3r3 s p hpinj hdepth_p
      · rw [Finset.not_nonempty_iff_eq_empty] at hfib
        rw [hfib, Finset.card_empty, Nat.cast_zero]
        have hq_nn : 0 ≤ q := by
          dsimp only [q]
          have hd_le_n : d ≤ n := by
            have := hH_card ⟨0, by omega⟩
            have hle : (H ⟨0, by omega⟩).card ≤ n := by
              calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
                _ = n := Fintype.card_fin n
            omega
          have hd'_le : d' * (d' + 1) ≤ 3 * n ^ 2 := by
            dsimp only [d']
            have h1 : d / 6 + 1 ≤ n := by omega
            have h2 : d / 6 + 2 ≤ 3 * n := by omega
            calc
              (d / 6 + 1) * (d / 6 + 2) ≤ n * (3 * n) := Nat.mul_le_mul h1 h2
              _ = 3 * n ^ 2 := by ring
          have hd'_real : (d' : ℝ) * ((d' : ℝ) + 1) ≤ 3 * (n : ℝ) ^ 2 := by
            exact_mod_cast hd'_le
          have hn2_pos : (0 : ℝ) < 3 * (n : ℝ) ^ 2 := by positivity
          rw [sub_nonneg, div_le_one hn2_pos]
          exact hd'_real
        exact mul_nonneg hq_nn (Nat.cast_nonneg _)
    have hFK_le : ((F K).card : ℝ) ≤ q ^ K * (Nat.factorial n : ℝ) := by
      have hind : ∀ r : ℕ, r ≤ K → ((F r).card : ℝ) ≤ q ^ r * (Nat.factorial n : ℝ) := by
        intro r
        induction r with
        | zero =>
          intro _
          have hF0 : F 0 = Finset.univ := by
            ext π
            simp only [F, GoodBlocks, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ⟨fun _ ht => absurd ht (Nat.not_lt_zero _),
              fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
          rw [hF0, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, pow_zero, one_mul]
        | succ r ih =>
          intro hr
          have hq_nn : 0 ≤ q := by
            dsimp only [q]
            have hd_le_n : d ≤ n := by
              have := hH_card ⟨0, by omega⟩
              have hle : (H ⟨0, by omega⟩).card ≤ n := by
                calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
                  _ = n := Fintype.card_fin n
              omega
            have hd'_le : d' * (d' + 1) ≤ 3 * n ^ 2 := by
              dsimp only [d']
              have h1 : d / 6 + 1 ≤ n := by omega
              have h2 : d / 6 + 2 ≤ 3 * n := by omega
              calc (d / 6 + 1) * (d / 6 + 2) ≤ n * (3 * n) := Nat.mul_le_mul h1 h2
                _ = 3 * n ^ 2 := by ring
            have hd'_real : (d' : ℝ) * ((d' : ℝ) + 1) ≤ 3 * (n : ℝ) ^ 2 := by
              exact_mod_cast hd'_le
            rw [sub_nonneg, div_le_one (by positivity)]
            exact hd'_real
          calc
            ((F (r + 1)).card : ℝ) ≤ q * ((F r).card : ℝ) := hF_step r (by omega)
            _ ≤ q * (q ^ r * (Nat.factorial n : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hr)) hq_nn
            _ = q ^ (r + 1) * (Nat.factorial n : ℝ) := by rw [pow_succ']; ring
      exact hind K le_rfl
    -- Bound the exceptional event `¬ GoodPrefix (K - 1)` by union bound + hypergeometric tail.
    let BadPref : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π => ¬ GoodPrefix (K - 1) π
    have hBadPref_le : 2 ^ (d / 6) * BadPref.card ≤ 2 * n * Nat.factorial n := by
      have hsub : BadPref ⊆ Finset.univ.biUnion fun i : Fin n =>
          Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (suffixSet π (3 * (K - 1)) ∩ H i).card ≤ d / 6 := by
        intro π hπ
        rw [Finset.mem_filter] at hπ
        have hnot : ¬ ∀ i : Fin n, d' ≤ (suffixSet π (3 * (K - 1)) ∩ H i).card := hπ.2
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ π, by dsimp only [d'] at hi; omega⟩⟩
      have hcard_le : BadPref.card ≤ ∑ i : Fin n,
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (suffixSet π (3 * (K - 1)) ∩ H i).card ≤ d / 6).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc
        2 ^ (d / 6) * BadPref.card
            ≤ 2 ^ (d / 6) * ∑ i : Fin n,
                (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                  (suffixSet π (3 * (K - 1)) ∩ H i).card ≤ d / 6).card :=
          Nat.mul_le_mul_left _ hcard_le
        _ = ∑ i : Fin n, 2 ^ (d / 6) *
              (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                (suffixSet π (3 * (K - 1)) ∩ H i).card ≤ d / 6).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _i : Fin n, 2 * Nat.factorial n := by
          refine Finset.sum_le_sum fun i _ =>
            card_perm_small_suffix_inter_le (H i) (hH_card i) (by omega) (by dsimp only [K]; omega)
        _ = 2 * n * Nat.factorial n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    -- Every simple walk lies in `F K ∪ BadPref`.
    have hsimp_sub : (Finset.univ.filter s.IsSimpleWalk) ⊆ F K ∪ BadPref := by
      intro π hπ
      have hsimp : s.IsSimpleWalk π := (Finset.mem_filter.mp hπ).2
      rw [Finset.mem_union]
      by_cases hgp : GoodPrefix (K - 1) π
      · left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_, ?_⟩
        · intro t _ ht3 hbad
          exact not_isSimpleWalk_of_isBadTripleOrder (by omega) s π (3 * t) ht3 hbad hsimp
        · intro t ht i
          have hsub_suf : suffixSet π (3 * (K - 1)) ⊆ suffixSet π (3 * t) := by
            intro x hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            have hj_ge := (Finset.mem_filter.mp hj).2
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩, rfl⟩
          exact (hgp i).trans (Finset.card_le_card (Finset.inter_subset_inter_right hsub_suf))
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ π, hgp⟩
    have hcard_simp : ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
        ((F K).card : ℝ) + (BadPref.card : ℝ) := by
      have hle : (Finset.univ.filter s.IsSimpleWalk).card ≤ (F K).card + BadPref.card :=
        (Finset.card_le_card hsimp_sub).trans (Finset.card_union_le _ _)
      exact_mod_cast hle
    have hBadPref_real : (BadPref.card : ℝ) / (Nat.factorial n : ℝ) ≤
        2 * (n : ℝ) / (2 : ℝ) ^ (d / 6) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d / 6) := by positivity
      have hcast : ((2 : ℝ) ^ (d / 6)) * (BadPref.card : ℝ) ≤
          2 * (n : ℝ) * (Nat.factorial n : ℝ) := by
        exact_mod_cast hBadPref_le
      rw [div_le_div_iff₀ hfac_pos hpow_pos]
      linarith
    have hq_exp : q ^ K ≤
        Real.exp (-(((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) /
          (3 * (n : ℝ) ^ 2))) := by
      let x : ℝ := ((d' : ℝ) * ((d' : ℝ) + 1)) / (3 * (n : ℝ) ^ 2)
      have hq_le : q ≤ Real.exp (-x) := by
        have h := Real.add_one_le_exp (-x)
        dsimp only [q, x] at h ⊢
        linarith
      have hq_nn : 0 ≤ q := by
        dsimp only [q]
        have hd_le_n : d ≤ n := by
          have := hH_card ⟨0, by omega⟩
          have hle : (H ⟨0, by omega⟩).card ≤ n := by
            calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := Fintype.card_fin n
          omega
        have hd'_le : d' * (d' + 1) ≤ 3 * n ^ 2 := by
          dsimp only [d']
          have h1 : d / 6 + 1 ≤ n := by omega
          have h2 : d / 6 + 2 ≤ 3 * n := by omega
          calc (d / 6 + 1) * (d / 6 + 2) ≤ n * (3 * n) := Nat.mul_le_mul h1 h2
            _ = 3 * n ^ 2 := by ring
        have hd'_real : (d' : ℝ) * ((d' : ℝ) + 1) ≤ 3 * (n : ℝ) ^ 2 := by exact_mod_cast hd'_le
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hd'_real
      calc
        q ^ K ≤ (Real.exp (-x)) ^ K := pow_le_pow_left₀ hq_nn hq_le K
        _ = Real.exp ((K : ℝ) * (-x)) := (Real.exp_natCast_mul K (-x)).symm
        _ = Real.exp (-(((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) /
              (3 * (n : ℝ) ^ 2))) := by
          congr 1
          dsimp only [x, d', K]
          push_cast
          ring
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    have hprob_eq : s.treatProb =
        ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) / (Nat.factorial n : ℝ) := by
      unfold treatProb
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hprob_eq]
    calc
      ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) / (Nat.factorial n : ℝ)
          ≤ ((F K).card : ℝ) / (Nat.factorial n : ℝ) +
              (BadPref.card : ℝ) / (Nat.factorial n : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hcard_simp hfac_pos.le
      _ ≤ q ^ K + 2 * (n : ℝ) / (2 : ℝ) ^ (d / 6) := by
        have hFK_div : ((F K).card : ℝ) / (Nat.factorial n : ℝ) ≤ q ^ K := by
          rw [div_le_iff₀ hfac_pos]
          exact hFK_le
        linarith
      _ ≤ 2 * (n : ℝ) / (2 : ℝ) ^ (d / 6) +
            Real.exp (-(((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) /
              (3 * (n : ℝ) ^ 2))) := by linarith

/-- **Linear Tukey-Depth Exponential Decay**: for every `n ≥ 6` and `α > 0`, every step list `s`
with Tukey depth `d ≥ α n` (`¬ s.HasClosedDepth (d - 1)`) satisfies exponential decay
`p(s) ≤ 4 n exp(-(log 2 / 6) α n) + exp(-(α² / 1188) n)`. -/
theorem treatProb_le_exp_of_linearDepth {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (s : StepList n) (hdepth : ¬ s.HasClosedDepth (d - 1)) (hlin : α * (n : ℝ) ≤ (d : ℝ)) :
    s.treatProb ≤
      4 * (n : ℝ) * Real.exp (-(Real.log 2 / 6 * α) * (n : ℝ)) +
        Real.exp (-(α ^ 2 / 1188) * (n : ℝ)) := by
  have hmain := treatProb_le_of_highDepth hn hd s hdepth
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hterm1 : 2 * (n : ℝ) / (2 : ℝ) ^ (d / 6) ≤
      4 * (n : ℝ) * Real.exp (-(Real.log 2 / 6 * α) * (n : ℝ)) := by
    have hd_div : (d : ℝ) / 6 - 1 ≤ ((d / 6 : ℕ) : ℝ) := by
      have : d < 6 * (d / 6 + 1) := by omega
      have hcast : (d : ℝ) < 6 * (((d / 6 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_le : Real.exp ((Real.log 2 / 6 * α) * (n : ℝ)) ≤ 2 * (2 : ℝ) ^ (d / 6) := by
      have hpow : (2 : ℝ) ^ (d / 6) = Real.exp (((d / 6 : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_natCast_mul, Real.exp_log zero_lt_two]
      have h2pow : 2 * (2 : ℝ) ^ (d / 6) = Real.exp ((((d / 6 : ℕ) : ℝ) + 1) * Real.log 2) := by
        rw [hpow, add_mul, one_mul, Real.exp_add, Real.exp_log zero_lt_two, mul_comm]
      rw [h2pow]
      apply Real.exp_le_exp.mpr
      have h1 : α * (n : ℝ) / 6 ≤ ((d / 6 : ℕ) : ℝ) + 1 := by linarith
      nlinarith
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (d / 6) := by positivity
    have hneg : -(Real.log 2 / 6 * α) * (n : ℝ) = -((Real.log 2 / 6 * α) * (n : ℝ)) := by ring
    rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ h2pow_pos (Real.exp_pos _)]
    nlinarith
  have hterm2 :
      Real.exp (-(((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) /
        (3 * (n : ℝ) ^ 2))) ≤
      Real.exp (-(α ^ 2 / 1188) * (n : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hd1 : α * (n : ℝ) / 6 ≤ ((d / 6 + 1 : ℕ) : ℝ) := by
      have : d ≤ 6 * (d / 6 + 1) := by omega
      have hcast : (d : ℝ) ≤ 6 * ((d / 6 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hd2 : α * (n : ℝ) / 6 ≤ ((d / 6 + 2 : ℕ) : ℝ) := by
      have : d ≤ 6 * (d / 6 + 2) := by omega
      have hcast : (d : ℝ) ≤ 6 * ((d / 6 + 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hn11 : (n : ℝ) / 11 ≤ ((n / 6 : ℕ) : ℝ) := by
      have : n ≤ 11 * (n / 6) := by omega
      have hcast : (n : ℝ) ≤ 11 * ((n / 6 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hprod : (α * (n : ℝ) / 6) * (α * (n : ℝ) / 6) * ((n : ℝ) / 11) ≤
        ((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) := by
      apply mul_le_mul _ hn11 (by positivity) (by positivity)
      exact mul_le_mul hd1 hd2 (by positivity) (by positivity)
    have hdiv : (α ^ 2 / 1188) * (n : ℝ) ≤
        ((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) /
          (3 * (n : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have heq : (α ^ 2 / 1188) * (n : ℝ) * (3 * (n : ℝ) ^ 2) =
          (α * (n : ℝ) / 6) * (α * (n : ℝ) / 6) * ((n : ℝ) / 11) := by ring
      linarith
    linarith
  linarith

/-- **Confirmation of `MainConjecture` in the High-Depth Regime (`d ≥ 30 √(n log n)`)**:
for every `n ≥ 6` and every `s : StepList n` with Tukey depth `≥ 30 √(n log n)`
(`¬ s.HasClosedDepth (d - 1)` with `30 √(n log n) ≤ d`), we have `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_highDepth {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (s : StepList n) (hdepth : ¬ s.HasClosedDepth (d - 1))
    (hC : 30 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (d : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  by_cases hcol : ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0
  · rw [s.treatProb_eq_zero_of_collinear (by omega) hcol]
    have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    positivity
  · have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hd_le_n : d ≤ n := by
      have h := card_pos_det2_ge_of_not_hasClosedDepth s hcol hdepth ⟨0, by omega⟩
      have hle : (Finset.univ.filter fun j : Fin n =>
          0 < det2 (s.steps ⟨0, by omega⟩) (s.steps j)).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      omega
    have hlog_gt_one : 1 < Real.log (n : ℝ) := by
      have he : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num))
        hn_real
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) he
    have hn_ge_900 : 900 ≤ n := by
      have h1 : 30 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
        have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
        linarith
      have hsq : (30 * Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      rw [mul_pow, Real.sq_sqrt hn_pos.le] at hsq
      have : (900 : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    have hn_real900 : (900 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_900
    have hmain := treatProb_le_of_highDepth hn hd s hdepth
    -- First term ≤ 1 / n.
    have hterm1 : 2 * (n : ℝ) / (2 : ℝ) ^ (d / 6) ≤ 1 / (n : ℝ) := by
      have hlog_le_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hsqrt_pos
        have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
          rw [Real.log_pow]
          ring
        linarith
      have hsqrt_ge_30 : 30 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have hlog_le_n15 : 15 * Real.log (n : ℝ) ≤ (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        nlinarith
      have h3log : 3 * Real.log (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 3 * Real.log (n : ℝ))]
        apply Real.sqrt_le_sqrt
        nlinarith
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_natCast_mul]; norm_num
          have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
          _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_half
      have hd_div : (d : ℝ) / 6 - 1 ≤ ((d / 6 : ℕ) : ℝ) := by
        have : d < 6 * (d / 6 + 1) := by omega
        have hcast : (d : ℝ) < 6 * (((d / 6 : ℕ) : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hpow_ge : 2 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (d / 6) := by
        have h2n2_le : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
        have hn3_eq : (n : ℝ) ^ 3 = Real.exp (3 * Real.log (n : ℝ)) := by
          have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
          rw [h3, Real.exp_natCast_mul, Real.exp_log hn_pos]
        have h2pow_eq : (2 : ℝ) ^ (d / 6) = Real.exp (((d / 6 : ℕ) : ℝ) * Real.log 2) := by
          rw [Real.exp_natCast_mul, Real.exp_log zero_lt_two]
        rw [h2pow_eq]
        refine le_trans h2n2_le ?_
        rw [hn3_eq]
        apply Real.exp_le_exp.mpr
        have hd6_ge : 14 * Real.log (n : ℝ) ≤ ((d / 6 : ℕ) : ℝ) := by linarith
        nlinarith
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    -- Second term ≤ 1 / n.
    have hterm2 :
        Real.exp (-(((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) /
          (3 * (n : ℝ) ^ 2))) ≤ 1 / (n : ℝ) := by
      have h1n : 1 / (n : ℝ) = Real.exp (-Real.log (n : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
      rw [h1n]
      apply Real.exp_le_exp.mpr
      have hd1 : (d : ℝ) / 6 ≤ ((d / 6 + 1 : ℕ) : ℝ) := by
        have : d ≤ 6 * (d / 6 + 1) := by omega
        have hcast : (d : ℝ) ≤ 6 * ((d / 6 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hd2 : (d : ℝ) / 6 ≤ ((d / 6 + 2 : ℕ) : ℝ) := by
        have : d ≤ 6 * (d / 6 + 2) := by omega
        have hcast : (d : ℝ) ≤ 6 * ((d / 6 + 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hn7 : (n : ℝ) / 7 ≤ ((n / 6 : ℕ) : ℝ) := by
        have : n ≤ 7 * (n / 6) := by omega
        have hcast : (n : ℝ) ≤ 7 * ((n / 6 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hdsq : 900 * ((n : ℝ) * Real.log (n : ℝ)) ≤ (d : ℝ) ^ 2 := by
        have hsq : (30 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 ≤ (d : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hC 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
        linarith
      have hprod : ((d : ℝ) / 6) * ((d : ℝ) / 6) * ((n : ℝ) / 7) ≤
          ((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) := by
        apply mul_le_mul _ hn7 (by positivity) (by positivity)
        exact mul_le_mul hd1 hd2 (by positivity) (by positivity)
      have hdiv : Real.log (n : ℝ) ≤
          ((d / 6 + 1 : ℕ) : ℝ) * ((d / 6 + 2 : ℕ) : ℝ) * ((n / 6 : ℕ) : ℝ) /
            (3 * (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 3 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
            ((d : ℝ) / 6) * ((d : ℝ) / 6) * ((n : ℝ) / 7) := by
          have : ((d : ℝ) / 6) * ((d : ℝ) / 6) * ((n : ℝ) / 7) = (d : ℝ) ^ 2 * (n : ℝ) / 252 := by
            ring
          rw [this]
          nlinarith
        linarith
      linarith
    have h2n_le : 1 / (n : ℝ) + 1 / (n : ℝ) ≤ 2 / ((n : ℝ) - 1) := by
      have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      rw [← add_div, one_add_one_eq_two, div_le_div_iff₀ hn_pos hnm1_pos]
      linarith
    linarith

end StepList

/-- **Intermediate-Depth Band Reduction of `MainConjecture`**: combining the confirmed small cases
`n ≤ 6`, the Closed Tukey-Depth-2 Upper Bound, and `StepList.treatProb_le_two_div_of_highDepth`,
`MainConjecture` reduces to step lists with `n ≥ 7` whose Tukey depth lies strictly between `2` and
`⌊30 √(n log n)⌋`. -/
theorem mainConjecture_iff_intermediate_depth :
    MainConjecture ↔
      ∀ (n : ℕ), 7 ≤ n → ∀ (s : StepList n),
        ¬ s.HasClosedDepthTwo →
        s.HasClosedDepth ⌊30 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_ge_seven_and_not_hasClosedDepthTwo]
  constructor
  · intro h n hn s hnd2 _
    exact h n hn s hnd2
  · intro h n hn s hnd2
    set k : ℕ := ⌊30 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊
    by_cases hk : s.HasClosedDepth k
    · exact h n hn s hnd2 hk
    · have hlt : 30 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hC : 30 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast; exact hlt.le
      exact s.treatProb_le_two_div_of_highDepth (by omega) (Nat.succ_pos k) (by simpa using hk) hC

end Rwd
