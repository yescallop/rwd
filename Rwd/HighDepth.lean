/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
* **Size-Bias Swap Coupling on Disjoint Triples (`StepList.sum_two_thirds_pow_badBlockCount_le`,
  `StepList.treatProb_le_of_highDepth`)**: for any `t ≤ ⌊n / 3⌋` disjoint triples,
  `𝔼[(2 / 3)^Y] ≤ exp(-65 t q / 324)`, yielding
  `p(s) ≤ exp(-65 d(d + 1) / (972 (n - 1)))` for all `n ≥ 4` and `¬ s.HasClosedDepth (d - 1)`.
* **Linear-Depth Exponential Decay (`StepList.treatProb_le_exp_of_linearDepth`)** and
  **Full Confirmation of `MainConjecture` above `4 √(n log n)`**
  (`StepList.treatProb_le_two_div_of_highDepth`), reducing `MainConjecture` to the intermediate
  depth band `3 ≤ d ≤ ⌊4 √(n log n)⌋` (`mainConjecture_iff_intermediate_depth`).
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

/-! ### Size-bias swap coupling on disjoint triples -/

/-- The `r`-th disjoint 3-step block `{π(3r), π(3r + 1), π(3r + 2)}` of a permutation `π`. -/
def blockTriple {n t : ℕ} (ht : 3 * t ≤ n) (π : Equiv.Perm (Fin n)) (r : Fin t) :
    Finset (Fin n) :=
  {π ⟨3 * r.val, by omega⟩, π ⟨3 * r.val + 1, by omega⟩, π ⟨3 * r.val + 2, by omega⟩}

open Classical in
/-- Number of bad triples among the first `t` disjoint 3-step blocks of `π`. -/
noncomputable def badBlockCount {n t : ℕ} (ht : 3 * t ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun r : Fin t => s.IsBadTriple (blockTriple ht π r)).card

/-- Permute each of the first `t` disjoint 3-step blocks internally by `g r : Equiv.Perm (Fin 3)`,
fixing all indices `≥ 3 * t`. -/
def permBlock {n t : ℕ} (ht : 3 * t ≤ n) (g : Fin t → Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < 3 * t then
      ⟨3 * (i.val / 3) + (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).val, by
        have hlt := (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).isLt
        omega⟩
    else i
  invFun i :=
    if h : i.val < 3 * t then
      ⟨3 * (i.val / 3) + ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).val, by
        have hlt := ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).isLt
        omega⟩
    else i
  left_inv i := by
    by_cases h : i.val < 3 * t
    · simp only [h, ↓reduceDIte]
      have hlt : (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).val < 3 :=
        (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).isLt
      have hlt2 : 3 * (i.val / 3) + (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).val < 3 * t :=
        by omega
      simp only [hlt2, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have hdiv : (3 * (i.val / 3) + (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).val) / 3 =
          i.val / 3 := by omega
      have hmod : (3 * (i.val / 3) + (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).val) % 3 =
          (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).val := by omega
      have hqeq : (⟨(3 * (i.val / 3) + (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).val) / 3,
          by omega⟩ : Fin t) = ⟨i.val / 3, by omega⟩ := Fin.ext hdiv
      have hkeq : (⟨(3 * (i.val / 3) + (g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩).val) % 3,
          by omega⟩ : Fin 3) = g ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ := Fin.ext hmod
      rw [hqeq, hkeq, hdiv, Equiv.symm_apply_apply]
      dsimp only
      omega
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.val < 3 * t
    · simp only [h, ↓reduceDIte]
      have hlt : ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).val < 3 :=
        ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).isLt
      have hlt2 :
          3 * (i.val / 3) + ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).val < 3 * t :=
        by omega
      simp only [hlt2, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have hdiv :
          (3 * (i.val / 3) + ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).val) / 3 =
            i.val / 3 := by omega
      have hmod :
          (3 * (i.val / 3) + ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).val) % 3 =
            ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).val := by omega
      have hqeq : (⟨(3 * (i.val / 3) +
          ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).val) / 3, by omega⟩ : Fin t) =
          ⟨i.val / 3, by omega⟩ := Fin.ext hdiv
      have hkeq : (⟨(3 * (i.val / 3) +
          ((g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩).val) % 3, by omega⟩ : Fin 3) =
          (g ⟨i.val / 3, by omega⟩).symm ⟨i.val % 3, by omega⟩ := Fin.ext hmod
      rw [hqeq, hkeq, hdiv, Equiv.apply_symm_apply]
      dsimp only
      omega
    · simp only [h, ↓reduceDIte]

lemma permBlock_apply_block {n t : ℕ} (ht : 3 * t ≤ n) (g : Fin t → Equiv.Perm (Fin 3))
    (r : Fin t) (k : Fin 3) :
    permBlock ht g ⟨3 * r.val + k.val, by omega⟩ =
      ⟨3 * r.val + (g r k).val, by have := (g r k).isLt; omega⟩ := by
  have hlt : 3 * r.val + k.val < 3 * t := by omega
  simp only [permBlock, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
  apply Fin.ext
  dsimp only
  have hdiv : (3 * r.val + k.val) / 3 = r.val := by omega
  have hmod : (3 * r.val + k.val) % 3 = k.val := by omega
  have hr : (⟨(3 * r.val + k.val) / 3, by omega⟩ : Fin t) = r := Fin.ext hdiv
  have hk : (⟨(3 * r.val + k.val) % 3, by omega⟩ : Fin 3) = k := Fin.ext hmod
  rw [hr, hk, hdiv]

lemma permBlock_apply_ge {n t : ℕ} (ht : 3 * t ≤ n) (g : Fin t → Equiv.Perm (Fin 3))
    (i : Fin n) (hi : 3 * t ≤ i.val) : permBlock ht g i = i := by
  have hnot : ¬ i.val < 3 * t := by omega
  simp [permBlock, hnot]

lemma blockTriple_mul_permBlock {n t : ℕ} (ht : 3 * t ≤ n) (π : Equiv.Perm (Fin n))
    (g : Fin t → Equiv.Perm (Fin 3)) (r : Fin t) :
    blockTriple ht (π * permBlock ht g) r = blockTriple ht π r := by
  have hmem : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n),
      x ∈ blockTriple ht σ r ↔ ∃ k : Fin 3, σ ⟨3 * r.val + k.val, by omega⟩ = x := by
    intro σ x
    simp only [blockTriple, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  ext x
  rw [hmem, hmem]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨g r k, ?_⟩
    change _ = π (permBlock ht g ⟨3 * r.val + k.val, by omega⟩)
    rw [permBlock_apply_block]
  · rintro ⟨k, rfl⟩
    refine ⟨(g r).symm k, ?_⟩
    change π (permBlock ht g ⟨3 * r.val + ((g r).symm k).val, by omega⟩) = _
    rw [permBlock_apply_block]
    congr 1
    apply Fin.ext
    simp [Equiv.apply_symm_apply]

lemma badBlockCount_mul_permBlock {n t : ℕ} (ht : 3 * t ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (g : Fin t → Equiv.Perm (Fin 3)) :
    s.badBlockCount ht (π * permBlock ht g) = s.badBlockCount ht π := by
  unfold badBlockCount
  congr 1
  ext r
  simp [blockTriple_mul_permBlock]

open Classical in
/-- Within a single `permBlock`-orbit of `π`, at most `6^t * (2/3)^(badBlockCount ht π)` internal
block orderings `g : Fin t → Equiv.Perm (Fin 3)` avoid all bad triple orders across the `t`
disjoint blocks. -/
lemma card_block_avoid_le {n t : ℕ} (ht : 3 * t ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
        ∀ r : Fin t, ¬ s.IsBadTripleOrder
          ((π * permBlock ht g) ⟨3 * r.val, by omega⟩)
          ((π * permBlock ht g) ⟨3 * r.val + 1, by omega⟩)
          ((π * permBlock ht g) ⟨3 * r.val + 2, by omega⟩)).card : ℝ) ≤
      (6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) := by
  classical
  let good : Fin t → Finset (Equiv.Perm (Fin 3)) := fun r =>
    Finset.univ.filter fun σ : Equiv.Perm (Fin 3) =>
      ¬ s.IsBadTripleOrder
        (π ⟨3 * r.val + (σ 0).val, by have := (σ 0).isLt; omega⟩)
        (π ⟨3 * r.val + (σ 1).val, by have := (σ 1).isLt; omega⟩)
        (π ⟨3 * r.val + (σ 2).val, by have := (σ 2).isLt; omega⟩)
  have hfilt :
      (Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
        ∀ r : Fin t, ¬ s.IsBadTripleOrder
          ((π * permBlock ht g) ⟨3 * r.val, by omega⟩)
          ((π * permBlock ht g) ⟨3 * r.val + 1, by omega⟩)
          ((π * permBlock ht g) ⟨3 * r.val + 2, by omega⟩)) =
      Fintype.piFinset good := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, good]
    refine forall_congr' fun r => ?_
    have h0 := permBlock_apply_block ht g r 0
    have h1 := permBlock_apply_block ht g r 1
    have h2 := permBlock_apply_block ht g r 2
    simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h0, h1, h2]
  rw [hfilt, Fintype.card_piFinset]
  have hper_r : ∀ r : Fin t,
      (good r).card ≤ if s.IsBadTriple (blockTriple ht π r) then 4 else 6 := by
    intro r
    split_ifs with hbad
    · obtain ⟨p₁, p₂, hne12, hset₁, hset₂, h1ab, h1ac, h1bc, h2ab, h2ac, h2bc, hord₁, hord₂⟩ :=
        exists_two_badTripleOrders_of_isBadTriple s hbad
      let f : Fin 3 → Fin n := fun k => π ⟨3 * r.val + k.val, by omega⟩
      have hf_mem : ∀ x ∈ blockTriple ht π r, ∃ k : Fin 3, f k = x := by
        intro x hx
        simp only [blockTriple, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp [f]⟩
        · exact ⟨1, by simp [f]⟩
        · exact ⟨2, by simp [f]⟩
      have mkPerm : ∀ (a b c : Fin n), a ∈ blockTriple ht π r → b ∈ blockTriple ht π r →
          c ∈ blockTriple ht π r → a ≠ b → a ≠ c → b ≠ c →
          ∃ σ : Equiv.Perm (Fin 3), f (σ 0) = a ∧ f (σ 1) = b ∧ f (σ 2) = c := by
        intro a b c ha hb hc hab hac hbc
        obtain ⟨ka, hka⟩ := hf_mem a ha
        obtain ⟨kb, hkb⟩ := hf_mem b hb
        obtain ⟨kc, hkc⟩ := hf_mem c hc
        have hkab : ka ≠ kb := fun h => hab (by rw [← hka, ← hkb, h])
        have hkac : ka ≠ kc := fun h => hac (by rw [← hka, ← hkc, h])
        have hkbc : kb ≠ kc := fun h => hbc (by rw [← hkb, ← hkc, h])
        let fn : Fin 3 → Fin 3 := ![ka, kb, kc]
        have hfn_inj : Function.Injective fn := by
          intro x y hxy
          fin_cases x <;> fin_cases y <;> simp_all [fn]
        exact ⟨Equiv.ofBijective fn ((Finite.injective_iff_bijective).mp hfn_inj),
          by simpa [fn] using hka, by simpa [fn] using hkb, by simpa [fn] using hkc⟩
      have ha₁ : p₁.1 ∈ blockTriple ht π r := hset₁ ▸ by simp
      have hb₁ : p₁.2.1 ∈ blockTriple ht π r := hset₁ ▸ by simp
      have hc₁ : p₁.2.2 ∈ blockTriple ht π r := hset₁ ▸ by simp
      have ha₂ : p₂.1 ∈ blockTriple ht π r := hset₂ ▸ by simp
      have hb₂ : p₂.2.1 ∈ blockTriple ht π r := hset₂ ▸ by simp
      have hc₂ : p₂.2.2 ∈ blockTriple ht π r := hset₂ ▸ by simp
      obtain ⟨σ₁, hσ₁0, hσ₁1, hσ₁2⟩ := mkPerm p₁.1 p₁.2.1 p₁.2.2 ha₁ hb₁ hc₁ h1ab h1ac h1bc
      obtain ⟨σ₂, hσ₂0, hσ₂1, hσ₂2⟩ := mkPerm p₂.1 p₂.2.1 p₂.2.2 ha₂ hb₂ hc₂ h2ab h2ac h2bc
      have hσ_ne : σ₁ ≠ σ₂ := by
        intro h
        apply hne12
        subst h
        exact Prod.ext (hσ₁0.symm.trans hσ₂0) (Prod.ext (hσ₁1.symm.trans hσ₂1)
          (hσ₁2.symm.trans hσ₂2))
      have hnot1 : σ₁ ∉ good r := by
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        simpa only [f, hσ₁0, hσ₁1, hσ₁2] using hord₁
      have hnot2 : σ₂ ∉ good r := by
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        simpa only [f, hσ₂0, hσ₂1, hσ₂2] using hord₂
      have hsub : good r ⊆ (Finset.univ : Finset (Equiv.Perm (Fin 3))) \ {σ₁, σ₂} := by
        intro σ hσ
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or]
        exact ⟨fun h => hnot1 (h ▸ hσ), fun h => hnot2 (h ▸ hσ)⟩
      calc (good r).card
          ≤ ((Finset.univ : Finset (Equiv.Perm (Fin 3))) \ {σ₁, σ₂}).card :=
            Finset.card_le_card hsub
        _ = 6 - 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_perm, Fintype.card_fin, Finset.card_pair hσ_ne]
            norm_num
        _ = 4 := by norm_num
    · calc (good r).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin 3))).card :=
            Finset.card_le_univ _
        _ = 6 := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; norm_num
  have hprod_nat : ∏ r : Fin t, (good r).card ≤
      ∏ r : Fin t, (if s.IsBadTriple (blockTriple ht π r) then 4 else 6) :=
    Finset.prod_le_prod (fun r _ => hper_r r)
  calc
    ((∏ r : Fin t, (good r).card : ℕ) : ℝ)
        ≤ ((∏ r : Fin t, (if s.IsBadTriple (blockTriple ht π r) then 4 else 6) : ℕ) : ℝ) := by
          exact_mod_cast hprod_nat
    _ = ∏ r : Fin t,
          ((6 : ℝ) * (if s.IsBadTriple (blockTriple ht π r) then ((2 : ℝ) / 3) else 1)) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs <;> norm_num
    _ = (6 : ℝ) ^ t * ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rfl

/-- Force distinct elements `(a, b, c)` into block `r` (`3r, 3r + 1, 3r + 2`) by three successive
transpositions. -/
private def forceTriple {n t : ℕ} (ht : 3 * t ≤ n) (π : Equiv.Perm (Fin n)) (r : Fin t)
    (a b c : Fin n) : Equiv.Perm (Fin n) :=
  let i₀ : Fin n := ⟨3 * r.val, by omega⟩
  let i₁ : Fin n := ⟨3 * r.val + 1, by omega⟩
  let i₂ : Fin n := ⟨3 * r.val + 2, by omega⟩
  let π₁ := π * Equiv.swap i₀ (π.symm a)
  let π₂ := π₁ * Equiv.swap i₁ (π₁.symm b)
  π₂ * Equiv.swap i₂ (π₂.symm c)

private lemma forceTriple_apply_block {n t : ℕ} (ht : 3 * t ≤ n) (π : Equiv.Perm (Fin n))
    (r : Fin t) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    forceTriple ht π r a b c ⟨3 * r.val, by omega⟩ = a ∧
    forceTriple ht π r a b c ⟨3 * r.val + 1, by omega⟩ = b ∧
    forceTriple ht π r a b c ⟨3 * r.val + 2, by omega⟩ = c := by
  let i₀ : Fin n := ⟨3 * r.val, by omega⟩
  let i₁ : Fin n := ⟨3 * r.val + 1, by omega⟩
  let i₂ : Fin n := ⟨3 * r.val + 2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  let π₁ := π * Equiv.swap i₀ (π.symm a)
  let π₂ := π₁ * Equiv.swap i₁ (π₁.symm b)
  have h1_0 : π₁ i₀ = a := by simp [π₁]
  have h1b_ne0 : π₁.symm b ≠ i₀ := fun h => hab (by rw [← h1_0, ← h, Equiv.apply_symm_apply])
  have h2_0 : π₂ i₀ = a := by
    simp only [π₂, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h01 h1b_ne0.symm, h1_0]
  have h2_1 : π₂ i₁ = b := by simp [π₂]
  have h2c_ne0 : π₂.symm c ≠ i₀ := fun h => hac (by rw [← h2_0, ← h, Equiv.apply_symm_apply])
  have h2c_ne1 : π₂.symm c ≠ i₁ := fun h => hbc (by rw [← h2_1, ← h, Equiv.apply_symm_apply])
  refine ⟨?_, ?_, ?_⟩
  · change π₂ (Equiv.swap i₂ (π₂.symm c) i₀) = a
    rw [Equiv.swap_apply_of_ne_of_ne h02 h2c_ne0.symm, h2_0]
  · change π₂ (Equiv.swap i₂ (π₂.symm c) i₁) = b
    rw [Equiv.swap_apply_of_ne_of_ne h12 h2c_ne1.symm, h2_1]
  · change π₂ (Equiv.swap i₂ (π₂.symm c) i₂) = c
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

private lemma badBlockCount_forceTriple_le {n t : ℕ} (ht : 3 * t ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (r : Fin t) (a b c : Fin n) :
    s.badBlockCount ht (forceTriple ht π r a b c) ≤ s.badBlockCount ht π + 4 := by
  classical
  let i₀ : Fin n := ⟨3 * r.val, by omega⟩
  let i₁ : Fin n := ⟨3 * r.val + 1, by omega⟩
  let i₂ : Fin n := ⟨3 * r.val + 2, by omega⟩
  let π₁ := π * Equiv.swap i₀ (π.symm a)
  let π₂ := π₁ * Equiv.swap i₁ (π₁.symm b)
  let j₀ := π.symm a
  let j₁ := π₁.symm b
  let j₂ := π₂.symm c
  let blockOf : Fin n → Finset (Fin t) := fun x =>
    if hx : x.val < 3 * t then {⟨x.val / 3, by omega⟩} else ∅
  have hcard_bo : ∀ x : Fin n, (blockOf x).card ≤ 1 := by
    intro x; dsimp only [blockOf]; split_ifs <;> simp
  let changed : Finset (Fin t) := {r} ∪ blockOf j₀ ∪ blockOf j₁ ∪ blockOf j₂
  have hcard_ch : changed.card ≤ 4 := by
    have h1 := Finset.card_union_le ({r} ∪ blockOf j₀ ∪ blockOf j₁) (blockOf j₂)
    have h2 := Finset.card_union_le ({r} ∪ blockOf j₀) (blockOf j₁)
    have h3 := Finset.card_union_le ({r} : Finset (Fin t)) (blockOf j₀)
    have hr1 : ({r} : Finset (Fin t)).card = 1 := Finset.card_singleton r
    linarith [hcard_bo j₀, hcard_bo j₁, hcard_bo j₂]
  have hagree : ∀ r' : Fin t, r' ∉ changed →
      blockTriple ht (forceTriple ht π r a b c) r' = blockTriple ht π r' := by
    intro r' hr'
    have hr'_ne : r' ≠ r := fun h => hr' (by simp [changed, h])
    have hnot_j : ∀ (j : Fin n), r' ∉ blockOf j → ∀ k : Fin 3,
        (⟨3 * r'.val + k.val, by omega⟩ : Fin n) ≠ j := by
      intro j hj k hEq
      apply hj
      have hjlt : j.val < 3 * t := by
        have := congrArg Fin.val hEq
        dsimp only at this; omega
      simp only [blockOf, hjlt, ↓reduceDIte, Finset.mem_singleton]
      apply Fin.ext
      have hEq_val := congrArg Fin.val hEq
      have hk3 : k.val < 3 := k.isLt
      dsimp only at hEq_val ⊢
      omega
    have hne_pt : ∀ k : Fin 3,
        let x : Fin n := ⟨3 * r'.val + k.val, by omega⟩
        forceTriple ht π r a b c x = π x := by
      intro k x
      have hx_i0 : x ≠ i₀ := fun h => hr'_ne (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [x, i₀] at this; omega))
      have hx_i1 : x ≠ i₁ := fun h => hr'_ne (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [x, i₁] at this; omega))
      have hx_i2 : x ≠ i₂ := fun h => hr'_ne (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [x, i₂] at this; omega))
      have hx_j0 : x ≠ j₀ := hnot_j j₀ (fun h => hr' (by simp [changed, h])) k
      have hx_j1 : x ≠ j₁ := hnot_j j₁ (fun h => hr' (by simp [changed, h])) k
      have hx_j2 : x ≠ j₂ := hnot_j j₂ (fun h => hr' (by simp [changed, h])) k
      change π (Equiv.swap i₀ j₀ (Equiv.swap i₁ j₁ (Equiv.swap i₂ j₂ x))) = π x
      rw [Equiv.swap_apply_of_ne_of_ne hx_i2 hx_j2,
        Equiv.swap_apply_of_ne_of_ne hx_i1 hx_j1,
        Equiv.swap_apply_of_ne_of_ne hx_i0 hx_j0]
    have h0 := hne_pt 0; have h1 := hne_pt 1; have h2 := hne_pt 2
    simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    simp only [blockTriple, h0, h1, h2]
  have hsub :
      (Finset.univ.filter fun r' : Fin t =>
        s.IsBadTriple (blockTriple ht (forceTriple ht π r a b c) r')) ⊆
      (Finset.univ.filter fun r' : Fin t => s.IsBadTriple (blockTriple ht π r')) ∪ changed := by
    intro r' hr'
    by_cases hch : r' ∈ changed
    · exact Finset.mem_union_right _ hch
    · refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      rwa [← hagree r' hch]
  calc
    s.badBlockCount ht (forceTriple ht π r a b c)
        ≤ ((Finset.univ.filter fun r' : Fin t => s.IsBadTriple (blockTriple ht π r')) ∪
            changed).card := Finset.card_le_card hsub
    _ ≤ s.badBlockCount ht π + changed.card := Finset.card_union_le _ _
    _ ≤ s.badBlockCount ht π + 4 := Nat.add_le_add_left hcard_ch _

private lemma card_forceTriple_fiber {n t : ℕ} (ht : 3 * t ≤ n) (r : Fin t)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (σ : Equiv.Perm (Fin n))
    (hσ0 : σ ⟨3 * r.val, by omega⟩ = a)
    (hσ1 : σ ⟨3 * r.val + 1, by omega⟩ = b)
    (hσ2 : σ ⟨3 * r.val + 2, by omega⟩ = c) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      forceTriple ht π r a b c = σ).card = n * (n - 1) * (n - 2) := by
  classical
  let i₀ : Fin n := ⟨3 * r.val, by omega⟩
  let i₁ : Fin n := ⟨3 * r.val + 1, by omega⟩
  let i₂ : Fin n := ⟨3 * r.val + 2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  let S₁ := {j : Fin n // j ≠ i₀}
  let S₂ := {j : Fin n // j ≠ i₀ ∧ j ≠ i₁}
  let F := {π : Equiv.Perm (Fin n) // forceTriple ht π r a b c = σ}
  have e : (Fin n × S₁ × S₂) ≃ F :=
    { toFun := fun ⟨j₀, j₁, j₂⟩ =>
        let π₂ := σ * Equiv.swap i₂ j₂.val
        let π₁ := π₂ * Equiv.swap i₁ j₁.val
        let π := π₁ * Equiv.swap i₀ j₀
        ⟨π, by
          have h2_0 : π₂ i₀ = a := by
            change σ (Equiv.swap i₂ j₂.val i₀) = a
            rw [Equiv.swap_apply_of_ne_of_ne h02 j₂.property.1.symm]
            exact hσ0
          have h2_1 : π₂ i₁ = b := by
            change σ (Equiv.swap i₂ j₂.val i₁) = b
            rw [Equiv.swap_apply_of_ne_of_ne h12 j₂.property.2.symm]
            exact hσ1
          have h2_j2 : π₂ j₂.val = c := by
            change σ (Equiv.swap i₂ j₂.val j₂.val) = c
            rw [Equiv.swap_apply_right]
            exact hσ2
          have h1_0 : π₁ i₀ = a := by
            simp only [π₁, Equiv.Perm.coe_mul, Function.comp_apply,
              Equiv.swap_apply_of_ne_of_ne h01 j₁.property.symm, h2_0]
          have h1_j1 : π₁ j₁.val = b := by simp [π₁, h2_1]
          have h0_j0 : π j₀ = a := by simp [π, h1_0]
          have hsymm0 : π.symm a = j₀ := by rw [← h0_j0, Equiv.symm_apply_apply]
          have hπ1_eq : π * Equiv.swap i₀ (π.symm a) = π₁ := by
            rw [hsymm0]; simp [π, mul_assoc]
          have hsymm1 : π₁.symm b = j₁.val := by rw [← h1_j1, Equiv.symm_apply_apply]
          have hπ2_eq : π₁ * Equiv.swap i₁ (π₁.symm b) = π₂ := by
            rw [hsymm1]; simp [π₁, mul_assoc]
          have hsymm2 : π₂.symm c = j₂.val := by rw [← h2_j2, Equiv.symm_apply_apply]
          change ((π * Equiv.swap i₀ (π.symm a)) *
            Equiv.swap i₁ ((π * Equiv.swap i₀ (π.symm a)).symm b)) *
            Equiv.swap i₂ (((π * Equiv.swap i₀ (π.symm a)) *
              Equiv.swap i₁ ((π * Equiv.swap i₀ (π.symm a)).symm b)).symm c) = σ
          rw [hπ1_eq, hπ2_eq, hsymm2]
          simp [π₂, mul_assoc]⟩
      invFun := fun π =>
        let π₁ := π.val * Equiv.swap i₀ (π.val.symm a)
        let π₂ := π₁ * Equiv.swap i₁ (π₁.symm b)
        have h1_0 : π₁ i₀ = a := by simp [π₁]
        have h1b : π₁.symm b ≠ i₀ := fun h =>
          hab (by rw [← h1_0, ← h, Equiv.apply_symm_apply])
        have h2_0 : π₂ i₀ = a := by
          simp only [π₂, Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne h01 h1b.symm, h1_0]
        have h2_1 : π₂ i₁ = b := by simp [π₂]
        have h2c0 : π₂.symm c ≠ i₀ := fun h =>
          hac (by rw [← h2_0, ← h, Equiv.apply_symm_apply])
        have h2c1 : π₂.symm c ≠ i₁ := fun h =>
          hbc (by rw [← h2_1, ← h, Equiv.apply_symm_apply])
        ⟨π.val.symm a, ⟨π₁.symm b, h1b⟩, ⟨π₂.symm c, h2c0, h2c1⟩⟩
      left_inv := fun ⟨j₀, j₁, j₂⟩ => by
        let π₂ := σ * Equiv.swap i₂ j₂.val
        let π₁ := π₂ * Equiv.swap i₁ j₁.val
        let π := π₁ * Equiv.swap i₀ j₀
        have h2_0 : π₂ i₀ = a := by
          change σ (Equiv.swap i₂ j₂.val i₀) = a
          rw [Equiv.swap_apply_of_ne_of_ne h02 j₂.property.1.symm]
          exact hσ0
        have h2_1 : π₂ i₁ = b := by
          change σ (Equiv.swap i₂ j₂.val i₁) = b
          rw [Equiv.swap_apply_of_ne_of_ne h12 j₂.property.2.symm]
          exact hσ1
        have h2_j2 : π₂ j₂.val = c := by
          change σ (Equiv.swap i₂ j₂.val j₂.val) = c
          rw [Equiv.swap_apply_right]
          exact hσ2
        have h1_0 : π₁ i₀ = a := by
          simp only [π₁, Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne h01 j₁.property.symm, h2_0]
        have h1_j1 : π₁ j₁.val = b := by simp [π₁, h2_1]
        have h0_j0 : π j₀ = a := by simp [π, h1_0]
        have hsymm0 : π.symm a = j₀ := by rw [← h0_j0, Equiv.symm_apply_apply]
        have hπ1_eq : π * Equiv.swap i₀ (π.symm a) = π₁ := by
          rw [hsymm0]; simp [π, mul_assoc]
        have hsymm1 : π₁.symm b = j₁.val := by rw [← h1_j1, Equiv.symm_apply_apply]
        have hπ2_eq : π₁ * Equiv.swap i₁ (π₁.symm b) = π₂ := by
          rw [hsymm1]; simp [π₁, mul_assoc]
        have hsymm2 : π₂.symm c = j₂.val := by rw [← h2_j2, Equiv.symm_apply_apply]
        apply Prod.ext
        · exact hsymm0
        · apply Prod.ext
          · apply Subtype.ext; change (π * Equiv.swap i₀ (π.symm a)).symm b = j₁.val
            rw [hπ1_eq, hsymm1]
          · apply Subtype.ext
            change ((π * Equiv.swap i₀ (π.symm a)) *
              Equiv.swap i₁ ((π * Equiv.swap i₀ (π.symm a)).symm b)).symm c = j₂.val
            rw [hπ1_eq, hπ2_eq, hsymm2]
      right_inv := fun π => by
        apply Subtype.ext
        have hft : forceTriple ht π.val r a b c = σ := π.property
        let π₁ := π.val * Equiv.swap i₀ (π.val.symm a)
        let π₂ := π₁ * Equiv.swap i₁ (π₁.symm b)
        have hσ_eq : π₂ * Equiv.swap i₂ (π₂.symm c) = σ := hft
        calc
          ((σ * Equiv.swap i₂ (π₂.symm c)) * Equiv.swap i₁ (π₁.symm b)) *
              Equiv.swap i₀ (π.val.symm a)
              = (((π₂ * Equiv.swap i₂ (π₂.symm c)) * Equiv.swap i₂ (π₂.symm c)) *
                  Equiv.swap i₁ (π₁.symm b)) * Equiv.swap i₀ (π.val.symm a) := by
                rw [hσ_eq]
          _ = π.val := by simp [π₂, π₁, mul_assoc] }
  have hcard_F : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      forceTriple ht π r a b c = σ).card = Fintype.card F := by
    rw [Fintype.card_subtype]
  rw [hcard_F, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have hS1 : Fintype.card S₁ = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hS2 : Fintype.card S₂ = n - 2 := by
    have hfilt : (Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ j ≠ i₁) =
        Finset.univ \ {i₀, i₁} := by
      ext j; simp [not_or]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair h01]
  rw [hS1, hS2, mul_assoc]

open Classical in
private lemma card_badOrdTriples_eq {n : ℕ} (s : StepList n) :
    (Finset.univ.filter fun x : Fin n × Fin n × Fin n =>
      x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧ s.IsBadTriple {x.1, x.2.1, x.2.2}).card =
    6 * Nat.card {u : Finset (Fin n) // u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧
      s.IsBadTriple u} := by
  classical
  let badOrd := Finset.univ.filter fun x : Fin n × Fin n × Fin n =>
    x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧ s.IsBadTriple {x.1, x.2.1, x.2.2}
  let badSet := ((Finset.univ : Finset (Fin n)).powersetCard 3).filter s.IsBadTriple
  have hcard_bs : Nat.card {u : Finset (Fin n) //
      u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} = badSet.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext u; simp [badSet]
  rw [hcard_bs]
  let f : Fin n × Fin n × Fin n → Finset (Fin n) := fun x => {x.1, x.2.1, x.2.2}
  have hmaps : ∀ x ∈ badOrd, f x ∈ badSet := by
    intro x hx
    simp only [badOrd, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [badSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨by simp [f, hx.1, hx.2.1, hx.2.2.1], hx.2.2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ u ∈ badSet, (badOrd.filter fun x => f x = u).card = 6 := by
    intro u hu
    simp only [badSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      at hu
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hu.1
    have hEq : badOrd.filter (fun x => f x = {a, b, c}) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨x, y, z⟩
      simp only [badOrd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, f]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz, _⟩, hset⟩
        have hx : x ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> simp_all
      · rintro (⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
          ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩)
        all_goals
          rw [hx, hy, hz]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, by ext w; simp [or_comm, or_left_comm]⟩
          · first | exact hab | exact hab.symm | exact hac | exact hac.symm |
              exact hbc | exact hbc.symm
          · first | exact hab | exact hab.symm | exact hac | exact hac.symm |
              exact hbc | exact hbc.symm
          · first | exact hab | exact hab.symm | exact hac | exact hac.symm |
              exact hbc | exact hbc.symm
          · rw [show ({_, _, _} : Finset (Fin n)) = {a, b, c} by
              ext w; simp [or_comm, or_left_comm]]
            exact hu.2
    rw [hEq]
    simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Size-Bias Swap Coupling on Disjoint Triples**: for every `n ≥ 3`, `3 * t ≤ n`, and step list
`s : StepList n`, the average of `(2 / 3)^Y` over all `n!` permutations (where `Y` counts bad
triples among the first `t` disjoint 3-step blocks) satisfies `𝔼[(2/3)^Y] ≤ exp(-65 t q / 324)`. -/
theorem sum_two_thirds_pow_badBlockCount_le {n t : ℕ} (hn : 3 ≤ n) (ht : 3 * t ≤ n)
    (s : StepList n) :
    ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) ≤
      (n.factorial : ℝ) * Real.exp
        (-(65 : ℝ) * (t : ℝ) *
          (Nat.card {u : Finset (Fin n) //
            u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
  classical
  let badOrd : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun x =>
    x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧ s.IsBadTriple {x.1, x.2.1, x.2.2}
  have hbadOrd_card : badOrd.card =
      6 * Nat.card {u : Finset (Fin n) //
        u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} :=
    card_badOrdTriples_eq s
  -- Exact size-bias identity for any `g : ℕ → ℝ`.
  have hsize_bias : ∀ g : ℕ → ℝ,
      ((n * (n - 1) * (n - 2) : ℕ) : ℝ) *
        ∑ σ : Equiv.Perm (Fin n), (s.badBlockCount ht σ : ℝ) * g (s.badBlockCount ht σ) =
      ∑ r : Fin t, ∑ x ∈ badOrd, ∑ π : Equiv.Perm (Fin n),
        g (s.badBlockCount ht (forceTriple ht π r x.1 x.2.1 x.2.2)) := by
    intro g
    have hinner : ∀ (r : Fin t) (x : Fin n × Fin n × Fin n), x ∈ badOrd →
        ∑ π : Equiv.Perm (Fin n),
            g (s.badBlockCount ht (forceTriple ht π r x.1 x.2.1 x.2.2)) =
          ((n * (n - 1) * (n - 2) : ℕ) : ℝ) *
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              σ ⟨3 * r.val, by omega⟩ = x.1 ∧
              σ ⟨3 * r.val + 1, by omega⟩ = x.2.1 ∧
              σ ⟨3 * r.val + 2, by omega⟩ = x.2.2),
              g (s.badBlockCount ht σ) := by
      intro r x hx
      simp only [badOrd, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let Sσ := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        σ ⟨3 * r.val, by omega⟩ = x.1 ∧
        σ ⟨3 * r.val + 1, by omega⟩ = x.2.1 ∧
        σ ⟨3 * r.val + 2, by omega⟩ = x.2.2)
      have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          forceTriple ht π r x.1 x.2.1 x.2.2 ∈ Sσ := by
        intro π _
        simp only [Sσ, Finset.mem_filter, Finset.mem_univ, true_and]
        exact forceTriple_apply_block ht π r hx.1 hx.2.1 hx.2.2.1
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      calc
        ∑ π ∈ Finset.univ.filter (fun π => forceTriple ht π r x.1 x.2.1 x.2.2 = σ),
            g (s.badBlockCount ht (forceTriple ht π r x.1 x.2.1 x.2.2))
            = ∑ _π ∈ Finset.univ.filter (fun π => forceTriple ht π r x.1 x.2.1 x.2.2 = σ),
                g (s.badBlockCount ht σ) :=
              Finset.sum_congr rfl fun π hπ => by
                rw [(Finset.mem_filter.mp hπ).2]
        _ = ((Finset.univ.filter fun π => forceTriple ht π r x.1 x.2.1 x.2.2 = σ).card : ℝ) *
              g (s.badBlockCount ht σ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) * g (s.badBlockCount ht σ) := by
            rw [card_forceTriple_fiber ht r hx.1 hx.2.1 hx.2.2.1 σ hσ.1 hσ.2.1 hσ.2.2]
    have hsum_x : ∀ r : Fin t,
        ∑ x ∈ badOrd, ∑ π : Equiv.Perm (Fin n),
            g (s.badBlockCount ht (forceTriple ht π r x.1 x.2.1 x.2.2)) =
          ((n * (n - 1) * (n - 2) : ℕ) : ℝ) *
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              s.IsBadTriple (blockTriple ht σ r)),
              g (s.badBlockCount ht σ) := by
      intro r
      rw [Finset.sum_congr rfl (fun x hx => hinner r x hx), ← Finset.mul_sum]
      congr 1
      let key : Equiv.Perm (Fin n) → Fin n × Fin n × Fin n := fun σ =>
        (σ ⟨3 * r.val, by omega⟩, σ ⟨3 * r.val + 1, by omega⟩, σ ⟨3 * r.val + 2, by omega⟩)
      have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          s.IsBadTriple (blockTriple ht σ r)), key σ ∈ badOrd := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simp only [badOrd, Finset.mem_filter, Finset.mem_univ, true_and, key]
        refine ⟨σ.injective.ne (by simp [Fin.ext_iff]),
          σ.injective.ne (by simp [Fin.ext_iff]),
          σ.injective.ne (by simp [Fin.ext_iff]), hσ⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases x with ⟨a, b, c⟩
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.mk.injEq, badOrd] at hx ⊢
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h1, h2, h3⟩
        simpa only [blockTriple, h1, h2, h3] using hx.2.2.2
      · rintro ⟨_, h1, h2, h3⟩
        exact ⟨h1, h2, h3⟩
    rw [Finset.sum_congr rfl (fun r _ => hsum_x r), ← Finset.mul_sum]
    congr 1
    calc
      ∑ σ : Equiv.Perm (Fin n), (s.badBlockCount ht σ : ℝ) * g (s.badBlockCount ht σ)
          = ∑ σ : Equiv.Perm (Fin n),
              ∑ r : Fin t, if s.IsBadTriple (blockTriple ht σ r)
                then g (s.badBlockCount ht σ) else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rfl
      _ = ∑ r : Fin t, ∑ σ : Equiv.Perm (Fin n),
            if s.IsBadTriple (blockTriple ht σ r) then g (s.badBlockCount ht σ) else 0 :=
          Finset.sum_comm
      _ = ∑ r : Fin t, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            s.IsBadTriple (blockTriple ht σ r)), g (s.badBlockCount ht σ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_filter]
  -- Differential inequality for `L(v) = ∑ π, exp (-v * badBlockCount ht π)`.
  let denom : ℝ := (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
  have hdenom_eq : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = denom := by
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    simp only [Nat.cast_mul, h1, h2, denom]
  have hdenom_pos : 0 < denom := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h0 : (0 : ℝ) < (n : ℝ) := by linarith
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    dsimp only [denom]; positivity
  let α : ℝ := (t : ℝ) * (badOrd.card : ℝ) / denom
  let L : ℝ → ℝ := fun v =>
    ∑ π : Equiv.Perm (Fin n), Real.exp (-v * (s.badBlockCount ht π : ℝ))
  have hL_pos : ∀ v : ℝ, 0 < L v := fun v =>
    Finset.sum_pos (fun π _ => Real.exp_pos _) Finset.univ_nonempty
  have hL_deriv : ∀ v : ℝ,
      HasDerivAt L
        (-∑ π : Equiv.Perm (Fin n),
          (s.badBlockCount ht π : ℝ) * Real.exp (-v * (s.badBlockCount ht π : ℝ))) v := by
    intro v
    have hterm : ∀ π : Equiv.Perm (Fin n),
        HasDerivAt (fun x => Real.exp (-x * (s.badBlockCount ht π : ℝ)))
          (-(s.badBlockCount ht π : ℝ) * Real.exp (-v * (s.badBlockCount ht π : ℝ))) v := by
      intro π
      have hlin : HasDerivAt (fun x => -x * (s.badBlockCount ht π : ℝ))
          (-(s.badBlockCount ht π : ℝ)) v := by
        simpa using ((hasDerivAt_id v).neg.mul_const (s.badBlockCount ht π : ℝ))
      simpa [mul_comm] using hlin.exp
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun π _ => hterm π) using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun π _ => by ring
  let h : ℝ → ℝ := fun v => Real.log (L v) + (α / 4) * (1 - Real.exp (-4 * v))
  have hh_deriv : ∀ v : ℝ,
      HasDerivAt h
        ((-∑ π : Equiv.Perm (Fin n),
            (s.badBlockCount ht π : ℝ) * Real.exp (-v * (s.badBlockCount ht π : ℝ))) / L v +
          α * Real.exp (-4 * v)) v := by
    intro v
    have h1 := (hL_deriv v).log (hL_pos v).ne'
    have h2 : HasDerivAt (fun x => (α / 4) * (1 - Real.exp (-4 * x)))
        (α * Real.exp (-4 * v)) v := by
      have hexp : HasDerivAt (fun x => Real.exp (-4 * x)) (-4 * Real.exp (-4 * v)) v := by
        have hlin : HasDerivAt (fun x => -4 * x) (-4) v := by
          simpa using ((hasDerivAt_id v).const_mul (-4 : ℝ))
        simpa [mul_comm] using hlin.exp
      have hsub := (hasDerivAt_const v (1 : ℝ)).sub hexp
      have hmul := hsub.const_mul (α / 4)
      convert hmul using 1
      ring
    exact h1.add h2
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun v _ => (hh_deriv v).continuousAt.continuousWithinAt
    · exact fun v _ => (hh_deriv v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      rw [(hh_deriv v).deriv]
      have hsb := hsize_bias (fun k => Real.exp (-v * (k : ℝ)))
      have hge :
          (t : ℝ) * (badOrd.card : ℝ) * Real.exp (-4 * v) * L v ≤
            denom * ∑ σ : Equiv.Perm (Fin n),
              (s.badBlockCount ht σ : ℝ) * Real.exp (-v * (s.badBlockCount ht σ : ℝ)) := by
        rw [← hdenom_eq, hsb]
        calc
          (t : ℝ) * (badOrd.card : ℝ) * Real.exp (-4 * v) * L v
              = ∑ _r : Fin t, ∑ _x ∈ badOrd, ∑ π : Equiv.Perm (Fin n),
                  Real.exp (-4 * v) * Real.exp (-v * (s.badBlockCount ht π : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
                dsimp only [L]
                ring
          _ ≤ ∑ r : Fin t, ∑ x ∈ badOrd, ∑ π : Equiv.Perm (Fin n),
                Real.exp (-v * (s.badBlockCount ht (forceTriple ht π r x.1 x.2.1 x.2.2) : ℝ)) := by
              refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun x _ =>
                Finset.sum_le_sum fun π _ => ?_
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hle : (s.badBlockCount ht (forceTriple ht π r x.1 x.2.1 x.2.2) : ℝ) ≤
                  (s.badBlockCount ht π : ℝ) + 4 := by
                exact_mod_cast badBlockCount_forceTriple_le ht s π r x.1 x.2.1 x.2.2
              have hv0 : 0 ≤ v := le_of_lt hv
              nlinarith
      have hdiv : α * Real.exp (-4 * v) ≤
          (∑ σ : Equiv.Perm (Fin n),
            (s.badBlockCount ht σ : ℝ) * Real.exp (-v * (s.badBlockCount ht σ : ℝ))) / L v := by
        rw [le_div_iff₀ (hL_pos v)]
        dsimp only [α]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
        linarith
      rw [neg_div]
      linarith
  have hv_nonneg : (0 : ℝ) ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hle := hh_anti (Set.mem_Ici.mpr le_rfl) hv_nonneg hv_nonneg
  have hL0 : L 0 = (n.factorial : ℝ) := by
    simp [L, Fintype.card_perm, Fintype.card_fin]
  have hLv : L (Real.log (3 / 2)) =
      ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) := by
    refine Finset.sum_congr rfl fun π _ => ?_
    have h1 : Real.exp (-Real.log (3 / 2) * (s.badBlockCount ht π : ℝ)) =
        (Real.exp (-Real.log (3 / 2))) ^ (s.badBlockCount ht π) := by
      rw [mul_comm, Real.exp_natCast_mul]
    rw [h1, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  have hexp4 : Real.exp (-4 * Real.log (3 / 2)) = 16 / 81 := by
    have h4 : (-4 : ℝ) * Real.log (3 / 2) = ((4 : ℕ) : ℝ) * (-Real.log (3 / 2)) := by norm_num
    rw [h4, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  have hh0 : h 0 = Real.log (n.factorial : ℝ) := by
    simp [h, hL0]
  have hhv : h (Real.log (3 / 2)) =
      Real.log (∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) +
        (65 / 324 : ℝ) * α := by
    dsimp only [h]
    rw [hLv, hexp4]
    ring
  rw [hh0, hhv] at hle
  have hlog_le :
      Real.log (∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π)) ≤
        Real.log ((n.factorial : ℝ) * Real.exp (-(65 / 324 : ℝ) * α)) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith
  have hsum_pos : 0 < ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) :=
    Finset.sum_pos (fun π _ => by positivity) Finset.univ_nonempty
  have hfinal := (Real.log_le_log_iff hsum_pos (by positivity)).mp hlog_le
  refine le_trans hfinal (le_of_eq ?_)
  congr 2
  dsimp only [α, denom]
  rw [hbadOrd_card]
  push_cast
  field_simp [hdenom_pos.ne']
  ring

/-- **Exponential High-Depth Bound**: for every `n ≥ 4`, `d ≥ 1`, and step list `s : StepList n`
with closed Tukey depth at least `d` (`¬ s.HasClosedDepth (d - 1)`),
`p(s) ≤ exp(-65 d(d + 1) / (972 (n - 1)))`. -/
theorem treatProb_le_of_highDepth {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (s : StepList n)
    (hdepth : ¬ s.HasClosedDepth (d - 1)) :
    s.treatProb ≤ Real.exp (-(65 : ℝ) * (d : ℝ) * ((d : ℝ) + 1) / (972 * ((n : ℝ) - 1))) := by
  classical
  by_cases hcol : ∀ i j : Fin n, det2 (s.steps i) (s.steps j) = 0
  · rw [s.treatProb_eq_zero_of_collinear (by omega) hcol]
    exact (Real.exp_pos _).le
  · let t : ℕ := n / 3
    have ht : 3 * t ≤ n := Nat.mul_div_le n 3
    have ht_ge : (n : ℝ) - 2 ≤ 3 * (t : ℝ) := by
      have : n ≤ 3 * t + 2 := by dsimp only [t]; omega
      have hcast : (n : ℝ) ≤ 3 * (t : ℝ) + 2 := by exact_mod_cast this
      linarith
    have h6t_pos : (0 : ℝ) < (6 : ℝ) ^ t := by positivity
    -- Orbit averaging over `g : Fin t → Equiv.Perm (Fin 3)`.
    have horbit :
        (6 : ℝ) ^ t * ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
          (6 : ℝ) ^ t * ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) := by
      have hcard_G : Fintype.card (Fin t → Equiv.Perm (Fin 3)) = 6 ^ t := by
        rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
        norm_num
      have hswap :
          (6 ^ t : ℕ) * (Finset.univ.filter s.IsSimpleWalk).card =
            ∑ π : Equiv.Perm (Fin n),
              (Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
                s.IsSimpleWalk (π * permBlock ht g)).card := by
        calc
          (6 ^ t : ℕ) * (Finset.univ.filter s.IsSimpleWalk).card
              = ∑ _g : Fin t → Equiv.Perm (Fin 3), (Finset.univ.filter s.IsSimpleWalk).card := by
                rw [Finset.sum_const, Finset.card_univ, hcard_G, smul_eq_mul]
          _ = ∑ g : Fin t → Equiv.Perm (Fin 3),
                (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                  s.IsSimpleWalk (π * permBlock ht g)).card := by
                refine Finset.sum_congr rfl fun g _ => ?_
                symm
                refine Finset.card_bij (fun π _ => π * permBlock ht g)
                  (fun π hπ => by simpa using hπ)
                  (fun π₁ _ π₂ _ h => mul_right_cancel h)
                  (fun σ hσ => ⟨σ * (permBlock ht g)⁻¹, by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
                    rwa [mul_assoc, inv_mul_cancel, mul_one], by
                    rw [mul_assoc, inv_mul_cancel, mul_one]⟩)
          _ = ∑ g : Fin t → Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin n),
                if s.IsSimpleWalk (π * permBlock ht g) then 1 else 0 := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [Finset.card_filter]
          _ = ∑ π : Equiv.Perm (Fin n), ∑ g : Fin t → Equiv.Perm (Fin 3),
                if s.IsSimpleWalk (π * permBlock ht g) then 1 else 0 := Finset.sum_comm
          _ = ∑ π : Equiv.Perm (Fin n),
                (Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
                  s.IsSimpleWalk (π * permBlock ht g)).card := by
                refine Finset.sum_congr rfl fun π _ => ?_
                rw [Finset.card_filter]
      have hswap_real :
          (6 : ℝ) ^ t * ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) =
            ∑ π : Equiv.Perm (Fin n),
              ((Finset.univ.filter fun g : Fin t → Equiv.Perm (Fin 3) =>
                s.IsSimpleWalk (π * permBlock ht g)).card : ℝ) := by
        exact_mod_cast hswap
      rw [hswap_real, Finset.mul_sum]
      refine Finset.sum_le_sum fun π _ => ?_
      refine le_trans ?_ (card_block_avoid_le ht s π)
      exact_mod_cast Finset.card_le_card fun g hg => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        intro r hord
        exact not_isSimpleWalk_of_isBadTripleOrder hn s (π * permBlock ht g) (3 * r.val)
          (by omega) hord hg
    have hcard_le :
        ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) ≤
          ∑ π : Equiv.Perm (Fin n), ((2 : ℝ) / 3) ^ (s.badBlockCount ht π) :=
      le_of_mul_le_mul_left horbit h6t_pos
    have hprob_eq :
        s.treatProb = ((Finset.univ.filter s.IsSimpleWalk).card : ℝ) / (n.factorial : ℝ) := by
      simp only [treatProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hnfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hsum_le := sum_two_thirds_pow_badBlockCount_le (by omega) ht s
    have hprob_exp :
        s.treatProb ≤ Real.exp
          (-(65 : ℝ) * (t : ℝ) *
            (Nat.card {u : Finset (Fin n) //
              u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) /
            (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
      rw [hprob_eq, div_le_iff₀ hnfact_pos]
      simpa [mul_comm] using le_trans hcard_le hsum_le
    refine le_trans hprob_exp (Real.exp_le_exp.mpr ?_)
    have h6B :
        (n : ℝ) * ((d : ℝ) * ((d : ℝ) + 1)) ≤
          6 * (Nat.card {u : Finset (Fin n) //
            u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) := by
      have hnat := six_mul_card_badTriples_ge s Finset.univ d
        (fun i _ => by simpa [Nat.sub_add_cancel hd] using
          card_pos_det2_ge_of_not_hasClosedDepth s hcol hdepth i)
      rw [Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hden1 : (0 : ℝ) < 54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
    have hden2 : (0 : ℝ) < 972 * ((n : ℝ) - 1) := by positivity
    have hneg1 : -(65 : ℝ) * (t : ℝ) *
        (Nat.card {u : Finset (Fin n) //
          u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) /
        (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) =
        -(65 * (t : ℝ) *
          (Nat.card {u : Finset (Fin n) //
            u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) /
          (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) := by ring
    have hneg2 : -(65 : ℝ) * (d : ℝ) * ((d : ℝ) + 1) / (972 * ((n : ℝ) - 1)) =
        -(65 * (d : ℝ) * ((d : ℝ) + 1) / (972 * ((n : ℝ) - 1))) := by ring
    rw [hneg1, hneg2, neg_le_neg_iff, div_le_div_iff₀ hden2 hden1]
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by positivity
    have hstep1 :
        65 * (d : ℝ) * ((d : ℝ) + 1) * (54 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤
          65 * (d : ℝ) * ((d : ℝ) + 1) * (54 * (n : ℝ) * ((n : ℝ) - 1) * (3 * (t : ℝ))) := by
      have hfac : 0 ≤ 65 * (d : ℝ) * ((d : ℝ) + 1) * (54 * (n : ℝ) * ((n : ℝ) - 1)) := by
        positivity
      nlinarith
    have hstep2 :
        65 * (d : ℝ) * ((d : ℝ) + 1) * (54 * (n : ℝ) * ((n : ℝ) - 1) * (3 * (t : ℝ))) =
          10530 * (t : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((d : ℝ) * ((d : ℝ) + 1))) := by ring
    have hstep3 :
        10530 * (t : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) * ((d : ℝ) * ((d : ℝ) + 1))) ≤
          10530 * (t : ℝ) * ((n : ℝ) - 1) *
            (6 * (Nat.card {u : Finset (Fin n) //
              u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ)) := by
      have hfac : 0 ≤ 10530 * (t : ℝ) * ((n : ℝ) - 1) := by positivity
      exact mul_le_mul_of_nonneg_left h6B hfac
    have hstep4 :
        10530 * (t : ℝ) * ((n : ℝ) - 1) *
            (6 * (Nat.card {u : Finset (Fin n) //
              u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ)) =
          65 * (t : ℝ) *
            (Nat.card {u : Finset (Fin n) //
              u ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 ∧ s.IsBadTriple u} : ℝ) *
            (972 * ((n : ℝ) - 1)) := by ring
    linarith

/-- **Linear Tukey-Depth Exponential Decay**: for every `n ≥ 4` and `α > 0`, every step list `s`
with Tukey depth `d ≥ α n` (`¬ s.HasClosedDepth (d - 1)`) satisfies
`p(s) ≤ exp(-(65 / 972) α² n)`. -/
theorem treatProb_le_exp_of_linearDepth {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (s : StepList n) (hdepth : ¬ s.HasClosedDepth (d - 1)) (hlin : α * (n : ℝ) ≤ (d : ℝ)) :
    s.treatProb ≤ Real.exp (-(65 / 972 : ℝ) * α ^ 2 * (n : ℝ)) := by
  refine le_trans (s.treatProb_le_of_highDepth hn hd hdepth) (Real.exp_le_exp.mpr ?_)
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hden : (0 : ℝ) < 972 * ((n : ℝ) - 1) := by positivity
  rw [show -(65 : ℝ) * (d : ℝ) * ((d : ℝ) + 1) / (972 * ((n : ℝ) - 1)) =
      -(65 * (d : ℝ) * ((d : ℝ) + 1) / (972 * ((n : ℝ) - 1))) by ring,
    show -(65 / 972 : ℝ) * α ^ 2 * (n : ℝ) = -(65 * α ^ 2 * (n : ℝ) / 972) by ring,
    neg_le_neg_iff, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 972) hden]
  have hd_sq : α ^ 2 * (n : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hlin 2
    simpa [mul_pow] using this
  have hdd1 : (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
  nlinarith

/-- **Confirmation of `MainConjecture` in the High-Depth Regime (`d ≥ 4 √(n log n)`)**:
for every `n ≥ 4` and every `s : StepList n` with Tukey depth `≥ 4 √(n log n)`
(`¬ s.HasClosedDepth (d - 1)` with `4 √(n log n) ≤ d`), we have `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_highDepth {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d)
    (s : StepList n) (hdepth : ¬ s.HasClosedDepth (d - 1))
    (hC : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (d : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  refine le_trans (s.treatProb_le_of_highDepth hn hd hdepth) ?_
  have h2div : 2 / ((n : ℝ) - 1) = Real.exp (-Real.log (((n : ℝ) - 1) / 2)) := by
    rw [Real.exp_neg, Real.exp_log (by linarith), inv_div]
  rw [h2div]
  apply Real.exp_le_exp.mpr
  have hlog_le : Real.log (((n : ℝ) - 1) / 2) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hdsq : 16 * ((n : ℝ) * Real.log (n : ℝ)) ≤ (d : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hC 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hden : (0 : ℝ) < 972 * ((n : ℝ) - 1) := by positivity
  rw [show -(65 : ℝ) * (d : ℝ) * ((d : ℝ) + 1) / (972 * ((n : ℝ) - 1)) =
      -(65 * (d : ℝ) * ((d : ℝ) + 1) / (972 * ((n : ℝ) - 1))) by ring,
    neg_le_neg_iff]
  refine le_trans hlog_le ?_
  rw [le_div_iff₀ hden]
  have hdd1 : (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
  nlinarith

end StepList

/-- **Intermediate-Depth Band Reduction of `MainConjecture`**: combining the confirmed small cases
`n ≤ 6`, the Closed Tukey-Depth-2 Upper Bound, and `StepList.treatProb_le_two_div_of_highDepth`,
`MainConjecture` reduces to step lists with `n ≥ 7` whose Tukey depth lies strictly between `2` and
`⌊4 √(n log n)⌋`. -/
theorem mainConjecture_iff_intermediate_depth :
    MainConjecture ↔
      ∀ (n : ℕ), 7 ≤ n → ∀ (s : StepList n),
        ¬ s.HasClosedDepthTwo →
        s.HasClosedDepth ⌊4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_ge_seven_and_not_hasClosedDepthTwo]
  constructor
  · intro h n hn s hnd2 _
    exact h n hn s hnd2
  · intro h n hn s hnd2
    set k : ℕ := ⌊4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊
    by_cases hk : s.HasClosedDepth k
    · exact h n hn s hnd2 hk
    · have hlt : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hC : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast; exact hlt.le
      exact s.treatProb_le_two_div_of_highDepth (by omega) (Nat.succ_pos k) (by simpa using hk) hC

end Rwd
