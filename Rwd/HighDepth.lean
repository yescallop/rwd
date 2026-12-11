/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.DepthTwo

/-!
# Closed Tukey depth and local crossing certificates

Closed Tukey depth extends the one- and two-mark half-plane predicates.
A bad consecutive triple forces a self-intersection in any simple walk.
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

end StepList
end Rwd
