/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.ThreeRay.ThreeRunExclusion
public import Rwd.ThreeRay.Combinatorics

/-!
# Unimodal Three-Run Bound and Same-Ray Rotation Identity (Theorem D)

This file formalizes the upper-bound direction of Theorem D from
`notes/2026-12-04/010-compensated-three-run-count.md`, which is used to close
the single boundary population `(nB, nC) = (3, 19)` in Theorem E(1).

## Main results

- `Rwd.unimodal_threeInsert_max_necessary`: in a `k = 1` unimodal residual
  chain (rising `B`-steps `(b, b)` followed by falling `C`-steps `(c, -c)`),
  if the `g_max`-anchored three-run insertion `(g_max ← x, g₁ ← y, g₂ ← z)`
  with interior gap heights `0 < h₁ < h₂ < 1` is simple, then `y < h₁` and
  `1 - h₂ < x`.
- `Rwd.unimodal_threeInsert_min_necessary`: the reflected `g_min`-anchored
  necessity `z < 1 - h₂` and `h₁ < y`.
- `Rwd.card_simple_threeInsert_pair_le_unimodal`: the per-pair simple count
  is bounded by `unimodalPairBound a h₁ h₂`.
- `Rwd.sum_unimodalPairBound_sameRay`: summing `unimodalPairBound` over all
  permutations of a single ray and all interior gap pairs `(p, q)` gives
  `2 * n! * (n - 1) * (n - 2)` (an average of `4` per pair instead of `6`).
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

section UnimodalGeometry

/-- A residual chain of `nB` rising `B`-steps `(b, b)` followed by `nC` falling
`C`-steps `(c, -c)` with positive step lengths. -/
def IsUnimodalResidual (nB nC : ℕ) (r : Fin (nB + nC) → Plane) : Prop :=
  (∀ i : Fin (nB + nC), i.val < nB → (r i).1 = (r i).2 ∧ 0 < (r i).1) ∧
  (∀ i : Fin (nB + nC), nB ≤ i.val → (r i).1 = -(r i).2 ∧ 0 < (r i).1)

lemma IsUnimodalResidual.u_pos {nB nC : ℕ} {r : Fin (nB + nC) → Plane}
    (hu : IsUnimodalResidual nB nC r) (i : Fin (nB + nC)) : 0 < (r i).1 := by
  by_cases h : i.val < nB
  · exact (hu.1 i h).2
  · exact (hu.2 i (Nat.not_lt.mp h)).2

lemma IsUnimodalResidual.u_eq_v_of_le {nB nC : ℕ} {r : Fin (nB + nC) → Plane}
    (hu : IsUnimodalResidual nB nC r) {k : ℕ} (hk : k ≤ nB) :
    (residualVert r k).1 = (residualVert r k).2 := by
  induction k with
  | zero => simp [residualVert_zero]
  | succ k ih =>
    have hlt : k < nB + nC := by omega
    rw [show k + 1 = (⟨k, hlt⟩ : Fin (nB + nC)).val + 1 from rfl, residualVert_succ r ⟨k, hlt⟩]
    have h1 := ih (by omega)
    have h2 := (hu.1 ⟨k, hlt⟩ (by simp; omega)).1
    simp only [Prod.fst_add, Prod.snd_add]; linarith

lemma IsUnimodalResidual.v_strictMono_rise {nB nC : ℕ} {r : Fin (nB + nC) → Plane}
    (hu : IsUnimodalResidual nB nC r) {a b : ℕ} (hab : a < b) (hb : b ≤ nB) :
    (residualVert r a).2 < (residualVert r b).2 := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hlt : b < nB + nC := by omega
    rw [show b + 1 = (⟨b, hlt⟩ : Fin (nB + nC)).val + 1 from rfl, residualVert_succ r ⟨b, hlt⟩]
    have hstep : 0 < (r ⟨b, hlt⟩).2 := by
      have := hu.1 ⟨b, hlt⟩ (by simp; omega); linarith
    by_cases heq : a = b
    · subst heq; simp only [Prod.snd_add]; linarith
    · have := ih (by omega) (by omega)
      simp only [Prod.snd_add]; linarith

lemma residualVert_end_coords {m : ℕ} (r : Fin m → Plane)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0) :
    residualVert r m = (2, 0) := by
  rw [residualVert_self]
  ext
  · rw [Prod.fst_sum]; exact hr_sum_u
  · rw [Prod.snd_sum]; exact hr_sum_v

lemma IsUnimodalResidual.u_add_v_eq_two_of_ge {nB nC : ℕ} {r : Fin (nB + nC) → Plane}
    (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0)
    {k : ℕ} (hk_lo : nB ≤ k) (hk_hi : k ≤ nB + nC) :
    (residualVert r k).1 + (residualVert r k).2 = 2 := by
  obtain ⟨d, hd⟩ : ∃ d, k + d = nB + nC := ⟨nB + nC - k, by omega⟩
  induction d generalizing k with
  | zero =>
    have hk_eq : k = nB + nC := by omega
    subst hk_eq
    rw [residualVert_end_coords r hr_sum_u hr_sum_v]; norm_num
  | succ d ih =>
    have hlt : k < nB + nC := by omega
    have hsucc := ih (k := k + 1) (by omega) (by omega) (by omega)
    rw [show k + 1 = (⟨k, hlt⟩ : Fin (nB + nC)).val + 1 from rfl,
      residualVert_succ r ⟨k, hlt⟩] at hsucc
    have hstep := (hu.2 ⟨k, hlt⟩ (by simp; omega)).1
    simp only [Prod.fst_add, Prod.snd_add] at hsucc
    linarith

lemma IsUnimodalResidual.v_peak {nB nC : ℕ} {r : Fin (nB + nC) → Plane}
    (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0) :
    (residualVert r nB).2 = 1 := by
  have h1 := hu.u_eq_v_of_le (le_refl nB)
  have h2 := hu.u_add_v_eq_two_of_ge hr_sum_u hr_sum_v (le_refl nB) (by omega)
  linarith

lemma IsUnimodalResidual.v_strictAnti_fall {nB nC : ℕ} {r : Fin (nB + nC) → Plane}
    (hu : IsUnimodalResidual nB nC r) {a b : ℕ}
    (ha : nB ≤ a) (hab : a < b) (hb : b ≤ nB + nC) :
    (residualVert r b).2 < (residualVert r a).2 := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hlt : b < nB + nC := by omega
    rw [show b + 1 = (⟨b, hlt⟩ : Fin (nB + nC)).val + 1 from rfl, residualVert_succ r ⟨b, hlt⟩]
    have hstep : (r ⟨b, hlt⟩).2 < 0 := by
      have := hu.2 ⟨b, hlt⟩ (by simp; omega); linarith
    by_cases heq : a = b
    · subst heq; simp only [Prod.snd_add]; linarith
    · have := ih (by omega) (by omega)
      simp only [Prod.snd_add]; linarith

lemma IsUnimodalResidual.v_pos_of_interior {nB nC : ℕ} {r : Fin (nB + nC) → Plane}
    (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0)
    {g : Fin (nB + nC)} (hg0 : g.val ≠ 0) :
    0 < (residualVert r g.val).2 := by
  by_cases h : g.val ≤ nB
  · have h0 : (residualVert r 0).2 = 0 := by simp [residualVert_zero]
    linarith [hu.v_strictMono_rise (by omega : 0 < g.val) h]
  · have hend : (residualVert r (nB + nC)).2 = 0 := by
      rw [residualVert_end_coords r hr_sum_u hr_sum_v]
    linarith [hu.v_strictAnti_fall (by omega : nB ≤ g.val) g.isLt (le_refl _)]

lemma IsUnimodalResidual.v_lt_one_of_ne_peak {nB nC : ℕ} {r : Fin (nB + nC) → Plane}
    (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0)
    {g : Fin (nB + nC)} (hgB : g.val ≠ nB) :
    (residualVert r g.val).2 < 1 := by
  have hpeak := hu.v_peak hr_sum_u hr_sum_v
  by_cases h : g.val < nB
  · linarith [hu.v_strictMono_rise h (le_refl nB)]
  · linarith [hu.v_strictAnti_fall (le_refl nB) (by omega : nB < g.val) (le_of_lt g.isLt)]

/-- Every height `h ∈ (0, 1)` is attained on some rising step `k < nB`. -/
lemma IsUnimodalResidual.exists_rise_step_covering {nB nC : ℕ}
    {r : Fin (nB + nC) → Plane} (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∃ k : Fin (nB + nC), k.val < nB ∧
      (residualVert r k.val).2 ≤ h ∧ h ≤ (residualVert r (k.val + 1)).2 := by
  have hpeak := hu.v_peak hr_sum_u hr_sum_v
  have h0 : (residualVert r 0).2 ≤ h := by simp [residualVert_zero]; linarith
  suffices ∀ N ≤ nB, (residualVert r 0).2 ≤ h → h ≤ (residualVert r N).2 →
      ∃ j < N, (residualVert r j).2 ≤ h ∧ h ≤ (residualVert r (j + 1)).2 by
    obtain ⟨j, hj, hlo, hhi⟩ := this nB (le_refl _) h0 (by linarith)
    exact ⟨⟨j, by omega⟩, hj, hlo, hhi⟩
  intro N
  induction N with
  | zero => intro _ _ hhi; simp [residualVert_zero] at hhi; linarith
  | succ N ih =>
    intro hN hlo hhi
    by_cases hmid : (residualVert r N).2 ≤ h
    · exact ⟨N, Nat.lt_succ_self N, hmid, hhi⟩
    · obtain ⟨j, hj, hjlo, hjhi⟩ := ih (by omega) hlo (le_of_not_ge hmid)
      exact ⟨j, by omega, hjlo, hjhi⟩

/-- Every height `h ∈ (0, 1)` is attained on some falling step `nB ≤ k < nB + nC`. -/
lemma IsUnimodalResidual.exists_fall_step_covering {nB nC : ℕ}
    {r : Fin (nB + nC) → Plane} (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∃ k : Fin (nB + nC), nB ≤ k.val ∧
      (residualVert r (k.val + 1)).2 ≤ h ∧ h ≤ (residualVert r k.val).2 := by
  have hpeak := hu.v_peak hr_sum_u hr_sum_v
  have hend : (residualVert r (nB + nC)).2 = 0 := by
    rw [residualVert_end_coords r hr_sum_u hr_sum_v]
  suffices ∀ d ≤ nC, (residualVert r (nB + d)).2 ≤ h →
      ∃ j < d, (residualVert r (nB + j + 1)).2 ≤ h ∧ h ≤ (residualVert r (nB + j)).2 by
    obtain ⟨j, hj, hlo, hhi⟩ := this nC (le_refl _) (by linarith)
    exact ⟨⟨nB + j, by omega⟩, by simp, hlo, hhi⟩
  intro d
  induction d with
  | zero => intro _ hle; simp at hle; linarith
  | succ d ih =>
    intro hd hle
    by_cases hmid : h ≤ (residualVert r (nB + d)).2
    · exact ⟨d, Nat.lt_succ_self d, by simpa [Nat.add_assoc] using hle, hmid⟩
    · obtain ⟨j, hj, hjlo, hjhi⟩ := ih (by omega) (le_of_not_ge hmid)
      exact ⟨j, by omega, hjlo, hjhi⟩

/-- Helper: evaluate `s.walk π (j + θ)` on edge `j` for `θ ∈ [0, 1]`. -/
private lemma walk_on_edge_Icc {N : ℕ} (s : StepList N) (π : Equiv.Perm (Fin N))
    (j : Fin N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    s.walk π ((j.val : ℝ) + θ) = s.waypoint π j.val + θ • s.steps (π j) := by
  have h := StepList.walk_eq_on_Icc s π j (t := (j.val : ℝ) + θ) ⟨by linarith, by linarith⟩
  simpa [add_sub_cancel_left] using h

/-- Helper: extensionality for `StepList`. -/
private lemma stepList_eq_of_steps_eq {N : ℕ} {s₁ s₂ : StepList N} (h : s₁.steps = s₂.steps) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr

/-- **Unimodal `g_max`-anchored necessity (Theorem D, first half)**:
In a `k = 1` unimodal residual chain (`nB` rising steps then `nC` falling steps),
if the three-run walk placing `x` at `g_max = nB`, `y` at `g₁`, and `z` at `g₂`
(with `g₁, g₂` distinct interior gaps and `h₁ < h₂`) is simple, then
`y < h₁` and `1 - h₂ < x`. -/
theorem unimodal_threeInsert_max_necessary {nB nC : ℕ}
    (r : Fin (nB + nC) → Plane)
    (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0)
    (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxyz : x + y + z = 1)
    {g₁ g₂ : Fin (nB + nC)}
    (hg₁0 : g₁.val ≠ 0) (hg₁B : g₁.val ≠ nB)
    (hg₂0 : g₂.val ≠ 0) (hg₂B : g₂.val ≠ nB)
    (hg12 : g₁ ≠ g₂)
    (hh12 : (residualVert r g₁.val).2 < (residualVert r g₂.val).2)
    (hsimp : (threeInsertStepList r hu.u_pos hr_sum_u hr_sum_v hx hy hz hxyz).IsSimpleWalk
      (threeInsertPerm ⟨nB, by omega⟩ g₁ g₂)) :
    y < (residualVert r g₁.val).2 ∧ 1 - (residualVert r g₂.val).2 < x := by
  let g_max : Fin (nB + nC) := ⟨nB, by omega⟩
  let s := threeInsertStepList r hu.u_pos hr_sum_u hr_sum_v hx hy hz hxyz
  let π := threeInsertPerm g_max g₁ g₂
  have hinj : Set.InjOn (s.walk π) (Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ)) :=
    (s.isSimpleWalk_iff_injOn_Ico (by omega) π).mp hsimp
  have h01 : g_max ≠ g₁ := fun h ↦ hg₁B (congrArg Fin.val h).symm
  have h02 : g_max ≠ g₂ := fun h ↦ hg₂B (congrArg Fin.val h).symm
  set h₁ := (residualVert r g₁.val).2
  set h₂ := (residualVert r g₂.val).2
  have hh₁0 : 0 < h₁ := hu.v_pos_of_interior hr_sum_u hr_sum_v hg₁0
  have hh₁1 : h₁ < 1 := hu.v_lt_one_of_ne_peak hr_sum_u hr_sum_v hg₁B
  have hh₂0 : 0 < h₂ := hu.v_pos_of_interior hr_sum_u hr_sum_v hg₂0
  have hh₂1 : h₂ < 1 := hu.v_lt_one_of_ne_peak hr_sum_u hr_sum_v hg₂B
  have hwp := fun (k : ℕ) (hk : k ≤ nB + nC) ↦
    waypoint_threeInsert_before r hu.u_pos hr_sum_u hr_sum_v hx hy hz hxyz h01 h02 hg12 k hk
  have hstep_pos := fun (k : Fin (nB + nC)) ↦
    threeInsertPerm_apply_step h01 h02 hg12 k
  have hins1_pos := threeInsertPerm_apply_ins1 h01 hg12
  have hins2_pos := threeInsertPerm_apply_ins2 h02 hg12
  -- Start waypoint and step vector of residual step `k` in `s.walk π`.
  have hstep_wp : ∀ (k : Fin (nB + nC)),
      let j : Fin (nB + nC + 3) := ⟨k.val + insCount g_max g₁ g₂ (k.val + 1), by
        have := insCount_le_three g_max g₁ g₂ (k.val + 1); omega⟩
      let W : ℝ := (if g_max.val ≤ k.val then x else 0) +
        (if g₁.val ≤ k.val then y else 0) + (if g₂.val ≤ k.val then z else 0)
      s.waypoint π j.val = (residualVert r k.val) - (2 * W, 0) ∧ s.steps (π j) = r k := by
    intro k
    have h1 := hwp (k.val + 1) (by omega)
    have hlen : k.val + insCount g_max g₁ g₂ (k.val + 1) + 1 =
        (k.val + 1) + insCount g_max g₁ g₂ (k.val + 1) := by omega
    have hlt : k.val + insCount g_max g₁ g₂ (k.val + 1) < nB + nC + 3 := by
      have := insCount_le_three g_max g₁ g₂ (k.val + 1); omega
    have hstep_eq : s.steps (π ⟨k.val + insCount g_max g₁ g₂ (k.val + 1), hlt⟩) = r k := by
      rw [hstep_pos k]; simp [s, threeInsertStepList, k.isLt]
    refine ⟨?_, hstep_eq⟩
    have hwp_succ : s.waypoint π (k.val + insCount g_max g₁ g₂ (k.val + 1) + 1) =
        s.waypoint π (k.val + insCount g_max g₁ g₂ (k.val + 1)) + r k := by
      rw [show k.val + insCount g_max g₁ g₂ (k.val + 1) + 1 =
          (⟨k.val + insCount g_max g₁ g₂ (k.val + 1), hlt⟩ : Fin (nB + nC + 3)).val + 1 from rfl,
        StepList.waypoint_succ s π ⟨k.val + insCount g_max g₁ g₂ (k.val + 1), hlt⟩, hstep_eq]
    rw [hlen, h1, residualVert_succ r k] at hwp_succ
    ext
    · have := congrArg Prod.fst hwp_succ
      simp only [Prod.fst_add, Prod.fst_sub, Nat.lt_succ_iff] at this ⊢
      split_ifs at this ⊢ <;> linarith
    · have := congrArg Prod.snd hwp_succ
      simp only [Prod.snd_add, Prod.snd_sub] at this ⊢; linarith
  -- Start waypoint and step vector of `ins1` at `g₁`.
  have hins1_wp :
      let j1 : Fin (nB + nC + 3) := ⟨g₁.val + insCount g_max g₁ g₂ g₁.val, by
        have := insCount_le_three g_max g₁ g₂ g₁.val; omega⟩
      let W1 : ℝ := (if g_max.val < g₁.val then x else 0) +
        (if g₂.val < g₁.val then z else 0)
      s.waypoint π j1.val = (residualVert r g₁.val) - (2 * W1, 0) ∧
        s.steps (π j1) = (-2 * y, 0) := by
    have h1 := hwp g₁.val (le_of_lt g₁.isLt)
    have hlt : g₁.val + insCount g_max g₁ g₂ g₁.val < nB + nC + 3 := by
      have := insCount_le_three g_max g₁ g₂ g₁.val; omega
    have hstep1 : s.steps (π ⟨g₁.val + insCount g_max g₁ g₂ g₁.val, hlt⟩) = (-2 * y, 0) := by
      rw [hins1_pos]; simp [s, threeInsertStepList]
    refine ⟨?_, hstep1⟩
    rw [h1]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, lt_irrefl, ↓reduceIte]; split_ifs <;> ring
    · simp
  -- Start waypoint and step vector of `ins2` at `g₂`.
  have hins2_wp :
      let j2 : Fin (nB + nC + 3) := ⟨g₂.val + insCount g_max g₁ g₂ g₂.val, by
        have := insCount_le_three g_max g₁ g₂ g₂.val; omega⟩
      let W2 : ℝ := (if g_max.val < g₂.val then x else 0) +
        (if g₁.val < g₂.val then y else 0)
      s.waypoint π j2.val = (residualVert r g₂.val) - (2 * W2, 0) ∧
        s.steps (π j2) = (-2 * z, 0) := by
    have h2 := hwp g₂.val (le_of_lt g₂.isLt)
    have hlt : g₂.val + insCount g_max g₁ g₂ g₂.val < nB + nC + 3 := by
      have := insCount_le_three g_max g₁ g₂ g₂.val; omega
    have hstep2 : s.steps (π ⟨g₂.val + insCount g_max g₁ g₂ g₂.val, hlt⟩) = (-2 * z, 0) := by
      rw [hins2_pos]; simp [s, threeInsertStepList]
    refine ⟨?_, hstep2⟩
    rw [h2]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, lt_irrefl, ↓reduceIte]; split_ifs <;> ring
    · simp
  -- Part 1: prove `y < h₁`.
  have hy_lt : y < h₁ := by
    by_contra hge
    push Not at hge
    let j1 : Fin (nB + nC + 3) := ⟨g₁.val + insCount g_max g₁ g₂ g₁.val, by
      have := insCount_le_three g_max g₁ g₂ g₁.val; omega⟩
    by_cases hg1_rise : g₁.val < nB
    · -- `g₁` is rising; find falling step `k ≥ nB` covering height `h₁`.
      obtain ⟨k, hk_ge, hk_lo, hk_hi⟩ := hu.exists_fall_step_covering hr_sum_u hr_sum_v hh₁0 hh₁1
      let jk : Fin (nB + nC + 3) := ⟨k.val + insCount g_max g₁ g₂ (k.val + 1), by
        have := insCount_le_three g_max g₁ g₂ (k.val + 1); omega⟩
      have hg2_not_lt : ¬ (g₂.val < g₁.val) := by
        intro hlt; linarith [hu.v_strictMono_rise hlt (le_of_lt hg1_rise)]
      have hg2_le_k : g₂.val ≤ k.val := by
        by_cases hg2_rise : g₂.val < nB
        · omega
        · by_contra hgt
          have : (residualVert r g₂.val).2 ≤ (residualVert r (k.val + 1)).2 := by
            by_cases heq : k.val + 1 = g₂.val
            · rw [heq]
            · exact le_of_lt (hu.v_strictAnti_fall (by omega) (by omega) (le_of_lt g₂.isLt))
          linarith
      have hW1 : (if g_max.val < g₁.val then x else 0) +
          (if g₂.val < g₁.val then z else 0) = 0 := by
        simp [g_max, show ¬ (nB < g₁.val) by omega, hg2_not_lt]
      have hWk : (if g_max.val ≤ k.val then x else 0) +
          (if g₁.val ≤ k.val then y else 0) +
          (if g₂.val ≤ k.val then z else 0) = 1 := by
        simp [g_max, hk_ge, show g₁.val ≤ k.val by omega, hg2_le_k, hxyz]
      -- On `j1`: `θ1 = h₁ / y ∈ (0, 1]` hits `(-h₁, h₁)`.
      -- On `jk`: `θk = (v(k) - h₁) / (r k).1 ∈ [0, 1]` hits `(-h₁, h₁)`.
      -- Moreover `j1.val + 1 < jk.val` and `θk < 1` if `jk.val + 1 = nB + nC + 3`!
      set θ1 : ℝ := h₁ / y
      have hθ1_0 : 0 ≤ θ1 := div_nonneg (le_of_lt hh₁0) (le_of_lt hy)
      have hθ1_1 : θ1 ≤ 1 := (div_le_one hy).mpr hge
      have hstep_k := hu.2 k hk_ge
      have hvk_succ : (residualVert r (k.val + 1)).2 = (residualVert r k.val).2 - (r k).1 := by
        rw [residualVert_succ r k]; simp only [Prod.snd_add]; linarith
      set θk : ℝ := ((residualVert r k.val).2 - h₁) / (r k).1
      have hθk_0 : 0 ≤ θk := div_nonneg (by linarith) (le_of_lt hstep_k.2)
      have hθk_1 : θk ≤ 1 := (div_le_one hstep_k.2).mpr (by linarith)
      have hw1 : s.walk π ((j1.val : ℝ) + θ1) = (-h₁, h₁) := by
        rw [walk_on_edge_Icc s π j1 hθ1_0 hθ1_1, hins1_wp.1, hins1_wp.2, hW1]
        have hu1 := hu.u_eq_v_of_le (le_of_lt hg1_rise)
        ext
        · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, θ1]
          field_simp [ne_of_gt hy]; linarith
        · simp [h₁]
      have hwk : s.walk π ((jk.val : ℝ) + θk) = (-h₁, h₁) := by
        rw [walk_on_edge_Icc s π jk hθk_0 hθk_1, (hstep_wp k).1, (hstep_wp k).2, hWk]
        have hfall_k := hu.u_add_v_eq_two_of_ge hr_sum_u hr_sum_v hk_ge (le_of_lt k.isLt)
        ext
        · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, θk]
          field_simp [ne_of_gt hstep_k.2]; linarith
        · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, θk]
          have hrk2 : (r k).2 = -(r k).1 := by linarith
          rw [hrk2]; field_simp [ne_of_gt hstep_k.2]; ring
      have hgap : j1.val + 2 ≤ jk.val := by
        have hinc : insCount g_max g₁ g₂ g₁.val + 2 ≤ insCount g_max g₁ g₂ (k.val + 1) := by
          unfold insCount
          have h1 : g_max.val < k.val + 1 := by simp [g_max]; omega
          have h2 : ¬ (g_max.val < g₁.val) := by simp [g_max]; omega
          have h3 : g₁.val < k.val + 1 := by omega
          have h4 : ¬ (g₁.val < g₁.val) := lt_irrefl _
          have h5 : (if g₂.val < g₁.val then 1 else 0) ≤
              (if g₂.val < k.val + 1 then 1 else 0) := by split_ifs <;> omega
          simp only [h1, h2, h3, h4, ↓reduceIte]; omega
        change g₁.val + insCount g_max g₁ g₂ g₁.val + 2 ≤
          k.val + insCount g_max g₁ g₂ (k.val + 1)
        omega
      have ht1_mem : (j1.val : ℝ) + θ1 ∈ Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ) := by
        refine ⟨by positivity, ?_⟩
        have hle : (j1.val : ℝ) + θ1 ≤ ((j1.val + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact hle.trans_lt (by exact_mod_cast (by omega : j1.val + 1 < nB + nC + 3))
      have htk_lt : (jk.val : ℝ) + θk < (nB + nC + 3 : ℕ) := by
        by_cases hlast : jk.val + 1 < nB + nC + 3
        · have hle : (jk.val : ℝ) + θk ≤ ((jk.val + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact hle.trans_lt (by exact_mod_cast hlast)
        · -- `jk.val = nB + nC + 2`, so `k.val = nB + nC - 1`, hence `v(k + 1) = 0 < h₁`.
          have hk_last : k.val + 1 = nB + nC := by
            have := insCount_le_three g_max g₁ g₂ (k.val + 1)
            change ¬ (k.val + insCount g_max g₁ g₂ (k.val + 1) + 1 < nB + nC + 3) at hlast
            omega
          have hvk1 : (residualVert r (k.val + 1)).2 = 0 := by
            rw [hk_last, residualVert_end_coords r hr_sum_u hr_sum_v]
          have hθk_lt1 : θk < 1 := (div_lt_one hstep_k.2).mpr (by linarith)
          have hj_le : (jk.val : ℝ) + 1 ≤ (nB + nC + 3 : ℕ) := by exact_mod_cast jk.isLt
          linarith
      have htk_mem : (jk.val : ℝ) + θk ∈ Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ) :=
        ⟨by positivity, htk_lt⟩
      have heq := hinj ht1_mem htk_mem (hw1.trans hwk.symm)
      have hlt_real : (j1.val : ℝ) + 1 < (jk.val : ℝ) := by
        exact_mod_cast (by omega : j1.val + 1 < jk.val)
      linarith
    · -- `g₁` is falling (`nB < g₁.val`); find rising step `k < nB` covering `h₁`.
      have hg1_fall : nB < g₁.val := by omega
      obtain ⟨k, hk_lt, hk_lo, hk_hi⟩ := hu.exists_rise_step_covering hr_sum_u hr_sum_v hh₁0 hh₁1
      let jk : Fin (nB + nC + 3) := ⟨k.val + insCount g_max g₁ g₂ (k.val + 1), by
        have := insCount_le_three g_max g₁ g₂ (k.val + 1); omega⟩
      have hg2_lt_g1 : g₂.val < g₁.val := by
        by_contra hge2
        have hgt2 : g₁.val < g₂.val := by
          have : g₁.val ≠ g₂.val := fun h ↦ hg12 (Fin.ext h)
          omega
        linarith [hu.v_strictAnti_fall (le_of_lt hg1_fall) hgt2 (le_of_lt g₂.isLt)]
      have hk_lt_g2 : k.val < g₂.val := by
        by_cases hg2_rise : g₂.val < nB
        · by_contra hle2
          have : (residualVert r g₂.val).2 ≤ (residualVert r k.val).2 := by
            by_cases heq : g₂.val = k.val
            · rw [heq]
            · exact le_of_lt (hu.v_strictMono_rise (by omega) (le_of_lt hk_lt))
          linarith
        · omega
      have hW1 : (if g_max.val < g₁.val then x else 0) +
          (if g₂.val < g₁.val then z else 0) = x + z := by
        simp [g_max, hg1_fall, hg2_lt_g1]
      have hWk : (if g_max.val ≤ k.val then x else 0) +
          (if g₁.val ≤ k.val then y else 0) +
          (if g₂.val ≤ k.val then z else 0) = 0 := by
        simp [g_max, show ¬ (nB ≤ k.val) by omega, show ¬ (g₁.val ≤ k.val) by omega,
          show ¬ (g₂.val ≤ k.val) by omega]
      set θ1 : ℝ := (y - h₁) / y
      have hθ1_0 : 0 ≤ θ1 := div_nonneg (by linarith) (le_of_lt hy)
      have hθ1_1 : θ1 ≤ 1 := (div_le_one hy).mpr (by linarith)
      have hstep_k := hu.1 k hk_lt
      have hvk_succ : (residualVert r (k.val + 1)).2 = (residualVert r k.val).2 + (r k).1 := by
        rw [residualVert_succ r k]; simp only [Prod.snd_add]; linarith
      set θk : ℝ := (h₁ - (residualVert r k.val).2) / (r k).1
      have hθk_0 : 0 ≤ θk := div_nonneg (by linarith) (le_of_lt hstep_k.2)
      have hθk_1 : θk ≤ 1 := (div_le_one hstep_k.2).mpr (by linarith)
      have hw1 : s.walk π ((j1.val : ℝ) + θ1) = (h₁, h₁) := by
        rw [walk_on_edge_Icc s π j1 hθ1_0 hθ1_1, hins1_wp.1, hins1_wp.2, hW1]
        have hfall1 := hu.u_add_v_eq_two_of_ge hr_sum_u hr_sum_v
          (le_of_lt hg1_fall) (le_of_lt g₁.isLt)
        ext
        · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, θ1]
          field_simp [ne_of_gt hy]; linarith
        · simp [h₁]
      have hwk : s.walk π ((jk.val : ℝ) + θk) = (h₁, h₁) := by
        rw [walk_on_edge_Icc s π jk hθk_0 hθk_1, (hstep_wp k).1, (hstep_wp k).2, hWk]
        have hrise_k := hu.u_eq_v_of_le (le_of_lt hk_lt)
        ext
        · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, θk]
          field_simp [ne_of_gt hstep_k.2]; linarith
        · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, θk]
          have hrk2 : (r k).2 = (r k).1 := hstep_k.1.symm
          rw [hrk2]; field_simp [ne_of_gt hstep_k.2]; ring
      have hgap : jk.val + 2 ≤ j1.val := by
        have hinc : insCount g_max g₁ g₂ (k.val + 1) + 1 ≤ insCount g_max g₁ g₂ g₁.val := by
          unfold insCount
          have h1 : ¬ (g_max.val < k.val + 1) := by simp [g_max]; omega
          have h2 : g_max.val < g₁.val := by simp [g_max]; omega
          have h3 : ¬ (g₁.val < k.val + 1) := by omega
          have h4 : ¬ (g₁.val < g₁.val) := lt_irrefl _
          have h5 : (if g₂.val < k.val + 1 then 1 else 0) ≤
              (if g₂.val < g₁.val then 1 else 0) := by split_ifs <;> omega
          simp only [h1, h2, h3, h4, ↓reduceIte]; omega
        change k.val + insCount g_max g₁ g₂ (k.val + 1) + 2 ≤
          g₁.val + insCount g_max g₁ g₂ g₁.val
        omega
      have hj1_lt : j1.val + 1 < nB + nC + 3 := by
        have hcnt : insCount g_max g₁ g₂ g₁.val ≤ 2 := by
          unfold insCount; simp only [lt_irrefl, ↓reduceIte]; split_ifs <;> omega
        change g₁.val + insCount g_max g₁ g₂ g₁.val + 1 < nB + nC + 3
        omega
      have htk_mem : (jk.val : ℝ) + θk ∈ Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ) := by
        refine ⟨by positivity, ?_⟩
        have hle : (jk.val : ℝ) + θk ≤ ((jk.val + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact hle.trans_lt (by exact_mod_cast (by omega : jk.val + 1 < nB + nC + 3))
      have ht1_mem : (j1.val : ℝ) + θ1 ∈ Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ) := by
        refine ⟨by positivity, ?_⟩
        have hle : (j1.val : ℝ) + θ1 ≤ ((j1.val + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact hle.trans_lt (by exact_mod_cast hj1_lt)
      have heq := hinj htk_mem ht1_mem (hwk.trans hw1.symm)
      have hlt_real : (jk.val : ℝ) + 1 < (j1.val : ℝ) := by
        exact_mod_cast (by omega : jk.val + 1 < j1.val)
      linarith
  -- Part 2: prove `1 - h₂ < x`, using `hy_lt : y < h₁ < h₂`.
  refine ⟨hy_lt, ?_⟩
  by_contra hge
  push Not at hge
  let j2 : Fin (nB + nC + 3) := ⟨g₂.val + insCount g_max g₁ g₂ g₂.val, by
    have := insCount_le_three g_max g₁ g₂ g₂.val; omega⟩
  by_cases hg2_rise : g₂.val < nB
  · -- `g₂` is rising; find falling step `k ≥ nB` covering height `h₂`.
    obtain ⟨k, hk_ge, hk_lo, hk_hi⟩ := hu.exists_fall_step_covering hr_sum_u hr_sum_v hh₂0 hh₂1
    let jk : Fin (nB + nC + 3) := ⟨k.val + insCount g_max g₁ g₂ (k.val + 1), by
      have := insCount_le_three g_max g₁ g₂ (k.val + 1); omega⟩
    have hg1_iff : g₁.val < g₂.val ↔ g₁.val ≤ k.val := by
      constructor
      · intro h; omega
      · intro h
        by_cases hg1_rise : g₁.val < nB
        · by_contra hge1
          have hgt1 : g₂.val < g₁.val := by
            have : g₁.val ≠ g₂.val := fun heq ↦ hg12 (Fin.ext heq)
            omega
          linarith [hu.v_strictMono_rise hgt1 (le_of_lt hg1_rise)]
        · have : (residualVert r k.val).2 ≤ (residualVert r g₁.val).2 := by
            by_cases heq : g₁.val = k.val
            · rw [heq]
            · exact le_of_lt (hu.v_strictAnti_fall (by omega : nB ≤ g₁.val)
                (by omega : g₁.val < k.val) (le_of_lt k.isLt))
          linarith
    set Y : ℝ := if g₁.val < g₂.val then y else 0
    have hW2 : (if g_max.val < g₂.val then x else 0) +
        (if g₁.val < g₂.val then y else 0) = Y := by
      simp [g_max, show ¬ (nB < g₂.val) by omega, Y]
    have hWk : (if g_max.val ≤ k.val then x else 0) +
        (if g₁.val ≤ k.val then y else 0) +
        (if g₂.val ≤ k.val then z else 0) = x + z + Y := by
      simp [g_max, hk_ge, show g₂.val ≤ k.val by omega, Y, hg1_iff]; ring
    set u_pt : ℝ := 2 - h₂ - 2 * (x + z + Y)
    set θ2 : ℝ := (h₂ - 2 * Y - u_pt) / (2 * z)
    have hθ2_0 : 0 ≤ θ2 := div_nonneg (by simp [u_pt]; linarith) (by linarith)
    have hθ2_1 : θ2 ≤ 1 := (div_le_one (by linarith)).mpr (by simp [u_pt]; linarith)
    have hstep_k := hu.2 k hk_ge
    have hvk_succ : (residualVert r (k.val + 1)).2 = (residualVert r k.val).2 - (r k).1 := by
      rw [residualVert_succ r k]; simp only [Prod.snd_add]; linarith
    set θk : ℝ := ((residualVert r k.val).2 - h₂) / (r k).1
    have hθk_0 : 0 ≤ θk := div_nonneg (by linarith) (le_of_lt hstep_k.2)
    have hθk_1 : θk ≤ 1 := (div_le_one hstep_k.2).mpr (by linarith)
    have hw2 : s.walk π ((j2.val : ℝ) + θ2) = (u_pt, h₂) := by
      rw [walk_on_edge_Icc s π j2 hθ2_0 hθ2_1, hins2_wp.1, hins2_wp.2, hW2]
      have hu2 := hu.u_eq_v_of_le (le_of_lt hg2_rise)
      ext
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, θ2]
        field_simp [ne_of_gt hz]; linarith
      · simp [h₂]
    have hwk : s.walk π ((jk.val : ℝ) + θk) = (u_pt, h₂) := by
      rw [walk_on_edge_Icc s π jk hθk_0 hθk_1, (hstep_wp k).1, (hstep_wp k).2, hWk]
      have hfall_k := hu.u_add_v_eq_two_of_ge hr_sum_u hr_sum_v hk_ge (le_of_lt k.isLt)
      ext
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, θk, u_pt]
        field_simp [ne_of_gt hstep_k.2]; linarith
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, θk]
        have hrk2 : (r k).2 = -(r k).1 := by linarith
        rw [hrk2]; field_simp [ne_of_gt hstep_k.2]; ring
    have hgap : j2.val + 2 ≤ jk.val := by
      have hinc : insCount g_max g₁ g₂ g₂.val + 2 ≤ insCount g_max g₁ g₂ (k.val + 1) := by
        unfold insCount
        have h1 : g_max.val < k.val + 1 := by simp [g_max]; omega
        have h2 : ¬ (g_max.val < g₂.val) := by simp [g_max]; omega
        have h3 : g₂.val < k.val + 1 := by omega
        have h4 : ¬ (g₂.val < g₂.val) := lt_irrefl _
        have h5 : (if g₁.val < g₂.val then 1 else 0) ≤
            (if g₁.val < k.val + 1 then 1 else 0) := by split_ifs <;> omega
        simp only [h1, h2, h3, h4, ↓reduceIte]; omega
      change g₂.val + insCount g_max g₁ g₂ g₂.val + 2 ≤
        k.val + insCount g_max g₁ g₂ (k.val + 1)
      omega
    have ht2_mem : (j2.val : ℝ) + θ2 ∈ Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ) := by
      refine ⟨by positivity, ?_⟩
      have hle : (j2.val : ℝ) + θ2 ≤ ((j2.val + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact hle.trans_lt (by exact_mod_cast (by omega : j2.val + 1 < nB + nC + 3))
    have htk_lt : (jk.val : ℝ) + θk < (nB + nC + 3 : ℕ) := by
      by_cases hlast : jk.val + 1 < nB + nC + 3
      · have hle : (jk.val : ℝ) + θk ≤ ((jk.val + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact hle.trans_lt (by exact_mod_cast hlast)
      · have hk_last : k.val + 1 = nB + nC := by
          have := insCount_le_three g_max g₁ g₂ (k.val + 1)
          change ¬ (k.val + insCount g_max g₁ g₂ (k.val + 1) + 1 < nB + nC + 3) at hlast
          omega
        have hvk1 : (residualVert r (k.val + 1)).2 = 0 := by
          rw [hk_last, residualVert_end_coords r hr_sum_u hr_sum_v]
        have hθk_lt1 : θk < 1 := (div_lt_one hstep_k.2).mpr (by linarith)
        have hj_le : (jk.val : ℝ) + 1 ≤ (nB + nC + 3 : ℕ) := by exact_mod_cast jk.isLt
        linarith
    have htk_mem : (jk.val : ℝ) + θk ∈ Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ) :=
      ⟨by positivity, htk_lt⟩
    have heq := hinj ht2_mem htk_mem (hw2.trans hwk.symm)
    have hlt_real : (j2.val : ℝ) + 1 < (jk.val : ℝ) := by
      exact_mod_cast (by omega : j2.val + 1 < jk.val)
    linarith
  · -- `g₂` is falling (`nB < g₂.val`); find rising step `k < nB` covering `h₂`.
    have hg2_fall : nB < g₂.val := by omega
    obtain ⟨k, hk_lt, hk_lo, hk_hi⟩ := hu.exists_rise_step_covering hr_sum_u hr_sum_v hh₂0 hh₂1
    let jk : Fin (nB + nC + 3) := ⟨k.val + insCount g_max g₁ g₂ (k.val + 1), by
      have := insCount_le_three g_max g₁ g₂ (k.val + 1); omega⟩
    have hg1_iff : g₁.val < g₂.val ↔ g₁.val ≤ k.val := by
      constructor
      · intro h
        by_cases hg1_rise : g₁.val < nB
        · by_contra hgt
          have : (residualVert r (k.val + 1)).2 ≤ (residualVert r g₁.val).2 := by
            by_cases heq : k.val + 1 = g₁.val
            · rw [heq]
            · exact le_of_lt (hu.v_strictMono_rise (by omega) (le_of_lt hg1_rise))
          linarith
        · linarith [hu.v_strictAnti_fall (by omega : nB ≤ g₁.val) h (le_of_lt g₂.isLt)]
      · intro h; omega
    set Y : ℝ := if g₁.val < g₂.val then y else 0
    have hW2 : (if g_max.val < g₂.val then x else 0) +
        (if g₁.val < g₂.val then y else 0) = x + Y := by
      simp [g_max, hg2_fall, Y]
    have hWk : (if g_max.val ≤ k.val then x else 0) +
        (if g₁.val ≤ k.val then y else 0) +
        (if g₂.val ≤ k.val then z else 0) = Y := by
      simp [g_max, show ¬ (nB ≤ k.val) by omega, show ¬ (g₂.val ≤ k.val) by omega, Y, hg1_iff]
    set u_pt : ℝ := h₂ - 2 * Y
    set θ2 : ℝ := (2 - h₂ - 2 * (x + Y) - u_pt) / (2 * z)
    have hθ2_0 : 0 ≤ θ2 := div_nonneg (by simp [u_pt]; linarith) (by linarith)
    have hθ2_1 : θ2 ≤ 1 := (div_le_one (by linarith)).mpr (by simp [u_pt]; linarith)
    have hstep_k := hu.1 k hk_lt
    have hvk_succ : (residualVert r (k.val + 1)).2 = (residualVert r k.val).2 + (r k).1 := by
      rw [residualVert_succ r k]; simp only [Prod.snd_add]; linarith
    set θk : ℝ := (h₂ - (residualVert r k.val).2) / (r k).1
    have hθk_0 : 0 ≤ θk := div_nonneg (by linarith) (le_of_lt hstep_k.2)
    have hθk_1 : θk ≤ 1 := (div_le_one hstep_k.2).mpr (by linarith)
    have hw2 : s.walk π ((j2.val : ℝ) + θ2) = (u_pt, h₂) := by
      rw [walk_on_edge_Icc s π j2 hθ2_0 hθ2_1, hins2_wp.1, hins2_wp.2, hW2]
      have hfall2 := hu.u_add_v_eq_two_of_ge hr_sum_u hr_sum_v
        (le_of_lt hg2_fall) (le_of_lt g₂.isLt)
      ext
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, θ2]
        field_simp [ne_of_gt hz]; linarith
      · simp [h₂]
    have hwk : s.walk π ((jk.val : ℝ) + θk) = (u_pt, h₂) := by
      rw [walk_on_edge_Icc s π jk hθk_0 hθk_1, (hstep_wp k).1, (hstep_wp k).2, hWk]
      have hrise_k := hu.u_eq_v_of_le (le_of_lt hk_lt)
      ext
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, θk, u_pt]
        field_simp [ne_of_gt hstep_k.2]; linarith
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, θk]
        have hrk2 : (r k).2 = (r k).1 := hstep_k.1.symm
        rw [hrk2]; field_simp [ne_of_gt hstep_k.2]; ring
    have hgap : jk.val + 2 ≤ j2.val := by
      have hinc : insCount g_max g₁ g₂ (k.val + 1) + 1 ≤ insCount g_max g₁ g₂ g₂.val := by
        unfold insCount
        have h1 : ¬ (g_max.val < k.val + 1) := by simp [g_max]; omega
        have h2 : g_max.val < g₂.val := by simp [g_max]; omega
        have h3 : ¬ (g₂.val < k.val + 1) := by omega
        have h4 : ¬ (g₂.val < g₂.val) := lt_irrefl _
        have h5 : (if g₁.val < k.val + 1 then 1 else 0) ≤
            (if g₁.val < g₂.val then 1 else 0) := by split_ifs <;> omega
        simp only [h1, h2, h3, h4, ↓reduceIte]; omega
      change k.val + insCount g_max g₁ g₂ (k.val + 1) + 2 ≤
        g₂.val + insCount g_max g₁ g₂ g₂.val
      omega
    have hj2_lt : j2.val + 1 < nB + nC + 3 := by
      have hcnt : insCount g_max g₁ g₂ g₂.val ≤ 2 := by
        unfold insCount; simp only [lt_irrefl, ↓reduceIte]; split_ifs <;> omega
      change g₂.val + insCount g_max g₁ g₂ g₂.val + 1 < nB + nC + 3
      omega
    have htk_mem : (jk.val : ℝ) + θk ∈ Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ) := by
      refine ⟨by positivity, ?_⟩
      have hle : (jk.val : ℝ) + θk ≤ ((jk.val + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact hle.trans_lt (by exact_mod_cast (by omega : jk.val + 1 < nB + nC + 3))
    have ht2_mem : (j2.val : ℝ) + θ2 ∈ Set.Ico (0 : ℝ) (nB + nC + 3 : ℕ) := by
      refine ⟨by positivity, ?_⟩
      have hle : (j2.val : ℝ) + θ2 ≤ ((j2.val + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact hle.trans_lt (by exact_mod_cast hj2_lt)
    have heq := hinj htk_mem ht2_mem (hwk.trans hw2.symm)
    have hlt_real : (jk.val : ℝ) + 1 < (j2.val : ℝ) := by
      exact_mod_cast (by omega : jk.val + 1 < j2.val)
    linarith

/-- **Unimodal `g_min`-anchored necessity (Theorem D, second half)**:
By vertical reflection `reflectV` and cyclic shift by `nB`,
if the `g_min`-anchored walk `(g_min ← y, g₁ ← x, g₂ ← z)` (with `h₁ < h₂`)
is simple, then `z < 1 - h₂` and `h₁ < y`. -/
theorem unimodal_threeInsert_min_necessary {nB nC : ℕ}
    (r : Fin (nB + nC) → Plane)
    (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0)
    (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxyz : x + y + z = 1)
    {g₁ g₂ : Fin (nB + nC)}
    (hg₁0 : g₁.val ≠ 0) (hg₁B : g₁.val ≠ nB)
    (hg₂0 : g₂.val ≠ 0) (hg₂B : g₂.val ≠ nB)
    (hg12 : g₁ ≠ g₂)
    (hh12 : (residualVert r g₁.val).2 < (residualVert r g₂.val).2)
    (hsimp : (threeInsertStepList r hu.u_pos hr_sum_u hr_sum_v hy hx hz
        (by linarith)).IsSimpleWalk (threeInsertPerm ⟨0, by omega⟩ g₁ g₂)) :
    z < 1 - (residualVert r g₂.val).2 ∧ (residualVert r g₁.val).2 < y := by
  have : NeZero (nB + nC) := ⟨by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin (nB + nC)) ≠ g₁ := fun h ↦ hg₁0 (congrArg Fin.val h).symm
  have h02 : (⟨0, by omega⟩ : Fin (nB + nC)) ≠ g₂ := fun h ↦ hg₂0 (congrArg Fin.val h).symm
  let r1 : Fin (nB + nC) → Plane := fun i ↦ reflectV (r i)
  have hr1_u : ∀ i, 0 < (r1 i).1 := fun i ↦ hu.u_pos i
  have hr1_sum_u : ∑ i, (r1 i).1 = 2 := hr_sum_u
  have hr1_sum_v : ∑ i, (r1 i).2 = 0 := by
    simp [r1, reflectV, Finset.sum_neg_distrib, hr_sum_v]
  have hsimp1 : (threeInsertStepList r1 hr1_u hr1_sum_u hr1_sum_v hy hx hz
      (by linarith)).IsSimpleWalk (threeInsertPerm ⟨0, by omega⟩ g₁ g₂) := by
    have heq : threeInsertStepList r1 hr1_u hr1_sum_u hr1_sum_v hy hx hz (by linarith) =
        (threeInsertStepList r hu.u_pos hr_sum_u hr_sum_v hy hx hz (by linarith)).mapLinear
          reflectV := by
      apply stepList_eq_of_steps_eq; funext i
      simp only [StepList.mapLinear, threeInsertStepList, r1]
      split_ifs <;> simp [reflectV]
    rw [heq]
    exact (StepList.isSimpleWalk_mapLinear _ reflectV _).mpr hsimp
  let sh : Fin (nB + nC) := ⟨nB, by omega⟩
  let r2_raw := shiftResidual r1 sh
  have hcast : nC + nB = nB + nC := add_comm nC nB
  let r2 : Fin (nC + nB) → Plane := fun i ↦ r2_raw (Fin.cast hcast i)
  have hu2 : IsUnimodalResidual nC nB r2 := by
    constructor
    · intro i hi
      have hidx : (Fin.cast hcast i + sh).val = i.val + nB := by
        simp only [Fin.val_add, Fin.val_cast, sh]
        rw [Nat.mod_eq_of_lt (by omega)]
      have hge : nB ≤ (Fin.cast hcast i + sh).val := by omega
      have h := hu.2 (Fin.cast hcast i + sh) hge
      simp only [r2, r2_raw, shiftResidual, r1, reflectV, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      exact ⟨by linarith, h.2⟩
    · intro i hi
      have hidx : (Fin.cast hcast i + sh).val = i.val - nC := by
        simp only [Fin.val_add, Fin.val_cast, sh]
        have h1 : i.val + nB = (nB + nC) + (i.val - nC) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hlt : (Fin.cast hcast i + sh).val < nB := by omega
      have h := hu.1 (Fin.cast hcast i + sh) hlt
      simp only [r2, r2_raw, shiftResidual, r1, reflectV, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      exact ⟨by linarith, h.2⟩
  have hr2_raw_u : ∀ i, 0 < (r2_raw i).1 := fun i ↦ hr1_u (i + sh)
  have hr2_raw_sum_u : ∑ i, (r2_raw i).1 = 2 := by
    simpa [r2_raw, shiftResidual] using
      (Equiv.sum_comp (Equiv.addRight sh) (fun i ↦ (r1 i).1)).trans hr1_sum_u
  have hr2_raw_sum_v : ∑ i, (r2_raw i).2 = 0 := by
    simpa [r2_raw, shiftResidual] using
      (Equiv.sum_comp (Equiv.addRight sh) (fun i ↦ (r1 i).2)).trans hr1_sum_v
  have hr2_sum_u : ∑ i, (r2 i).1 = 2 := by
    simpa [r2] using (Equiv.sum_comp (finCongr hcast) (fun i ↦ (r2_raw i).1)).trans hr2_raw_sum_u
  have hr2_sum_v : ∑ i, (r2 i).2 = 0 := by
    simpa [r2] using (Equiv.sum_comp (finCongr hcast) (fun i ↦ (r2_raw i).2)).trans hr2_raw_sum_v
  have hsimp2_raw := (isSimpleWalk_threeInsert_shift r1 hr1_u hr1_sum_u hr1_sum_v
    hy hx hz (by linarith) ⟨0, by omega⟩ g₁ g₂ sh).mpr hsimp1
  have hheight_r1 : ∀ (k : ℕ), k ≤ nB + nC →
      (residualVert r1 k).2 = -(residualVert r k).2 := by
    intro k hk
    induction k with
    | zero => simp [residualVert_zero]
    | succ k ih =>
      have hlt : k < nB + nC := by omega
      rw [show k + 1 = (⟨k, hlt⟩ : Fin (nB + nC)).val + 1 from rfl,
        residualVert_succ r1 ⟨k, hlt⟩, residualVert_succ r ⟨k, hlt⟩]
      have hstep : (r1 ⟨k, hlt⟩).2 = -(r ⟨k, hlt⟩).2 := rfl
      simp only [Prod.snd_add, hstep]
      linarith [ih (by omega)]
  have hheight_r2 : ∀ (g : Fin (nB + nC)),
      (residualVert r2_raw (g - sh).val).2 = 1 - (residualVert r g.val).2 := by
    intro g
    have hshift := gapHeight_shiftResidual r1 hr1_sum_v sh (g - sh)
    simp only [sub_add_cancel] at hshift
    rw [residualVert_snd_eq_gapHeight, hshift, ← residualVert_snd_eq_gapHeight,
      ← residualVert_snd_eq_gapHeight, hheight_r1 g.val (le_of_lt g.isLt),
      hheight_r1 sh.val (le_of_lt sh.isLt)]
    have hpeak := hu.v_peak hr_sum_u hr_sum_v
    change -(residualVert r g.val).2 - -(residualVert r nB).2 = 1 - (residualVert r g.val).2
    linarith
  have hg0_shift : (⟨0, by omega⟩ - sh : Fin (nB + nC)).val = nC := by
    rw [Fin.val_sub]
    simp only [sh]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  let g₁' : Fin (nC + nB) := Fin.cast hcast.symm (g₂ - sh)
  let g₂' : Fin (nC + nB) := Fin.cast hcast.symm (g₁ - sh)
  have hvertex_cast : ∀ k, (residualVert r2 k).2 = (residualVert r2_raw k).2 := by
    intro k
    induction k with
    | zero => simp [residualVert_zero]
    | succ k ih =>
      by_cases hlt : k < nC + nB
      · rw [show k + 1 = (⟨k, hlt⟩ : Fin (nC + nB)).val + 1 from rfl,
          residualVert_succ r2 ⟨k, hlt⟩,
          show k + 1 = (⟨k, by omega⟩ : Fin (nB + nC)).val + 1 from rfl,
          residualVert_succ r2_raw ⟨k, by omega⟩]
        simp only [Prod.snd_add, r2, ih]; rfl
      · unfold residualVert
        have hf1 : (Finset.univ.filter fun i : Fin (nC + nB) ↦ i.val < k + 1) = Finset.univ := by
          ext i; simp; omega
        have hf2 : (Finset.univ.filter fun i : Fin (nB + nC) ↦ i.val < k + 1) = Finset.univ := by
          ext i; simp; omega
        rw [hf1, hf2, Prod.snd_sum, Prod.snd_sum, hr2_sum_v, hr2_raw_sum_v]
  have hh1' : (residualVert r2 g₁'.val).2 = 1 - (residualVert r g₂.val).2 := by
    rw [hvertex_cast]; simpa [g₁'] using hheight_r2 g₂
  have hh2' : (residualVert r2 g₂'.val).2 = 1 - (residualVert r g₁.val).2 := by
    rw [hvertex_cast]; simpa [g₂'] using hheight_r2 g₁
  have hsimp_swap : (threeInsertStepList r2_raw hr2_raw_u hr2_raw_sum_u hr2_raw_sum_v
      hy hz hx (by linarith)).IsSimpleWalk
      (threeInsertPerm (⟨0, by omega⟩ - sh) (g₂ - sh) (g₁ - sh)) := by
    let τ : Equiv.Perm (Fin (nB + nC + 3)) :=
      Equiv.swap ⟨nB + nC + 1, by omega⟩ ⟨nB + nC + 2, by omega⟩
    have hs_eq : threeInsertStepList r2_raw hr2_raw_u hr2_raw_sum_u hr2_raw_sum_v hy hz hx
        (by linarith) =
        (threeInsertStepList r2_raw hr2_raw_u hr2_raw_sum_u hr2_raw_sum_v hy hx hz
          (by linarith)).relabel τ := by
      apply stepList_eq_of_steps_eq; funext i
      simp only [StepList.relabel, threeInsertStepList, τ]
      by_cases hi : i.val < nB + nC
      · have hne1 : i ≠ ⟨nB + nC + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne2 : i ≠ ⟨nB + nC + 2, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; simp [hi]
      · by_cases hi0 : i.val = nB + nC
        · have hne1 : i ≠ ⟨nB + nC + 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : i ≠ ⟨nB + nC + 2, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; simp [hi0]
        · by_cases hi1 : i.val = nB + nC + 1
          · have hieq : i = ⟨nB + nC + 1, by omega⟩ := Fin.ext hi1
            rw [hieq, Equiv.swap_apply_left]; simp
          · have hi2 : i.val = nB + nC + 2 := by omega
            have hieq : i = ⟨nB + nC + 2, by omega⟩ := Fin.ext hi2
            rw [hieq, Equiv.swap_apply_right]; simp
    have hperm_eq : τ * threeInsertPerm (⟨0, by omega⟩ - sh) (g₂ - sh) (g₁ - sh) =
        threeInsertPerm (⟨0, by omega⟩ - sh) (g₁ - sh) (g₂ - sh) := by
      have h01' : (⟨0, by omega⟩ - sh : Fin (nB + nC)) ≠ g₁ - sh := fun h ↦
        h01 (sub_left_inj.mp h)
      have h02' : (⟨0, by omega⟩ - sh : Fin (nB + nC)) ≠ g₂ - sh := fun h ↦
        h02 (sub_left_inj.mp h)
      have h12' : g₁ - sh ≠ g₂ - sh := fun h ↦ hg12 (sub_left_inj.mp h)
      have hlist : (threeInsertList (⟨0, by omega⟩ - sh) (g₂ - sh) (g₁ - sh)).map τ =
          threeInsertList (⟨0, by omega⟩ - sh) (g₁ - sh) (g₂ - sh) := by
        unfold threeInsertList
        rw [List.map_flatMap]
        refine List.flatMap_congr fun j _ ↦ ?_
        have hfix_j : τ ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hfix_0 : τ ⟨nB + nC, by omega⟩ = ⟨nB + nC, by omega⟩ := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hτ1 : τ ⟨nB + nC + 1, by omega⟩ = ⟨nB + nC + 2, by omega⟩ :=
          Equiv.swap_apply_left _ _
        have hτ2 : τ ⟨nB + nC + 2, by omega⟩ = ⟨nB + nC + 1, by omega⟩ :=
          Equiv.swap_apply_right _ _
        rw [List.map_append, List.map_append, List.map_append, List.map_cons, List.map_nil, hfix_j]
        by_cases hj0 : j = ⟨0, by omega⟩ - sh
        · have hj1 : j ≠ g₁ - sh := hj0 ▸ h01'
          have hj2 : j ≠ g₂ - sh := hj0 ▸ h02'
          simp only [ite_eq_left hj0, ite_eq_right hj1, ite_eq_right hj2,
            List.map_cons, List.map_nil, hfix_0]
        · by_cases hj1 : j = g₁ - sh
          · have hj2 : j ≠ g₂ - sh := hj1 ▸ h12'
            simp only [ite_eq_right hj0, ite_eq_left hj1, ite_eq_right hj2,
              List.map_cons, List.map_nil, List.nil_append, List.append_nil, hτ2]
          · by_cases hj2 : j = g₂ - sh
            · simp only [ite_eq_right hj0, ite_eq_right hj1, ite_eq_left hj2,
                List.map_cons, List.map_nil, List.nil_append, List.append_nil, hτ1]
            · simp only [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hj2,
                List.map_nil, List.nil_append]
      ext j
      change (τ ((threeInsertList (⟨0, by omega⟩ - sh) (g₂ - sh) (g₁ - sh))[j.val]'(by
        rw [threeInsertList_length]; exact j.isLt))).val =
        ((threeInsertList (⟨0, by omega⟩ - sh) (g₁ - sh) (g₂ - sh))[j.val]'(by
          rw [threeInsertList_length]; exact j.isLt)).val
      congr 1
      have hmap : τ ((threeInsertList (⟨0, by omega⟩ - sh) (g₂ - sh) (g₁ - sh))[j.val]'(by
          rw [threeInsertList_length]; exact j.isLt)) =
        ((threeInsertList (⟨0, by omega⟩ - sh) (g₂ - sh) (g₁ - sh)).map τ)[j.val]'(by
          simp [threeInsertList_length, j.isLt]) := by
        simp [List.getElem_map]
      rw [hmap]
      congr 1
    rw [hs_eq, StepList.isSimpleWalk_relabel, hperm_eq]
    exact hsimp2_raw
  have hfin_eq : (⟨nC, by omega⟩ : Fin (nC + nB)) =
      Fin.cast hcast.symm (⟨0, by omega⟩ - sh) := by
    apply Fin.ext
    simpa [Fin.val_cast] using hg0_shift.symm
  have hcast_simp : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (rA : Fin m₂ → Plane)
      (huA : ∀ i, 0 < (rA i).1) (hsuA : ∑ i, (rA i).1 = 2) (hsvA : ∑ i, (rA i).2 = 0)
      (gA₀ gA₁ gA₂ : Fin m₂),
      (threeInsertStepList rA huA hsuA hsvA hy hz hx (by linarith)).IsSimpleWalk
        (threeInsertPerm gA₀ gA₁ gA₂) →
      (threeInsertStepList (fun i : Fin m₁ ↦ rA (Fin.cast hm i))
        (fun i ↦ huA (Fin.cast hm i))
        ((Equiv.sum_comp (finCongr hm) (fun i ↦ (rA i).1)).trans hsuA)
        ((Equiv.sum_comp (finCongr hm) (fun i ↦ (rA i).2)).trans hsvA)
        hy hz hx (by linarith)).IsSimpleWalk
        (threeInsertPerm (Fin.cast hm.symm gA₀) (Fin.cast hm.symm gA₁) (Fin.cast hm.symm gA₂)) := by
    intro m₁ m₂ hm
    subst hm
    intro rA huA hsuA hsvA gA₀ gA₁ gA₂ h
    exact h
  have hsimp2 : (threeInsertStepList r2 hu2.u_pos hr2_sum_u hr2_sum_v hy hz hx
      (by linarith)).IsSimpleWalk (threeInsertPerm ⟨nC, by omega⟩ g₁' g₂') := by
    rw [hfin_eq]
    exact hcast_simp hcast r2_raw hr2_raw_u hr2_raw_sum_u hr2_raw_sum_v
      (⟨0, by omega⟩ - sh) (g₂ - sh) (g₁ - sh) hsimp_swap
  have hg1'0 : g₁'.val ≠ 0 := by
    simp only [g₁', Fin.val_cast]
    intro heq
    have : g₂ = sh := sub_eq_zero.mp (Fin.ext heq)
    exact hg₂B (congrArg Fin.val this)
  have hg1'C : g₁'.val ≠ nC := by
    simp only [g₁', Fin.val_cast]
    intro heq
    have : g₂ - sh = ⟨0, by omega⟩ - sh := Fin.ext (by rw [heq, hg0_shift])
    have : g₂ = ⟨0, by omega⟩ := by simpa using this
    exact hg₂0 (congrArg Fin.val this)
  have hg2'0 : g₂'.val ≠ 0 := by
    simp only [g₂', Fin.val_cast]
    intro heq
    have : g₁ = sh := sub_eq_zero.mp (Fin.ext heq)
    exact hg₁B (congrArg Fin.val this)
  have hg2'C : g₂'.val ≠ nC := by
    simp only [g₂', Fin.val_cast]
    intro heq
    have : g₁ - sh = ⟨0, by omega⟩ - sh := Fin.ext (by rw [heq, hg0_shift])
    have : g₁ = ⟨0, by omega⟩ := by simpa using this
    exact hg₁0 (congrArg Fin.val this)
  have hg12' : g₁' ≠ g₂' := by
    intro h
    have : g₂ - sh = g₁ - sh := by simpa [g₁', g₂'] using h
    exact hg12 (by simpa using this.symm)
  have hres := unimodal_threeInsert_max_necessary r2 hu2 hr2_sum_u hr2_sum_v hC hB
    hy hz hx (by linarith) hg1'0 hg1'C hg2'0 hg2'C hg12' (by linarith) hsimp2
  rw [hh1', hh2'] at hres
  exact ⟨hres.1, by linarith [hres.2]⟩

end UnimodalGeometry

section UnimodalBound

/-- The unimodal per-pair upper bound `F(h₁, 1 - h₂)` from Theorem D. -/
noncomputable def unimodalPairBound (a : Fin 3 → ℝ) (h₁ h₂ : ℝ) : ℕ :=
  open Classical in
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((if a j < h₁ ∧ 1 - h₂ < a i then 1 else 0) +
      (if a j < 1 - h₂ ∧ h₁ < a i then 1 else 0))

/-- In a `k = 1` unimodal residual chain, for any two interior gaps `g₁, g₂` with
`h₁ < h₂`, the number of simple three-run assignments on `{g₁, g₂}` (out of 12)
is at most `unimodalPairBound a h₁ h₂`. -/
theorem card_simple_threeInsert_pair_le_unimodal {nB nC : ℕ}
    (r : Fin (nB + nC) → Plane)
    (hu : IsUnimodalResidual nB nC r)
    (hr_sum_u : ∑ i, (r i).1 = 2) (hr_sum_v : ∑ i, (r i).2 = 0)
    (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = 1)
    {g₁ g₂ : Fin (nB + nC)}
    (hg₁0 : g₁.val ≠ 0) (hg₁B : g₁.val ≠ nB)
    (hg₂0 : g₂.val ≠ 0) (hg₂B : g₂.val ≠ nB)
    (hg12 : g₁ ≠ g₂)
    (hh12 : (residualVert r g₁.val).2 < (residualVert r g₂.val).2) :
    open Classical in
    ∑ σ : Equiv.Perm (Fin 3),
      ((if IsSimpleThreeInsertAssignment r hu.u_pos hr_sum_u hr_sum_v
          ⟨nB, by omega⟩ ⟨0, by omega⟩ g₁ g₂ ha ha_sum true σ then 1 else 0) +
       (if IsSimpleThreeInsertAssignment r hu.u_pos hr_sum_u hr_sum_v
          ⟨nB, by omega⟩ ⟨0, by omega⟩ g₁ g₂ ha ha_sum false σ then 1 else 0)) ≤
      unimodalPairBound a (residualVert r g₁.val).2 (residualVert r g₂.val).2 := by
  classical
  have hsum_max : ∑ σ : Equiv.Perm (Fin 3),
      (if IsSimpleThreeInsertAssignment r hu.u_pos hr_sum_u hr_sum_v
        ⟨nB, by omega⟩ ⟨0, by omega⟩ g₁ g₂ ha ha_sum true σ then 1 else 0) ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        (if a j < (residualVert r g₁.val).2 ∧
          1 - (residualVert r g₂.val).2 < a i then 1 else 0) := by
    have hpt : ∀ σ : Equiv.Perm (Fin 3),
        (if IsSimpleThreeInsertAssignment r hu.u_pos hr_sum_u hr_sum_v
          ⟨nB, by omega⟩ ⟨0, by omega⟩ g₁ g₂ ha ha_sum true σ then (1 : ℕ) else 0) ≤
        (if a (σ 1) < (residualVert r g₁.val).2 ∧
          1 - (residualVert r g₂.val).2 < a (σ 0) then 1 else 0) := by
      intro σ
      split_ifs with h1 h2
      · exact le_refl 1
      · exfalso; apply h2
        have hsum3 : a (σ 0) + a (σ 1) + a (σ 2) = 1 := by
          have := Equiv.sum_comp σ a; rw [Fin.sum_univ_three] at this; linarith
        exact unimodal_threeInsert_max_necessary r hu hr_sum_u hr_sum_v hB hC
          (ha (σ 0)) (ha (σ 1)) (ha (σ 2)) hsum3 hg₁0 hg₁B hg₂0 hg₂B hg12 hh12 h1
      · exact Nat.zero_le _
      · exact le_refl 0
    refine (Finset.sum_le_sum fun σ _ ↦ hpt σ).trans (le_of_eq ?_)
    let f : Fin 3 → Fin 3 → ℕ := fun i j ↦
      if a j < (residualVert r g₁.val).2 ∧
        1 - (residualVert r g₂.val).2 < a i then 1 else 0
    change ∑ σ : Equiv.Perm (Fin 3), f (σ 0) (σ 1) =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, f i j
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin 3)) (fun i ↦ Finset.univ.erase i)
      (fun p ↦ f p.1 p.2)]
    refine Finset.sum_bij (fun σ _ ↦ (⟨σ 0, σ 1⟩ : (_ : Fin 3) × Fin 3)) ?_ ?_ ?_ ?_
    · intro σ _
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      exact fun h ↦ absurd (σ.injective h) (by decide)
    · intro σ₁ _ σ₂ _ h
      have h0 : σ₁ 0 = σ₂ 0 := congrArg Sigma.fst h
      have h1 : σ₁ 1 = σ₂ 1 := eq_of_heq (Sigma.mk.inj h).2
      apply Equiv.ext; intro x
      match x with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ =>
        have hne01 : σ₁ 2 ≠ σ₁ 0 := fun heq ↦ absurd (σ₁.injective heq) (by decide)
        have hne11 : σ₁ 2 ≠ σ₁ 1 := fun heq ↦ absurd (σ₁.injective heq) (by decide)
        have hne02 : σ₂ 2 ≠ σ₂ 0 := fun heq ↦ absurd (σ₂.injective heq) (by decide)
        have hne12 : σ₂ 2 ≠ σ₂ 1 := fun heq ↦ absurd (σ₂.injective heq) (by decide)
        have hsum1 : (σ₁ 0).val + (σ₁ 1).val + (σ₁ 2).val = 3 := by
          have := Equiv.sum_comp σ₁ (fun k : Fin 3 ↦ k.val)
          rw [Fin.sum_univ_three] at this; exact this
        have hsum2 : (σ₂ 0).val + (σ₂ 1).val + (σ₂ 2).val = 3 := by
          have := Equiv.sum_comp σ₂ (fun k : Fin 3 ↦ k.val)
          rw [Fin.sum_univ_three] at this; exact this
        apply Fin.ext
        have hv0 := congrArg Fin.val h0
        have hv1 := congrArg Fin.val h1
        change (σ₁ 2).val = (σ₂ 2).val; omega
    · intro ⟨i, j⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hmem
      let k : Fin 3 := ⟨3 - i.val - j.val, by
        have := i.isLt; have := j.isLt
        have hij : i.val ≠ j.val := fun h ↦ hmem (Fin.ext h.symm)
        omega⟩
      have hki : k ≠ i := by
        intro h; have := congrArg Fin.val h; simp only [k] at this
        have := i.isLt; have := j.isLt
        have hij : i.val ≠ j.val := fun h ↦ hmem (Fin.ext h.symm)
        omega
      have hkj : k ≠ j := by
        intro h; have := congrArg Fin.val h; simp only [k] at this
        have := i.isLt; have := j.isLt
        have hij : i.val ≠ j.val := fun h ↦ hmem (Fin.ext h.symm)
        omega
      let g : Fin 3 → Fin 3 := fun x ↦ if x = 0 then i else if x = 1 then j else k
      have hginj : Function.Injective g := by
        intro x y hxy
        match x, y with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hxy (by simpa [g] using hmem.symm)
        | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hxy (by simpa [g] using hki.symm)
        | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hxy (by simpa [g] using hmem)
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hxy (by simpa [g] using hkj.symm)
        | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hxy (by simpa [g] using hki)
        | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hxy (by simpa [g] using hkj)
        | ⟨2, _⟩, ⟨2, _⟩ => rfl
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), Finset.mem_univ _, ?_⟩
      ext <;> simp [g]
    · intro σ _; rfl
  have hsum_min : ∑ σ : Equiv.Perm (Fin 3),
      (if IsSimpleThreeInsertAssignment r hu.u_pos hr_sum_u hr_sum_v
        ⟨nB, by omega⟩ ⟨0, by omega⟩ g₁ g₂ ha ha_sum false σ then 1 else 0) ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        (if a j < 1 - (residualVert r g₂.val).2 ∧
          (residualVert r g₁.val).2 < a i then 1 else 0) := by
    have hpt : ∀ σ : Equiv.Perm (Fin 3),
        (if IsSimpleThreeInsertAssignment r hu.u_pos hr_sum_u hr_sum_v
          ⟨nB, by omega⟩ ⟨0, by omega⟩ g₁ g₂ ha ha_sum false σ then (1 : ℕ) else 0) ≤
        (if a (σ 2) < 1 - (residualVert r g₂.val).2 ∧
          (residualVert r g₁.val).2 < a (σ 0) then 1 else 0) := by
      intro σ
      split_ifs with h1 h2
      · exact le_refl 1
      · exfalso; apply h2
        have hsum3 : a (σ 1) + a (σ 0) + a (σ 2) = 1 := by
          have := Equiv.sum_comp σ a; rw [Fin.sum_univ_three] at this; linarith
        exact unimodal_threeInsert_min_necessary r hu hr_sum_u hr_sum_v hB hC
          (ha (σ 1)) (ha (σ 0)) (ha (σ 2)) hsum3 hg₁0 hg₁B hg₂0 hg₂B hg12 hh12 h1
      · exact Nat.zero_le _
      · exact le_refl 0
    refine (Finset.sum_le_sum fun σ _ ↦ hpt σ).trans (le_of_eq ?_)
    let f : Fin 3 → Fin 3 → ℕ := fun i j ↦
      if a j < 1 - (residualVert r g₂.val).2 ∧
        (residualVert r g₁.val).2 < a i then 1 else 0
    change ∑ σ : Equiv.Perm (Fin 3), f (σ 0) (σ 2) =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, f i j
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin 3)) (fun i ↦ Finset.univ.erase i)
      (fun p ↦ f p.1 p.2)]
    refine Finset.sum_bij (fun σ _ ↦ (⟨σ 0, σ 2⟩ : (_ : Fin 3) × Fin 3)) ?_ ?_ ?_ ?_
    · intro σ _
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      exact fun h ↦ absurd (σ.injective h) (by decide)
    · intro σ₁ _ σ₂ _ h
      have h0 : σ₁ 0 = σ₂ 0 := congrArg Sigma.fst h
      have h2 : σ₁ 2 = σ₂ 2 := eq_of_heq (Sigma.mk.inj h).2
      apply Equiv.ext; intro x
      match x with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ =>
        have hsum1 : (σ₁ 0).val + (σ₁ 1).val + (σ₁ 2).val = 3 := by
          have := Equiv.sum_comp σ₁ (fun k : Fin 3 ↦ k.val)
          rw [Fin.sum_univ_three] at this; exact this
        have hsum2 : (σ₂ 0).val + (σ₂ 1).val + (σ₂ 2).val = 3 := by
          have := Equiv.sum_comp σ₂ (fun k : Fin 3 ↦ k.val)
          rw [Fin.sum_univ_three] at this; exact this
        apply Fin.ext
        have hv0 := congrArg Fin.val h0
        have hv2 := congrArg Fin.val h2
        change (σ₁ 1).val = (σ₂ 1).val; omega
      | ⟨2, _⟩ => exact h2
    · intro ⟨i, j⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hmem
      let k : Fin 3 := ⟨3 - i.val - j.val, by
        have := i.isLt; have := j.isLt
        have hij : i.val ≠ j.val := fun h ↦ hmem (Fin.ext h.symm)
        omega⟩
      have hki : k ≠ i := by
        intro h; have := congrArg Fin.val h; simp only [k] at this
        have := i.isLt; have := j.isLt
        have hij : i.val ≠ j.val := fun h ↦ hmem (Fin.ext h.symm)
        omega
      have hkj : k ≠ j := by
        intro h; have := congrArg Fin.val h; simp only [k] at this
        have := i.isLt; have := j.isLt
        have hij : i.val ≠ j.val := fun h ↦ hmem (Fin.ext h.symm)
        omega
      let g : Fin 3 → Fin 3 := fun x ↦ if x = 0 then i else if x = 2 then j else k
      have hginj : Function.Injective g := by
        intro x y hxy
        match x, y with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hxy (by simpa [g] using hki.symm)
        | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hxy (by simpa [g] using hmem.symm)
        | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hxy (by simpa [g] using hki)
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hxy (by simpa [g] using hkj)
        | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hxy (by simpa [g] using hmem)
        | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hxy (by simpa [g] using hkj.symm)
        | ⟨2, _⟩, ⟨2, _⟩ => rfl
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), Finset.mem_univ _, ?_⟩
      ext <;> simp [g]
    · intro σ _; rfl
  rw [Finset.sum_add_distrib]
  unfold unimodalPairBound
  simp only [Finset.sum_add_distrib]
  exact Nat.add_le_add hsum_max hsum_min

/-- Three-block rotation of a single-ray permutation `σ : Equiv.Perm (Fin n)` with cuts
`0 < p < q < n`: moves the prefix `[0, p)` to the end `[n - p, n)`, shifting `[p, n)` down by `p`.
The new cut positions are `p' = q - p` and `q' = n - p`. -/
def rot3Index (n p : ℕ) (hp : p < n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val + p < n then ⟨i.val + p, h⟩ else ⟨i.val + p - n, by omega⟩
  invFun i :=
    if h : p ≤ i.val then ⟨i.val - p, by omega⟩ else ⟨i.val + n - p, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val + p < n
    · simp only [dite_eq_left h]
      simp
    · simp only [dite_eq_right h]
      have h2 : ¬ (p ≤ i.val + p - n) := by omega
      simp [dite_eq_right h2]; omega
  right_inv i := by
    apply Fin.ext
    by_cases h : p ≤ i.val
    · simp only [dite_eq_left h]
      have h2 : i.val - p + p < n := by omega
      simp [dite_eq_left h2]; omega
    · simp only [dite_eq_right h]
      have h2 : ¬ (i.val + n - p + p < n) := by omega
      simp [dite_eq_right h2]; omega

/-- Set of valid interior cut pairs `(p, q)` with `0 < p < q < n`. -/
def interiorCutPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioo 0 n) ×ˢ (Finset.Ioo 0 n)).filter (fun pq ↦ pq.1 < pq.2)

lemma card_interiorCutPairs (n : ℕ) (hn : 2 ≤ n) :
    2 * (interiorCutPairs n).card = (n - 1) * (n - 2) := by
  have h1 : (interiorCutPairs n).card = (n - 1).choose 2 := by
    have hcard : ((Finset.univ : Finset (Fin (n - 1))).powersetCard 2).card =
        (n - 1).choose 2 := by simp
    rw [← hcard]
    refine Finset.card_bij (fun pq _ ↦ {⟨pq.1 - 1, by
        simp [interiorCutPairs] at *; omega⟩, ⟨pq.2 - 1, by
        simp [interiorCutPairs] at *; omega⟩}) ?_ ?_ ?_
    · intro ⟨p, q⟩ hmem
      simp only [interiorCutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hmem
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, Finset.card_pair ?_⟩
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    · intro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 heq
      simp only [interiorCutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at h1 h2
      have hmem1 : (⟨p₁ - 1, by omega⟩ : Fin (n - 1)) ∈
          ({⟨p₂ - 1, by omega⟩, ⟨q₂ - 1, by omega⟩} : Finset (Fin (n - 1))) := by
        rw [← heq]; simp
      have hmem2 : (⟨q₁ - 1, by omega⟩ : Fin (n - 1)) ∈
          ({⟨p₂ - 1, by omega⟩, ⟨q₂ - 1, by omega⟩} : Finset (Fin (n - 1))) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at hmem1 hmem2
      rcases hmem1 with hp1 | hp1 <;> rcases hmem2 with hq1 | hq1 <;>
        (ext <;> dsimp <;> omega)
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS.2
      by_cases hlt : u.val < v.val
      · refine ⟨(u.val + 1, v.val + 1), ?_, ?_⟩
        · simp only [interiorCutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
          omega
        · ext x; simp [Fin.ext_iff]
      · refine ⟨(v.val + 1, u.val + 1), ?_, ?_⟩
        · simp only [interiorCutPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
          have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
          omega
        · ext x; simp [Fin.ext_iff, or_comm]
  rw [h1, Nat.choose_two_right]
  have heven : 2 ∣ (n - 1) * (n - 2) := by
    rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (n - 2), by rw [hk]; ring⟩
    · have : n - 2 = 2 * k := by omega
      exact ⟨(n - 1) * k, by rw [this]; ring⟩
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  exact Nat.mul_div_cancel' heven

/-- Helper: partial prefix sum of `w ∘ σ` up to index `k`. -/
def rayPrefixSum {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), w (σ i)

/-- **Same-Ray 3-Rotation Sum Identity (Theorem D)**:
Summing `unimodalPairBound a (rayPrefixSum w σ p) (rayPrefixSum w σ q)` over all
permutations `σ : Equiv.Perm (Fin n)` and all interior cut pairs `(p, q)` with
`0 < p < q < n` yields identically `2 * n! * (n - 1) * (n - 2)` (average `4` per pair). -/
theorem sum_unimodalPairBound_sameRay {n : ℕ} (hn : 3 ≤ n)
    (a : Fin 3 → ℝ) (ha_sum : ∑ i, a i = 1) (ha_inj : Function.Injective a)
    (w : Fin n → ℝ) (hw_sum : ∑ j, w j = 1)
    (hw_ne : ∀ S₁ S₂ : Finset (Fin n), S₁ ≠ S₂ → ∑ j ∈ S₁, w j ≠ ∑ j ∈ S₂, w j)
    (haw_ne : ∀ (i : Fin 3) (S : Finset (Fin n)),
      S.Nonempty → S ≠ Finset.univ → a i ≠ ∑ j ∈ S, w j) :
    ∑ σ : Equiv.Perm (Fin n), ∑ pq ∈ interiorCutPairs n,
      unimodalPairBound a (rayPrefixSum w σ pq.1) (rayPrefixSum w σ pq.2) =
      2 * Nat.factorial n * (n - 1) * (n - 2) := by
  classical
  let S_dom : Finset (Equiv.Perm (Fin n) × (ℕ × ℕ)) :=
    Finset.univ ×ˢ interiorCutPairs n
  let stepT : Equiv.Perm (Fin n) × (ℕ × ℕ) → Equiv.Perm (Fin n) × (ℕ × ℕ) := fun z ↦
    if h : z.2.1 < n then (z.1 * rot3Index n z.2.1 h, (z.2.2 - z.2.1, n - z.2.1)) else z
  have hmemT : ∀ z ∈ S_dom, stepT z ∈ S_dom := by
    intro ⟨σ, p, q⟩ hz
    simp only [S_dom, Finset.mem_product, Finset.mem_univ, true_and, interiorCutPairs,
      Finset.mem_filter, Finset.mem_Ioo] at hz ⊢
    have hp : p < n := hz.1.1.2
    simp only [stepT, dite_eq_left hp]
    omega
  have hstep3 : ∀ z ∈ S_dom, stepT (stepT (stepT z)) = z := by
    intro ⟨σ, p, q⟩ hz
    simp only [S_dom, Finset.mem_product, Finset.mem_univ, true_and, interiorCutPairs,
      Finset.mem_filter, Finset.mem_Ioo] at hz
    have hp : p < n := hz.1.1.2
    have hqp : q - p < n := by omega
    have hnq : n - q < n := by omega
    have h1 : stepT (σ, (p, q)) = (σ * rot3Index n p hp, (q - p, n - p)) := by
      simp [stepT, dite_eq_left hp]
    have h2 : stepT (σ * rot3Index n p hp, (q - p, n - p)) =
        (σ * rot3Index n p hp * rot3Index n (q - p) hqp, (n - q, n - (q - p))) := by
      simp only [stepT, dite_eq_left hqp]
      congr 2; omega
    have h3 : stepT (σ * rot3Index n p hp * rot3Index n (q - p) hqp, (n - q, n - (q - p))) =
        (σ * rot3Index n p hp * rot3Index n (q - p) hqp * rot3Index n (n - q) hnq, (p, q)) := by
      simp only [stepT, dite_eq_left hnq]
      congr 2 <;> omega
    rw [h1, h2, h3]
    congr 1
    have hrot_id : rot3Index n p hp * rot3Index n (q - p) hqp * rot3Index n (n - q) hnq = 1 := by
      apply Equiv.ext; intro i
      apply Fin.ext
      have hval : ∀ (k : ℕ) (hk : k < n) (j : Fin n),
          (rot3Index n k hk j).val = if j.val + k < n then j.val + k else j.val + k - n := by
        intro k hk j; simp only [rot3Index, Equiv.coe_fn_mk]; split_ifs <;> rfl
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hval]
      have hi := i.isLt
      split_ifs <;> omega
    rw [mul_assoc, mul_assoc, ← mul_assoc (rot3Index n p hp), hrot_id, mul_one]
  have hpref_T : ∀ (σ : Equiv.Perm (Fin n)) (p q : ℕ) (hp0 : 0 < p) (hpq : p < q) (hqn : q < n),
      rayPrefixSum w (σ * rot3Index n p (by omega)) (q - p) =
        rayPrefixSum w σ q - rayPrefixSum w σ p ∧
      1 - rayPrefixSum w (σ * rot3Index n p (by omega)) (n - p) = rayPrefixSum w σ p := by
    intro σ p q hp0 hpq hqn
    set ρ := rot3Index n p (by omega)
    constructor
    · have h1 : rayPrefixSum w (σ * ρ) (q - p) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p ≤ j.val ∧ j.val < q), w (σ j) := by
        unfold rayPrefixSum
        refine Finset.sum_bij (fun i _ ↦ ρ i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hlt : i.val + p < n := by omega
          simp only [ρ, rot3Index, Equiv.coe_fn_mk, dite_eq_left hlt]; omega
        · intro i₁ _ i₂ _ h; exact ρ.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val - p, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · apply Fin.ext
            have hlt : j.val - p + p < n := by omega
            simp only [ρ, rot3Index, Equiv.coe_fn_mk, dite_eq_left hlt]; omega
        · intro i _; rfl
      have hsplit : Finset.univ.filter (fun j : Fin n ↦ j.val < q) =
          Finset.univ.filter (fun j : Fin n ↦ j.val < p) ∪
          Finset.univ.filter (fun j : Fin n ↦ p ≤ j.val ∧ j.val < q) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j.val < p))
          (Finset.univ.filter (fun j : Fin n ↦ p ≤ j.val ∧ j.val < q)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      rw [h1, show rayPrefixSum w σ q =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < q), w (σ j) from rfl,
        hsplit, Finset.sum_union hdisj]
      unfold rayPrefixSum; ring
    · have h1 : rayPrefixSum w (σ * ρ) (n - p) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p ≤ j.val), w (σ j) := by
        unfold rayPrefixSum
        refine Finset.sum_bij (fun i _ ↦ ρ i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hlt : i.val + p < n := by omega
          simp only [ρ, rot3Index, Equiv.coe_fn_mk, dite_eq_left hlt]; omega
        · intro i₁ _ i₂ _ h; exact ρ.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val - p, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · apply Fin.ext
            have hlt : j.val - p + p < n := by omega
            simp only [ρ, rot3Index, Equiv.coe_fn_mk, dite_eq_left hlt]; omega
        · intro i _; rfl
      have htot : ∑ j : Fin n, w (σ j) = 1 :=
        (Equiv.sum_comp σ w).trans hw_sum
      have hsum_split : rayPrefixSum w σ p +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p ≤ j.val), w (σ j) = 1 := by
        unfold rayPrefixSum
        rw [← Finset.sum_union]
        · have huniv : Finset.univ.filter (fun j : Fin n ↦ j.val < p) ∪
              Finset.univ.filter (fun j : Fin n ↦ p ≤ j.val) = Finset.univ := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact lt_or_ge _ _
          rw [huniv, htot]
        · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      rw [h1]; linarith
  let f : Equiv.Perm (Fin n) × (ℕ × ℕ) → ℕ := fun z ↦
    unimodalPairBound a (rayPrefixSum w z.1 z.2.1) (rayPrefixSum w z.1 z.2.2)
  have horbit_twelve : ∀ z ∈ S_dom, f z + f (stepT z) + f (stepT (stepT z)) = 12 := by
    intro ⟨σ, p, q⟩ hz
    simp only [S_dom, Finset.mem_product, Finset.mem_univ, true_and, interiorCutPairs,
      Finset.mem_filter, Finset.mem_Ioo] at hz
    have hp0 : 0 < p := hz.1.1.1
    have hpq : p < q := hz.2
    have hqn : q < n := hz.1.2.2
    set x0 : ℝ := rayPrefixSum w σ p
    set x1 : ℝ := rayPrefixSum w σ q - rayPrefixSum w σ p
    set x2 : ℝ := 1 - rayPrefixSum w σ q
    let x : Fin 3 → ℝ := ![x0, x1, x2]
    have hx_sum : ∑ r : Fin 3, x r = 1 := by
      rw [Fin.sum_univ_three]; simp [x, x0, x1, x2]
    let S0 : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n ↦ i.val < p)).image σ
    let S1 : Finset (Fin n) :=
      (Finset.univ.filter (fun i : Fin n ↦ p ≤ i.val ∧ i.val < q)).image σ
    let S2 : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val)).image σ
    have hS0_sum : x 0 = ∑ j ∈ S0, w j := by
      simp only [x, Matrix.cons_val_zero, x0, rayPrefixSum, S0]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
    have hS1_sum : x 1 = ∑ j ∈ S1, w j := by
      have hx1 : x 1 = rayPrefixSum w σ q - rayPrefixSum w σ p := rfl
      rw [hx1, show S1 = (Finset.univ.filter (fun i : Fin n ↦ p ≤ i.val ∧ i.val < q)).image σ
        from rfl, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
      have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.val < q) =
          Finset.univ.filter (fun i : Fin n ↦ i.val < p) ∪
          Finset.univ.filter (fun i : Fin n ↦ p ≤ i.val ∧ i.val < q) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.val < p))
          (Finset.univ.filter (fun i : Fin n ↦ p ≤ i.val ∧ i.val < q)) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      unfold rayPrefixSum; rw [hsplit, Finset.sum_union hdisj]; ring
    have hS2_sum : x 2 = ∑ j ∈ S2, w j := by
      have hx2 : x 2 = 1 - rayPrefixSum w σ q := rfl
      rw [hx2, show S2 = (Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val)).image σ from rfl,
        Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
      have htot : ∑ i : Fin n, w (σ i) = 1 := (Equiv.sum_comp σ w).trans hw_sum
      have hsum_split : rayPrefixSum w σ q +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val), w (σ i) = 1 := by
        unfold rayPrefixSum
        rw [← Finset.sum_union]
        · have huniv : Finset.univ.filter (fun i : Fin n ↦ i.val < q) ∪
              Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val) = Finset.univ := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact lt_or_ge _ _
          rw [huniv, htot]
        · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      linarith
    have hS0_ne : S0.Nonempty := ⟨σ ⟨0, by omega⟩,
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, by simp [hp0], rfl⟩⟩
    have hS1_ne : S1.Nonempty := ⟨σ ⟨p, by omega⟩,
      Finset.mem_image.mpr ⟨⟨p, by omega⟩, by simp [hpq], rfl⟩⟩
    have hS2_ne : S2.Nonempty := ⟨σ ⟨q, by omega⟩,
      Finset.mem_image.mpr ⟨⟨q, by omega⟩, by simp, rfl⟩⟩
    have hS0_neq1 : S0 ≠ S1 := by
      intro h; have hmem : σ ⟨0, by omega⟩ ∈ S1 := h ▸ Finset.mem_image_of_mem _ (by simp [hp0])
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have := congrArg Fin.val (σ.injective heq); simp at hi this; omega
    have hS0_neq2 : S0 ≠ S2 := by
      intro h; have hmem : σ ⟨0, by omega⟩ ∈ S2 := h ▸ Finset.mem_image_of_mem _ (by simp [hp0])
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have := congrArg Fin.val (σ.injective heq); simp at hi this; omega
    have hS1_neq2 : S1 ≠ S2 := by
      intro h; have hmem : σ ⟨p, by omega⟩ ∈ S2 := h ▸ Finset.mem_image_of_mem _ (by simp [hpq])
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have := congrArg Fin.val (σ.injective heq); simp at hi this; omega
    have hS0_nu : S0 ≠ Finset.univ := by
      intro h; have hmem : σ ⟨q, by omega⟩ ∈ S0 := h.symm ▸ Finset.mem_univ _
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have := congrArg Fin.val (σ.injective heq); simp at hi this; omega
    have hS1_nu : S1 ≠ Finset.univ := by
      intro h; have hmem : σ ⟨0, by omega⟩ ∈ S1 := h.symm ▸ Finset.mem_univ _
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have := congrArg Fin.val (σ.injective heq); simp at hi this; omega
    have hS2_nu : S2 ≠ Finset.univ := by
      intro h; have hmem : σ ⟨0, by omega⟩ ∈ S2 := h.symm ▸ Finset.mem_univ _
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have := congrArg Fin.val (σ.injective heq); simp at hi this; omega
    have hx_inj : Function.Injective x := by
      intro r₁ r₂ h
      match r₁, r₂ with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exfalso; exact hw_ne S0 S1 hS0_neq1 (hS0_sum.symm.trans (h.trans hS1_sum))
      | ⟨0, _⟩, ⟨2, _⟩ => exfalso; exact hw_ne S0 S2 hS0_neq2 (hS0_sum.symm.trans (h.trans hS2_sum))
      | ⟨1, _⟩, ⟨0, _⟩ =>
        exfalso; exact hw_ne S1 S0 hS0_neq1.symm (hS1_sum.symm.trans (h.trans hS0_sum))
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨2, _⟩ => exfalso; exact hw_ne S1 S2 hS1_neq2 (hS1_sum.symm.trans (h.trans hS2_sum))
      | ⟨2, _⟩, ⟨0, _⟩ =>
        exfalso; exact hw_ne S2 S0 hS0_neq2.symm (hS2_sum.symm.trans (h.trans hS0_sum))
      | ⟨2, _⟩, ⟨1, _⟩ =>
        exfalso; exact hw_ne S2 S1 hS1_neq2.symm (hS2_sum.symm.trans (h.trans hS1_sum))
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
    have hdisj : ∀ i r, a i ≠ x r := by
      intro i r
      match r with
      | ⟨0, _⟩ => exact hS0_sum ▸ haw_ne i S0 hS0_ne hS0_nu
      | ⟨1, _⟩ => exact hS1_sum ▸ haw_ne i S1 hS1_ne hS1_nu
      | ⟨2, _⟩ => exact hS2_sum ▸ haw_ne i S2 hS2_ne hS2_nu
    have h1 := hpref_T σ p q hp0 hpq hqn
    have hp : p < n := by omega
    have hqp : q - p < n := by omega
    set σ1 := σ * rot3Index n p hp
    have h2 := hpref_T σ1 (q - p) (n - p) (by omega) (by omega) (by omega)
    have hT1 : stepT (σ, (p, q)) = (σ1, (q - p, n - p)) := by simp [stepT, dite_eq_left hp, σ1]
    have hT2 : stepT (stepT (σ, (p, q))) =
        (σ1 * rot3Index n (q - p) hqp, (n - q, n - (q - p))) := by
      rw [hT1]; simp only [stepT, dite_eq_left hqp]; congr 2; omega
    have hf0 : f (σ, (p, q)) =
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((if a j < x 0 ∧ x 2 < a i then 1 else 0) +
            (if a j < x 2 ∧ x 0 < a i then 1 else 0)) := by
      rfl
    have hf1 : f (stepT (σ, (p, q))) =
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((if a j < x 1 ∧ x 0 < a i then 1 else 0) +
            (if a j < x 0 ∧ x 1 < a i then 1 else 0)) := by
      rw [hT1]; simp only [f, unimodalPairBound, h1.1, h1.2, x, x0, x1]
      rfl
    have hf2 : f (stepT (stepT (σ, (p, q)))) =
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((if a j < x 2 ∧ x 1 < a i then 1 else 0) +
            (if a j < x 1 ∧ x 2 < a i then 1 else 0)) := by
      rw [hT2]
      have ha1 : n - p - (q - p) = n - q := by omega
      have h2_1 : rayPrefixSum w (σ1 * rot3Index n (q - p) hqp) (n - q) = x 2 := by
        have := h2.1
        rw [ha1] at this
        rw [this]
        have hsum_s1 : rayPrefixSum w σ1 (n - p) = 1 - x0 := by linarith [h1.2]
        rw [hsum_s1, h1.1]; simp [x, x0, x1, x2]
      have h2_2 : 1 - rayPrefixSum w (σ1 * rot3Index n (q - p) hqp) (n - (q - p)) = x 1 := by
        rw [h2.2, h1.1]; rfl
      simp only [f, unimodalPairBound, h2_1, h2_2]
    rw [hf0, hf1, hf2]
    have htwelve := interleaving_sum_eq_twelve a x ha_sum hx_sum ha_inj hx_inj hdisj
    rw [← htwelve]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h6 : ∀ g : Fin 3 → Fin 3 → ℕ,
        ∑ r : Fin 3, ∑ s ∈ Finset.univ.erase r, g r s =
        (g 0 2 + g 2 0) + (g 1 0 + g 0 1) + (g 2 1 + g 1 2) := by
      intro g
      rw [Fin.sum_univ_three]
      have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
      have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
      have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [e0, e1, e2]
      simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      omega
    exact (h6 (fun r s ↦ if a j < x r ∧ x s < a i then 1 else 0)).symm
  have hsum_T : ∑ z ∈ S_dom, f (stepT z) = ∑ z ∈ S_dom, f z := by
    refine Finset.sum_bij (fun z _ ↦ stepT z) hmemT ?_ ?_ (fun _ _ ↦ rfl)
    · intro z₁ hz₁ z₂ hz₂ h
      have h2 := congrArg stepT h
      have h3 := congrArg stepT h2
      rw [hstep3 z₁ hz₁, hstep3 z₂ hz₂] at h3
      exact h3
    · intro z hz
      exact ⟨stepT (stepT z), hmemT _ (hmemT _ hz), hstep3 z hz⟩
  have hsum_T2 : ∑ z ∈ S_dom, f (stepT (stepT z)) = ∑ z ∈ S_dom, f z := by
    refine (Finset.sum_bij (fun z _ ↦ stepT z) hmemT ?_ ?_ (fun _ _ ↦ rfl)).trans hsum_T
    · intro z₁ hz₁ z₂ hz₂ h
      have h2 := congrArg stepT h
      have h3 := congrArg stepT h2
      rw [hstep3 z₁ hz₁, hstep3 z₂ hz₂] at h3
      exact h3
    · intro z hz
      exact ⟨stepT (stepT z), hmemT _ (hmemT _ hz), hstep3 z hz⟩
  have h3sum : 3 * ∑ z ∈ S_dom, f z = 12 * S_dom.card := by
    have h := Finset.sum_congr rfl horbit_twelve
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
    rw [hsum_T, hsum_T2] at h
    linarith
  have hS_sum : ∑ z ∈ S_dom, f z = 4 * S_dom.card := by omega
  have hcard : S_dom.card = Nat.factorial n * (interiorCutPairs n).card := by
    simp [S_dom, Fintype.card_perm]
  have hcut := card_interiorCutPairs n (by omega)
  rw [← Finset.sum_product']
  change ∑ z ∈ S_dom, f z = 2 * Nat.factorial n * (n - 1) * (n - 2)
  rw [hS_sum, hcard]
  calc 4 * (Nat.factorial n * (interiorCutPairs n).card)
      = 2 * Nat.factorial n * (2 * (interiorCutPairs n).card) := by ring
    _ = 2 * Nat.factorial n * ((n - 1) * (n - 2)) := by rw [hcut]
    _ = 2 * Nat.factorial n * (n - 1) * (n - 2) := by ring

end UnimodalBound

end Rwd
