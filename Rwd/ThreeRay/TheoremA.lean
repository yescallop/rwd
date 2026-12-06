/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.Umlaufsatz.DiagSplit

/-!
# Theorem A: Extremum Dichotomy and Turning-Number Parity for Three-Ray Simple Walks

For any simple closed walk `s : StepList n` (`n ≥ 3`), `π : Equiv.Perm (Fin n)` whose steps lie
on the three canonical rays
- `A`: `(-2a, 0)` with `a > 0`,
- `B`: `(b, b)` with `b > 0`,
- `C`: `(c, -c)` with `c > 0`,
this file proves:
1. `threeRay_turningSum_eq`: `P.turningSum = 2 * Real.pi * ((nCB : ℝ) - nBC)`, where `nCB` and
   `nBC` count the `C → B` and `B → C` transitions along the cycle.
2. `threeRay_winding_eq_pm_one`: `(nCB : ℤ) - nBC = 1 ∨ (nCB : ℤ) - nBC = -1`.
3. `threeRay_max_vertex_dichotomy`: at the lex-min vertex of `rot90 P` (maximizing `v`, breaking
   ties by minimizing `u`), the outgoing step is `C`, the incoming step is `A` or `B`, and
   `incoming = A ↔ P.turningSum = 2π` (while `incoming = B ↔ P.turningSum = -2π`).
4. `threeRay_min_vertex_dichotomy`: at the lex-min vertex of `rot270 P` (minimizing `v`, breaking
   ties by maximizing `u`), the incoming step is `C`, the outgoing step is `A` or `B`, and
   `outgoing = A ↔ P.turningSum = -2π` (while `outgoing = B ↔ P.turningSum = 2π`).
5. `threeRay_extremum_dichotomy`: combining (3) and (4), **exactly one** of the max-`v` vertex
   and the min-`v` vertex is incident to an `A`-step, and its orientation matches the sign of
   `nCB - nBC`.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

/-- The three canonical rays `A = (-2, 0)`, `B = (1, 1)`, `C = (1, -1)`. -/
inductive ThreeRayType where
  | A
  | B
  | C
  deriving DecidableEq, Repr

/-- Predicate that a nonzero plane vector `v` lies strictly on ray `t`. -/
def OnThreeRay (t : ThreeRayType) (v : Plane) : Prop :=
  match t with
  | .A => v.1 < 0 ∧ v.2 = 0
  | .B => 0 < v.1 ∧ v.2 = v.1
  | .C => 0 < v.1 ∧ v.2 = -v.1

lemma onThreeRay_eq_smul {t : ThreeRayType} {v : Plane} (hv : OnThreeRay t v) :
    match t with
    | .A => ∃ c : ℝ, 0 < c ∧ v = c • ((-2 : ℝ), (0 : ℝ))
    | .B => ∃ c : ℝ, 0 < c ∧ v = c • ((1 : ℝ), (1 : ℝ))
    | .C => ∃ c : ℝ, 0 < c ∧ v = c • ((1 : ℝ), (-1 : ℝ)) := by
  cases t with
  | A =>
    refine ⟨-v.1 / 2, by linarith [hv.1], ?_⟩
    ext <;> simp [hv.2]
  | B =>
    refine ⟨v.1, hv.1, ?_⟩
    ext <;> simp [hv.2]
  | C =>
    refine ⟨v.1, hv.1, ?_⟩
    ext <;> simp [hv.2]

/-- Canonical turning angle between two of the three rays. -/
noncomputable def threeRayAngle (t₁ t₂ : ThreeRayType) : ℝ :=
  match t₁, t₂ with
  | .A, .A => 0
  | .B, .B => 0
  | .C, .C => 0
  | .B, .A => 3 * Real.pi / 4
  | .A, .C => 3 * Real.pi / 4
  | .C, .B => Real.pi / 2
  | .A, .B => -(3 * Real.pi / 4)
  | .C, .A => -(3 * Real.pi / 4)
  | .B, .C => -(Real.pi / 2)

/-- Exact turning angle between any two vectors on the three canonical rays. -/
lemma turnAngle_onThreeRay {t₁ t₂ : ThreeRayType} {u v : Plane}
    (hu : OnThreeRay t₁ u) (hv : OnThreeRay t₂ v) :
    turnAngle u v = threeRayAngle t₁ t₂ := by
  unfold threeRayAngle
  cases t₁ <;> cases t₂
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂]
    have hne : ((-2 : ℝ), (0 : ℝ)) ≠ 0 := by intro h; have := congrArg Prod.fst h; norm_num at this
    simpa using turnAngle_eq_zero_of_pos_smul hne one_pos
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂, turnAngle_AB]
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂, turnAngle_AC]
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂, turnAngle_BA]
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂]
    have hne : ((1 : ℝ), (1 : ℝ)) ≠ 0 := by intro h; have := congrArg Prod.fst h; norm_num at this
    simpa using turnAngle_eq_zero_of_pos_smul hne one_pos
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂, turnAngle_BC]
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂, turnAngle_CA]
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂, turnAngle_CB]
  · obtain ⟨c₁, hc₁, rfl⟩ := onThreeRay_eq_smul hu
    obtain ⟨c₂, hc₂, rfl⟩ := onThreeRay_eq_smul hv
    rw [turnAngle_scale_left hc₁, turnAngle_scale_right hc₂]
    have hne : ((1 : ℝ), (-1 : ℝ)) ≠ 0 := by intro h; have := congrArg Prod.fst h; norm_num at this
    simpa using turnAngle_eq_zero_of_pos_smul hne one_pos

/-- Count of transitions `(t₁, t₂)` along a cyclic sequence `τ : Fin n → ThreeRayType`. -/
def transCount {n : ℕ} [NeZero n] (τ : Fin n → ThreeRayType)
    (t₁ t₂ : ThreeRayType) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ τ i = t₁ ∧ τ (i + 1) = t₂).card

/-- Flow conservation on a 3-state cyclic sequence `τ : Fin n → ThreeRayType`:
`nBA - nAB = nCB - nBC` and `nAC - nCA = nCB - nBC`. -/
lemma transCount_flow {n : ℕ} [NeZero n] (τ : Fin n → ThreeRayType) :
    ((transCount τ .B .A : ℤ) - transCount τ .A .B =
      (transCount τ .C .B : ℤ) - transCount τ .B .C) ∧
    ((transCount τ .A .C : ℤ) - transCount τ .C .A =
      (transCount τ .C .B : ℤ) - transCount τ .B .C) := by
  have hdeg : ∀ t : ThreeRayType,
      (transCount τ t .A : ℤ) + transCount τ t .B + transCount τ t .C =
      (transCount τ .A t : ℤ) + transCount τ .B t + transCount τ .C t := by
    intro t
    have hout : transCount τ t .A + transCount τ t .B + transCount τ t .C =
        (Finset.univ.filter fun i : Fin n ↦ τ i = t).card := by
      unfold transCount
      have hd1 : Disjoint
          (Finset.univ.filter fun i : Fin n ↦ τ i = t ∧ τ (i + 1) = .A)
          (Finset.univ.filter fun i : Fin n ↦ τ i = t ∧ τ (i + 1) = .B) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by have := h1.2.symm.trans h2.2; cases this
      have hd2 : Disjoint
          ((Finset.univ.filter fun i : Fin n ↦ τ i = t ∧ τ (i + 1) = .A) ∪
           (Finset.univ.filter fun i : Fin n ↦ τ i = t ∧ τ (i + 1) = .B))
          (Finset.univ.filter fun i : Fin n ↦ τ i = t ∧ τ (i + 1) = .C) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with h1 | h1
          · exact ThreeRayType.noConfusion (h1.2.symm.trans h2.2)
          · exact ThreeRayType.noConfusion (h1.2.symm.trans h2.2)
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases τ (i + 1) <;> simp
    have hin : transCount τ .A t + transCount τ .B t + transCount τ .C t =
        (Finset.univ.filter fun i : Fin n ↦ τ (i + 1) = t).card := by
      unfold transCount
      have hd1 : Disjoint
          (Finset.univ.filter fun i : Fin n ↦ τ i = .A ∧ τ (i + 1) = t)
          (Finset.univ.filter fun i : Fin n ↦ τ i = .B ∧ τ (i + 1) = t) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by have := h1.1.symm.trans h2.1; cases this
      have hd2 : Disjoint
          ((Finset.univ.filter fun i : Fin n ↦ τ i = .A ∧ τ (i + 1) = t) ∪
           (Finset.univ.filter fun i : Fin n ↦ τ i = .B ∧ τ (i + 1) = t))
          (Finset.univ.filter fun i : Fin n ↦ τ i = .C ∧ τ (i + 1) = t) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with h1 | h1
          · exact ThreeRayType.noConfusion (h1.1.symm.trans h2.1)
          · exact ThreeRayType.noConfusion (h1.1.symm.trans h2.1)
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases τ i <;> simp
    have hbij : (Finset.univ.filter fun i : Fin n ↦ τ i = t).card =
        (Finset.univ.filter fun i : Fin n ↦ τ (i + 1) = t).card := by
      refine Finset.card_bij (fun i _ ↦ i - 1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel] at hi ⊢
        exact hi
      · intro a _ b _ h; have := congrArg (· + 1) h; simpa using this
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j + 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj,
          by simp⟩
    exact_mod_cast (hout.trans hbij).trans hin.symm
  have hA := hdeg .A
  have hB := hdeg .B
  omega

/-- **Exact turning sum for a three-ray polygon**:
`P.turningSum = 2 * Real.pi * ((transCount τ .C .B : ℝ) - transCount τ .B .C)`. -/
theorem threeRay_turningSum_eq {K : ℕ} [NeZero K] (P : SimplePoly K)
    (τ : Fin K → ThreeRayType) (hτ : ∀ i : Fin K, OnThreeRay (τ i) (P.edge i)) :
    P.turningSum =
      2 * Real.pi * ((transCount τ .C .B : ℝ) - (transCount τ .B .C : ℝ)) := by
  have hflow := transCount_flow τ
  have h1 : (transCount τ .B .A : ℝ) - transCount τ .A .B =
      (transCount τ .C .B : ℝ) - transCount τ .B .C := by exact_mod_cast hflow.1
  have h2 : (transCount τ .A .C : ℝ) - transCount τ .C .A =
      (transCount τ .C .B : ℝ) - transCount τ .B .C := by exact_mod_cast hflow.2
  have hterm : ∀ i : Fin K, turnAngle (P.edge i) (P.edge (i + 1)) =
      (if τ i = .B ∧ τ (i + 1) = .A then (3 * Real.pi / 4 : ℝ) else 0) +
      (if τ i = .A ∧ τ (i + 1) = .C then (3 * Real.pi / 4 : ℝ) else 0) +
      (if τ i = .C ∧ τ (i + 1) = .B then (Real.pi / 2 : ℝ) else 0) +
      (if τ i = .A ∧ τ (i + 1) = .B then -(3 * Real.pi / 4 : ℝ) else 0) +
      (if τ i = .C ∧ τ (i + 1) = .A then -(3 * Real.pi / 4 : ℝ) else 0) +
      (if τ i = .B ∧ τ (i + 1) = .C then -(Real.pi / 2 : ℝ) else 0) := by
    intro i
    rw [turnAngle_onThreeRay (hτ i) (hτ (i + 1))]
    cases τ i <;> cases τ (i + 1) <;> simp [threeRayAngle]
  unfold SimplePoly.turningSum
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  change (transCount τ .B .A : ℝ) * (3 * Real.pi / 4) +
    (transCount τ .A .C : ℝ) * (3 * Real.pi / 4) +
    (transCount τ .C .B : ℝ) * (Real.pi / 2) +
    (transCount τ .A .B : ℝ) * -(3 * Real.pi / 4) +
    (transCount τ .C .A : ℝ) * -(3 * Real.pi / 4) +
    (transCount τ .B .C : ℝ) * -(Real.pi / 2) = _
  linear_combination (3 * Real.pi / 4) * h1 + (3 * Real.pi / 4) * h2

/-- **Turning-number parity for a three-ray simple polygon**:
`nCB - nBC = +1` (iff `P.turningSum = 2π`) or `nCB - nBC = -1` (iff `P.turningSum = -2π`). -/
theorem threeRay_winding_eq_pm_one {K : ℕ} [NeZero K] (P : SimplePoly K)
    (τ : Fin K → ThreeRayType) (hτ : ∀ i : Fin K, OnThreeRay (τ i) (P.edge i)) :
    ((transCount τ .C .B : ℤ) - transCount τ .B .C = 1 ∧ P.turningSum = 2 * Real.pi) ∨
    ((transCount τ .C .B : ℤ) - transCount τ .B .C = -1 ∧ P.turningSum = -(2 * Real.pi)) := by
  have hsum := threeRay_turningSum_eq P τ hτ
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rcases P.turningSum_eq_pm_two_pi with hpos | hneg
  · left
    refine ⟨?_, hpos⟩
    have hR : ((transCount τ .C .B : ℝ) - transCount τ .B .C) = 1 := by
      have : 2 * Real.pi * ((transCount τ .C .B : ℝ) - transCount τ .B .C) = 2 * Real.pi * 1 := by
        linarith
      exact mul_left_cancel₀ hpi this
    exact_mod_cast hR
  · right
    refine ⟨?_, hneg⟩
    have hR : ((transCount τ .C .B : ℝ) - transCount τ .B .C) = -1 := by
      have : 2 * Real.pi * ((transCount τ .C .B : ℝ) - transCount τ .B .C) =
          2 * Real.pi * (-1) := by
        linarith
      exact mul_left_cancel₀ hpi this
    exact_mod_cast hR

/-- **Max-height vertex dichotomy**:
At the lex-min vertex `i_max` of `P.mapLinear rot90` (which maximizes `v = (P.v i).2` and breaks
ties by minimizing `u = (P.v i).1`):
- the outgoing edge `i_max` is of type `C`,
- the incoming edge `i_max - 1` is of type `A` or `B`,
- `τ (i_max - 1) = .A` implies `P.turningSum = 2 * Real.pi`,
- `τ (i_max - 1) = .B` implies `P.turningSum = -(2 * Real.pi)`. -/
theorem threeRay_max_vertex_dichotomy {K : ℕ} [NeZero K] (P : SimplePoly K)
    (τ : Fin K → ThreeRayType) (hτ : ∀ i : Fin K, OnThreeRay (τ i) (P.edge i)) :
    ∃ i_max : Fin K,
      (∀ j : Fin K, (P.v j).2 ≤ (P.v i_max).2) ∧
      (∀ j : Fin K, (P.v j).2 = (P.v i_max).2 → (P.v i_max).1 ≤ (P.v j).1) ∧
      τ i_max = .C ∧
      ((τ (i_max - 1) = .A ∧ P.turningSum = 2 * Real.pi) ∨
       (τ (i_max - 1) = .B ∧ P.turningSum = -(2 * Real.pi))) := by
  set Q := P.mapLinear SimplePoly.rot90
  obtain ⟨i_max, hi_max⟩ := Q.exists_lexMin
  have hmax_v : ∀ j : Fin K, (P.v j).2 ≤ (P.v i_max).2 := fun j ↦ by
    rcases hi_max j with h | ⟨heq, _⟩
    · simp only [Q, SimplePoly.mapLinear, SimplePoly.rot90, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h
      linarith
    · simp only [Q, SimplePoly.mapLinear, SimplePoly.rot90, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at heq
      linarith
  have hmin_u : ∀ j : Fin K, (P.v j).2 = (P.v i_max).2 → (P.v i_max).1 ≤ (P.v j).1 := fun j hv ↦ by
    rcases hi_max j with h | ⟨_, hle⟩
    · simp only [Q, SimplePoly.mapLinear, SimplePoly.rot90, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h
      linarith
    · simp only [Q, SimplePoly.mapLinear, SimplePoly.rot90, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at hle
      exact hle
  -- Outgoing edge `P.edge i_max = P.v (i_max + 1) - P.v i_max` must be type `C`:
  have hout_C : τ i_max = .C := by
    have hout := hτ i_max
    have hv1 := hmax_v (i_max + 1)
    cases h : τ i_max with
    | A =>
      rw [h] at hout
      have hveq : (P.v (i_max + 1)).2 = (P.v i_max).2 := by
        have := hout.2; simp only [SimplePoly.edge, Prod.snd_sub] at this; linarith
      have hu1 := hmin_u (i_max + 1) hveq
      have := hout.1; simp only [SimplePoly.edge, Prod.fst_sub] at this; linarith
    | B =>
      rw [h] at hout
      have := hout.1; have h2 := hout.2
      simp only [SimplePoly.edge, Prod.fst_sub, Prod.snd_sub] at this h2; linarith
    | C => rfl
  -- Incoming edge `P.edge (i_max - 1) = P.v i_max - P.v (i_max - 1)` cannot be type `C`:
  have hin_ne_C : τ (i_max - 1) ≠ .C := by
    intro h
    have hin := hτ (i_max - 1)
    rw [h] at hin
    have hv_prev := hmax_v (i_max - 1)
    have h1 := hin.1; have h2 := hin.2
    simp only [SimplePoly.edge, sub_add_cancel, Prod.fst_sub, Prod.snd_sub] at h1 h2
    linarith
  have hQ_e1 : Q.edge (i_max - 1) = SimplePoly.rot90 (P.edge (i_max - 1)) := by
    simp only [Q, SimplePoly.mapLinear, SimplePoly.edge, map_sub]
  have hQ_e2 : Q.edge i_max = SimplePoly.rot90 (P.edge i_max) := by
    simp only [Q, SimplePoly.mapLinear, SimplePoly.edge, map_sub]
  have hdet_eq : det2 (Q.edge (i_max - 1)) (Q.edge i_max) =
      det2 (P.edge (i_max - 1)) (P.edge i_max) := by
    rw [hQ_e1, hQ_e2, SimplePoly.det2_rot90]
  have hQ_turn : Q.turningSum = P.turningSum := P.turningSum_mapRot90
  refine ⟨i_max, hmax_v, hmin_u, hout_C, ?_⟩
  cases h : τ (i_max - 1) with
  | A =>
    left; refine ⟨rfl, ?_⟩
    have hin := hτ (i_max - 1); rw [h] at hin
    have hout := hτ i_max; rw [hout_C] at hout
    have hpos : 0 < det2 (Q.edge (i_max - 1)) (Q.edge i_max) := by
      rw [hdet_eq]; simp only [det2, hin.2, hout.2]; nlinarith [hin.1, hout.1]
    rw [← hQ_turn]
    exact Q.turningSum_eq_two_pi_of_lexMin_pos hi_max hpos
  | B =>
    right; refine ⟨rfl, ?_⟩
    have hin := hτ (i_max - 1); rw [h] at hin
    have hout := hτ i_max; rw [hout_C] at hout
    have hneg : det2 (Q.edge (i_max - 1)) (Q.edge i_max) < 0 := by
      rw [hdet_eq]; simp only [det2, hin.2, hout.2]; nlinarith [hin.1, hout.1]
    rw [← hQ_turn]
    exact Q.turningSum_eq_neg_two_pi_of_lexMin_neg hi_max hneg
  | C => exact False.elim (hin_ne_C h)

/-- **Min-height vertex dichotomy**:
At the lex-min vertex `i_min` of `P.mapLinear rot270` (which minimizes `v = (P.v i).2` and breaks
ties by maximizing `u = (P.v i).1`):
- the incoming edge `i_min - 1` is of type `C`,
- the outgoing edge `i_min` is of type `A` or `B`,
- `τ i_min = .A` implies `P.turningSum = -(2 * Real.pi)`,
- `τ i_min = .B` implies `P.turningSum = 2 * Real.pi`. -/
theorem threeRay_min_vertex_dichotomy {K : ℕ} [NeZero K] (P : SimplePoly K)
    (τ : Fin K → ThreeRayType) (hτ : ∀ i : Fin K, OnThreeRay (τ i) (P.edge i)) :
    ∃ i_min : Fin K,
      (∀ j : Fin K, (P.v i_min).2 ≤ (P.v j).2) ∧
      (∀ j : Fin K, (P.v j).2 = (P.v i_min).2 → (P.v j).1 ≤ (P.v i_min).1) ∧
      τ (i_min - 1) = .C ∧
      ((τ i_min = .A ∧ P.turningSum = -(2 * Real.pi)) ∨
       (τ i_min = .B ∧ P.turningSum = 2 * Real.pi)) := by
  set Q := P.mapLinear SimplePoly.rot270
  obtain ⟨i_min, hi_min⟩ := Q.exists_lexMin
  have hmin_v : ∀ j : Fin K, (P.v i_min).2 ≤ (P.v j).2 := fun j ↦ by
    rcases hi_min j with h | ⟨heq, _⟩
    · simp only [Q, SimplePoly.mapLinear, SimplePoly.rot270, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h
      linarith
    · simp only [Q, SimplePoly.mapLinear, SimplePoly.rot270, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at heq
      linarith
  have hmax_u : ∀ j : Fin K, (P.v j).2 = (P.v i_min).2 → (P.v j).1 ≤ (P.v i_min).1 := fun j hv ↦ by
    rcases hi_min j with h | ⟨_, hle⟩
    · simp only [Q, SimplePoly.mapLinear, SimplePoly.rot270, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h
      linarith
    · simp only [Q, SimplePoly.mapLinear, SimplePoly.rot270, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at hle
      linarith
  -- Incoming edge `P.edge (i_min - 1) = P.v i_min - P.v (i_min - 1)` must be type `C`:
  have hin_C : τ (i_min - 1) = .C := by
    have hin := hτ (i_min - 1)
    have hv_prev := hmin_v (i_min - 1)
    cases h : τ (i_min - 1) with
    | A =>
      rw [h] at hin
      have hveq : (P.v (i_min - 1)).2 = (P.v i_min).2 := by
        have := hin.2; simp only [SimplePoly.edge, sub_add_cancel, Prod.snd_sub] at this; linarith
      have hu_prev := hmax_u (i_min - 1) hveq
      have := hin.1; simp only [SimplePoly.edge, sub_add_cancel, Prod.fst_sub] at this; linarith
    | B =>
      rw [h] at hin
      have h1 := hin.1; have h2 := hin.2
      simp only [SimplePoly.edge, sub_add_cancel, Prod.fst_sub, Prod.snd_sub] at h1 h2; linarith
    | C => rfl
  -- Outgoing edge `P.edge i_min = P.v (i_min + 1) - P.v i_min` cannot be type `C`:
  have hout_ne_C : τ i_min ≠ .C := by
    intro h
    have hout := hτ i_min
    rw [h] at hout
    have hv1 := hmin_v (i_min + 1)
    have h1 := hout.1; have h2 := hout.2
    simp only [SimplePoly.edge, Prod.fst_sub, Prod.snd_sub] at h1 h2; linarith
  have hQ_e1 : Q.edge (i_min - 1) = SimplePoly.rot270 (P.edge (i_min - 1)) := by
    simp only [Q, SimplePoly.mapLinear, SimplePoly.edge, map_sub]
  have hQ_e2 : Q.edge i_min = SimplePoly.rot270 (P.edge i_min) := by
    simp only [Q, SimplePoly.mapLinear, SimplePoly.edge, map_sub]
  have hdet_eq : det2 (Q.edge (i_min - 1)) (Q.edge i_min) =
      det2 (P.edge (i_min - 1)) (P.edge i_min) := by
    rw [hQ_e1, hQ_e2, SimplePoly.det2_rot270]
  have hQ_turn : Q.turningSum = P.turningSum := P.turningSum_mapRot270
  refine ⟨i_min, hmin_v, hmax_u, hin_C, ?_⟩
  cases h : τ i_min with
  | A =>
    left; refine ⟨rfl, ?_⟩
    have hin := hτ (i_min - 1); rw [hin_C] at hin
    have hout := hτ i_min; rw [h] at hout
    have hneg : det2 (Q.edge (i_min - 1)) (Q.edge i_min) < 0 := by
      rw [hdet_eq]; simp only [det2, hin.2, hout.2]; nlinarith [hin.1, hout.1]
    rw [← hQ_turn]
    exact Q.turningSum_eq_neg_two_pi_of_lexMin_neg hi_min hneg
  | B =>
    right; refine ⟨rfl, ?_⟩
    have hin := hτ (i_min - 1); rw [hin_C] at hin
    have hout := hτ i_min; rw [h] at hout
    have hpos : 0 < det2 (Q.edge (i_min - 1)) (Q.edge i_min) := by
      rw [hdet_eq]; simp only [det2, hin.2, hout.2]; nlinarith [hin.1, hout.1]
    rw [← hQ_turn]
    exact Q.turningSum_eq_two_pi_of_lexMin_pos hi_min hpos
  | C => exact False.elim (hout_ne_C h)

/-- **Theorem A (Extremum Dichotomy & Turning-Number Parity)**:
In every simple closed three-ray polygon `P`, there exist a max-`v` (min-`u`) vertex `i_max`
and a min-`v` (max-`u`) vertex `i_min` such that either:
- **CCW (`+1`)**: `(nCB : ℤ) - nBC = 1`, `τ (i_max - 1) = .A`, `τ i_max = .C`,
  `τ (i_min - 1) = .C`, and `τ i_min = .B` (so `g_max` receives an `A`-run and `g_min` does not);
- **CW (`-1`)**: `(nCB : ℤ) - nBC = -1`, `τ (i_max - 1) = .B`, `τ i_max = .C`,
  `τ (i_min - 1) = .C`, and `τ i_min = .A` (so `g_min` receives an `A`-run and `g_max` does not). -/
theorem threeRay_theoremA {K : ℕ} [NeZero K] (P : SimplePoly K)
    (τ : Fin K → ThreeRayType) (hτ : ∀ i : Fin K, OnThreeRay (τ i) (P.edge i)) :
    ∃ i_max i_min : Fin K,
      (∀ j : Fin K, (P.v j).2 ≤ (P.v i_max).2) ∧
      (∀ j : Fin K, (P.v i_min).2 ≤ (P.v j).2) ∧
      τ i_max = .C ∧ τ (i_min - 1) = .C ∧
      (((transCount τ .C .B : ℤ) - transCount τ .B .C = 1 ∧
        τ (i_max - 1) = .A ∧ τ i_min = .B) ∨
       ((transCount τ .C .B : ℤ) - transCount τ .B .C = -1 ∧
        τ (i_max - 1) = .B ∧ τ i_min = .A)) := by
  obtain ⟨i_max, hmax_v, _, hout_max, hmax_dich⟩ := threeRay_max_vertex_dichotomy P τ hτ
  obtain ⟨i_min, hmin_v, _, hin_min, hmin_dich⟩ := threeRay_min_vertex_dichotomy P τ hτ
  have hwind := threeRay_winding_eq_pm_one P τ hτ
  have hpi_ne : (2 * Real.pi : ℝ) ≠ -(2 * Real.pi) := by linarith [Real.pi_pos]
  refine ⟨i_max, i_min, hmax_v, hmin_v, hout_max, hin_min, ?_⟩
  rcases hwind with ⟨hw1, htp⟩ | ⟨hwm1, htn⟩
  · left
    refine ⟨hw1, ?_, ?_⟩
    · rcases hmax_dich with ⟨hA, _⟩ | ⟨_, hneg⟩
      · exact hA
      · exact False.elim (hpi_ne (htp.symm.trans hneg))
    · rcases hmin_dich with ⟨_, hneg⟩ | ⟨hB, _⟩
      · exact False.elim (hpi_ne (htp.symm.trans hneg))
      · exact hB
  · right
    refine ⟨hwm1, ?_, ?_⟩
    · rcases hmax_dich with ⟨_, hpos⟩ | ⟨hB, _⟩
      · exact False.elim (hpi_ne (hpos.symm.trans htn))
      · exact hB
    · rcases hmin_dich with ⟨hA, _⟩ | ⟨_, hpos⟩
      · exact hA
      · exact False.elim (hpi_ne (hpos.symm.trans htn))

end Rwd
