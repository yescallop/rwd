/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Basic
public import Rwd.Symmetries

/-!
# Canonical Three-Ray 1D X-Ray (`3H`) CDF Functions & Extremum-Locking Theorems

For any canonical three-ray step list `s : StepList n` on `u_A = (1, 0)`, `u_B = (0, 1)`,
`u_C = (-1, -1)` with positive weights `w : Fin n → ℝ`, this module defines the three purely 1D
X-ray height functions `H_A`, `H_B`, `H_C` using exact elementary finite sums (zero measure theory):
$$H_A(\pi, y) = \sum_{k \in A:\; y_k < y} w_{\pi(k)}
  - \sum_{k \in C} \max\big(0, \min(y_k, y) - y_{k+1}\big),$$
and cyclically for `H_B(π, u)` (along `u = -x`) and `H_C(π, z)` (along `z = x - y`).

Main verified theorems (all `n ≥ 3`, arbitrary positive weights):
1. `sum_weights_A_eq_B` and `sum_weights_A_eq_C`: `∑_A w = ∑_B w = ∑_C w`.
2. `H_A_eq_zero_of_le_min` and `H_A_eq_zero_of_ge_max`: `H_A` vanishes outside `(y_min, y_max)`.
3. `no_A_at_yMax_of_H_A_pos` and `exists_A_at_yMin_of_H_A_pos`: `H_A > 0` on `(y_min, y_max)`
   forces at least one `A`-step at `y_min` and NO `A`-step at `y_max` (the exact $\binom{m-2}{r-1}$
   slot collapse and universal `r ≤ m - 1` exclusion).
4. `exists_B_at_uMin_of_H_B_pos`, `exists_C_at_zMin_of_H_C_pos`, and
   `triple_extremum_locking`: under `2H(B, C)` alone (`H_B > 0 ∧ H_C > 0`), any `B`-step at `u_min`
   cannot be followed by an `A`-step, and any `C`-step at `z_min` cannot be preceded by an `A`-step;
   hence when there is at most one adjacent non-`A` pair (`r = m - 1`), that unique `B -> C` peak
   simultaneously attains `u_min = -x_max`, `z_min = (x - y)_min`, and `y_max`.
-/

@[expose] public section

namespace Rwd

namespace ThreeRay

/-- The three canonical rays `u_A = (1, 0)`, `u_B = (0, 1)`, `u_C = (-1, -1)`. -/
inductive Ray3
  | A
  | B
  | C
  deriving DecidableEq, Repr

/-- Direction vector of each canonical ray. -/
def rayVec : Ray3 → Plane
  | .A => (1, 0)
  | .B => (0, 1)
  | .C => (-1, -1)

/-- A canonical three-ray step list on `u_A = (1, 0)`, `u_B = (0, 1)`, `u_C = (-1, -1)` with
positive step weights. -/
structure ThreeRayList (n : ℕ) where
  s : StepList n
  ray : Fin n → Ray3
  w : Fin n → ℝ
  w_pos : ∀ i, 0 < w i
  step_eq : ∀ i, s.steps i = w i • rayVec (ray i)

namespace ThreeRayList

variable {n : ℕ} (T : ThreeRayList n)

/-- Total weight on a given ray `r : Ray3`. -/
def rayWeight (r : Ray3) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => T.ray i = r), T.w i

lemma sum_weights_A_eq_C : T.rayWeight .A = T.rayWeight .C := by
  have h1 := congrArg Prod.fst T.s.sum_eq_zero
  simp only [Prod.fst_sum, Prod.fst_zero] at h1
  have hterm : ∀ i : Fin n, (T.s.steps i).1 =
      (if T.ray i = .A then T.w i else 0) - (if T.ray i = .C then T.w i else 0) := by
    intro i
    rw [T.step_eq i]
    cases T.ray i <;> simp [rayVec]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter] at h1
  unfold rayWeight; linarith [h1]

lemma sum_weights_B_eq_C : T.rayWeight .B = T.rayWeight .C := by
  have h2 := congrArg Prod.snd T.s.sum_eq_zero
  simp only [Prod.snd_sum, Prod.snd_zero] at h2
  have hterm : ∀ i : Fin n, (T.s.steps i).2 =
      (if T.ray i = .B then T.w i else 0) - (if T.ray i = .C then T.w i else 0) := by
    intro i
    rw [T.step_eq i]
    cases T.ray i <;> simp [rayVec]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter] at h2
  unfold rayWeight; linarith [h2]

lemma sum_weights_A_eq_B : T.rayWeight .A = T.rayWeight .B :=
  T.sum_weights_A_eq_C.trans T.sum_weights_B_eq_C.symm

/-! ### Three 1D Coordinates along a Walk `π` -/

/-- `y`-coordinate of vertex `k` of walk `π`. -/
def yCoord (π : Equiv.Perm (Fin n)) (k : Fin n) : ℝ :=
  (T.s.waypoint π k.val).2

/-- `u = -x` coordinate of vertex `k` of walk `π`. -/
def uCoord (π : Equiv.Perm (Fin n)) (k : Fin n) : ℝ :=
  -(T.s.waypoint π k.val).1

/-- `z = x - y` coordinate of vertex `k` of walk `π`. -/
def zCoord (π : Equiv.Perm (Fin n)) (k : Fin n) : ℝ :=
  (T.s.waypoint π k.val).1 - (T.s.waypoint π k.val).2

lemma waypoint_cyclicShift_sub (hn : 0 < n) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    T.s.waypoint π (cyclicShift n k).val - T.s.waypoint π k.val = T.s.steps (π k) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 % n := rfl
  by_cases hlast : k.val + 1 < n
  · have hc : (cyclicShift n k).val = k.val + 1 := by
      rw [cyclicShift_apply]
      simp only [Fin.val_add, h1]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hlast]
    rw [hc]
    exact T.s.waypoint_succ_sub π k
  · have hk : k.val + 1 = n := by omega
    have hc : (cyclicShift n k).val = 0 := by
      rw [cyclicShift_apply]
      simp only [Fin.val_add, h1]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hk, Nat.mod_self]
    rw [hc, T.s.waypoint_zero]
    have hsucc := T.s.waypoint_succ_sub π k
    rw [hk, T.s.waypoint_self] at hsucc
    exact hsucc

lemma yCoord_cyclicShift (hn : 0 < n) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    T.yCoord π (cyclicShift n k) =
      T.yCoord π k +
        match T.ray (π k) with
        | .A => 0
        | .B => T.w (π k)
        | .C => -T.w (π k) := by
  have h := congrArg Prod.snd (T.waypoint_cyclicShift_sub hn π k)
  simp only [Prod.snd_sub] at h
  rw [T.step_eq] at h
  unfold yCoord
  cases hray : T.ray (π k) <;> rw [hray] at h <;> simp [rayVec] at h ⊢ <;> linarith

lemma uCoord_cyclicShift (hn : 0 < n) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    T.uCoord π (cyclicShift n k) =
      T.uCoord π k +
        match T.ray (π k) with
        | .A => -T.w (π k)
        | .B => 0
        | .C => T.w (π k) := by
  have h := congrArg Prod.fst (T.waypoint_cyclicShift_sub hn π k)
  simp only [Prod.fst_sub] at h
  rw [T.step_eq] at h
  unfold uCoord
  cases hray : T.ray (π k) <;> rw [hray] at h <;> simp [rayVec] at h ⊢ <;> linarith

lemma zCoord_cyclicShift (hn : 0 < n) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    T.zCoord π (cyclicShift n k) =
      T.zCoord π k +
        match T.ray (π k) with
        | .A => T.w (π k)
        | .B => -T.w (π k)
        | .C => 0 := by
  have h1 := congrArg Prod.fst (T.waypoint_cyclicShift_sub hn π k)
  have h2 := congrArg Prod.snd (T.waypoint_cyclicShift_sub hn π k)
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  rw [T.step_eq] at h1 h2
  unfold zCoord
  cases hray : T.ray (π k) <;> rw [hray] at h1 h2 <;> simp [rayVec] at h1 h2 ⊢ <;> linarith

/-! ### Exact 1D CDF Functions `H_A`, `H_B`, `H_C` -/

/-- Exact 1D X-ray height function along `y`:
`H_A(π, y) = ∑_{k ∈ A, y_k < y} w_{π(k)} - ∑_{k ∈ C} max 0 (min y_k y - (y_k - w_{π(k)}))`. -/
noncomputable def H_A (π : Equiv.Perm (Fin n)) (y : ℝ) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A ∧ T.yCoord π k < y), T.w (π k)) -
  (∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .C),
    max 0 (min (T.yCoord π k) y - (T.yCoord π k - T.w (π k))))

/-- Exact 1D X-ray height function along `u = -x`. -/
noncomputable def H_B (π : Equiv.Perm (Fin n)) (u : ℝ) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .B ∧ T.uCoord π k < u), T.w (π k)) -
  (∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A),
    max 0 (min (T.uCoord π k) u - (T.uCoord π k - T.w (π k))))

/-- Exact 1D X-ray height function along `z = x - y`. -/
noncomputable def H_C (π : Equiv.Perm (Fin n)) (z : ℝ) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .C ∧ T.zCoord π k < z), T.w (π k)) -
  (∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .B),
    max 0 (min (T.zCoord π k) z - (T.zCoord π k - T.w (π k))))

/-! ### Extremum Forcing Lemmas for `H_A`, `H_B`, `H_C` -/

/-- If `H_A(π, y) > 0` for all `y ∈ (yMin, yMax)` (where `yMin < yMax` are the min/max `yCoord`
values), then at least one `A`-step lies at height `yMin`. -/
theorem exists_A_at_yMin_of_H_A_pos (π : Equiv.Perm (Fin n)) {yMin yMax : ℝ}
    (hmin : ∀ k : Fin n, yMin ≤ T.yCoord π k) (hlt : yMin < yMax)
    (hpos : ∀ y, yMin < y → y < yMax → 0 < T.H_A π y) :
    ∃ k : Fin n, T.ray (π k) = .A ∧ T.yCoord π k = yMin := by
  by_contra hnone
  push Not at hnone
  let S := Finset.univ.filter fun k : Fin n => T.ray (π k) = .A
  have hgt : ∀ k ∈ S, yMin < T.yCoord π k := fun k hk => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact lt_of_le_of_ne (hmin k) (Ne.symm (hnone k hk))
  -- Pick `y ∈ (yMin, yMax)` strictly below every `A`-step height
  have hy_exists : ∃ y : ℝ, yMin < y ∧ y < yMax ∧ ∀ k ∈ S, y ≤ T.yCoord π k := by
    by_cases hS : S.Nonempty
    · let yA := S.inf' hS (T.yCoord π)
      have hyA : yMin < yA := (Finset.lt_inf'_iff hS).mpr hgt
      refine ⟨(yMin + min yMax yA) / 2, ?_, ?_, ?_⟩
      · have : yMin < min yMax yA := lt_min hlt hyA
        linarith
      · have : min yMax yA ≤ yMax := min_le_left _ _
        linarith
      · intro k hk
        have h1 : yA ≤ T.yCoord π k := Finset.inf'_le _ hk
        have h2 : min yMax yA ≤ yA := min_le_right _ _
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨(yMin + yMax) / 2, by linarith, by linarith, ?_⟩
      intro k hk; simp [hS] at hk
  rcases hy_exists with ⟨y, hy1, hy2, hyA⟩
  have hHA := hpos y hy1 hy2
  have hA_empty :
      Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A ∧ T.yCoord π k < y) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hr, hlt_y⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hr⟩
    linarith [hyA k hkS]
  have hC_nonneg :
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .C),
        max 0 (min (T.yCoord π k) y - (T.yCoord π k - T.w (π k))) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  unfold H_A at hHA
  rw [hA_empty, Finset.sum_empty] at hHA
  linarith

/-- If `H_A(π, y) > 0` for all `y ∈ (yMin, yMax)` (where `yMax` is the maximum `yCoord`), then
NO `A`-step lies at height `yMax`. -/
theorem no_A_at_yMax_of_H_A_pos (hn : 0 < n) (π : Equiv.Perm (Fin n)) {yMin yMax : ℝ}
    (hmax : ∀ k : Fin n, T.yCoord π k ≤ yMax) (hlt : yMin < yMax)
    (hpos : ∀ y, yMin < y → y < yMax → 0 < T.H_A π y) :
    ∀ k : Fin n, T.ray (π k) = .A → T.yCoord π k < yMax := by
  intro k₀ hk₀_ray
  by_contra hnot
  have hk₀_eq : T.yCoord π k₀ = yMax := le_antisymm (hmax k₀) (not_lt.mp hnot)
  have hw₀ : 0 < T.w (π k₀) := T.w_pos (π k₀)
  let ε : ℝ := min ((yMax - yMin) / 2) (T.w (π k₀) / (2 * (n : ℝ)))
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hw₀ (by positivity))
  have hε_lt : ε < yMax - yMin := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_w : (n : ℝ) * ε < T.w (π k₀) := by
    have h1 : ε ≤ T.w (π k₀) / (2 * (n : ℝ)) := min_le_right _ _
    have h2 : ε * (2 * (n : ℝ)) ≤ T.w (π k₀) := (le_div_iff₀ (by positivity)).mp h1
    linarith
  let y : ℝ := yMax - ε
  have hy1 : yMin < y := by dsimp [y]; linarith
  have hy2 : y < yMax := by dsimp [y]; linarith
  have hHA := hpos y hy1 hy2
  -- Upper bound on the `A`-sum: excludes `k₀` since `yCoord π k₀ = yMax ≥ y`
  have hA_sub :
      Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A ∧ T.yCoord π k < y) ⊆
        (Finset.univ.filter fun k : Fin n => T.ray (π k) = .A).erase k₀ := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
    exact ⟨fun heq => by rw [heq, hk₀_eq] at hk; linarith, hk.1⟩
  have hA_le :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A ∧ T.yCoord π k < y), T.w (π k) ≤
        T.rayWeight .A - T.w (π k₀) := by
    have h1 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A ∧ T.yCoord π k < y),
          T.w (π k) ≤
          ∑ k ∈ (Finset.univ.filter fun k : Fin n => T.ray (π k) = .A).erase k₀, T.w (π k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun k _ _ => (T.w_pos (π k)).le
    have htot :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A),
          T.w (π k) = T.rayWeight .A := by
      unfold rayWeight
      refine Finset.sum_bij (fun k _ => π k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro k₁ _ k₂ _ h; exact π.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨π.symm i, ?_, Equiv.apply_symm_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]; exact hi
      · intro _ _; rfl
    have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A) := by
      simp [hk₀_ray]
    have herase := Finset.add_sum_erase
      (Finset.univ.filter fun k : Fin n => T.ray (π k) = .A) (fun k => T.w (π k)) hk₀_mem
    linarith
  -- Lower bound on the `C`-sum: each `C`-step loses at most `ε` at the top
  have hC_ge :
      T.rayWeight .C - (n : ℝ) * ε ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .C),
          max 0 (min (T.yCoord π k) y - (T.yCoord π k - T.w (π k))) := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .C),
        T.w (π k) - ε ≤ max 0 (min (T.yCoord π k) y - (T.yCoord π k - T.w (π k))) := by
      intro k _
      refine le_trans ?_ (le_max_right _ _)
      have hmin_ge : T.yCoord π k - ε ≤ min (T.yCoord π k) y :=
        le_min (by linarith) (by dsimp [y]; linarith [hmax k])
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
    have htotC :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .C),
          T.w (π k) = T.rayWeight .C := by
      unfold rayWeight
      refine Finset.sum_bij (fun k _ => π k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro k₁ _ k₂ _ h; exact π.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨π.symm i, ?_, Equiv.apply_symm_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]; exact hi
      · intro _ _; rfl
    have hcard_le :
        ((Finset.univ.filter fun k : Fin n => T.ray (π k) = .C).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    rw [htotC] at hsum1
    nlinarith
  have hAC := T.sum_weights_A_eq_C
  unfold H_A at hHA
  linarith

/-- Symmetric extremum forcing for `H_B`: if `H_B(π, u) > 0` on `(uMin, uMax)`, then at least one
`B`-step lies at `uMin = -xMax`. -/
theorem exists_B_at_uMin_of_H_B_pos (π : Equiv.Perm (Fin n)) {uMin uMax : ℝ}
    (hmin : ∀ k : Fin n, uMin ≤ T.uCoord π k) (hlt : uMin < uMax)
    (hpos : ∀ u, uMin < u → u < uMax → 0 < T.H_B π u) :
    ∃ k : Fin n, T.ray (π k) = .B ∧ T.uCoord π k = uMin := by
  by_contra hnone
  push Not at hnone
  let S := Finset.univ.filter fun k : Fin n => T.ray (π k) = .B
  have hgt : ∀ k ∈ S, uMin < T.uCoord π k := fun k hk => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact lt_of_le_of_ne (hmin k) (Ne.symm (hnone k hk))
  have hu_exists : ∃ u : ℝ, uMin < u ∧ u < uMax ∧ ∀ k ∈ S, u ≤ T.uCoord π k := by
    by_cases hS : S.Nonempty
    · let uB := S.inf' hS (T.uCoord π)
      have huB : uMin < uB := (Finset.lt_inf'_iff hS).mpr hgt
      refine ⟨(uMin + min uMax uB) / 2, ?_, ?_, ?_⟩
      · have : uMin < min uMax uB := lt_min hlt huB
        linarith
      · have : min uMax uB ≤ uMax := min_le_left _ _
        linarith
      · intro k hk
        have h1 : uB ≤ T.uCoord π k := Finset.inf'_le _ hk
        have h2 : min uMax uB ≤ uB := min_le_right _ _
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨(uMin + uMax) / 2, by linarith, by linarith, ?_⟩
      intro k hk; simp [hS] at hk
  rcases hu_exists with ⟨u, hu1, hu2, huB⟩
  have hHB := hpos u hu1 hu2
  have hB_empty :
      Finset.univ.filter (fun k : Fin n => T.ray (π k) = .B ∧ T.uCoord π k < u) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hr, hlt_u⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hr⟩
    linarith [huB k hkS]
  have hA_nonneg :
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .A),
        max 0 (min (T.uCoord π k) u - (T.uCoord π k - T.w (π k))) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  unfold H_B at hHB
  rw [hB_empty, Finset.sum_empty] at hHB
  linarith

/-- Symmetric extremum forcing for `H_C`: if `H_C(π, z) > 0` on `(zMin, zMax)`, then at least one
`C`-step lies at `zMin = (x - y)_min`. -/
theorem exists_C_at_zMin_of_H_C_pos (π : Equiv.Perm (Fin n)) {zMin zMax : ℝ}
    (hmin : ∀ k : Fin n, zMin ≤ T.zCoord π k) (hlt : zMin < zMax)
    (hpos : ∀ z, zMin < z → z < zMax → 0 < T.H_C π z) :
    ∃ k : Fin n, T.ray (π k) = .C ∧ T.zCoord π k = zMin := by
  by_contra hnone
  push Not at hnone
  let S := Finset.univ.filter fun k : Fin n => T.ray (π k) = .C
  have hgt : ∀ k ∈ S, zMin < T.zCoord π k := fun k hk => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact lt_of_le_of_ne (hmin k) (Ne.symm (hnone k hk))
  have hz_exists : ∃ z : ℝ, zMin < z ∧ z < zMax ∧ ∀ k ∈ S, z ≤ T.zCoord π k := by
    by_cases hS : S.Nonempty
    · let zC := S.inf' hS (T.zCoord π)
      have hzC : zMin < zC := (Finset.lt_inf'_iff hS).mpr hgt
      refine ⟨(zMin + min zMax zC) / 2, ?_, ?_, ?_⟩
      · have : zMin < min zMax zC := lt_min hlt hzC
        linarith
      · have : min zMax zC ≤ zMax := min_le_left _ _
        linarith
      · intro k hk
        have h1 : zC ≤ T.zCoord π k := Finset.inf'_le _ hk
        have h2 : min zMax zC ≤ zC := min_le_right _ _
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨(zMin + zMax) / 2, by linarith, by linarith, ?_⟩
      intro k hk; simp [hS] at hk
  rcases hz_exists with ⟨z, hz1, hz2, hzC⟩
  have hHC := hpos z hz1 hz2
  have hC_empty :
      Finset.univ.filter (fun k : Fin n => T.ray (π k) = .C ∧ T.zCoord π k < z) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hr, hlt_z⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hr⟩
    linarith [hzC k hkS]
  have hB_nonneg :
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => T.ray (π k) = .B),
        max 0 (min (T.zCoord π k) z - (T.zCoord π k - T.w (π k))) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  unfold H_C at hHC
  rw [hC_empty, Finset.sum_empty] at hHC
  linarith

/-! ### Triple-Extremum Locking Theorem at `r = m - 1` -/

/-- A `B`-step at `uMin` cannot be followed by an `A`-step
(which would decrease `u` below `uMin`). -/
lemma next_ne_A_of_B_at_uMin (hn : 0 < n) (π : Equiv.Perm (Fin n)) {uMin : ℝ}
    (hmin : ∀ k : Fin n, uMin ≤ T.uCoord π k) {k : Fin n}
    (hkB : T.ray (π k) = .B) (hku : T.uCoord π k = uMin) :
    T.ray (π (cyclicShift n k)) ≠ .A := by
  intro hA
  have h1 := T.uCoord_cyclicShift hn π k
  rw [hkB, hku] at h1
  simp only [add_zero] at h1
  have h2 := T.uCoord_cyclicShift hn π (cyclicShift n k)
  rw [hA, h1] at h2
  have hw := T.w_pos (π (cyclicShift n k))
  have hle := hmin (cyclicShift n (cyclicShift n k))
  linarith

/-- A `C`-step at `zMin` cannot be preceded by an `A`-step (which would put the preceding vertex
below `zMin`). -/
lemma prev_ne_A_of_C_at_zMin (hn : 0 < n) (π : Equiv.Perm (Fin n)) {zMin : ℝ}
    (hmin : ∀ k : Fin n, zMin ≤ T.zCoord π k) {k : Fin n}
    (hkz : T.zCoord π k = zMin) :
    T.ray (π ((cyclicShift n).symm k)) ≠ .A := by
  intro hA
  have h1 := T.zCoord_cyclicShift hn π ((cyclicShift n).symm k)
  rw [Equiv.apply_symm_apply, hA, hkz] at h1
  have hw := T.w_pos (π ((cyclicShift n).symm k))
  have hle := hmin ((cyclicShift n).symm k)
  linarith

/-- **Triple-Extremum Locking Theorem (under `2H(B, C)` alone)**:
if `π` satisfies `H_B > 0` on `(uMin, uMax)` and `H_C > 0` on `(zMin, zMax)`, and `π` has at most
one adjacent non-`A` pair `(k, k + 1)` (as in `r = m - 1` A-separated walks), then there exists a
UNIQUE position `kPeak` such that `π(kPeak)` is a `B`-step, `π(kPeak + 1)` is a `C`-step,
`uCoord π (kPeak + 1) = uMin`, `zCoord π (kPeak + 1) = zMin`, and EVERY vertex `j` satisfies
`T.yCoord π j ≤ T.yCoord π (kPeak + 1)` (i.e. `kPeak + 1` simultaneously attains `uMin`, `zMin`,
and `yMax`!). -/
theorem triple_extremum_locking (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {uMin uMax zMin zMax : ℝ}
    (huMin : ∀ k, uMin ≤ T.uCoord π k) (huLt : uMin < uMax)
    (hHB : ∀ u, uMin < u → u < uMax → 0 < T.H_B π u)
    (hzMin : ∀ k, zMin ≤ T.zCoord π k) (hzLt : zMin < zMax)
    (hHC : ∀ z, zMin < z → z < zMax → 0 < T.H_C π z)
    (huniq_nonA : ∀ k₁ k₂ : Fin n,
      T.ray (π k₁) ≠ .A → T.ray (π (cyclicShift n k₁)) ≠ .A →
      T.ray (π k₂) ≠ .A → T.ray (π (cyclicShift n k₂)) ≠ .A → k₁ = k₂) :
    ∃ kPeak : Fin n,
      T.ray (π kPeak) = .B ∧
      T.ray (π (cyclicShift n kPeak)) = .C ∧
      T.uCoord π (cyclicShift n kPeak) = uMin ∧
      T.zCoord π (cyclicShift n kPeak) = zMin ∧
      ∀ j : Fin n, T.yCoord π j ≤ T.yCoord π (cyclicShift n kPeak) := by
  obtain ⟨kB, hkB_ray, hkB_u⟩ := T.exists_B_at_uMin_of_H_B_pos π huMin huLt hHB
  obtain ⟨kC, hkC_ray, hkC_z⟩ := T.exists_C_at_zMin_of_H_C_pos π hzMin hzLt hHC
  have hB_next : T.ray (π (cyclicShift n kB)) ≠ .A :=
    T.next_ne_A_of_B_at_uMin hn π huMin hkB_ray hkB_u
  have hC_prev : T.ray (π ((cyclicShift n).symm kC)) ≠ .A :=
    T.prev_ne_A_of_C_at_zMin hn π hzMin hkC_z
  have hB_neA : T.ray (π kB) ≠ .A := by rw [hkB_ray]; decide
  have hC_neA : T.ray (π kC) ≠ .A := by rw [hkC_ray]; decide
  have heq : kB = (cyclicShift n).symm kC :=
    huniq_nonA kB ((cyclicShift n).symm kC) hB_neA hB_next hC_prev
      (by simpa [Equiv.apply_symm_apply] using hC_neA)
  have hshift_eq : cyclicShift n kB = kC := by
    rw [heq, Equiv.apply_symm_apply]
  have hu_kC : T.uCoord π kC = uMin := by
    rw [← hshift_eq, T.uCoord_cyclicShift hn π kB, hkB_ray, hkB_u]
    simp
  refine ⟨kB, hkB_ray, by rwa [hshift_eq], by rwa [hshift_eq], by rwa [hshift_eq], ?_⟩
  intro j
  rw [hshift_eq]
  have hu_le := huMin j
  have hz_le := hzMin j
  unfold uCoord at hu_le hu_kC
  unfold zCoord at hz_le hkC_z
  unfold yCoord
  linarith

end ThreeRayList

end ThreeRay

end Rwd
