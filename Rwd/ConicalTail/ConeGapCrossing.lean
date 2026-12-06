/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.HeavyCoreTightGap

/-!
# Exact Cone-Gap Crossing, Extreme-Corner Trap, and Binomial-Mode Pigeonhole

Formalizes three elementary building blocks for closing the `C₁ √n ≤ d ≤ 4 √(n log n)` regime:

1. **Exact Cone-Gap Crossing (Step 3, Lemma 3.1)**:
   * `not_isSimpleWalk_of_coneGap_bc` and `not_isSimpleWalk_of_coneGap_cb`: if `b` lies in the
     right flanking cone (`y_b > 0`, `x_b > α y_b`), `c` lies in the left flanking cone
     (`y_c > 0`, `x_c < -α y_c`), and the intermediate gap displacement `w = (x_w, y_w)` lies in
     the narrow downward cone (`y_w < 0`, `|x_w| ≤ α (-y_w)`) with `-y_w ≤ min y_b y_c`, then
     segments `b` and `c` intersect and `¬ s.IsSimpleWalk π`.
2. **Exact Extreme-Corner Trap (Step 4, Lemma 4.1)**:
   * `not_isSimpleWalk_of_trappedCorner_ccw` and `not_isSimpleWalk_of_trappedCorner_cw`: if a
     CCW trapped corner (`det2 h₁ h₂ > 0`, `y₁ > 0`, `y₂ < 0`) or CW trapped corner
     (`det2 h₂ h₁ > 0`, `y₁ < 0`, `y₂ > 0`) is separated by a gap displacement `w = (x_w, y_w)`
     in a narrow rightward cone (`x_w > 0`, `|y_w| ≤ ε x_w`) below the corner clearance, then
     segments `h₁` and `h₂` intersect and `¬ s.IsSimpleWalk π`.
3. **Exact Binomial-Mode Pigeonhole Lower Bound (Step 3, Lemma 3.2)**:
   * `binomial_mode_ge_one_div_succ`: for all `n ≥ 1` and `m ≤ n`, `m` maximizes the `Bin(n, m/n)`
     point mass, hence `((n + 1 : ℝ))⁻¹ ≤ C(n, m) (m / n)^m (1 - m / n)^(n - m)` with zero
     Stirling approximation.
-/

@[expose] public section

namespace Rwd

namespace ConeGapCrossing

open StepList HeavyCoreTightGap

/-- **Step 3, Lemma 3.1 (`b` before `c`)**:
If `v_i = b` (`y_b > 0`, `x_b > α y_b`) and `v_j = c` (`y_c > 0`, `x_c < -α y_c`) are cyclically
non-adjacent edges separated by a downward narrow-cone displacement `w = (x_w, y_w)` (`y_w < 0`,
`|x_w| ≤ α (-y_w)`, `-y_w ≤ min y_b y_c`), then `¬ s.IsSimpleWalk π`. -/
theorem not_isSimpleWalk_of_coneGap_bc {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) (hnotwrap : ¬ (i = 0 ∧ j = n - 1))
    {α : ℝ} (hα : 0 ≤ α)
    (hyb : 0 < (s.steps (π ⟨i, by omega⟩)).2)
    (hxb : α * (s.steps (π ⟨i, by omega⟩)).2 < (s.steps (π ⟨i, by omega⟩)).1)
    (hyc : 0 < (s.steps (π ⟨j, hjn⟩)).2)
    (hxc : (s.steps (π ⟨j, hjn⟩)).1 < -(α * (s.steps (π ⟨j, hjn⟩)).2))
    (hyw : (s.waypoint π j - s.waypoint π (i + 1)).2 < 0)
    (hxw : |(s.waypoint π j - s.waypoint π (i + 1)).1| ≤
      α * -(s.waypoint π j - s.waypoint π (i + 1)).2)
    (hle_b : -(s.waypoint π j - s.waypoint π (i + 1)).2 ≤ (s.steps (π ⟨i, by omega⟩)).2)
    (hle_c : -(s.waypoint π j - s.waypoint π (i + 1)).2 ≤ (s.steps (π ⟨j, hjn⟩)).2) :
    ¬ s.IsSimpleWalk π := by
  have hxw_lo : -(α * -(s.waypoint π j - s.waypoint π (i + 1)).2) ≤
      (s.waypoint π j - s.waypoint π (i + 1)).1 := (abs_le.mp hxw).1
  have hxw_hi : (s.waypoint π j - s.waypoint π (i + 1)).1 ≤
      α * -(s.waypoint π j - s.waypoint π (i + 1)).2 := (abs_le.mp hxw).2
  have hxb_pos : 0 < (s.steps (π ⟨i, by omega⟩)).1 := by nlinarith
  have hxc_neg : (s.steps (π ⟨j, hjn⟩)).1 < 0 := by nlinarith
  have hαb : α * -(s.waypoint π j - s.waypoint π (i + 1)).2 ≤
      α * (s.steps (π ⟨i, by omega⟩)).2 := mul_le_mul_of_nonneg_left hle_b hα
  have hαc : α * -(s.waypoint π j - s.waypoint π (i + 1)).2 ≤
      α * (s.steps (π ⟨j, hjn⟩)).2 := mul_le_mul_of_nonneg_left hle_c hα
  apply not_isSimpleWalk_of_nonAdj_det2_pos s π hij hjn hnotwrap
  · unfold det2; nlinarith
  · unfold det2; nlinarith
  · unfold det2
    have h1 : (s.steps (π ⟨j, hjn⟩)).1 * (s.waypoint π j - s.waypoint π (i + 1)).2 ≤
        -(s.steps (π ⟨j, hjn⟩)).1 * (s.steps (π ⟨i, by omega⟩)).2 := by nlinarith
    have h2 : -((s.steps (π ⟨j, hjn⟩)).2 * (s.waypoint π j - s.waypoint π (i + 1)).1) ≤
        α * (s.steps (π ⟨i, by omega⟩)).2 * (s.steps (π ⟨j, hjn⟩)).2 := by nlinarith
    have h3 : α * (s.steps (π ⟨i, by omega⟩)).2 * (s.steps (π ⟨j, hjn⟩)).2 <
        (s.steps (π ⟨i, by omega⟩)).1 * (s.steps (π ⟨j, hjn⟩)).2 := by nlinarith
    linarith
  · unfold det2; nlinarith
  · unfold det2
    have h1 : -((s.waypoint π j - s.waypoint π (i + 1)).2 * (s.steps (π ⟨i, by omega⟩)).1) ≤
        (s.steps (π ⟨i, by omega⟩)).1 * (s.steps (π ⟨j, hjn⟩)).2 := by nlinarith
    have h2 : (s.waypoint π j - s.waypoint π (i + 1)).1 * (s.steps (π ⟨i, by omega⟩)).2 ≤
        α * (s.steps (π ⟨j, hjn⟩)).2 * (s.steps (π ⟨i, by omega⟩)).2 := by nlinarith
    have h3 : α * (s.steps (π ⟨j, hjn⟩)).2 * (s.steps (π ⟨i, by omega⟩)).2 <
        -(s.steps (π ⟨j, hjn⟩)).1 * (s.steps (π ⟨i, by omega⟩)).2 := by nlinarith
    linarith

/-- **Step 3, Lemma 3.1 (`c` before `b`)**:
Symmetric counterpart to `not_isSimpleWalk_of_coneGap_bc` when `v_i = c` and `v_j = b`. -/
theorem not_isSimpleWalk_of_coneGap_cb {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) (hnotwrap : ¬ (i = 0 ∧ j = n - 1))
    {α : ℝ} (hα : 0 ≤ α)
    (hyc : 0 < (s.steps (π ⟨i, by omega⟩)).2)
    (hxc : (s.steps (π ⟨i, by omega⟩)).1 < -(α * (s.steps (π ⟨i, by omega⟩)).2))
    (hyb : 0 < (s.steps (π ⟨j, hjn⟩)).2)
    (hxb : α * (s.steps (π ⟨j, hjn⟩)).2 < (s.steps (π ⟨j, hjn⟩)).1)
    (hyw : (s.waypoint π j - s.waypoint π (i + 1)).2 < 0)
    (hxw : |(s.waypoint π j - s.waypoint π (i + 1)).1| ≤
      α * -(s.waypoint π j - s.waypoint π (i + 1)).2)
    (hle_c : -(s.waypoint π j - s.waypoint π (i + 1)).2 ≤ (s.steps (π ⟨i, by omega⟩)).2)
    (hle_b : -(s.waypoint π j - s.waypoint π (i + 1)).2 ≤ (s.steps (π ⟨j, hjn⟩)).2) :
    ¬ s.IsSimpleWalk π := by
  have hxw_lo : -(α * -(s.waypoint π j - s.waypoint π (i + 1)).2) ≤
      (s.waypoint π j - s.waypoint π (i + 1)).1 := (abs_le.mp hxw).1
  have hxw_hi : (s.waypoint π j - s.waypoint π (i + 1)).1 ≤
      α * -(s.waypoint π j - s.waypoint π (i + 1)).2 := (abs_le.mp hxw).2
  have hxb_pos : 0 < (s.steps (π ⟨j, hjn⟩)).1 := by nlinarith
  have hxc_neg : (s.steps (π ⟨i, by omega⟩)).1 < 0 := by nlinarith
  have hαc : α * -(s.waypoint π j - s.waypoint π (i + 1)).2 ≤
      α * (s.steps (π ⟨i, by omega⟩)).2 := mul_le_mul_of_nonneg_left hle_c hα
  have hαb : α * -(s.waypoint π j - s.waypoint π (i + 1)).2 ≤
      α * (s.steps (π ⟨j, hjn⟩)).2 := mul_le_mul_of_nonneg_left hle_b hα
  apply not_isSimpleWalk_of_nonAdj_det2_neg s π hij hjn hnotwrap
  · unfold det2; nlinarith
  · unfold det2; nlinarith
  · unfold det2
    have h1 : -((s.waypoint π j - s.waypoint π (i + 1)).2 * (s.steps (π ⟨j, hjn⟩)).1) ≤
        (s.steps (π ⟨j, hjn⟩)).1 * (s.steps (π ⟨i, by omega⟩)).2 := by nlinarith
    have h2 : (s.waypoint π j - s.waypoint π (i + 1)).1 * (s.steps (π ⟨j, hjn⟩)).2 ≤
        α * (s.steps (π ⟨i, by omega⟩)).2 * (s.steps (π ⟨j, hjn⟩)).2 := by nlinarith
    have h3 : α * (s.steps (π ⟨i, by omega⟩)).2 * (s.steps (π ⟨j, hjn⟩)).2 <
        -(s.steps (π ⟨i, by omega⟩)).1 * (s.steps (π ⟨j, hjn⟩)).2 := by nlinarith
    linarith
  · unfold det2; nlinarith
  · unfold det2
    have h1 : (s.steps (π ⟨i, by omega⟩)).1 * (s.waypoint π j - s.waypoint π (i + 1)).2 ≤
        -(s.steps (π ⟨i, by omega⟩)).1 * (s.steps (π ⟨j, hjn⟩)).2 := by nlinarith
    have h2 : -((s.steps (π ⟨i, by omega⟩)).2 * (s.waypoint π j - s.waypoint π (i + 1)).1) ≤
        α * (s.steps (π ⟨j, hjn⟩)).2 * (s.steps (π ⟨i, by omega⟩)).2 := by nlinarith
    have h3 : α * (s.steps (π ⟨j, hjn⟩)).2 * (s.steps (π ⟨i, by omega⟩)).2 <
        (s.steps (π ⟨j, hjn⟩)).1 * (s.steps (π ⟨i, by omega⟩)).2 := by nlinarith
    linarith

/-- **Step 4, Lemma 4.1 (CCW Trapped Corner)**:
If `v_i = h₁`, `v_j = h₂` form a CCW trapped corner (`det2 h₁ h₂ > 0`, `y₁ > 0`, `y₂ < 0`)
separated by a narrow rightward-cone displacement `w = (x_w, y_w)` (`x_w > 0`, `|y_w| ≤ ε x_w`)
within the corner clearance, then `¬ s.IsSimpleWalk π`. -/
theorem not_isSimpleWalk_of_trappedCorner_ccw {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) (hnotwrap : ¬ (i = 0 ∧ j = n - 1))
    {ε : ℝ}
    (hD : 0 < det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩)))
    (hxw : 0 < (s.waypoint π j - s.waypoint π (i + 1)).1)
    (hyw : |(s.waypoint π j - s.waypoint π (i + 1)).2| ≤
      ε * (s.waypoint π j - s.waypoint π (i + 1)).1)
    (hcone1 : ε * |(s.steps (π ⟨i, by omega⟩)).1| ≤ (s.steps (π ⟨i, by omega⟩)).2)
    (hcone2 : ε * |(s.steps (π ⟨j, hjn⟩)).1| ≤ -(s.steps (π ⟨j, hjn⟩)).2)
    (hclear1 : ((s.steps (π ⟨i, by omega⟩)).2 + ε * |(s.steps (π ⟨i, by omega⟩)).1|) *
      (s.waypoint π j - s.waypoint π (i + 1)).1 ≤
      det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩)))
    (hclear2 : (-(s.steps (π ⟨j, hjn⟩)).2 + ε * |(s.steps (π ⟨j, hjn⟩)).1|) *
      (s.waypoint π j - s.waypoint π (i + 1)).1 ≤
      det2 (s.steps (π ⟨i, by omega⟩)) (s.steps (π ⟨j, hjn⟩))) :
    ¬ s.IsSimpleWalk π := by
  have h1_abs : |(s.steps (π ⟨i, by omega⟩)).1 * (s.waypoint π j - s.waypoint π (i + 1)).2| ≤
      ε * |(s.steps (π ⟨i, by omega⟩)).1| * (s.waypoint π j - s.waypoint π (i + 1)).1 := by
    rw [abs_mul]
    calc |(s.steps (π ⟨i, by omega⟩)).1| * |(s.waypoint π j - s.waypoint π (i + 1)).2|
        ≤ |(s.steps (π ⟨i, by omega⟩)).1| * (ε * (s.waypoint π j - s.waypoint π (i + 1)).1) :=
          mul_le_mul_of_nonneg_left hyw (abs_nonneg _)
      _ = ε * |(s.steps (π ⟨i, by omega⟩)).1| * (s.waypoint π j - s.waypoint π (i + 1)).1 := by ring
  have h2_abs : |(s.steps (π ⟨j, hjn⟩)).1 * (s.waypoint π j - s.waypoint π (i + 1)).2| ≤
      ε * |(s.steps (π ⟨j, hjn⟩)).1| * (s.waypoint π j - s.waypoint π (i + 1)).1 := by
    rw [abs_mul]
    calc |(s.steps (π ⟨j, hjn⟩)).1| * |(s.waypoint π j - s.waypoint π (i + 1)).2|
        ≤ |(s.steps (π ⟨j, hjn⟩)).1| * (ε * (s.waypoint π j - s.waypoint π (i + 1)).1) :=
          mul_le_mul_of_nonneg_left hyw (abs_nonneg _)
      _ = ε * |(s.steps (π ⟨j, hjn⟩)).1| * (s.waypoint π j - s.waypoint π (i + 1)).1 := by ring
  have h1_lo := (abs_le.mp h1_abs).1
  have h1_hi := (abs_le.mp h1_abs).2
  have h2_lo := (abs_le.mp h2_abs).1
  have h2_hi := (abs_le.mp h2_abs).2
  apply not_isSimpleWalk_of_nonAdj_det2_pos s π hij hjn hnotwrap hD
  · unfold det2; nlinarith
  · unfold det2 at hclear2 ⊢; nlinarith
  · unfold det2; nlinarith
  · unfold det2 at hclear1 ⊢; nlinarith

/-- **Step 4, Lemma 4.1 (CW Trapped Corner)**:
Symmetric counterpart to `not_isSimpleWalk_of_trappedCorner_ccw` when `det2 h₂ h₁ > 0`,
`y₁ < 0`, and `y₂ > 0`. -/
theorem not_isSimpleWalk_of_trappedCorner_cw {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i + 1 < j) (hjn : j < n) (hnotwrap : ¬ (i = 0 ∧ j = n - 1))
    {ε : ℝ}
    (hD : 0 < det2 (s.steps (π ⟨j, hjn⟩)) (s.steps (π ⟨i, by omega⟩)))
    (hxw : 0 < (s.waypoint π j - s.waypoint π (i + 1)).1)
    (hyw : |(s.waypoint π j - s.waypoint π (i + 1)).2| ≤
      ε * (s.waypoint π j - s.waypoint π (i + 1)).1)
    (hcone1 : ε * |(s.steps (π ⟨i, by omega⟩)).1| ≤ -(s.steps (π ⟨i, by omega⟩)).2)
    (hcone2 : ε * |(s.steps (π ⟨j, hjn⟩)).1| ≤ (s.steps (π ⟨j, hjn⟩)).2)
    (hclear1 : (-(s.steps (π ⟨i, by omega⟩)).2 + ε * |(s.steps (π ⟨i, by omega⟩)).1|) *
      (s.waypoint π j - s.waypoint π (i + 1)).1 ≤
      det2 (s.steps (π ⟨j, hjn⟩)) (s.steps (π ⟨i, by omega⟩)))
    (hclear2 : ((s.steps (π ⟨j, hjn⟩)).2 + ε * |(s.steps (π ⟨j, hjn⟩)).1|) *
      (s.waypoint π j - s.waypoint π (i + 1)).1 ≤
      det2 (s.steps (π ⟨j, hjn⟩)) (s.steps (π ⟨i, by omega⟩))) :
    ¬ s.IsSimpleWalk π := by
  have h1_abs : |(s.steps (π ⟨i, by omega⟩)).1 * (s.waypoint π j - s.waypoint π (i + 1)).2| ≤
      ε * |(s.steps (π ⟨i, by omega⟩)).1| * (s.waypoint π j - s.waypoint π (i + 1)).1 := by
    rw [abs_mul]
    calc |(s.steps (π ⟨i, by omega⟩)).1| * |(s.waypoint π j - s.waypoint π (i + 1)).2|
        ≤ |(s.steps (π ⟨i, by omega⟩)).1| * (ε * (s.waypoint π j - s.waypoint π (i + 1)).1) :=
          mul_le_mul_of_nonneg_left hyw (abs_nonneg _)
      _ = ε * |(s.steps (π ⟨i, by omega⟩)).1| * (s.waypoint π j - s.waypoint π (i + 1)).1 := by ring
  have h2_abs : |(s.steps (π ⟨j, hjn⟩)).1 * (s.waypoint π j - s.waypoint π (i + 1)).2| ≤
      ε * |(s.steps (π ⟨j, hjn⟩)).1| * (s.waypoint π j - s.waypoint π (i + 1)).1 := by
    rw [abs_mul]
    calc |(s.steps (π ⟨j, hjn⟩)).1| * |(s.waypoint π j - s.waypoint π (i + 1)).2|
        ≤ |(s.steps (π ⟨j, hjn⟩)).1| * (ε * (s.waypoint π j - s.waypoint π (i + 1)).1) :=
          mul_le_mul_of_nonneg_left hyw (abs_nonneg _)
      _ = ε * |(s.steps (π ⟨j, hjn⟩)).1| * (s.waypoint π j - s.waypoint π (i + 1)).1 := by ring
  have h1_lo := (abs_le.mp h1_abs).1
  have h1_hi := (abs_le.mp h1_abs).2
  have h2_lo := (abs_le.mp h2_abs).1
  have h2_hi := (abs_le.mp h2_abs).2
  apply not_isSimpleWalk_of_nonAdj_det2_neg s π hij hjn hnotwrap hD
  · unfold det2; nlinarith
  · unfold det2 at hclear2 ⊢; nlinarith
  · unfold det2; nlinarith
  · unfold det2 at hclear1 ⊢; nlinarith

/-- Adjacent binomial term inequality: for `k < m ≤ n` and `p = m / n`,
`P(Bin(n, p) = k) ≤ P(Bin(n, p) = k + 1)`. -/
private lemma binomTerm_le_succ {n m k : ℕ} (hkm : k < m) (hmn : m ≤ n) :
    (n.choose k : ℝ) * ((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - k) ≤
      (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) ^ (k + 1) * (1 - (m : ℝ) / n) ^ (n - (k + 1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp0 : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
  have hq0 : (0 : ℝ) ≤ 1 - (m : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn]; exact_mod_cast hmn
  have hnk : n - k = n - (k + 1) + 1 := by omega
  rw [hnk, pow_succ, pow_succ]
  have hchoose : ((n.choose (k + 1) : ℕ) * (k + 1) : ℝ) = (n.choose k : ℝ) * (n - k : ℝ) := by
    have h := Nat.choose_succ_right_eq n k
    have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) :=
      congrArg Nat.cast h
    push_cast [Nat.cast_sub (show k ≤ n by omega)] at hcast
    linarith
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hmul : (n.choose k : ℝ) * (1 - (m : ℝ) / n) ≤ (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) := by
    have hstep : (n.choose k : ℝ) * (1 - (m : ℝ) / n) * (k + 1) ≤
        (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) * (k + 1) := by
      have hrhs : (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) * (k + 1) =
          (n.choose k : ℝ) * (n - k : ℝ) * ((m : ℝ) / n) := by
        calc (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) * (k + 1)
            = ((n.choose (k + 1) : ℝ) * (k + 1)) * ((m : ℝ) / n) := by ring
          _ = (n.choose k : ℝ) * (n - k : ℝ) * ((m : ℝ) / n) := by rw [hchoose]
      rw [hrhs]
      have hdiff : (1 - (m : ℝ) / n) * (k + 1) ≤ (n - k : ℝ) * ((m : ℝ) / n) := by
        rw [show (1 - (m : ℝ) / n) * (k + 1) = ((n - m : ℝ) * (k + 1)) / n by
              field_simp [hn.ne'],
            show (n - k : ℝ) * ((m : ℝ) / n) = ((n - k : ℝ) * m) / n by
              field_simp [hn.ne']]
        apply div_le_div_of_nonneg_right _ hn.le
        have hkm' : (k + 1 : ℝ) ≤ m := by exact_mod_cast hkm
        have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
        nlinarith
      calc (n.choose k : ℝ) * (1 - (m : ℝ) / n) * (k + 1)
          = (n.choose k : ℝ) * ((1 - (m : ℝ) / n) * (k + 1)) := by ring
        _ ≤ (n.choose k : ℝ) * ((n - k : ℝ) * ((m : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        _ = (n.choose k : ℝ) * (n - k : ℝ) * ((m : ℝ) / n) := by ring
    exact le_of_mul_le_mul_right hstep hk1
  have hpow_nonneg : (0 : ℝ) ≤ ((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - (k + 1)) :=
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _)
  calc (n.choose k : ℝ) * ((m : ℝ) / n) ^ k * ((1 - (m : ℝ) / n) ^ (n - (k + 1)) *
        (1 - (m : ℝ) / n))
      = ((n.choose k : ℝ) * (1 - (m : ℝ) / n)) *
        (((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - (k + 1))) := by ring
    _ ≤ ((n.choose (k + 1) : ℝ) * ((m : ℝ) / n)) *
        (((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - (k + 1))) :=
      mul_le_mul_of_nonneg_right hmul hpow_nonneg
    _ = (n.choose (k + 1) : ℝ) * (((m : ℝ) / n) ^ k * ((m : ℝ) / n)) *
        (1 - (m : ℝ) / n) ^ (n - (k + 1)) := by ring

/-- Adjacent binomial term inequality: for `m ≤ k < n` and `p = m / n`,
`P(Bin(n, p) = k + 1) ≤ P(Bin(n, p) = k)`. -/
private lemma binomTerm_succ_le {n m k : ℕ} (hmk : m ≤ k) (hkn : k < n) :
    (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) ^ (k + 1) * (1 - (m : ℝ) / n) ^ (n - (k + 1)) ≤
      (n.choose k : ℝ) * ((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - k) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp0 : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
  have hq0 : (0 : ℝ) ≤ 1 - (m : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn]; exact_mod_cast (show m ≤ n by omega)
  have hnk : n - k = n - (k + 1) + 1 := by omega
  rw [hnk, pow_succ, pow_succ]
  have hchoose : ((n.choose (k + 1) : ℕ) * (k + 1) : ℝ) = (n.choose k : ℝ) * (n - k : ℝ) := by
    have h := Nat.choose_succ_right_eq n k
    have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) :=
      congrArg Nat.cast h
    push_cast [Nat.cast_sub (show k ≤ n by omega)] at hcast
    linarith
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hmul : (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) ≤ (n.choose k : ℝ) * (1 - (m : ℝ) / n) := by
    have hstep : (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) * (k + 1) ≤
        (n.choose k : ℝ) * (1 - (m : ℝ) / n) * (k + 1) := by
      have hlhs : (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) * (k + 1) =
          (n.choose k : ℝ) * (n - k : ℝ) * ((m : ℝ) / n) := by
        calc (n.choose (k + 1) : ℝ) * ((m : ℝ) / n) * (k + 1)
            = ((n.choose (k + 1) : ℝ) * (k + 1)) * ((m : ℝ) / n) := by ring
          _ = (n.choose k : ℝ) * (n - k : ℝ) * ((m : ℝ) / n) := by rw [hchoose]
      rw [hlhs]
      have hdiff : (n - k : ℝ) * ((m : ℝ) / n) ≤ (1 - (m : ℝ) / n) * (k + 1) := by
        rw [show (1 - (m : ℝ) / n) * (k + 1) = ((n - m : ℝ) * (k + 1)) / n by
              field_simp [hn.ne'],
            show (n - k : ℝ) * ((m : ℝ) / n) = ((n - k : ℝ) * m) / n by
              field_simp [hn.ne']]
        apply div_le_div_of_nonneg_right _ hn.le
        have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
        have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
        nlinarith
      calc (n.choose k : ℝ) * (n - k : ℝ) * ((m : ℝ) / n)
          = (n.choose k : ℝ) * ((n - k : ℝ) * ((m : ℝ) / n)) := by ring
        _ ≤ (n.choose k : ℝ) * ((1 - (m : ℝ) / n) * (k + 1)) :=
          mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        _ = (n.choose k : ℝ) * (1 - (m : ℝ) / n) * (k + 1) := by ring
    exact le_of_mul_le_mul_right hstep hk1
  have hpow_nonneg : (0 : ℝ) ≤ ((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - (k + 1)) :=
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _)
  calc (n.choose (k + 1) : ℝ) * (((m : ℝ) / n) ^ k * ((m : ℝ) / n)) *
        (1 - (m : ℝ) / n) ^ (n - (k + 1))
      = ((n.choose (k + 1) : ℝ) * ((m : ℝ) / n)) *
        (((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - (k + 1))) := by ring
    _ ≤ ((n.choose k : ℝ) * (1 - (m : ℝ) / n)) *
        (((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - (k + 1))) :=
      mul_le_mul_of_nonneg_right hmul hpow_nonneg
    _ = (n.choose k : ℝ) * ((m : ℝ) / n) ^ k *
        ((1 - (m : ℝ) / n) ^ (n - (k + 1)) * (1 - (m : ℝ) / n)) := by ring

/-- **Step 3, Lemma 3.2 (Exact Binomial-Mode Pigeonhole Lower Bound)**:
For any `n ≥ 1` and `m ≤ n`, `m` is a mode of `Bin(n, m / n)`, so
`((n + 1 : ℝ))⁻¹ ≤ C(n, m) * (m / n)^m * (1 - m / n)^(n - m)`. -/
theorem binomial_mode_ge_one_div_succ {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    ((n + 1 : ℝ))⁻¹ ≤
      (n.choose m : ℝ) * ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m) := by
  let f : ℕ → ℝ := fun k =>
    (n.choose k : ℝ) * ((m : ℝ) / n) ^ k * (1 - (m : ℝ) / n) ^ (n - k)
  have hmax : ∀ k ∈ Finset.range (n + 1), f k ≤ f m := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkm : k ≤ m
    · have hmono : ∀ d : ℕ, k + d ≤ m → f k ≤ f (k + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : f (k + d) ≤ f (k + d + 1) := binomTerm_le_succ (by omega) hmn
          exact h1.trans h2
      simpa [Nat.add_sub_of_le hkm] using hmono (m - k) (by omega)
    · have hmk : m ≤ k := by omega
      have hanti : ∀ d : ℕ, m + d ≤ n → f (m + d) ≤ f m := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          have h1 : f (m + d + 1) ≤ f (m + d) := binomTerm_succ_le (by omega) (by omega)
          exact h1.trans (ih (by omega))
      simpa [Nat.add_sub_of_le hmk] using hanti (k - m) (by omega)
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), f k = 1 := by
    have hbin := add_pow ((m : ℝ) / n) (1 - (m : ℝ) / n) n
    rw [add_sub_cancel, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]; ring
  have hsum_le : ∑ k ∈ Finset.range (n + 1), f k ≤ (n + 1 : ℝ) * f m := by
    calc ∑ k ∈ Finset.range (n + 1), f k
        ≤ ∑ _k ∈ Finset.range (n + 1), f m := Finset.sum_le_sum hmax
      _ = (n + 1 : ℝ) * f m := by simp
  rw [hsum_eq] at hsum_le
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos]
  linarith

end ConeGapCrossing

end Rwd
