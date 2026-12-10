/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.TwoThirds.Assembly

/-!
# Dyadic Harmonic Collapse & Supporting Chord Trapping Lemma (`TwoThirds` Upgrade)

This module provides two foundational building blocks for sharpening the unconditional
`Rwd.TwoThirds` upper bound:

1. **Direct Harmonic Collapse of Nonempty-Flank Sum (`nonempty_harmonic_sum_le`)**:
   replaces the uniform `1 / h` cutoff in `unflagged_nonempty_sum_le` by direct harmonic summation
   over rank fibers (`≤ 2 * k`), eliminating the parameter `h` and collapsing Terms 4 + 5 to
   `4 * C * W_max * k * (1 + log k)^5` (`O(L^6 / n)` when `W_max = O(L / (k * n))`).
2. **Coordinate-Free Supporting Chord Trapping Lemma (`supportingChord_flank_lt`)**:
   for any simple closed walk `π` of length `n ≥ 4`, if step `u = s_{π m}` is a supporting chord
   (both flanking runs `m - L .. m - 1` and `m + 1 .. m + R` lie strictly on the negative side
   `det2 u (walk t - waypoint m) < 0` with `L + 1 + R < n`) and every step in both runs has
   `chordDot2 u (s_{π j}) < 0`, then at least one flanking run has total
   backward projection strictly less than `‖u‖² = chordDot2 u u`:
   $$\min\Bigl(-\sum_{j=m-L}^{m-1} \langle u, s_{\pi j}\rangle,\;
     -\sum_{j=m+1}^{m+R} \langle u, s_{\pi j}\rangle\Bigr) < \langle u, u\rangle.$$
-/

@[expose] public section

namespace Rwd

/-! ### Section 1: Direct Harmonic Collapse of Nonempty-Flank Sum (Eliminating `h`) -/

/-- **Direct Harmonic Collapse of Nonempty-Flank Sum**: when `0 ≤ w p ≤ W_max` on `S` and each
rank `r₀, r₁ ∈ [1, k]` has fiber size at most `2 * k`, summing
`w p * C * (1 + log k)^4 * (1 / r₀ p + 1 / r₁ p)` directly (without any `h` cutoff) yields at most
`4 * C * W_max * k * (1 + log k)^5`. -/
theorem nonempty_harmonic_sum_le {α : Type*} (S : Finset α) (w : α → ℝ) (r₀ r₁ : α → ℕ)
    (k : ℕ) (hk : 1 ≤ k) {C W_max : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W_max)
    (hw_le : ∀ p ∈ S, w p ≤ W_max)
    (hr₀_ge : ∀ p ∈ S, 1 ≤ r₀ p) (hr₀_le : ∀ p ∈ S, r₀ p ≤ k)
    (hr₁_ge : ∀ p ∈ S, 1 ≤ r₁ p) (hr₁_le : ∀ p ∈ S, r₁ p ≤ k)
    (hfiber₀ : ∀ m ∈ Finset.Icc 1 k, (S.filter fun p => r₀ p = m).card ≤ 2 * k)
    (hfiber₁ : ∀ m ∈ Finset.Icc 1 k, (S.filter fun p => r₁ p = m).card ≤ 2 * k) :
    ∑ p ∈ S, w p * (C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))) ≤
      4 * C * W_max * (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 5 := by
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hL_nn : 0 ≤ 1 + Real.log (k : ℝ) := by linarith
  have hs₀ := sum_pair_inv_rank_le S r₀ k (2 * k) hk hr₀_ge hr₀_le hfiber₀
  have hs₁ := sum_pair_inv_rank_le S r₁ k (2 * k) hk hr₁_ge hr₁_le hfiber₁
  have hterm : ∀ p ∈ S,
      w p * (C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))) ≤
      W_max * (C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))) := by
    intro p hp
    have hr_nn : 0 ≤ C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ)) := by
      positivity
    exact mul_le_mul_of_nonneg_right (hw_le p hp) hr_nn
  have hadd : ∑ p ∈ S, (1 : ℝ) / (r₀ p : ℝ) + ∑ p ∈ S, (1 : ℝ) / (r₁ p : ℝ) ≤
      4 * (k : ℝ) * (1 + Real.log (k : ℝ)) := by
    push_cast at hs₀ hs₁
    linarith
  calc ∑ p ∈ S, w p * (C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ)))
      ≤ ∑ p ∈ S, W_max * (C * (1 + Real.log (k : ℝ)) ^ 4 * (1 / (r₀ p : ℝ) + 1 / (r₁ p : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = W_max * C * (1 + Real.log (k : ℝ)) ^ 4 *
          (∑ p ∈ S, (1 : ℝ) / (r₀ p : ℝ) + ∑ p ∈ S, (1 : ℝ) / (r₁ p : ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ W_max * C * (1 + Real.log (k : ℝ)) ^ 4 * (4 * (k : ℝ) * (1 + Real.log (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hadd (by positivity)
    _ = 4 * C * W_max * (k : ℝ) * (1 + Real.log (k : ℝ)) ^ 5 := by ring

/-! ### Section 2: Coordinate-Free Supporting Chord Trapping Lemma -/

/-- Planar Euclidean inner product `u.1 * v.1 + u.2 * v.2`. -/
def chordDot2 (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

private lemma chordDot2_add_right (u p q : Plane) :
    chordDot2 u (p + q) = chordDot2 u p + chordDot2 u q := by
  simp only [chordDot2, Prod.fst_add, Prod.snd_add]; ring

private lemma chordDot2_sub_right (u p q : Plane) :
    chordDot2 u (p - q) = chordDot2 u p - chordDot2 u q := by
  simp only [chordDot2, Prod.fst_sub, Prod.snd_sub]; ring

private lemma chordDot2_smul_right (u : Plane) (c : ℝ) (p : Plane) :
    chordDot2 u (c • p) = c * chordDot2 u p := by
  simp only [chordDot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma chordDot2_sum_right {ι : Type*} (u : Plane) (S : Finset ι) (g : ι → Plane) :
    chordDot2 u (∑ i ∈ S, g i) = ∑ i ∈ S, chordDot2 u (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chordDot2]
  | @insert a s ha ih => rw [Finset.sum_insert ha, chordDot2_add_right, ih, Finset.sum_insert ha]

private lemma chordDot2_self_pos {u : Plane} (hu : u ≠ 0) : 0 < chordDot2 u u := by
  have h0 : u.1 * u.1 + u.2 * u.2 ≠ 0 := fun h =>
    hu (Prod.ext (by simp; nlinarith) (by simp; nlinarith))
  exact lt_of_le_of_ne (by unfold chordDot2; nlinarith [sq_nonneg u.1, sq_nonneg u.2]) h0.symm

private lemma eq_of_chordDot2_det2_eq {u p q : Plane} (hu : u ≠ 0)
    (hdot : chordDot2 u p = chordDot2 u q) (hdet : det2 u p = det2 u q) : p = q := by
  have hsq : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    have h := chordDot2_self_pos hu
    unfold chordDot2 at h; linarith
  have h1 : u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2) = 0 := by unfold chordDot2 at hdot; linarith
  have h2 : u.1 * (p.2 - q.2) - u.2 * (p.1 - q.1) = 0 := by unfold det2 at hdet; linarith
  have hd1 : (u.1 ^ 2 + u.2 ^ 2) * (p.1 - q.1) = 0 := by
    calc (u.1 ^ 2 + u.2 ^ 2) * (p.1 - q.1)
        = u.1 * (u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2)) -
          u.2 * (u.1 * (p.2 - q.2) - u.2 * (p.1 - q.1)) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hd2 : (u.1 ^ 2 + u.2 ^ 2) * (p.2 - q.2) = 0 := by
    calc (u.1 ^ 2 + u.2 ^ 2) * (p.2 - q.2)
        = u.2 * (u.1 * (p.1 - q.1) + u.2 * (p.2 - q.2)) +
          u.1 * (u.1 * (p.2 - q.2) - u.2 * (p.1 - q.1)) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hp1 : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hsq.ne')
  have hp2 : p.2 = q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left hsq.ne')
  exact Prod.ext hp1 hp2

private lemma strictAntiOn_Icc_of_unit_steps {a b : ℕ} {f : ℝ → ℝ}
    (hstep : ∀ k : ℕ, a ≤ k → k < b → StrictAntiOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1))) :
    StrictAntiOn f (Set.Icc (a : ℝ) (b : ℝ)) := by
  intro x hx y hy hxy
  have hsub : ∀ d : ℕ, a + d ≤ b →
      ∀ ⦃p q : ℝ⦄, (a : ℝ) ≤ p → p < q → q ≤ ((a + d : ℕ) : ℝ) → f q < f p := by
    intro d
    induction d with
    | zero => intro _ p q hp hpq hq; simp at hq; linarith
    | succ d ih =>
      intro hd p q hp hpq hq
      have hmid_eq : ((a + (d + 1) : ℕ) : ℝ) = ((a + d : ℕ) : ℝ) + 1 := by push_cast; ring
      by_cases hq_le : q ≤ ((a + d : ℕ) : ℝ)
      · exact ih (by omega) hp hpq hq_le
      · push Not at hq_le
        have hstep_d := hstep (a + d) (by omega) (by omega)
        by_cases hp_ge : ((a + d : ℕ) : ℝ) ≤ p
        · exact hstep_d ⟨hp_ge, by linarith [hmid_eq]⟩ ⟨hq_le.le, by linarith [hmid_eq]⟩ hpq
        · push Not at hp_ge
          have h1 : f ((a + d : ℕ) : ℝ) < f p := ih (by omega) hp hp_ge le_rfl
          have h2 : f q < f ((a + d : ℕ) : ℝ) :=
            hstep_d ⟨le_rfl, by linarith⟩ ⟨hq_le.le, by linarith [hmid_eq]⟩ hq_le
          exact lt_trans h2 h1
  by_cases hab : a ≤ b
  · have hbd : a + (b - a) = b := by omega
    have hy' : y ≤ ((a + (b - a) : ℕ) : ℝ) := by rw [hbd]; exact hy.2
    exact hsub (b - a) (by omega) hx.1 hxy hy'
  · have : (b : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : b < a)
    linarith [hx.1, hy.2]

private lemma waypoint_sub_eq_sum {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    s.waypoint π b - s.waypoint π a =
      ∑ j : Fin n with a ≤ j.val ∧ j.val < b, s.steps (π j) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'
      have hemp : (Finset.univ.filter fun j : Fin n => b + 1 ≤ j.val ∧ j.val < b + 1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [sub_self, hemp, Finset.sum_empty]
    · have hab_le : a ≤ b := by omega
      have hsucc := s.waypoint_succ π ⟨b, by omega⟩
      have hfilt :
          (Finset.univ.filter fun j : Fin n => a ≤ j.val ∧ j.val < b + 1) =
          insert ⟨b, by omega⟩
            (Finset.univ.filter fun j : Fin n => a ≤ j.val ∧ j.val < b) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨b, by omega⟩ : Fin n) ∉
          Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < b) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, ← ih hab_le (by omega), hsucc]
      abel

/-- **Coordinate-Free Supporting Chord Trapping Lemma**:
suppose `π` is a simple closed walk for `s : StepList n` (`n ≥ 4`), step `u = s_{π m}` has
`L ≥ 1` consecutive steps before `m` (`m - L .. m - 1`) and `R ≥ 1` consecutive steps after `m`
(`m + 1 .. m + R`) with `L + 1 + R < n`, all with `chordDot2 u (s_{π j}) < 0`.
Suppose both flanking open runs lie strictly on the negative side of the supporting line through
`u` (`det2 u (s.walk π t - s.waypoint π m) < 0` on `[m - L, m)` and `(m + 1, m + 1 + R]`).
Then at least one of the two flanking runs has total backward `u`-projection strictly less than
`‖u‖² = chordDot2 u u`. -/
theorem supportingChord_flank_lt {n : ℕ} (hn : 4 ≤ n) (s : StepList n)
    (π : Equiv.Perm (Fin n)) (m L R : ℕ)
    (hmL : L ≤ m) (hL : 1 ≤ L) (hR : 1 ≤ R) (hmR : m + 1 + R ≤ n) (hdisj : L + 1 + R < n)
    (hnegL : ∀ j : Fin n, m - L ≤ j.val → j.val < m →
      chordDot2 (s.steps (π ⟨m, by omega⟩)) (s.steps (π j)) < 0)
    (hnegR : ∀ j : Fin n, m + 1 ≤ j.val → j.val < m + 1 + R →
      chordDot2 (s.steps (π ⟨m, by omega⟩)) (s.steps (π j)) < 0)
    (hsideL : ∀ t : ℝ, ((m - L : ℕ) : ℝ) ≤ t → t < (m : ℝ) →
      det2 (s.steps (π ⟨m, by omega⟩)) (s.walk π t - s.waypoint π m) < 0)
    (hsideR : ∀ t : ℝ, ((m + 1 : ℕ) : ℝ) < t → t ≤ ((m + 1 + R : ℕ) : ℝ) →
      det2 (s.steps (π ⟨m, by omega⟩)) (s.walk π t - s.waypoint π m) < 0)
    (hsimp : s.IsSimpleWalk π) :
    min (-∑ j : Fin n with m - L ≤ j.val ∧ j.val < m,
          chordDot2 (s.steps (π ⟨m, by omega⟩)) (s.steps (π j)))
        (-∑ j : Fin n with m + 1 ≤ j.val ∧ j.val < m + 1 + R,
          chordDot2 (s.steps (π ⟨m, by omega⟩)) (s.steps (π j))) <
      chordDot2 (s.steps (π ⟨m, by omega⟩)) (s.steps (π ⟨m, by omega⟩)) := by
  by_contra hnot
  push Not at hnot
  rw [le_min_iff] at hnot
  rcases hnot with ⟨hgeL, hgeR⟩
  have hn0 : 0 < n := by omega
  let u : Plane := s.steps (π ⟨m, by omega⟩)
  let O : Plane := s.waypoint π m
  have hu_ne : u ≠ 0 := s.nonzero _
  have hU_pos : 0 < chordDot2 u u := chordDot2_self_pos hu_ne
  let ξ : ℝ → ℝ := fun t => chordDot2 u (s.walk π t - O)
  let η : ℝ → ℝ := fun t => det2 u (s.walk π t - O)
  have hξ_cont : Continuous ξ := by
    have h1 : Continuous (fun t => s.walk π t - O) := (s.continuous_walk π).sub continuous_const
    exact (continuous_const.mul h1.fst).add (continuous_const.mul h1.snd)
  have hη_cont : Continuous η := by
    have h1 : Continuous (fun t => s.walk π t - O) := (s.continuous_walk π).sub continuous_const
    exact (continuous_const.mul h1.snd).sub (continuous_const.mul h1.fst)
  have hwalk_at : ∀ k : ℕ, k ≤ n → s.walk π (k : ℝ) = s.waypoint π k := fun k hk =>
    s.walk_nat π hk
  -- Values at endpoints `m - L`, `m`, `m + 1`, `m + 1 + R`
  have hξ_m : ξ (m : ℝ) = 0 := by
    simp [ξ, O, hwalk_at m (by omega), chordDot2]
  have hξ_m1 : ξ ((m + 1 : ℕ) : ℝ) = chordDot2 u u := by
    have hsucc := s.waypoint_succ π ⟨m, by omega⟩
    dsimp only [ξ, O, u]
    rw [hwalk_at (m + 1) (by omega), hsucc]
    have : s.waypoint π m + s.steps (π ⟨m, by omega⟩) - s.waypoint π m =
        s.steps (π ⟨m, by omega⟩) := by abel
    rw [this]
  have hξ_L : chordDot2 u u ≤ ξ ((m - L : ℕ) : ℝ) := by
    dsimp only [ξ, O]
    rw [hwalk_at (m - L) (by omega)]
    have hsub := waypoint_sub_eq_sum s π (m - L) m (by omega) (by omega)
    have hneg : s.waypoint π (m - L) - s.waypoint π m = -(s.waypoint π m - s.waypoint π (m - L)) :=
      by abel
    rw [hneg, hsub, show -(∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j)) =
      (-1 : ℝ) • ∑ j : Fin n with m - L ≤ j.val ∧ j.val < m, s.steps (π j) by simp,
      chordDot2_smul_right, chordDot2_sum_right]
    dsimp only [u] at hgeL ⊢
    linarith
  have hξ_R : ξ ((m + 1 + R : ℕ) : ℝ) ≤ 0 := by
    dsimp only [ξ, O]
    rw [hwalk_at (m + 1 + R) (by omega)]
    have hsub := waypoint_sub_eq_sum s π (m + 1) (m + 1 + R) (by omega) (by omega)
    have hsucc := s.waypoint_succ π ⟨m, by omega⟩
    have heq : s.waypoint π (m + 1 + R) - s.waypoint π m =
        u + (s.waypoint π (m + 1 + R) - s.waypoint π (m + 1)) := by
      dsimp only [u]; rw [hsucc]; abel
    rw [heq, chordDot2_add_right, hsub, chordDot2_sum_right]
    dsimp only [u] at hgeR ⊢
    linarith
  -- Strict antitone on `[m - L, m]` and `[m + 1, m + 1 + R]`
  have hξ_antiL : StrictAntiOn ξ (Set.Icc ((m - L : ℕ) : ℝ) (m : ℝ)) := by
    refine strictAntiOn_Icc_of_unit_steps fun k hk1 hk2 => ?_
    intro x hx y hy hxy
    let idx : Fin n := ⟨k, by omega⟩
    have hwx := s.walk_eq_on_Icc π idx hx
    have hwy := s.walk_eq_on_Icc π idx hy
    have hdiff : ξ y - ξ x = (y - x) * chordDot2 u (s.steps (π idx)) := by
      dsimp only [ξ]
      rw [← chordDot2_sub_right,
        show (s.walk π y - O) - (s.walk π x - O) = s.walk π y - s.walk π x by abel,
        hwx, hwy]
      have hsub : (s.waypoint π k + (y - k) • s.steps (π idx)) -
          (s.waypoint π k + (x - k) • s.steps (π idx)) = (y - x) • s.steps (π idx) := by
        ext <;> simp [smul_eq_mul] <;> ring
      rw [hsub, chordDot2_smul_right]
    have hneg : chordDot2 u (s.steps (π idx)) < 0 := hnegL idx hk1 hk2
    nlinarith
  have hξ_antiR : StrictAntiOn ξ (Set.Icc ((m + 1 : ℕ) : ℝ) ((m + 1 + R : ℕ) : ℝ)) := by
    refine strictAntiOn_Icc_of_unit_steps fun k hk1 hk2 => ?_
    intro x hx y hy hxy
    let idx : Fin n := ⟨k, by omega⟩
    have hwx := s.walk_eq_on_Icc π idx hx
    have hwy := s.walk_eq_on_Icc π idx hy
    have hdiff : ξ y - ξ x = (y - x) * chordDot2 u (s.steps (π idx)) := by
      dsimp only [ξ]
      rw [← chordDot2_sub_right,
        show (s.walk π y - O) - (s.walk π x - O) = s.walk π y - s.walk π x by abel,
        hwx, hwy]
      have hsub : (s.waypoint π k + (y - k) • s.steps (π idx)) -
          (s.waypoint π k + (x - k) • s.steps (π idx)) = (y - x) • s.steps (π idx) := by
        ext <;> simp [smul_eq_mul] <;> ring
      rw [hsub, chordDot2_smul_right]
    have hneg : chordDot2 u (s.steps (π idx)) < 0 := hnegR idx hk1 hk2
    nlinarith
  -- Find `tL ∈ [m - L, m)` with `ξ tL = chordDot2 u u` and `tR ∈ (m + 1, m + 1 + R]`
  have htL_ex : ∃ tL ∈ Set.Icc ((m - L : ℕ) : ℝ) (m : ℝ), ξ tL = chordDot2 u u := by
    have hle : ((m - L : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - L ≤ m)
    exact intermediate_value_Icc' hle hξ_cont.continuousOn ⟨by linarith [hξ_m], hξ_L⟩
  rcases htL_ex with ⟨tL, htL_mem, hξ_tL⟩
  have htR_ex : ∃ tR ∈ Set.Icc ((m + 1 : ℕ) : ℝ) ((m + 1 + R : ℕ) : ℝ), ξ tR = 0 := by
    have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + R : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + 1 ≤ m + 1 + R)
    exact intermediate_value_Icc' hle hξ_cont.continuousOn ⟨hξ_R, by linarith [hξ_m1]⟩
  rcases htR_ex with ⟨tR, htR_mem, hξ_tR⟩
  have htL_lt : tL < (m : ℝ) := lt_of_le_of_ne htL_mem.2 fun h => by
    rw [h, hξ_m] at hξ_tL; linarith
  have htR_gt : ((m + 1 : ℕ) : ℝ) < tR := lt_of_le_of_ne htR_mem.1 fun h => by
    rw [← h, hξ_m1] at hξ_tR; linarith
  -- Homeomorphisms `eL : [tL, m] ≃ₜ [0, ‖u‖²]` and `eR : [m + 1, tR] ≃ₜ [0, ‖u‖²]`
  have hL_anti : StrictAntiOn ξ (Set.Icc tL (m : ℝ)) :=
    hξ_antiL.mono (Set.Icc_subset_Icc htL_mem.1 le_rfl)
  have hR_anti : StrictAntiOn ξ (Set.Icc ((m + 1 : ℕ) : ℝ) tR) :=
    hξ_antiR.mono (Set.Icc_subset_Icc le_rfl htR_mem.2)
  have hL_img : ξ '' Set.Icc tL (m : ℝ) = Set.Icc 0 (chordDot2 u u) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hξ_m ▸ hL_anti.antitoneOn ht ⟨htL_lt.le, le_rfl⟩ ht.2,
             hξ_tL ▸ hL_anti.antitoneOn ⟨le_rfl, htL_lt.le⟩ ht ht.1⟩
    · intro z hz
      exact intermediate_value_Icc' htL_lt.le hξ_cont.continuousOn ⟨by linarith [hξ_m, hz.1],
        by linarith [hξ_tL, hz.2]⟩
  have hR_img : ξ '' Set.Icc ((m + 1 : ℕ) : ℝ) tR = Set.Icc 0 (chordDot2 u u) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hξ_tR ▸ hR_anti.antitoneOn ht ⟨htR_gt.le, le_rfl⟩ ht.2,
             hξ_m1 ▸ hR_anti.antitoneOn ⟨le_rfl, htR_gt.le⟩ ht ht.1⟩
    · intro z hz
      exact intermediate_value_Icc' htR_gt.le hξ_cont.continuousOn ⟨by linarith [hξ_tR, hz.1],
        by linarith [hξ_m1, hz.2]⟩
  have eL_bij : Function.Bijective (fun t : Set.Icc tL (m : ℝ) =>
      (⟨ξ t.val, hL_img ▸ ⟨t.val, t.property, rfl⟩⟩ : Set.Icc 0 (chordDot2 u u))) := by
    constructor
    · intro t₁ t₂ h
      exact Subtype.ext (hL_anti.injOn t₁.property t₂.property (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← hL_img] at hz; rcases hz with ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have eR_bij : Function.Bijective (fun t : Set.Icc ((m + 1 : ℕ) : ℝ) tR =>
      (⟨ξ t.val, hR_img ▸ ⟨t.val, t.property, rfl⟩⟩ : Set.Icc 0 (chordDot2 u u))) := by
    constructor
    · intro t₁ t₂ h
      exact Subtype.ext (hR_anti.injOn t₁.property t₂.property (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← hR_img] at hz; rcases hz with ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  let eL : Set.Icc tL (m : ℝ) ≃ₜ Set.Icc 0 (chordDot2 u u) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ eL_bij)
      ((hξ_cont.comp continuous_subtypeVal).subtype_mk _)
  let eR : Set.Icc ((m + 1 : ℕ) : ℝ) tR ≃ₜ Set.Icc 0 (chordDot2 u u) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ eR_bij)
      ((hξ_cont.comp continuous_subtypeVal).subtype_mk _)
  -- Height difference `g z = η (eL.symm z) - η (eR.symm z)` on `[0, chordDot2 u u]`
  let g : Set.Icc 0 (chordDot2 u u) → ℝ := fun z => η (eL.symm z).val - η (eR.symm z).val
  have hg_cont : Continuous g :=
    (hη_cont.comp (continuous_subtypeVal.comp eL.symm.continuous)).sub
      (hη_cont.comp (continuous_subtypeVal.comp eR.symm.continuous))
  let z0 : Set.Icc 0 (chordDot2 u u) := ⟨0, le_rfl, hU_pos.le⟩
  let z1 : Set.Icc 0 (chordDot2 u u) := ⟨chordDot2 u u, hU_pos.le, le_rfl⟩
  have heL0 : (eL.symm z0).val = (m : ℝ) := by
    have h0 : eL ⟨(m : ℝ), htL_lt.le, le_rfl⟩ = z0 := Subtype.ext hξ_m
    exact congrArg Subtype.val (eL.symm_apply_eq.mpr h0.symm)
  have heR0 : (eR.symm z0).val = tR := by
    have h0 : eR ⟨tR, htR_gt.le, le_rfl⟩ = z0 := Subtype.ext hξ_tR
    exact congrArg Subtype.val (eR.symm_apply_eq.mpr h0.symm)
  have heL1 : (eL.symm z1).val = tL := by
    have h1 : eL ⟨tL, le_rfl, htL_lt.le⟩ = z1 := Subtype.ext hξ_tL
    exact congrArg Subtype.val (eL.symm_apply_eq.mpr h1.symm)
  have heR1 : (eR.symm z1).val = ((m + 1 : ℕ) : ℝ) := by
    have h1 : eR ⟨((m + 1 : ℕ) : ℝ), le_rfl, htR_gt.le⟩ = z1 := Subtype.ext hξ_m1
    exact congrArg Subtype.val (eR.symm_apply_eq.mpr h1.symm)
  have hη_m : η (m : ℝ) = 0 := by simp [η, O, hwalk_at m (by omega), det2]
  have hη_m1 : η ((m + 1 : ℕ) : ℝ) = 0 := by
    have hsucc := s.waypoint_succ π ⟨m, by omega⟩
    dsimp only [η, O, u]
    rw [hwalk_at (m + 1) (by omega), hsucc]
    have : s.waypoint π m + s.steps (π ⟨m, by omega⟩) - s.waypoint π m =
        s.steps (π ⟨m, by omega⟩) := by abel
    rw [this, det2_self]
  have hg0 : 0 < g z0 := by
    dsimp only [g]; rw [heL0, heR0, hη_m]
    have hneg := hsideR tR htR_gt htR_mem.2
    dsimp only [η, O, u] at *; linarith
  have hg1 : g z1 < 0 := by
    dsimp only [g]; rw [heL1, heR1, hη_m1]
    have hneg := hsideL tL htL_mem.1 htL_lt
    dsimp only [η, O, u] at *; linarith
  -- Apply 1D-IVT to `x ↦ G x` on `[0, chordDot2 u u]`
  let G : ℝ → ℝ := fun x =>
    if hx : x ∈ Set.Icc 0 (chordDot2 u u) then g ⟨x, hx⟩ else 0
  have hG_cont : ContinuousOn G (Set.Icc 0 (chordDot2 u u)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hg_cont.congr fun x => ?_
    change g x = G x.val
    dsimp only [G]
    rw [dite_eq_left x.property]
  have hG0 : 0 < G 0 := by
    have hz : (0 : ℝ) ∈ Set.Icc 0 (chordDot2 u u) := ⟨le_rfl, hU_pos.le⟩
    dsimp only [G]; rw [dite_eq_left hz]; exact hg0
  have hG1 : G (chordDot2 u u) < 0 := by
    have hz : chordDot2 u u ∈ Set.Icc 0 (chordDot2 u u) := ⟨hU_pos.le, le_rfl⟩
    dsimp only [G]; rw [dite_eq_left hz]; exact hg1
  obtain ⟨xstar, hxstar_mem, hGx⟩ :=
    intermediate_value_Icc' hU_pos.le hG_cont ⟨hG1.le, hG0.le⟩
  have hgstar : g ⟨xstar, hxstar_mem⟩ = 0 := by
    dsimp only [G] at hGx; rwa [dite_eq_left hxstar_mem] at hGx
  let a : ℝ := (eL.symm ⟨xstar, hxstar_mem⟩).val
  let b : ℝ := (eR.symm ⟨xstar, hxstar_mem⟩).val
  have ha_mem : a ∈ Set.Icc tL (m : ℝ) := (eL.symm ⟨xstar, hxstar_mem⟩).property
  have hb_mem : b ∈ Set.Icc ((m + 1 : ℕ) : ℝ) tR := (eR.symm ⟨xstar, hxstar_mem⟩).property
  have hξ_eq : ξ a = ξ b := by
    have h1 : ξ a = xstar := congrArg Subtype.val (eL.apply_symm_apply ⟨xstar, hxstar_mem⟩)
    have h2 : ξ b = xstar := congrArg Subtype.val (eR.apply_symm_apply ⟨xstar, hxstar_mem⟩)
    exact h1.trans h2.symm
  have hη_eq : η a = η b := sub_eq_zero.mp hgstar
  have hwalk_eq : s.walk π a = s.walk π b := by
    have hsub_eq := eq_of_chordDot2_det2_eq hu_ne hξ_eq hη_eq
    have : (s.walk π a - O) + O = (s.walk π b - O) + O := congrArg (· + O) hsub_eq
    simpa using this
  -- Contradict injectivity of `s.walk π` on `[0, n)` (handling the `b = n` endpoint via `walk_n`)
  have hinj := (s.isSimpleWalk_iff_injOn_Ico hn0 π).mp hsimp
  have ha_ge0 : 0 ≤ a := le_trans (Nat.cast_nonneg (m - L)) (le_trans htL_mem.1 ha_mem.1)
  have ha_lt_n : a < (n : ℝ) := lt_of_le_of_lt ha_mem.2 (by exact_mod_cast (by omega : m < n))
  have hb_ge0 : 0 ≤ b := le_trans (Nat.cast_nonneg (m + 1)) hb_mem.1
  have hb_le_n : b ≤ (n : ℝ) :=
    le_trans hb_mem.2 (le_trans htR_mem.2 (by exact_mod_cast hmR))
  by_cases hbn : b = (n : ℝ)
  · have hmR_eq : m + 1 + R = n := by
      have hge : (n : ℝ) ≤ ((m + 1 + R : ℕ) : ℝ) := by linarith [hb_mem.2, htR_mem.2]
      have hge_nat : n ≤ m + 1 + R := by exact_mod_cast hge
      omega
    have ha_pos : 0 < a := by
      have hml_pos : 0 < m - L := by omega
      have : (0 : ℝ) < ((m - L : ℕ) : ℝ) := by exact_mod_cast hml_pos
      linarith [htL_mem.1, ha_mem.1]
    have hw0 : s.walk π a = s.walk π 0 := by rw [hwalk_eq, hbn, s.walk_n, s.walk_zero]
    have heq := hinj ⟨ha_ge0, ha_lt_n⟩ ⟨le_rfl, by exact_mod_cast hn0⟩ hw0
    linarith
  · have hb_lt_n : b < (n : ℝ) := lt_of_le_of_ne hb_le_n hbn
    have hab_ne : a ≠ b := by
      have hm_lt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + 1)
      linarith [ha_mem.2, hb_mem.1]
    exact hab_ne (hinj ⟨ha_ge0, ha_lt_n⟩ ⟨hb_ge0, hb_lt_n⟩ hwalk_eq)

end Rwd
