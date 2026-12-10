/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.TwoThirds.ChordTrap

/-!
# Universal Dual-Slope Pos-Pos Exclusion on the Lower Convex Hull

This module formalizes the **Universal Dual-Slope Pos-Pos Exclusion Lemma** for closed planar
walks under any reference direction `u ≠ 0` (such as a supporting chord `u = s_j`):

1. **Algebraic Identity (`chordDot2_det2_cross`)**:
   $$\langle u, a \rangle \det_2(u, b) - \det_2(u, a) \langle u, b \rangle
     = \langle u, u \rangle \det_2(a, b).$$
2. **Coordinate-Free Dual-Slope Pos-Pos Exclusion (`det2_nonneg_of_pos_chordDot2_of_dualMax`)**:
   for any `u ≠ 0`, any slope `λ : ℝ`, and any two vectors `a, b : Plane` with
   `0 < ⟨u, a⟩`, `0 < ⟨u, b⟩`, `λ ⟨u, a⟩ - det2 u a ≥ 0`, and `λ ⟨u, b⟩ - det2 u b ≤ 0`,
   we have `0 ≤ det2 a b`.
   Contrapositively, if a vertex of a closed walk maximizes the dual functional
   `φ_{u, λ}(P) = λ ⟨u, P⟩ - det2 u P` over all walk vertices and makes a strict clockwise turn
   `det2 e_in e_out < 0`, then **at least one** of the two incident steps satisfies `⟨u, e⟩ ≤ 0`
   (`negSet`).
3. **Closed-Walk Lower-Hull Vertex Theorem (`exists_incident_nonpos_dot_of_cw_dualMax`)** and
   **Supporting-Edge Corollary (`nonpos_dot_of_cw_supporting_edge`)**:
   every CW-turning lower-hull vertex is incident to a step in `negSet`, and every CW-turning
   lower-hull edge either lies in `negSet` itself or has both adjacent steps in `negSet`.
-/

@[expose] public section

namespace Rwd

/-- Dual linear functional `φ_{u, λ}(p) = λ ⟨u, p⟩ - det2 u p` in the frame of reference
vector `u : Plane`. -/
def dualSlopeVal (u : Plane) (lam : ℝ) (p : Plane) : ℝ :=
  lam * chordDot2 u p - det2 u p

private lemma dualSlopeVal_sub (u : Plane) (lam : ℝ) (p q : Plane) :
    dualSlopeVal u lam (p - q) = dualSlopeVal u lam p - dualSlopeVal u lam q := by
  simp only [dualSlopeVal, chordDot2, det2, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Frame-rotation determinant identity:
`⟨u, a⟩ det2 u b - det2 u a ⟨u, b⟩ = ⟨u, u⟩ det2 a b`. -/
theorem chordDot2_det2_cross (u a b : Plane) :
    chordDot2 u a * det2 u b - det2 u a * chordDot2 u b = chordDot2 u u * det2 a b := by
  simp only [chordDot2, det2]
  ring

/-- **Coordinate-Free Dual-Slope Pos-Pos Exclusion**: if `u ≠ 0`, both `a` and `b` have
strictly positive projection onto `u`, `dualSlopeVal u lam a ≥ 0`, and `dualSlopeVal u lam b ≤ 0`,
then `0 ≤ det2 a b`. -/
theorem det2_nonneg_of_pos_chordDot2_of_dualMax {u a b : Plane} (hu : u ≠ 0) (lam : ℝ)
    (ha_pos : 0 < chordDot2 u a) (hb_pos : 0 < chordDot2 u b)
    (ha_ge : 0 ≤ dualSlopeVal u lam a) (hb_le : dualSlopeVal u lam b ≤ 0) :
    0 ≤ det2 a b := by
  have huu : 0 < chordDot2 u u := by
    unfold chordDot2
    have h1 : 0 ≤ u.1 * u.1 := mul_self_nonneg u.1
    have h2 : 0 ≤ u.2 * u.2 := mul_self_nonneg u.2
    have hne : u.1 * u.1 + u.2 * u.2 ≠ 0 := fun h =>
      hu (Prod.ext (show u.1 = 0 by nlinarith) (show u.2 = 0 by nlinarith))
    exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
  have h1 : det2 u a ≤ lam * chordDot2 u a := by
    unfold dualSlopeVal at ha_ge; linarith
  have h2 : lam * chordDot2 u b ≤ det2 u b := by
    unfold dualSlopeVal at hb_le; linarith
  have hmul1 : det2 u a * chordDot2 u b ≤ (lam * chordDot2 u a) * chordDot2 u b :=
    mul_le_mul_of_nonneg_right h1 hb_pos.le
  have hmul2 : chordDot2 u a * (lam * chordDot2 u b) ≤ chordDot2 u a * det2 u b :=
    mul_le_mul_of_nonneg_left h2 ha_pos.le
  have hcross : 0 ≤ chordDot2 u a * det2 u b - det2 u a * chordDot2 u b := by
    linarith
  rw [chordDot2_det2_cross] at hcross
  nlinarith

/-- Contrapositive form: under a strict clockwise turn `det2 a b < 0` at a dual-slope
extremum (`0 ≤ dualSlopeVal u lam a` and `dualSlopeVal u lam b ≤ 0`), at least one of
`a` or `b` satisfies `chordDot2 u · ≤ 0`. -/
theorem nonpos_chordDot2_of_cw_dualMax {u a b : Plane} (hu : u ≠ 0) (lam : ℝ)
    (ha_ge : 0 ≤ dualSlopeVal u lam a) (hb_le : dualSlopeVal u lam b ≤ 0)
    (hcw : det2 a b < 0) :
    chordDot2 u a ≤ 0 ∨ chordDot2 u b ≤ 0 := by
  by_contra h
  push Not at h
  have hnn := det2_nonneg_of_pos_chordDot2_of_dualMax hu lam h.1 h.2 ha_ge hb_le
  linarith

/-- Prefix vertex `P_k = ∑_{r < k} s (π r)` of a closed walk indexed by `Fin n`. -/
def hullVertex {n : ℕ} (s : Fin n → Plane) (π : Equiv.Perm (Fin n)) (k : Fin n) : Plane :=
  ∑ r : Fin n with r.val < k.val, s (π r)

private lemma hullVertex_add_one_sub {n : ℕ} [NeZero n] (s : Fin n → Plane)
    (hzero : ∑ i : Fin n, s i = 0) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    hullVertex s π (k + 1) - hullVertex s π k = s (π k) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hsum : s (π k) = 0 := by
      have h1 : ∑ i : Fin 1, s i = s (π k) := by
        rw [Fin.sum_univ_one]
        congr 1
        exact Subsingleton.elim _ _
      exact h1.symm.trans hzero
    have hk : k + 1 = k := Subsingleton.elim _ _
    rw [hk, sub_self, hsum]
  · have hn2 : 2 ≤ n := by
      have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    have h1val : (1 : Fin n).val = 1 := by
      change 1 % n = 1
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hlast : k.val + 1 < n
    · have hval : (k + 1 : Fin n).val = k.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlast]
      have hset : (Finset.univ.filter fun r : Fin n => r.val < (k + 1 : Fin n).val) =
          insert k (Finset.univ.filter fun r : Fin n => r.val < k.val) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
        constructor
        · intro hr
          by_cases heq : r = k
          · exact Or.inl heq
          · right
            have hne : r.val ≠ k.val := fun h => heq (Fin.ext h)
            omega
        · rintro (rfl | hr) <;> omega
      have hk_not : k ∉ (Finset.univ.filter fun r : Fin n => r.val < k.val) := by
        simp
      unfold hullVertex
      rw [hset, Finset.sum_insert hk_not]
      abel
    · have hkn : k.val + 1 = n := by omega
      have hk1 : (k + 1 : Fin n) = 0 := by
        apply Fin.ext
        rw [Fin.val_add, h1val, hkn, Nat.mod_self]
        rfl
      have h0 : hullVertex s π 0 = 0 := by
        unfold hullVertex
        simp
      have hpart : (Finset.univ : Finset (Fin n)) =
          insert k (Finset.univ.filter fun r : Fin n => r.val < k.val) := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases heq : r = k
        · exact Or.inl heq
        · right
          have hne : r.val ≠ k.val := fun h => heq (Fin.ext h)
          omega
      have hk_not : k ∉ (Finset.univ.filter fun r : Fin n => r.val < k.val) := by
        simp
      have hsum : ∑ r : Fin n, s (π r) = 0 := by
        rw [Equiv.sum_comp π s, hzero]
      rw [hk1, h0]
      unfold hullVertex
      rw [hpart, Finset.sum_insert hk_not] at hsum
      have hneg : -(∑ r : Fin n with r.val < k.val, s (π r)) = s (π k) := by
        have := congrArg (fun x => x - ∑ r : Fin n with r.val < k.val, s (π r)) hsum
        simpa using this.symm
      simpa using hneg

private lemma hullVertex_sub_pred {n : ℕ} [NeZero n] (s : Fin n → Plane)
    (hzero : ∑ i : Fin n, s i = 0) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    hullVertex s π k - hullVertex s π (k - 1) = s (π (k - 1)) := by
  have h := hullVertex_add_one_sub s hzero π (k - 1)
  simpa using h

/-- **Universal Dual-Slope Pos-Pos Exclusion for Closed Walks**:
for any zero-sum closed walk `s ∘ π` (`n ≥ 1`), any nonzero reference vector `u`, and any
slope `λ : ℝ`, if vertex `k` maximizes `dualSlopeVal u λ (hullVertex s π ·)` over all
vertices and makes a strict clockwise turn `det2 (s (π (k - 1))) (s (π k)) < 0`, then at
least one of the two incident steps `s (π (k - 1))` or `s (π k)` lies in `negSet`
(`chordDot2 u · ≤ 0`). -/
theorem exists_incident_nonpos_dot_of_cw_dualMax {n : ℕ} [NeZero n]
    (s : Fin n → Plane) (hzero : ∑ i : Fin n, s i = 0) (π : Equiv.Perm (Fin n))
    {u : Plane} (hu : u ≠ 0) (lam : ℝ) (k : Fin n)
    (hmax : ∀ m : Fin n, dualSlopeVal u lam (hullVertex s π m) ≤
      dualSlopeVal u lam (hullVertex s π k))
    (hcw : det2 (s (π (k - 1))) (s (π k)) < 0) :
    chordDot2 u (s (π (k - 1))) ≤ 0 ∨ chordDot2 u (s (π k)) ≤ 0 := by
  have ha_ge : 0 ≤ dualSlopeVal u lam (s (π (k - 1))) := by
    rw [← hullVertex_sub_pred s hzero π k, dualSlopeVal_sub]
    linarith [hmax (k - 1)]
  have hb_le : dualSlopeVal u lam (s (π k)) ≤ 0 := by
    rw [← hullVertex_add_one_sub s hzero π k, dualSlopeVal_sub]
    linarith [hmax (k + 1)]
  exact nonpos_chordDot2_of_cw_dualMax hu lam ha_ge hb_le hcw

/-- **Lower-Hull Supporting-Edge Corollary**: if step `s (π k)` is a supporting edge of the
lower convex hull (both endpoints `k` and `k + 1` maximize `dualSlopeVal u λ` over all walk
vertices) and both endpoints make strict clockwise turns, then either `s (π k)` itself lies
in `negSet`, or BOTH adjacent steps `s (π (k - 1))` and `s (π (k + 1))` lie in `negSet`. -/
theorem nonpos_dot_of_cw_supporting_edge {n : ℕ} [NeZero n]
    (s : Fin n → Plane) (hzero : ∑ i : Fin n, s i = 0) (π : Equiv.Perm (Fin n))
    {u : Plane} (hu : u ≠ 0) (lam : ℝ) (k : Fin n)
    (hmax_k : ∀ m : Fin n, dualSlopeVal u lam (hullVertex s π m) ≤
      dualSlopeVal u lam (hullVertex s π k))
    (hmax_k1 : ∀ m : Fin n, dualSlopeVal u lam (hullVertex s π m) ≤
      dualSlopeVal u lam (hullVertex s π (k + 1)))
    (hcw_k : det2 (s (π (k - 1))) (s (π k)) < 0)
    (hcw_k1 : det2 (s (π k)) (s (π (k + 1))) < 0) :
    chordDot2 u (s (π k)) ≤ 0 ∨
      (chordDot2 u (s (π (k - 1))) ≤ 0 ∧ chordDot2 u (s (π (k + 1))) ≤ 0) := by
  have h1 := exists_incident_nonpos_dot_of_cw_dualMax s hzero π hu lam k hmax_k hcw_k
  have h2 := exists_incident_nonpos_dot_of_cw_dualMax s hzero π hu lam (k + 1) hmax_k1
    (by simpa using hcw_k1)
  rcases h1 with hprev | hk
  · rcases h2 with hk' | hnext
    · exact Or.inl (by simpa using hk')
    · exact Or.inr ⟨hprev, hnext⟩
  · exact Or.inl hk

end Rwd
