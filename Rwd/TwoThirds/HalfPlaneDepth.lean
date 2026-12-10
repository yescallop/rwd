/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.TwoThirds.ChordTrap
public import Rwd.TwoThirds.UniversalBallot

/-!
# Universal Half-Plane Depth Lemma & Directional Ballot Persistence

This module proves the coordinate-free **Universal Half-Plane Depth Lemma** from the dyadic
two-sided hypothesis produced by `Rwd/TwoThirds/DyadicShellSplit.lean`, and connects it directly
to the **Zero-Log Universal 1D Ballot Bound** in `Rwd/TwoThirds/UniversalBallot.lean`:

1. **Orthogonal Frame Decomposition (`chordDot2_frame_decomp`)**:
   for all `u n v : Plane`,
   $$\langle u, u \rangle \langle n, v \rangle
     = \langle n, u \rangle \langle u, v \rangle + \det_2(u, n)\,\det_2(u, v).$$
2. **Universal Half-Plane Depth Lemma (`exists_halfPlane_deep_subset_pos`,
   `exists_halfPlane_deep_subset_neg`)**:
   if `u ≠ 0` and `J_pos, J_neg` each have size `≥ R` with `⟨u, u⟩ / 2 < ⟨u, s i⟩` and opposite
   signs of `det2 u (s i)`, then for **every** direction `n : Plane` with `0 < ⟨n, u⟩`, there
   exists `J ∈ {J_pos, J_neg}` (`|J| ≥ R`) such that every `i ∈ J` satisfies
   `⟨n, u⟩ / 2 < ⟨n, s i⟩` (and symmetrically `⟨n, s i⟩ < ⟨n, u⟩ / 2` whenever `⟨n, u⟩ < 0`).
3. **Directional Ballot Persistence (`card_strictPosProj_le_factorial_div`)**:
   combining `exists_halfPlane_deep_subset_neg` with `card_strictPosPrefix_le_factorial_div` gives
   `(R + 1) * |{σ ∈ S_K : ∀ 1 ≤ t ≤ K, 0 < ∑_{r < t} ⟨n, s (σ r)⟩}| ≤ K!` whenever
   `∑ i, ⟨n, s i⟩ ≤ -⟨n, u⟩ / 2` and `⟨n, u⟩ < 0`.
-/

@[expose] public section

namespace Rwd

/-- Orthogonal frame expansion of `chordDot2 n v` in the `(u, u⊥)` basis:
`⟨u, u⟩ ⟨n, v⟩ = ⟨n, u⟩ ⟨u, v⟩ + det2 u n * det2 u v`. -/
theorem chordDot2_frame_decomp (u n v : Plane) :
    chordDot2 u u * chordDot2 n v =
      chordDot2 n u * chordDot2 u v + det2 u n * det2 u v := by
  simp only [chordDot2, det2]
  ring

private lemma chordDot2_self_pos_of_ne_zero {u : Plane} (hu : u ≠ 0) :
    0 < chordDot2 u u := by
  unfold chordDot2
  have h1 : 0 ≤ u.1 * u.1 := mul_self_nonneg u.1
  have h2 : 0 ≤ u.2 * u.2 := mul_self_nonneg u.2
  have hne : u.1 * u.1 + u.2 * u.2 ≠ 0 := fun h =>
    hu (Prod.ext (show u.1 = 0 by nlinarith) (show u.2 = 0 by nlinarith))
  exact lt_of_le_of_ne (by linarith) (Ne.symm hne)

/-- **Universal Half-Plane Depth Lemma (`0 < ⟨n, u⟩`)**: under the dyadic two-sided hypothesis
relative to `u ≠ 0`, every direction `n` with `0 < ⟨n, u⟩` admits a subset `J ∈ {J_pos, J_neg}`
of size `≥ R` on which every step satisfies `⟨n, u⟩ / 2 < ⟨n, s i⟩`. -/
theorem exists_halfPlane_deep_subset_pos {α : Type*} (s : α → Plane)
    {u n : Plane} (hu : u ≠ 0) (hnu : 0 < chordDot2 n u)
    (J_pos J_neg : Finset α) (R : ℕ) (hpos_card : R ≤ J_pos.card) (hneg_card : R ≤ J_neg.card)
    (hpos : ∀ i ∈ J_pos, chordDot2 u u / 2 < chordDot2 u (s i) ∧ 0 < det2 u (s i))
    (hneg : ∀ i ∈ J_neg, chordDot2 u u / 2 < chordDot2 u (s i) ∧ det2 u (s i) < 0) :
    ∃ J : Finset α, (J = J_pos ∨ J = J_neg) ∧ R ≤ J.card ∧
      ∀ i ∈ J, chordDot2 n u / 2 < chordDot2 n (s i) := by
  have huu : 0 < chordDot2 u u := chordDot2_self_pos_of_ne_zero hu
  by_cases hdet : 0 ≤ det2 u n
  · refine ⟨J_pos, Or.inl rfl, hpos_card, fun i hi => ?_⟩
    rcases hpos i hi with ⟨hdot, hdy⟩
    have hmul : chordDot2 n u * (chordDot2 u u / 2) < chordDot2 n u * chordDot2 u (s i) :=
      mul_lt_mul_of_pos_left hdot hnu
    have hterm : 0 ≤ det2 u n * det2 u (s i) := mul_nonneg hdet hdy.le
    have hdecomp := chordDot2_frame_decomp u n (s i)
    nlinarith
  · push Not at hdet
    refine ⟨J_neg, Or.inr rfl, hneg_card, fun i hi => ?_⟩
    rcases hneg i hi with ⟨hdot, hdy⟩
    have hmul : chordDot2 n u * (chordDot2 u u / 2) < chordDot2 n u * chordDot2 u (s i) :=
      mul_lt_mul_of_pos_left hdot hnu
    have hterm : 0 < det2 u n * det2 u (s i) := mul_pos_of_neg_of_neg hdet hdy
    have hdecomp := chordDot2_frame_decomp u n (s i)
    nlinarith

/-- **Universal Half-Plane Depth Lemma (`⟨n, u⟩ < 0`)**: symmetric negative-side version giving
`J ∈ {J_pos, J_neg}` (`|J| ≥ R`) with `⟨n, s i⟩ < ⟨n, u⟩ / 2 < 0` on `J`. -/
theorem exists_halfPlane_deep_subset_neg {α : Type*} (s : α → Plane)
    {u n : Plane} (hu : u ≠ 0) (hnu : chordDot2 n u < 0)
    (J_pos J_neg : Finset α) (R : ℕ) (hpos_card : R ≤ J_pos.card) (hneg_card : R ≤ J_neg.card)
    (hpos : ∀ i ∈ J_pos, chordDot2 u u / 2 < chordDot2 u (s i) ∧ 0 < det2 u (s i))
    (hneg : ∀ i ∈ J_neg, chordDot2 u u / 2 < chordDot2 u (s i) ∧ det2 u (s i) < 0) :
    ∃ J : Finset α, (J = J_pos ∨ J = J_neg) ∧ R ≤ J.card ∧
      ∀ i ∈ J, chordDot2 n (s i) < chordDot2 n u / 2 := by
  have hneg_dot : ∀ v : Plane, chordDot2 (-n) v = -chordDot2 n v := by
    intro v
    simp only [chordDot2, Prod.fst_neg, Prod.snd_neg]
    ring
  have hnu' : 0 < chordDot2 (-n) u := by rw [hneg_dot]; linarith
  rcases exists_halfPlane_deep_subset_pos s hu hnu' J_pos J_neg R hpos_card hneg_card hpos hneg
    with ⟨J, hJ_eq, hJ_card, hJ⟩
  refine ⟨J, hJ_eq, hJ_card, fun i hi => ?_⟩
  have h := hJ i hi
  rw [hneg_dot, hneg_dot] at h
  linarith

open Classical in
/-- **Zero-Log Directional Ballot Persistence**: for any `s : Fin K → Plane` satisfying the dyadic
two-sided hypothesis relative to `u ≠ 0`, and any direction `n : Plane` with `⟨n, u⟩ < 0` and
`∑ i, ⟨n, s i⟩ ≤ -⟨n, u⟩ / 2`, the number of permutations `σ ∈ S_K` with all prefix projections
`∑_{r < t} ⟨n, s (σ r)⟩ > 0` (`1 ≤ t ≤ K`) is at most `K! / (R + 1)`. -/
theorem card_strictPosProj_le_factorial_div {K : ℕ} (s : Fin K → Plane)
    {u n : Plane} (hu : u ≠ 0) (hnu : chordDot2 n u < 0)
    (J_pos J_neg : Finset (Fin K)) (R : ℕ)
    (hpos_card : R ≤ J_pos.card) (hneg_card : R ≤ J_neg.card)
    (hpos : ∀ i ∈ J_pos, chordDot2 u u / 2 < chordDot2 u (s i) ∧ 0 < det2 u (s i))
    (hneg : ∀ i ∈ J_neg, chordDot2 u u / 2 < chordDot2 u (s i) ∧ det2 u (s i) < 0)
    (hsum : ∑ i : Fin K, chordDot2 n (s i) ≤ -(chordDot2 n u / 2)) :
    (R + 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin K) =>
        ∀ t : ℕ, 1 ≤ t → t ≤ K → 0 < ballotPrefixSum (fun i => chordDot2 n (s i)) σ t).card ≤
      Nat.factorial K := by
  rcases exists_halfPlane_deep_subset_neg s hu hnu J_pos J_neg R hpos_card hneg_card hpos hneg
    with ⟨J, _, hJ_card, hJ⟩
  have hballot := card_strictPosPrefix_le_factorial_div (fun i => chordDot2 n (s i)) J
    (m := -(chordDot2 n u / 2)) hsum (fun i hi => by linarith [hJ i hi])
  have hmul : (R + 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin K) =>
        ∀ t : ℕ, 1 ≤ t → t ≤ K → 0 < ballotPrefixSum (fun i => chordDot2 n (s i)) σ t).card ≤
      (J.card + 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin K) =>
        ∀ t : ℕ, 1 ≤ t → t ≤ K → 0 < ballotPrefixSum (fun i => chordDot2 n (s i)) σ t).card :=
    Nat.mul_le_mul_right _ (by omega)
  exact le_trans hmul hballot

end Rwd
