/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Equivalences

/-! # Simple polygons and two finite dissection primitives

This standalone extract retains only the polygon data and nonintersection geometry needed
to remove an empty ear or split at an extremal interior vertex. It has no turning-angle,
trigonometric, winding, or Jordan-curve dependency.
-/

@[expose] public section

namespace Rwd

open Finset
open scoped BigOperators

/-! ### Section 3: Simple Closed Polygons and Lexicographic Extrema -/

/-- A simple closed polygon with `K ≥ 3` vertices (allowing collinear same-direction edges,
forbidding zero-length edges and backtracking). -/
structure SimplePoly (K : ℕ) [NeZero K] where
  hK : 3 ≤ K
  v : Fin K → Plane
  hstep : ∀ i : Fin K, v (i + 1) ≠ v i
  hno_back : ∀ (i : Fin K) (c : ℝ), 0 < c →
    v (i + 1 + 1) - v (i + 1) ≠ c • (v i - v (i + 1))
  hinter : ∀ i j : Fin K, i ≠ j →
    closedSeg (v i) (v (i + 1)) ∩ closedSeg (v j) (v (j + 1)) =
      if j = i + 1 then {v j}
      else if i = j + 1 then {v i}
      else ∅

namespace SimplePoly

variable {K : ℕ} [NeZero K]

/-- The `i`-th directed edge vector `v (i + 1) - v i`. -/
def edge (P : SimplePoly K) (i : Fin K) : Plane := P.v (i + 1) - P.v i

lemma edge_ne_zero (P : SimplePoly K) (i : Fin K) : P.edge i ≠ 0 :=
  sub_ne_zero.mpr (P.hstep i)

/-- Periodic vertex sequence `ℕ → Plane` for `chainCross`. -/
def seq (P : SimplePoly K) (k : ℕ) : Plane :=
  P.v (Fin.ofNat K k)

lemma seq_closed (P : SimplePoly K) : P.seq K = P.seq 0 := by
  simp [seq, Fin.ofNat]

lemma seq_of_lt (P : SimplePoly K) {k : ℕ} (hk : k < K) : P.seq k = P.v ⟨k, hk⟩ := by
  simp only [seq]; congr 1; apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt hk]

lemma seq_succ (P : SimplePoly K) (i : Fin K) : P.seq (i.val + 1) = P.v (i + 1) := by
  simp only [seq]; congr 1; apply Fin.ext; simp [Fin.ofNat, Fin.val_add]

/-- Every vertex of a `SimplePoly K` is distinct. -/
lemma injective_v (P : SimplePoly K) : Function.Injective P.v := by
  intro i j hij
  by_contra hne
  have hmem : P.v i ∈ closedSeg (P.v i) (P.v (i + 1)) ∩ closedSeg (P.v j) (P.v (j + 1)) :=
    ⟨left_mem_closedSeg _ _, hij ▸ left_mem_closedSeg _ _⟩
  rw [P.hinter i j hne] at hmem
  split_ifs at hmem with h1 h2
  · rw [h1] at hij; exact P.hstep i hij.symm
  · rw [h2] at hij; exact P.hstep j hij
  · exact hmem

/-- Lexicographic order on `Plane`: minimal `x`, breaking ties by minimal `y`. -/
def lexLe (p q : Plane) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Every `SimplePoly K` has a lexicographically minimal vertex `i₀`. -/
lemma exists_lexMin (P : SimplePoly K) : ∃ i₀ : Fin K, ∀ j : Fin K, lexLe (P.v i₀) (P.v j) := by
  classical
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨0, Finset.mem_univ _⟩
  let xMin := Finset.univ.inf' hne (fun i : Fin K ↦ (P.v i).1)
  let Sx := Finset.univ.filter (fun i : Fin K ↦ (P.v i).1 = xMin)
  have hSx_ne : Sx.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin K ↦ (P.v i).1)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_mem_eq_inf' hSx_ne (fun i : Fin K ↦ (P.v i).2)
  refine ⟨i₀, fun j ↦ ?_⟩
  have hx0 : (P.v i₀).1 = xMin := (Finset.mem_filter.mp hi₀S).2
  have hxj : xMin ≤ (P.v j).1 := Finset.inf'_le (fun i : Fin K ↦ (P.v i).1) (Finset.mem_univ j)
  rcases lt_or_eq_of_le hxj with hlt | heq
  · exact Or.inl (hx0.symm ▸ hlt)
  · right
    refine ⟨hx0.trans heq, ?_⟩
    have hjS : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
    rw [← hi₀_min]
    exact Finset.inf'_le (fun i : Fin K ↦ (P.v i).2) hjS

/-- At a lexicographically minimal vertex `i₀`, the incoming and outgoing edges are strictly
non-collinear (`det2 (P.edge (i₀ - 1)) (P.edge i₀) ≠ 0`). -/
lemma det2_ne_zero_of_lexMin (P : SimplePoly K) {i₀ : Fin K}
    (hmin : ∀ j : Fin K, lexLe (P.v i₀) (P.v j)) :
    det2 (P.edge (i₀ - 1)) (P.edge i₀) ≠ 0 := by
  intro hdet
  set a := P.v (i₀ - 1) - P.v i₀
  set b := P.v (i₀ + 1) - P.v i₀
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have h1 := P.injective_v h
    have h0 : (-1 : Fin K) = 0 := by simpa using congrArg (fun x ↦ x - i₀) h1
    have h1val : (1 : Fin K).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by have := P.hK; omega)]
    have hv := congrArg Fin.val h0
    rw [Fin.val_neg, h1val] at hv
    have := P.hK; simp [show K ≠ 1 by omega] at hv; omega
  have hb_ne : b ≠ 0 := P.edge_ne_zero i₀
  have hdet_ab : det2 a b = 0 := by
    have h1 : P.edge (i₀ - 1) = -a := by simp [edge, a]
    have h2 : P.edge i₀ = b := rfl
    rw [h1, h2] at hdet
    simp only [det2, Prod.fst_neg, Prod.snd_neg] at hdet ⊢; linarith
  have ha_pos : 0 < a.1 ∨ (a.1 = 0 ∧ 0 < a.2) := by
    rcases hmin (i₀ - 1) with h1 | ⟨h1, h2⟩
    · exact Or.inl (by simp [a]; linarith)
    · right; refine ⟨by simp [a]; linarith, ?_⟩
      by_contra hle; push Not at hle
      have hy : (P.v (i₀ - 1)).2 = (P.v i₀).2 := by simp [a] at hle; linarith
      exact ha_ne (sub_eq_zero.mpr (Prod.ext h1.symm hy))
  have hb_pos : 0 < b.1 ∨ (b.1 = 0 ∧ 0 < b.2) := by
    rcases hmin (i₀ + 1) with h1 | ⟨h1, h2⟩
    · exact Or.inl (by simp [b]; linarith)
    · right; refine ⟨by simp [b]; linarith, ?_⟩
      by_contra hle; push Not at hle
      have hy : (P.v (i₀ + 1)).2 = (P.v i₀).2 := by simp [b] at hle; linarith
      exact hb_ne (sub_eq_zero.mpr (Prod.ext h1.symm hy))
  have hback : ∃ c : ℝ, 0 < c ∧ b = c • a := by
    rcases ha_pos with ha1 | ⟨ha1, ha2⟩
    · rcases hb_pos with hb1 | ⟨hb1, hb2⟩
      · refine ⟨b.1 / a.1, div_pos hb1 ha1, Prod.ext ?_ ?_⟩
        · simp [smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt ha1)]
        · simp only [Prod.smul_snd, smul_eq_mul]
          simp only [det2] at hdet_ab
          have : b.1 * a.2 = a.1 * b.2 := by linarith
          field_simp [ne_of_gt ha1]; linarith
      · simp only [det2, hb1, mul_zero, sub_zero] at hdet_ab
        nlinarith
    · rcases hb_pos with hb1 | ⟨hb1, hb2⟩
      · simp only [det2, ha1, zero_mul, zero_sub, neg_eq_zero] at hdet_ab
        nlinarith
      · refine ⟨b.2 / a.2, div_pos hb2 ha2, Prod.ext ?_ ?_⟩
        · simp [ha1, hb1]
        · simp [smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt ha2)]
  obtain ⟨c, hc, hbc⟩ := hback
  have hnb := P.hno_back (i₀ - 1) c hc
  have h1 : (i₀ - 1) + 1 = i₀ := by abel
  rw [h1] at hnb
  exact hnb hbc

/-- Cyclic shift of a `SimplePoly K` by `s : Fin K`. -/
def shift (P : SimplePoly K) (s : Fin K) : SimplePoly K where
  hK := P.hK
  v := fun i ↦ P.v (i + s)
  hstep := fun i ↦ by
    have h1 : (i + 1) + s = (i + s) + 1 := by abel
    rw [h1]; exact P.hstep (i + s)
  hno_back := fun i c hc ↦ by
    have h1 : (i + 1) + s = (i + s) + 1 := by abel
    have h2 : (i + 1 + 1) + s = (i + s) + 1 + 1 := by abel
    rw [h1, h2]; exact P.hno_back (i + s) c hc
  hinter := fun i j hij ↦ by
    have hadd1 : ∀ x : Fin K, x + 1 + s = x + s + 1 := fun x ↦ by abel
    rw [hadd1 i, hadd1 j]
    have hne : i + s ≠ j + s := fun h ↦ hij (add_right_cancel h)
    rw [P.hinter (i + s) (j + s) hne]
    have hiff1 : (j + s = i + s + 1) ↔ (j = i + 1) := by
      constructor
      · intro h; exact add_right_cancel (h.trans (by abel))
      · intro h; rw [h]; abel
    have hiff2 : (i + s = j + s + 1) ↔ (i = j + 1) := by
      constructor
      · intro h; exact add_right_cancel (h.trans (by abel))
      · intro h; rw [h]; abel
    simp only [hiff1, hiff2]

/-- Construct a `SimplePoly n` directly from any simple walk `s.IsSimpleWalk π` (`3 ≤ n`). -/
def ofStepList {n : ℕ} [NeZero n] (hn : 3 ≤ n) (s : StepList n) (π : Equiv.Perm (Fin n))
    (hsimp : s.IsSimpleWalk π) : SimplePoly n where
  hK := hn
  v := fun i ↦ s.waypoint π i.val
  hstep := fun i ↦ by
    have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hwp : s.waypoint π (i + 1).val = s.waypoint π i.val + s.steps (π i) := by
      by_cases hlt : i.val + 1 < n
      · have hv : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
        rw [hv]; exact s.waypoint_succ π i
      · have hlast : i.val + 1 = n := by omega
        have hv : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
        have hws := s.waypoint_succ π i; rw [hlast] at hws
        rw [hv, s.waypoint_zero, ← s.waypoint_self π]; exact hws
    rw [hwp]
    intro h
    have h0 : s.steps (π i) = 0 := by
      have := congrArg (fun x ↦ x - s.waypoint π i.val) h
      simpa using this
    exact s.nonzero (π i) h0
  hno_back := fun i c hc hback ↦ by
    have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hwp_step : ∀ j : Fin n, s.waypoint π (j + 1).val - s.waypoint π j.val = s.steps (π j) := by
      intro j
      by_cases hlt : j.val + 1 < n
      · have hv : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
        rw [hv, s.waypoint_succ π j, add_sub_cancel_left]
      · have hlast : j.val + 1 = n := by omega
        have hv : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
        have hws := s.waypoint_succ π j; rw [hlast] at hws
        rw [hv, s.waypoint_zero, ← s.waypoint_self π, hws, add_sub_cancel_left]
    rw [hwp_step (i + 1), ← neg_sub, hwp_step i] at hback
    have hopp : s.steps (π (i + 1)) = (-c) • s.steps (π i) := by
      rw [neg_smul, ← smul_neg]; exact hback
    have hrot : finRotate n i = i + 1 := finRotate_apply i
    exact s.not_isSimpleWalk_of_opposite_adj π i hc (by rw [hrot]; exact hopp) hsimp
  hinter := fun i j hij ↦ by
    have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hseg : ∀ k : Fin n, closedSeg (s.waypoint π k.val) (s.waypoint π (k + 1).val) =
        s.closedStepSeg π k := by
      intro k
      unfold StepList.closedStepSeg
      by_cases hlt : k.val + 1 < n
      · have hv : (k + 1).val = k.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
        rw [hv]
      · have hlast : k.val + 1 = n := by omega
        have hv : (k + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
        rw [hv, hlast, s.waypoint_zero, s.waypoint_self π]
    have hlt_case : ∀ a b : Fin n, a < b →
        closedSeg (s.waypoint π a.val) (s.waypoint π (a + 1).val) ∩
        closedSeg (s.waypoint π b.val) (s.waypoint π (b + 1).val) =
        if b = a + 1 then {s.waypoint π b.val}
        else if a = b + 1 then {s.waypoint π a.val}
        else ∅ := by
      intro a b hab
      rw [hseg a, hseg b, (s.isSimpleWalk_iff_closedStepSeg_inter hn π).mp hsimp a b hab]
      have hiff1 : (b.val = a.val + 1) ↔ (b = a + 1) := by
        constructor
        · intro h; apply Fin.ext; rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; exact h
        · intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, h1val] at hv
          by_cases hlt : a.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; exact hv
          · have : a.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hv; omega
      have hiff2 : (a.val = 0 ∧ b.val + 1 = n) ↔ (a = b + 1) := by
        constructor
        · rintro ⟨h1, h2⟩; apply Fin.ext; rw [Fin.val_add, h1val, h2, Nat.mod_self]; exact h1
        · intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, h1val] at hv
          by_cases hlt : b.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hbn : b.val + 1 = n := by omega
            rw [hbn, Nat.mod_self] at hv; exact ⟨hv, hbn⟩
      simp only [hiff1, hiff2]
      split_ifs with h1 h2
      · rfl
      · have ha0 : a.val = 0 := (hiff2.mpr h2).1
        rw [ha0, s.waypoint_zero]
      · rfl
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_case i j hlt
    · rw [Set.inter_comm, hlt_case j i hgt]
      by_cases h1 : i = j + 1
      · have hne2 : j ≠ i + 1 := by
          intro h2
          have h11 : (1 : Fin n) + 1 = 0 := by
            have := congrArg (fun x ↦ x - j) (h2.trans (by rw [h1]))
            simpa [show j + 1 + 1 - j = (1 : Fin n) + 1 by abel] using this.symm
          have hv := congrArg Fin.val h11
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hv; simp at hv
        simp only [ite_eq_left h1, ite_eq_right hne2]
      · simp only [ite_eq_right h1]

lemma closedSeg_comm (a b : Plane) : closedSeg a b = closedSeg b a := by
  ext x; constructor <;> rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> simp <;> ring
  · refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> simp <;> ring

/-- Reverse the cyclic vertex order of a simple polygon. -/
def reverse {K : ℕ} [NeZero K] (P : SimplePoly K) : SimplePoly K where
  hK := P.hK
  v i := P.v (Fin.rev i)
  hstep i := by
    have hrev_succ : Fin.rev (i + 1) + 1 = Fin.rev i := by
      rw [Fin.rev_add]; abel
    intro heq
    have := P.hstep (Fin.rev (i + 1))
    rw [hrev_succ] at this
    exact this heq.symm
  hno_back i c hc hback := by
    have hrev1 : Fin.rev (i + 1) + 1 = Fin.rev i := by rw [Fin.rev_add]; abel
    have hrev2 : Fin.rev (i + 1 + 1) + 1 = Fin.rev (i + 1) := by rw [Fin.rev_add]; abel
    have h1 : P.v (Fin.rev (i + 1 + 1)) - P.v (Fin.rev (i + 1)) =
        -(P.v (Fin.rev (i + 1 + 1) + 1) - P.v (Fin.rev (i + 1 + 1))) := by
      rw [hrev2]; abel
    have h2 : P.v (Fin.rev i) - P.v (Fin.rev (i + 1)) =
        P.v (Fin.rev (i + 1) + 1) - P.v (Fin.rev (i + 1)) := by rw [hrev1]
    rw [h1, h2] at hback
    have hinv : P.v (Fin.rev (i + 1) + 1) - P.v (Fin.rev (i + 1)) =
        c⁻¹ • (P.v (Fin.rev (i + 1 + 1)) - P.v (Fin.rev (i + 1 + 1) + 1)) := by
      have h3 : -(P.v (Fin.rev (i + 1 + 1) + 1) - P.v (Fin.rev (i + 1 + 1))) =
          P.v (Fin.rev (i + 1 + 1)) - P.v (Fin.rev (i + 1 + 1) + 1) := by abel
      rw [h3] at hback
      rw [hback, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
    have hres := P.hno_back (Fin.rev (i + 1 + 1)) c⁻¹ (inv_pos.mpr hc)
    rw [← hrev2] at hinv
    exact hres hinv
  hinter i j hij := by
    have hrev_succ : ∀ x : Fin K, Fin.rev (x + 1) + 1 = Fin.rev x := fun x ↦ by
      rw [Fin.rev_add, sub_add_cancel]
    have hseg : ∀ x : Fin K,
        closedSeg (P.v (Fin.rev x)) (P.v (Fin.rev (x + 1))) =
        closedSeg (P.v (Fin.rev (x + 1))) (P.v (Fin.rev (x + 1) + 1)) := fun x ↦ by
      rw [hrev_succ x, closedSeg_comm]
    rw [hseg i, hseg j]
    have hne : Fin.rev (i + 1) ≠ Fin.rev (j + 1) := fun h ↦
      hij (add_right_cancel (Fin.rev_injective h))
    rw [P.hinter (Fin.rev (i + 1)) (Fin.rev (j + 1)) hne]
    have hiff1 : (Fin.rev (j + 1) = Fin.rev (i + 1) + 1) ↔ (i = j + 1) := by
      rw [hrev_succ i]
      constructor
      · intro h; exact (Fin.rev_injective h).symm
      · intro h; rw [h]
    have hiff2 : (Fin.rev (i + 1) = Fin.rev (j + 1) + 1) ↔ (j = i + 1) := by
      rw [hrev_succ j]
      constructor
      · intro h; exact (Fin.rev_injective h).symm
      · intro h; rw [h]
    by_cases hji : j = i + 1
    · have hij' : i ≠ j + 1 := by
        intro h
        have hK := P.hK
        have h1val : (1 : Fin K).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have h2 : (1 : Fin K) + 1 = 0 := by
          have := congrArg (fun x ↦ x - i) (h.trans (by rw [hji]))
          simpa [show i + 1 + 1 - i = (1 : Fin K) + 1 by abel] using this.symm
        have hv := congrArg Fin.val h2
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hv; simp at hv
      have h1 : ¬ (Fin.rev (j + 1) = Fin.rev (i + 1) + 1) := mt hiff1.mp hij'
      have h2 : Fin.rev (i + 1) = Fin.rev (j + 1) + 1 := hiff2.mpr hji
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_left hji]
      rw [hji]
    · by_cases hij' : i = j + 1
      · have h1 : Fin.rev (j + 1) = Fin.rev (i + 1) + 1 := hiff1.mpr hij'
        simp only [ite_eq_left h1, ite_eq_right hji, ite_eq_left hij']
        rw [hij']
      · have h1 : ¬ (Fin.rev (j + 1) = Fin.rev (i + 1) + 1) := mt hiff1.mp hij'
        have h2 : ¬ (Fin.rev (i + 1) = Fin.rev (j + 1) + 1) := mt hiff2.mp hji
        simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right hji, ite_eq_right hij']

/-- Helper: `(1 : Fin K).val = 1` when `2 ≤ K`. -/
lemma fin_one_val {K : ℕ} [NeZero K] (hK : 2 ≤ K) : (1 : Fin K).val = 1 := by
  have : (1 : Fin K).val = 1 % K := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]

/-- Helper: `((0 : Fin K) - 1).val = K - 1` when `2 ≤ K`. -/
lemma fin_zero_sub_one_val {K : ℕ} [NeZero K] (hK : 2 ≤ K) :
    ((0 : Fin K) - 1).val = K - 1 := by
  have h1v := fin_one_val (K := K) hK
  rw [zero_sub, Fin.val_neg]
  split_ifs with h
  · have := congrArg Fin.val h; rw [h1v] at this; simp at this
  · rw [h1v]

/-- Helper: `(i + 1 : Fin K).val = i.val + 1` when `i.val + 1 < K`. -/
lemma fin_add_one_val_of_lt {K : ℕ} [NeZero K] {i : Fin K} (hi : i.val + 1 < K) :
    (i + 1).val = i.val + 1 := by
  have h1 := fin_one_val (K := K) (by omega)
  change (i.val + (1 : Fin K).val) % K = i.val + 1
  rw [h1, Nat.mod_eq_of_lt hi]

/-- Helper: `(i - 1 : Fin K).val = i.val - 1` when `0 < i.val`. -/
lemma fin_sub_one_val_of_pos {K : ℕ} [NeZero K] {i : Fin K} (hi : 0 < i.val) :
    (i - 1).val = i.val - 1 := by
  rw [Fin.val_sub_one_of_ne_zero fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega]

/-- Helper: `(i + 1 : Fin K) = 0` when `i.val + 1 = K`. -/
lemma fin_add_one_eq_zero {K : ℕ} [NeZero K] {i : Fin K} (hi : i.val + 1 = K) :
    i + 1 = 0 := by
  apply Fin.ext
  by_cases hK : K = 1
  · subst hK; simp
  · have h1 := fin_one_val (K := K) (by omega)
    change (i.val + (1 : Fin K).val) % K = 0
    rw [h1, hi, Nat.mod_self]

/-- Barycentric coordinates of `p` with respect to a positively oriented triangle `(p₀, p₁, p₂)`. -/
noncomputable def baryA (p₀ p₁ p₂ p : Plane) : ℝ :=
  det2 (p₁ - p) (p₂ - p) / det2 (p₁ - p₀) (p₂ - p₀)

noncomputable def baryB (p₀ p₁ p₂ p : Plane) : ℝ :=
  det2 (p₂ - p) (p₀ - p) / det2 (p₁ - p₀) (p₂ - p₀)

noncomputable def baryC (p₀ p₁ p₂ p : Plane) : ℝ :=
  det2 (p₀ - p) (p₁ - p) / det2 (p₁ - p₀) (p₂ - p₀)

/-- Membership in the closed triangle `conv(p₀, p₁, p₂)` (when `det2 (p₁ - p₀) (p₂ - p₀) > 0`). -/
def InClosedTri (p₀ p₁ p₂ p : Plane) : Prop :=
  0 ≤ baryA p₀ p₁ p₂ p ∧ 0 ≤ baryB p₀ p₁ p₂ p ∧ 0 ≤ baryC p₀ p₁ p₂ p

lemma bary_sum_eq_one {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p + baryB p₀ p₁ p₂ p + baryC p₀ p₁ p₂ p = 1 := by
  unfold baryA baryB baryC
  rw [← add_div, ← add_div, div_eq_one_iff_eq hD]
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

lemma baryA_affine (p₀ p₁ p₂ a b : Plane) (t : ℝ) :
    baryA p₀ p₁ p₂ ((1 - t) • a + t • b) =
      (1 - t) * baryA p₀ p₁ p₂ a + t * baryA p₀ p₁ p₂ b := by
  unfold baryA
  set D := det2 (p₁ - p₀) (p₂ - p₀)
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hD]
    simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

lemma baryB_affine (p₀ p₁ p₂ a b : Plane) (t : ℝ) :
    baryB p₀ p₁ p₂ ((1 - t) • a + t • b) =
      (1 - t) * baryB p₀ p₁ p₂ a + t * baryB p₀ p₁ p₂ b := by
  unfold baryB
  set D := det2 (p₁ - p₀) (p₂ - p₀)
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hD]
    simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

lemma baryC_affine (p₀ p₁ p₂ a b : Plane) (t : ℝ) :
    baryC p₀ p₁ p₂ ((1 - t) • a + t • b) =
      (1 - t) * baryC p₀ p₁ p₂ a + t * baryC p₀ p₁ p₂ b := by
  unfold baryC
  set D := det2 (p₁ - p₀) (p₂ - p₀)
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hD]
    simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

lemma bary_reconstruct {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p • p₀ + baryB p₀ p₁ p₂ p • p₁ + baryC p₀ p₁ p₂ p • p₂ = p := by
  unfold baryA baryB baryC
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [hD]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [hD]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

lemma mem_closedSeg_of_baryA_zero {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0)
    (hT : InClosedTri p₀ p₁ p₂ p) (h0 : baryA p₀ p₁ p₂ p = 0) :
    p ∈ closedSeg p₁ p₂ := by
  have hsum := bary_sum_eq_one (p := p) hD
  have hrec := bary_reconstruct (p := p) hD
  rw [h0, zero_add] at hsum
  rw [h0, zero_smul, zero_add] at hrec
  refine ⟨baryC p₀ p₁ p₂ p, ⟨hT.2.2, by linarith [hT.2.1]⟩, ?_⟩
  dsimp only; conv_rhs => rw [← hrec]
  ext <;> simp only [Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -p₁.1 * hsum
  · linear_combination -p₁.2 * hsum

lemma mem_closedSeg_of_baryB_zero {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0)
    (hT : InClosedTri p₀ p₁ p₂ p) (h0 : baryB p₀ p₁ p₂ p = 0) :
    p ∈ closedSeg p₂ p₀ := by
  have hsum := bary_sum_eq_one (p := p) hD
  have hrec := bary_reconstruct (p := p) hD
  rw [h0, add_zero] at hsum
  rw [h0, zero_smul, add_zero] at hrec
  refine ⟨baryA p₀ p₁ p₂ p, ⟨hT.1, by linarith [hT.2.2]⟩, ?_⟩
  dsimp only; conv_rhs => rw [← hrec]
  ext <;> simp only [Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -p₂.1 * hsum
  · linear_combination -p₂.2 * hsum

lemma mem_closedSeg_of_baryC_zero {p₀ p₁ p₂ p : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0)
    (hT : InClosedTri p₀ p₁ p₂ p) (h0 : baryC p₀ p₁ p₂ p = 0) :
    p ∈ closedSeg p₀ p₁ := by
  have hsum := bary_sum_eq_one (p := p) hD
  have hrec := bary_reconstruct (p := p) hD
  rw [h0, add_zero] at hsum
  rw [h0, zero_smul, add_zero] at hrec
  refine ⟨baryB p₀ p₁ p₂ p, ⟨hT.2.1, by linarith [hT.1]⟩, ?_⟩
  dsimp only; conv_rhs => rw [← hrec]
  ext <;> simp only [Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -p₀.1 * hsum
  · linear_combination -p₀.2 * hsum

lemma bary_self_p0 {p₀ p₁ p₂ : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p₀ = 1 ∧ baryB p₀ p₁ p₂ p₀ = 0 ∧ baryC p₀ p₁ p₂ p₀ = 0 := by
  refine ⟨div_self hD, ?_, ?_⟩
  · unfold baryB; simp [det2]
  · unfold baryC; simp [det2]

lemma bary_self_p1 {p₀ p₁ p₂ : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p₁ = 0 ∧ baryB p₀ p₁ p₂ p₁ = 1 ∧ baryC p₀ p₁ p₂ p₁ = 0 := by
  refine ⟨by unfold baryA; simp [det2], ?_, by unfold baryC; simp [det2]⟩
  unfold baryB
  rw [div_eq_one_iff_eq hD]
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

lemma bary_self_p2 {p₀ p₁ p₂ : Plane} (hD : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    baryA p₀ p₁ p₂ p₂ = 0 ∧ baryB p₀ p₁ p₂ p₂ = 0 ∧ baryC p₀ p₁ p₂ p₂ = 1 := by
  refine ⟨by unfold baryA; simp [det2], by unfold baryB; simp [det2], ?_⟩
  unfold baryC
  rw [div_eq_one_iff_eq hD]
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

/-- Exit lemma for a segment `[x, b]` starting in a closed triangle `T = conv(p₀, p₁, p₂)`
with `b ∉ T`: there is an exit point `y ∈ closedSeg x b` on `∂T` where the first
barycentric coordinate to become negative hits `0` (so any coordinate that is `> 0` at `x`
and `≥ 0` at `b` remains `> 0` at `y`). -/
lemma seg_exit_tri {p₀ p₁ p₂ x b : Plane}
    (hx : InClosedTri p₀ p₁ p₂ x) (hb : ¬ InClosedTri p₀ p₁ p₂ b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      let y := (1 - t) • x + t • b
      InClosedTri p₀ p₁ p₂ y ∧
      ((baryA p₀ p₁ p₂ y = 0 ∧ baryA p₀ p₁ p₂ b < 0) ∨
       (baryB p₀ p₁ p₂ y = 0 ∧ baryB p₀ p₁ p₂ b < 0) ∨
       (baryC p₀ p₁ p₂ y = 0 ∧ baryC p₀ p₁ p₂ b < 0)) := by
  set a0 := baryA p₀ p₁ p₂ x; set a1 := baryA p₀ p₁ p₂ b
  set b0 := baryB p₀ p₁ p₂ x; set b1 := baryB p₀ p₁ p₂ b
  set c0 := baryC p₀ p₁ p₂ x; set c1 := baryC p₀ p₁ p₂ b
  have ha0 : 0 ≤ a0 := hx.1; have hb0 : 0 ≤ b0 := hx.2.1; have hc0 : 0 ≤ c0 := hx.2.2
  have hneg : a1 < 0 ∨ b1 < 0 ∨ c1 < 0 := by
    by_contra h; push Not at h; exact hb ⟨h.1, h.2.1, h.2.2⟩
  -- For each coordinate `u0 ≥ 0`, its exit time is `u0 / (u0 - u1)` when `u1 < 0`.
  let tA : ℝ := if a1 < 0 then a0 / (a0 - a1) else 2
  let tB : ℝ := if b1 < 0 then b0 / (b0 - b1) else 2
  let tC : ℝ := if c1 < 0 then c0 / (c0 - c1) else 2
  let t : ℝ := min tA (min tB tC)
  have ht_nonneg : 0 ≤ t := by
    apply le_min
    · dsimp only [tA]; split_ifs with h
      · exact div_nonneg ha0 (by linarith)
      · norm_num
    · apply le_min
      · dsimp only [tB]; split_ifs with h
        · exact div_nonneg hb0 (by linarith)
        · norm_num
      · dsimp only [tC]; split_ifs with h
        · exact div_nonneg hc0 (by linarith)
        · norm_num
  have ht_lt1 : t < 1 := by
    rcases hneg with h | h | h
    · exact (min_le_left _ _).trans_lt
        (by simp only [tA, ite_eq_left h]; exact (div_lt_one (by linarith)).mpr (by linarith))
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
        (by simp only [tB, ite_eq_left h]; exact (div_lt_one (by linarith)).mpr (by linarith))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (by simp only [tC, ite_eq_left h]; exact (div_lt_one (by linarith)).mpr (by linarith))
  have hcoord_nonneg : ∀ {u0 u1 : ℝ}, 0 ≤ u0 →
      t ≤ (if u1 < 0 then u0 / (u0 - u1) else 2) → 0 ≤ (1 - t) * u0 + t * u1 := by
    intro u0 u1 hu0 hle
    by_cases h : u1 < 0
    · simp only [ite_eq_left h] at hle
      have hmul : t * (u0 - u1) ≤ u0 := (le_div_iff₀ (by linarith)).mp hle
      linarith
    · push Not at h; nlinarith
  have hA_nn : 0 ≤ baryA p₀ p₁ p₂ ((1 - t) • x + t • b) := by
    rw [baryA_affine]; exact hcoord_nonneg ha0 (min_le_left _ _)
  have hB_nn : 0 ≤ baryB p₀ p₁ p₂ ((1 - t) • x + t • b) := by
    rw [baryB_affine]; exact hcoord_nonneg hb0 ((min_le_right _ _).trans (min_le_left _ _))
  have hC_nn : 0 ≤ baryC p₀ p₁ p₂ ((1 - t) • x + t • b) := by
    rw [baryC_affine]; exact hcoord_nonneg hc0 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t, ⟨ht_nonneg, le_of_lt ht_lt1⟩, ⟨hA_nn, hB_nn, hC_nn⟩, ?_⟩
  rcases min_cases tA (min tB tC) with ⟨htA, _⟩ | ⟨htBC, _⟩
  · left
    have hlt : a1 < 0 := by
      by_contra hge
      have ht2 : t = 2 := by change min tA (min tB tC) = 2; rw [htA]; simp [tA, ite_eq_right hge]
      linarith
    refine ⟨?_, hlt⟩
    rw [baryA_affine]; dsimp only [t]; rw [htA]; simp only [tA, ite_eq_left hlt]
    change (1 - a0 / (a0 - a1)) * a0 + a0 / (a0 - a1) * a1 = 0
    field_simp [show a0 - a1 ≠ 0 by linarith]; ring
  · rcases min_cases tB tC with ⟨htB, _⟩ | ⟨htC, _⟩
    · right; left
      have hlt : b1 < 0 := by
        by_contra hge
        have ht2 : t = 2 := by
          change min tA (min tB tC) = 2; rw [htBC, htB]; simp [tB, ite_eq_right hge]
        linarith
      refine ⟨?_, hlt⟩
      rw [baryB_affine]; dsimp only [t]; rw [htBC, htB]; simp only [tB, ite_eq_left hlt]
      change (1 - b0 / (b0 - b1)) * b0 + b0 / (b0 - b1) * b1 = 0
      field_simp [show b0 - b1 ≠ 0 by linarith]; ring
    · right; right
      have hlt : c1 < 0 := by
        by_contra hge
        have ht2 : t = 2 := by
          change min tA (min tB tC) = 2; rw [htBC, htC]; simp [tC, ite_eq_right hge]
        linarith
      refine ⟨?_, hlt⟩
      rw [baryC_affine]; dsimp only [t]; rw [htBC, htC]; simp only [tC, ite_eq_left hlt]
      change (1 - c0 / (c0 - c1)) * c0 + c0 / (c0 - c1) * c1 = 0
      field_simp [show c0 - c1 ≠ 0 by linarith]; ring

/-- **Ear-cut chord disjointness**: If `p₀, p₁, p₂` form a positively oriented triangle
(`0 < det2 (p₁ - p₀) (p₂ - p₀)`) and a segment `[a, b]` has neither endpoint in `T \ {p₁, p₂}`,
meets `[p₀, p₁]` only at `{a, b} ∩ {p₁}`, meets `[p₀, p₂]` only at `{a, b} ∩ {p₂}`, and is not
the chord `[p₁, p₂]` itself, then `[a, b]` meets `[p₁, p₂]` only at `{a, b} ∩ {p₁, p₂}` (and
contains no interior point of `T`). -/
lemma closedSeg_inter_tri_of_no_vert {p₀ p₁ p₂ a b : Plane}
    (hD : 0 < det2 (p₁ - p₀) (p₂ - p₀))
    (ha_tri : InClosedTri p₀ p₁ p₂ a → a = p₁ ∨ a = p₂)
    (hb_tri : InClosedTri p₀ p₁ p₂ b → b = p₁ ∨ b = p₂)
    (he0 : ∀ y ∈ closedSeg a b, y ∈ closedSeg p₀ p₁ → y = p₁ ∧ (a = p₁ ∨ b = p₁))
    (he2 : ∀ y ∈ closedSeg a b, y ∈ closedSeg p₀ p₂ → y = p₂ ∧ (a = p₂ ∨ b = p₂))
    (hnot_chord : ¬ ((a = p₁ ∧ b = p₂) ∨ (a = p₂ ∧ b = p₁)))
    (hab : a ≠ b) :
    ∀ z ∈ closedSeg a b, InClosedTri p₀ p₁ p₂ z → z = p₁ ∨ z = p₂ := by
  have hDne : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0 := ne_of_gt hD
  intro z hz_ab hz_tri
  by_contra hne
  push Not at hne
  obtain ⟨hz_ne1, hz_ne2⟩ := hne
  -- First rule out `z ∈ [p₀, p₁]` or `z ∈ [p₀, p₂]`:
  have hB_pos : 0 < baryB p₀ p₁ p₂ z := by
    refine lt_of_le_of_ne hz_tri.2.1 fun h0 ↦ ?_
    have hz_e2 := mem_closedSeg_of_baryB_zero hDne hz_tri h0.symm
    rw [closedSeg_comm] at hz_e2
    exact hz_ne2 (he2 z hz_ab hz_e2).1
  have hC_pos : 0 < baryC p₀ p₁ p₂ z := by
    refine lt_of_le_of_ne hz_tri.2.2 fun h0 ↦ ?_
    have hz_e0 := mem_closedSeg_of_baryC_zero hDne hz_tri h0.symm
    exact hz_ne1 (he0 z hz_ab hz_e0).1
  -- Helper: if an endpoint `e ∈ {a, b}` has `0 < baryA e`, derive a contradiction.
  have h_no_pos_A : ∀ e : Plane, e ∈ ({a, b} : Set Plane) → 0 < baryA p₀ p₁ p₂ e → False := by
    intro e he hAe
    have he_not_tri : ¬ InClosedTri p₀ p₁ p₂ e := by
      intro htri
      have he12 : e = p₁ ∨ e = p₂ := by
        rcases he with rfl | rfl
        · exact ha_tri htri
        · exact hb_tri htri
      rcases he12 with rfl | rfl
      · linarith [(bary_self_p1 hDne).1]
      · linarith [(bary_self_p2 hDne).1]
    -- Choose `δ ∈ (0, 1)` so `x = (1 - δ) • z + δ • e` lies strictly inside `T` with `baryA x > 0`.
    set dB := |baryB p₀ p₁ p₂ e - baryB p₀ p₁ p₂ z| + 1
    set dC := |baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z| + 1
    set δ : ℝ := min (1 / 2) (min (baryB p₀ p₁ p₂ z / (2 * dB)) (baryC p₀ p₁ p₂ z / (2 * dC)))
    have hδ0 : 0 < δ := lt_min (by norm_num)
      (lt_min (div_pos hB_pos (by positivity)) (div_pos hC_pos (by positivity)))
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set x : Plane := (1 - δ) • z + δ • e
    have hxA : 0 < baryA p₀ p₁ p₂ x := by
      simp only [x]; rw [baryA_affine]; nlinarith [hz_tri.1]
    have hxB : 0 < baryB p₀ p₁ p₂ x := by
      simp only [x]; rw [baryB_affine]
      have hδB : δ ≤ baryB p₀ p₁ p₂ z / (2 * dB) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : δ * dB ≤ baryB p₀ p₁ p₂ z / 2 := by
        have := mul_le_mul_of_nonneg_right hδB (by positivity : (0 : ℝ) ≤ dB)
        rwa [show baryB p₀ p₁ p₂ z / (2 * dB) * dB = baryB p₀ p₁ p₂ z / 2 by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < dB)]] at this
      have h2 : -(baryB p₀ p₁ p₂ e - baryB p₀ p₁ p₂ z) ≤ dB := by
        linarith [neg_le_abs (baryB p₀ p₁ p₂ e - baryB p₀ p₁ p₂ z)]
      nlinarith
    have hxC : 0 < baryC p₀ p₁ p₂ x := by
      simp only [x]; rw [baryC_affine]
      have hδC : δ ≤ baryC p₀ p₁ p₂ z / (2 * dC) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : δ * dC ≤ baryC p₀ p₁ p₂ z / 2 := by
        have := mul_le_mul_of_nonneg_right hδC (by positivity : (0 : ℝ) ≤ dC)
        rwa [show baryC p₀ p₁ p₂ z / (2 * dC) * dC = baryC p₀ p₁ p₂ z / 2 by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < dC)]] at this
      have h2 : -(baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z) ≤ dC := by
        linarith [neg_le_abs (baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z)]
      nlinarith
    have hx_tri : InClosedTri p₀ p₁ p₂ x := ⟨le_of_lt hxA, le_of_lt hxB, le_of_lt hxC⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hy_tri, hy_exit⟩ := seg_exit_tri hx_tri he_not_tri
    set y : Plane := (1 - t) • x + t • e
    have hyA : 0 < baryA p₀ p₁ p₂ y := by
      simp only [y]; rw [baryA_affine]; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
    -- `y ∈ closedSeg a b` because `z ∈ closedSeg a b` and `e ∈ {a, b}`:
    have hy_ab : y ∈ closedSeg a b := by
      rcases hz_ab with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rcases he with rfl | rfl
      · have h0 : 0 ≤ s * (1 - δ) * (1 - t) :=
          mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
        have h1 : s * (1 - δ) * (1 - t) ≤ 1 := by
          have h12 : s * (1 - δ) ≤ 1 := by nlinarith
          have h12_0 : 0 ≤ s * (1 - δ) := mul_nonneg hs0 (by linarith)
          nlinarith
        refine ⟨s * (1 - δ) * (1 - t), ⟨h0, h1⟩, ?_⟩
        ext <;> simp [y, x] <;> ring
      · have h0 : 0 ≤ (1 - s) * (1 - δ) * (1 - t) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        have h1 : (1 - s) * (1 - δ) * (1 - t) ≤ 1 := by
          have h12 : (1 - s) * (1 - δ) ≤ 1 := by nlinarith
          have h12_0 : 0 ≤ (1 - s) * (1 - δ) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        refine ⟨1 - (1 - s) * (1 - δ) * (1 - t), ⟨by linarith, by linarith⟩, ?_⟩
        ext <;> simp [y, x] <;> ring
    rcases hy_exit with ⟨_, hlt⟩ | ⟨hB0, _⟩ | ⟨hC0, _⟩
    · linarith
    · have hy_e2 := mem_closedSeg_of_baryB_zero hDne hy_tri hB0
      rw [closedSeg_comm] at hy_e2
      have hyp2 := (he2 y hy_ab hy_e2).1
      rw [hyp2, (bary_self_p2 hDne).1] at hyA; linarith
    · have hy_e0 := mem_closedSeg_of_baryC_zero hDne hy_tri hC0
      have hyp1 := (he0 y hy_ab hy_e0).1
      rw [hyp1, (bary_self_p1 hDne).1] at hyA; linarith
  have hAa_le : baryA p₀ p₁ p₂ a ≤ 0 := le_of_not_gt (h_no_pos_A a (Set.mem_insert a _))
  have hAb_le : baryA p₀ p₁ p₂ b ≤ 0 := le_of_not_gt (h_no_pos_A b (Set.mem_insert_of_mem a rfl))
  rcases hz_ab with ⟨s, ⟨hs0, hs1⟩, hzs⟩
  have hAz_eq : baryA p₀ p₁ p₂ z = (1 - s) * baryA p₀ p₁ p₂ a + s * baryA p₀ p₁ p₂ b := by
    have hzs' : z = (1 - s) • a + s • b := by rw [← hzs]; ext <;> simp <;> ring
    rw [hzs', baryA_affine]
  have hAz_0 : baryA p₀ p₁ p₂ z = 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - s) hAa_le
    have h2 := mul_nonpos_of_nonneg_of_nonpos hs0 hAb_le
    linarith [hz_tri.1]
  -- Now `baryA a = 0 ∨ s = 1` and `baryA b = 0 ∨ s = 0`.
  have ha_or_s1 : baryA p₀ p₁ p₂ a = 0 ∨ s = 1 := by
    by_contra h; push Not at h
    have hAa_neg : baryA p₀ p₁ p₂ a < 0 := lt_of_le_of_ne hAa_le h.1
    have hs1' : s < 1 := lt_of_le_of_ne hs1 h.2
    have h2 := mul_nonpos_of_nonneg_of_nonpos hs0 hAb_le
    nlinarith
  have hb_or_s0 : baryA p₀ p₁ p₂ b = 0 ∨ s = 0 := by
    by_contra h; push Not at h
    have hAb_neg : baryA p₀ p₁ p₂ b < 0 := lt_of_le_of_ne hAb_le h.1
    have hs0' : 0 < s := lt_of_le_of_ne hs0 h.2.symm
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - s) hAa_le
    nlinarith
  rcases ha_or_s1 with hAa0 | rfl
  · rcases hb_or_s0 with hAb0 | rfl
    · -- Both `baryA a = 0` and `baryA b = 0`: both lie on the line `p₁ p₂`.
      have hCz_lt1 : baryC p₀ p₁ p₂ z < 1 := by linarith [bary_sum_eq_one hDne (p := z)]
      have h_no_out : ∀ e f : Plane, (e = a ∧ f = b) ∨ (e = b ∧ f = a) →
          baryA p₀ p₁ p₂ e = 0 → baryA p₀ p₁ p₂ f = 0 → ¬ InClosedTri p₀ p₁ p₂ e → False := by
        intro e f hef hAe0 hAf0 he_out
        have hsum_e := bary_sum_eq_one hDne (p := e)
        have hCe_out : baryC p₀ p₁ p₂ e < 0 ∨ 1 < baryC p₀ p₁ p₂ e := by
          by_contra h; push Not at h
          exact he_out ⟨le_of_eq hAe0.symm, by linarith, h.1⟩
        have hz_ef : z ∈ closedSeg e f := by
          rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨s, ⟨hs0, hs1⟩, hzs⟩
          · rw [closedSeg_comm]; exact ⟨s, ⟨hs0, hs1⟩, hzs⟩
        rcases hCe_out with hCe_neg | hCe_gt1
        · -- `baryC e < 0 < baryC z`, so `p₁` lies strictly between `e` and `z`!
          set u : ℝ := -baryC p₀ p₁ p₂ e / (baryC p₀ p₁ p₂ z - baryC p₀ p₁ p₂ e)
          have hu0 : 0 < u := div_pos (by linarith) (by linarith)
          have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hp1_eq : (1 - u) • e + u • z = p₁ := by
            have hA : baryA p₀ p₁ p₂ ((1 - u) • e + u • z) = 0 := by
              rw [baryA_affine, hAe0, hAz_0]; ring
            have hC : baryC p₀ p₁ p₂ ((1 - u) • e + u • z) = 0 := by
              rw [baryC_affine]
              have hd : 0 < baryC p₀ p₁ p₂ z - baryC p₀ p₁ p₂ e := by linarith
              dsimp only [u]; field_simp [ne_of_gt hd]
              ring
            have hB : baryB p₀ p₁ p₂ ((1 - u) • e + u • z) = 1 := by
              linarith [bary_sum_eq_one hDne (p := (1 - u) • e + u • z)]
            have hrec := bary_reconstruct hDne (p := (1 - u) • e + u • z)
            rw [hA, hB, hC] at hrec; simpa using hrec.symm
          have hp1_in : p₁ ∈ closedSeg a b := by
            rcases hz_ef with ⟨r, ⟨hr0, hr1⟩, rfl⟩
            have hmem_ef : p₁ ∈ closedSeg e f := by
              refine ⟨u * r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
              rw [← hp1_eq]; ext <;> simp <;> ring
            rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem_ef
            · rwa [closedSeg_comm] at hmem_ef
          have hp1_e0 : p₁ ∈ closedSeg p₀ p₁ := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
          have hab_p1 := (he0 p₁ hp1_in hp1_e0).2
          have he_ne1 : e ≠ p₁ := fun h ↦ by rw [h, (bary_self_p1 hDne).2.2] at hCe_neg; linarith
          have hf_eq1 : f = p₁ := by
            rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab_p1.resolve_left he_ne1
            · exact hab_p1.resolve_right he_ne1
          -- Now `z ∈ closedSeg e p₁` has `baryC z ≤ max(baryC e, 0) = 0`, contradicting `hC_pos`!
          rcases hz_ef with ⟨r, ⟨hr0, hr1⟩, hzr⟩
          rw [hf_eq1] at hzr
          have : baryC p₀ p₁ p₂ z = (1 - r) * baryC p₀ p₁ p₂ e + r * baryC p₀ p₁ p₂ p₁ := by
            have hzr' : z = (1 - r) • e + r • p₁ := by rw [← hzr]; ext <;> simp <;> ring
            rw [hzr', baryC_affine]
          rw [(bary_self_p1 hDne).2.2] at this
          nlinarith
        · -- `baryC z < 1 < baryC e`, so `p₂` lies strictly between `e` and `z`!
          set u : ℝ := (baryC p₀ p₁ p₂ e - 1) / (baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z)
          have hu0 : 0 < u := div_pos (by linarith) (by linarith)
          have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hp2_eq : (1 - u) • e + u • z = p₂ := by
            have hA : baryA p₀ p₁ p₂ ((1 - u) • e + u • z) = 0 := by
              rw [baryA_affine, hAe0, hAz_0]; ring
            have hC : baryC p₀ p₁ p₂ ((1 - u) • e + u • z) = 1 := by
              rw [baryC_affine]
              have hd : 0 < baryC p₀ p₁ p₂ e - baryC p₀ p₁ p₂ z := by linarith
              dsimp only [u]; field_simp [ne_of_gt hd]
              ring
            have hB : baryB p₀ p₁ p₂ ((1 - u) • e + u • z) = 0 := by
              linarith [bary_sum_eq_one hDne (p := (1 - u) • e + u • z)]
            have hrec := bary_reconstruct hDne (p := (1 - u) • e + u • z)
            rw [hA, hB, hC] at hrec; simpa using hrec.symm
          have hp2_in : p₂ ∈ closedSeg a b := by
            rcases hz_ef with ⟨r, ⟨hr0, hr1⟩, rfl⟩
            have hmem_ef : p₂ ∈ closedSeg e f := by
              refine ⟨u * r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
              rw [← hp2_eq]; ext <;> simp <;> ring
            rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hmem_ef
            · rwa [closedSeg_comm] at hmem_ef
          have hp2_e2 : p₂ ∈ closedSeg p₀ p₂ := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
          have hab_p2 := (he2 p₂ hp2_in hp2_e2).2
          have he_ne2 : e ≠ p₂ := fun h ↦ by rw [h, (bary_self_p2 hDne).2.2] at hCe_gt1; linarith
          have hf_eq2 : f = p₂ := by
            rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab_p2.resolve_left he_ne2
            · exact hab_p2.resolve_right he_ne2
          rcases hz_ef with ⟨r, ⟨hr0, hr1⟩, hzr⟩
          rw [hf_eq2] at hzr
          have : baryC p₀ p₁ p₂ z = (1 - r) * baryC p₀ p₁ p₂ e + r * baryC p₀ p₁ p₂ p₂ := by
            have hzr' : z = (1 - r) • e + r • p₂ := by rw [← hzr]; ext <;> simp <;> ring
            rw [hzr', baryC_affine]
          rw [(bary_self_p2 hDne).2.2] at this
          nlinarith
      by_cases ha_in : InClosedTri p₀ p₁ p₂ a
      · by_cases hb_in : InClosedTri p₀ p₁ p₂ b
        · rcases ha_tri ha_in with rfl | rfl <;> rcases hb_tri hb_in with rfl | rfl
          · exact hab rfl
          · exact hnot_chord (Or.inl ⟨rfl, rfl⟩)
          · exact hnot_chord (Or.inr ⟨rfl, rfl⟩)
          · exact hab rfl
        · exact h_no_out b a (Or.inr ⟨rfl, rfl⟩) hAb0 hAa0 hb_in
      · exact h_no_out a b (Or.inl ⟨rfl, rfl⟩) hAa0 hAb0 ha_in
    · -- `s = 0`: `z = a`
      have hza : a = z := by simpa using hzs
      subst hza
      rcases ha_tri hz_tri with rfl | rfl
      · exact hz_ne1 rfl
      · exact hz_ne2 rfl
  · -- `s = 1`: `z = b`
    have hzb : b = z := by simpa using hzs
    subst hzb
    rcases hb_tri hz_tri with rfl | rfl
    · exact hz_ne1 rfl
    · exact hz_ne2 rfl

/-- **Diagonal-split disjointness**: If `P.v m` (`2 ≤ m ≤ K - 2`) maximizes `baryA` among all
vertices `P.v j` (`2 ≤ j ≤ K - 2`) in `T = conv(p₀, p₁, p₂)`, then the open diagonal
`(p₀, P.v m)` is disjoint from every edge `[P.v j, P.v (j + 1)]` of `P`. -/
lemma closedSeg_diag_disjoint_of_max_baryA {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (j : Fin K) :
    ∀ z ∈ closedSeg (P.v 0) (P.v m), z ∈ closedSeg (P.v j) (P.v (j + 1)) →
      z = P.v 0 ∨ z = P.v m := by
  set p₀ := P.v 0
  set p₁ := P.v 1
  set p₂ := P.v (0 - 1)
  have hDne : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0 := ne_of_gt hD
  have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
  have h0v : (0 : Fin K).val = 0 := rfl
  have h1v : (1 : Fin K).val = 1 := by
    have : (1 : Fin K).val = 1 % K := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hm1_val : (0 - 1 : Fin K).val = K - 1 := by
    rw [zero_sub, Fin.val_neg, h1v]; split_ifs <;> omega
  have hm_ne0 : m ≠ 0 := fun h ↦ by have := congrArg Fin.val h; omega
  have hm_ne1 : m ≠ 1 := fun h ↦ by have := congrArg Fin.val h; omega
  have hm_nem1 : m ≠ 0 - 1 := fun h ↦ by have := congrArg Fin.val h; omega
  -- `P.v m` does not lie on edge `0` (`[p₀, p₁]`) or edge `0 - 1` (`[p₂, p₀]`):
  have hm_not_e0 : P.v m ∉ closedSeg p₀ p₁ := by
    intro hmem
    have hm_in : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
      ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    have hinter := P.hinter 0 m hm_ne0.symm
    rw [h01] at hinter
    have hsub := Set.mem_inter hmem hm_in
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · exact hm_ne1 h1
    · exact hm_nem1 (by rw [h2]; abel)
    · exact Set.notMem_empty _ hsub
  have hm_not_e2 : P.v m ∉ closedSeg p₀ p₂ := by
    intro hmem
    rw [closedSeg_comm] at hmem
    have hm_in : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
      ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    have hinter := P.hinter (0 - 1) m hm_nem1.symm
    rw [sub_add_cancel] at hinter
    have hsub := Set.mem_inter hmem hm_in
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · exact hm_ne0 (by rw [h1])
    · rw [Set.mem_singleton_iff] at hsub
      exact hm_nem1 (P.injective_v hsub)
    · exact Set.notMem_empty _ hsub
  have hmB_pos : 0 < baryB p₀ p₁ p₂ (P.v m) :=
    lt_of_le_of_ne hm_tri.2.1 fun h0 ↦
      hm_not_e2 (closedSeg_comm p₂ p₀ ▸ mem_closedSeg_of_baryB_zero hDne hm_tri h0.symm)
  have hmC_pos : 0 < baryC p₀ p₁ p₂ (P.v m) :=
    lt_of_le_of_ne hm_tri.2.2 fun h0 ↦ hm_not_e0 (mem_closedSeg_of_baryC_zero hDne hm_tri h0.symm)
  have hmA_lt1 : baryA p₀ p₁ p₂ (P.v m) < 1 := by linarith [bary_sum_eq_one hDne (p := P.v m)]
  intro z hz_diag hz_j
  by_contra hne
  push Not at hne
  obtain ⟨hz_ne0, hz_nem⟩ := hne
  rcases hz_diag with ⟨t, ⟨ht0, ht1⟩, hzt⟩
  have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h ↦
    hz_ne0 (by rw [← h] at hzt; simpa using hzt.symm)
  have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h ↦
    hz_nem (by rw [h] at hzt; simpa using hzt.symm)
  have hzt' : z = (1 - t) • p₀ + t • P.v m := by rw [← hzt]; ext <;> simp [p₀] <;> ring
  have hzA : baryA p₀ p₁ p₂ (P.v m) < baryA p₀ p₁ p₂ z := by
    rw [hzt', baryA_affine, (bary_self_p0 hDne).1]; nlinarith
  have hzB : 0 < baryB p₀ p₁ p₂ z := by
    rw [hzt', baryB_affine, (bary_self_p0 hDne).2.1]; nlinarith
  have hzC : 0 < baryC p₀ p₁ p₂ z := by
    rw [hzt', baryC_affine, (bary_self_p0 hDne).2.2]; nlinarith
  have hz_tri : InClosedTri p₀ p₁ p₂ z := ⟨by linarith [hm_tri.1], le_of_lt hzB, le_of_lt hzC⟩
  -- `j` cannot be `0` or `0 - 1` (where `baryC = 0` or `baryB = 0`, contradicting `hzB, hzC`).
  have hj_ne0 : j ≠ 0 := by
    intro h; rw [h, h01] at hz_j
    rcases hz_j with ⟨s, _, hs⟩
    have hs' : z = (1 - s) • p₀ + s • p₁ := by rw [← hs]; ext <;> simp [p₀, p₁] <;> ring
    have : baryC p₀ p₁ p₂ z = 0 := by
      rw [hs', baryC_affine, (bary_self_p0 hDne).2.2, (bary_self_p1 hDne).2.2]; ring
    linarith
  have hj_nem1 : j ≠ 0 - 1 := by
    intro h; rw [h, sub_add_cancel] at hz_j
    rcases hz_j with ⟨s, _, hs⟩
    have hs' : z = (1 - s) • p₂ + s • p₀ := by rw [← hs]; ext <;> simp [p₀, p₂] <;> ring
    have : baryB p₀ p₁ p₂ z = 0 := by
      rw [hs', baryB_affine, (bary_self_p0 hDne).2.1, (bary_self_p2 hDne).2.1]; ring
    linarith
  -- At least one endpoint `k ∈ {j, j + 1}` has `baryA (P.v k) ≥ baryA z > baryA (P.v m)`.
  rcases hz_j with ⟨s, ⟨hs0, hs1⟩, hzs⟩
  have hzs' : z = (1 - s) • P.v j + s • P.v (j + 1) := by
    rw [← hzs]; ext <;> simp <;> ring
  have hAz_comb : baryA p₀ p₁ p₂ z =
      (1 - s) * baryA p₀ p₁ p₂ (P.v j) + s * baryA p₀ p₁ p₂ (P.v (j + 1)) := by
    rw [hzs', baryA_affine]
  have hex_k : ∃ k : Fin K, (k = j ∨ k = j + 1) ∧ baryA p₀ p₁ p₂ z ≤ baryA p₀ p₁ p₂ (P.v k) := by
    by_cases h : baryA p₀ p₁ p₂ (P.v j) ≤ baryA p₀ p₁ p₂ (P.v (j + 1))
    · exact ⟨j + 1, Or.inr rfl, by nlinarith⟩
    · exact ⟨j, Or.inl rfl, by nlinarith⟩
  obtain ⟨k, hk_or, hkA⟩ := hex_k
  have hk_ne0 : k ≠ 0 := by
    rcases hk_or with rfl | rfl
    · exact hj_ne0
    · intro h; exact hj_nem1 (by rw [← h]; abel)
  have hk_ne1 : k ≠ 1 := by
    intro h; rw [h, (bary_self_p1 hDne).1] at hkA; linarith [hm_tri.1]
  have hk_nem1 : k ≠ 0 - 1 := by
    intro h; rw [h, (bary_self_p2 hDne).1] at hkA; linarith [hm_tri.1]
  have hk2 : 2 ≤ k.val := by
    have h0v : k.val ≠ 0 := fun h ↦ hk_ne0 (Fin.ext h)
    have h1v : k.val ≠ 1 := fun h ↦ hk_ne1 (Fin.ext (by
      rw [h]; exact (Nat.mod_eq_of_lt (by omega : 1 < K)).symm))
    omega
  have hkhi : k.val ≤ K - 2 := by
    have hmv : k.val ≠ K - 1 := fun h ↦ hk_nem1 (Fin.ext (by rw [h, hm1_val]))
    omega
  have hk_not_tri : ¬ InClosedTri p₀ p₁ p₂ (P.v k) :=
    fun htri ↦ by linarith [hm_max k hk2 hkhi htri]
  -- Apply `seg_exit_tri` from `z ∈ T` to `P.v k ∉ T`:
  obtain ⟨u, ⟨hu0, hu1⟩, hy_tri, hy_exit⟩ := seg_exit_tri hz_tri hk_not_tri
  set y : Plane := (1 - u) • z + u • P.v k
  have hyA : baryA p₀ p₁ p₂ (P.v m) < baryA p₀ p₁ p₂ y := by
    simp only [y]; rw [baryA_affine]; rcases eq_or_lt_of_le hu0 with rfl | hu0' <;> nlinarith
  have hy_in_j : y ∈ closedSeg (P.v j) (P.v (j + 1)) := by
    rcases hk_or with rfl | rfl
    · refine ⟨(1 - u) * s, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      simp only [y]; rw [← hzs]; ext <;> simp <;> ring
    · refine ⟨(1 - u) * s + u, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      simp only [y]; rw [← hzs]; ext <;> simp <;> ring
  rcases hy_exit with ⟨_, hlt⟩ | ⟨hB0, _⟩ | ⟨hC0, _⟩
  · linarith [hm_tri.1]
  · -- `y ∈ [p₀, p₂] = edge (0 - 1)` AND `y ∈ edge j`:
    have hy_e2 : y ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) := by
      rw [sub_add_cancel]
      exact mem_closedSeg_of_baryB_zero hDne hy_tri hB0
    have hinter := P.hinter (0 - 1) j hj_nem1.symm
    have hsub := Set.mem_inter hy_e2 hy_in_j
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · rw [sub_add_cancel] at h1; exact hj_ne0 h1
    · rw [Set.mem_singleton_iff] at hsub
      rw [hsub, (bary_self_p2 hDne).1] at hyA; linarith [hm_tri.1]
    · exact Set.notMem_empty _ hsub
  · -- `y ∈ [p₀, p₁] = edge 0` AND `y ∈ edge j`:
    have hy_e0 : y ∈ closedSeg (P.v 0) (P.v (0 + 1)) := by
      rw [h01]; exact mem_closedSeg_of_baryC_zero hDne hy_tri hC0
    have hinter := P.hinter 0 j hj_ne0.symm
    have hsub := Set.mem_inter hy_e0 hy_in_j
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · rw [Set.mem_singleton_iff, h1, h01] at hsub
      rw [hsub, (bary_self_p1 hDne).1] at hyA; linarith [hm_tri.1]
    · exact hj_nem1 (by rw [h2]; abel)
    · exact Set.notMem_empty _ hsub

/-- Helper: `closedSeg` membership of any non-chord edge of `P` in the ear triangle `T`
occurs only at `P.v 1` or `P.v (0 - 1)`. -/
lemma earCut_edge_inter_tri {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j))
    {j : Fin K} (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ K - 2) :
    ∀ z ∈ closedSeg (P.v j) (P.v (j + 1)),
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) z → z = P.v 1 ∨ z = P.v (0 - 1) := by
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  have hj_succ : (j + 1).val = j.val + 1 := fin_add_one_val_of_lt (by omega)
  have hj_ne0 : j ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hj_nem1 : j ≠ 0 - 1 := fun h ↦ by have := congrArg Fin.val h; omega
  have htri_vert : ∀ k : Fin K, 1 ≤ k.val → k.val ≤ K - 1 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v k) → P.v k = P.v 1 ∨ P.v k = P.v (0 - 1) := by
    intro k hk1 hk2 htri
    by_cases h1 : k.val = 1
    · left; congr 1; exact Fin.ext (by omega)
    · by_cases h2 : k.val = K - 1
      · right; congr 1; exact Fin.ext (by omega)
      · exact False.elim (hno k (by omega) (by omega) htri)
  have he0 : ∀ y ∈ closedSeg (P.v j) (P.v (j + 1)), y ∈ closedSeg (P.v 0) (P.v 1) →
      y = P.v 1 ∧ (P.v j = P.v 1 ∨ P.v (j + 1) = P.v 1) := by
    intro y hyj hy0
    have hinter := P.hinter 0 j hj_ne0.symm
    have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
    rw [h01] at hinter
    have hmem := Set.mem_inter hy0 hyj
    rw [hinter] at hmem
    split_ifs at hmem with h1 h2
    · rw [Set.mem_singleton_iff] at hmem
      exact ⟨by rw [hmem, h1], Or.inl (by rw [h1])⟩
    · exact False.elim (hj_nem1 (by rw [h2]; abel))
    · exact False.elim (Set.notMem_empty _ hmem)
  have he2 : ∀ y ∈ closedSeg (P.v j) (P.v (j + 1)), y ∈ closedSeg (P.v 0) (P.v (0 - 1)) →
      y = P.v (0 - 1) ∧ (P.v j = P.v (0 - 1) ∨ P.v (j + 1) = P.v (0 - 1)) := by
    intro y hyj hy2
    rw [closedSeg_comm] at hy2
    have hinter := P.hinter (0 - 1) j hj_nem1.symm
    rw [sub_add_cancel] at hinter
    have hmem := Set.mem_inter hy2 hyj
    rw [hinter] at hmem
    split_ifs at hmem with h1 h2
    · exact False.elim (hj_ne0 h1)
    · rw [Set.mem_singleton_iff] at hmem
      exact ⟨hmem, Or.inr (by rw [← h2])⟩
    · exact False.elim (Set.notMem_empty _ hmem)
  have hnot_chord : ¬ ((P.v j = P.v 1 ∧ P.v (j + 1) = P.v (0 - 1)) ∨
      (P.v j = P.v (0 - 1) ∧ P.v (j + 1) = P.v 1)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · have hj1' := congrArg Fin.val (P.injective_v h1)
      have hj2' := congrArg Fin.val (P.injective_v h2)
      omega
    · have hj1' := congrArg Fin.val (P.injective_v h1); omega
  exact closedSeg_inter_tri_of_no_vert hD
    (htri_vert j (by omega) (by omega))
    (htri_vert (j + 1) (by omega) (by omega))
    he0 he2 hnot_chord (P.hstep j).symm

/-- Build a simple polygon from distinct vertices and the exact edge-intersection law.
A backward step places the shorter of two adjacent edges entirely in their intersection. -/
def ofInjectiveAndInter {K : ℕ} [NeZero K] (hK : 3 ≤ K) (v : Fin K → Plane)
    (hinj : Function.Injective v)
    (hinter : ∀ i j : Fin K, i ≠ j →
      closedSeg (v i) (v (i + 1)) ∩ closedSeg (v j) (v (j + 1)) =
        if j = i + 1 then {v j} else if i = j + 1 then {v i} else ∅) : SimplePoly K := by
  have hs (i : Fin K) : i + 1 ≠ i := by
    intro h
    have h10 : (1 : Fin K) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    have hv := congrArg Fin.val h10
    rw [fin_one_val (by omega), Fin.val_zero] at hv
    omega
  refine ⟨hK, v, fun i h => hs i (hinj h), ?_, hinter⟩
  intro i c hc heq
  have only (z : Plane) (hz₁ : z ∈ closedSeg (v i) (v (i + 1)))
      (hz₂ : z ∈ closedSeg (v (i + 1)) (v (i + 1 + 1))) : z = v (i + 1) := by
    have hz := Set.mem_inter hz₁ hz₂
    rw [hinter i (i + 1) (hs i).symm, ite_eq_left rfl] at hz
    exact Set.mem_singleton_iff.mp hz
  by_cases hle : c ≤ 1
  · apply hs (i + 1)
    apply hinj
    apply only _ _ (right_mem_closedSeg _ _)
    rw [closedSeg_comm]
    refine ⟨c, ⟨hc.le, hle⟩, ?_⟩
    dsimp only
    rw [← heq]
    abel
  · apply (hs i).symm
    apply hinj
    apply only _ (left_mem_closedSeg _ _) _
    refine ⟨c⁻¹, ⟨(inv_pos.mpr hc).le, inv_le_one_of_one_le₀ (le_of_not_ge hle)⟩, ?_⟩
    dsimp only
    rw [heq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_sub_cancel]

/-- Construct the `(K - 1)`-gon obtained by cutting off the ear vertex `P.v 0`. -/
def earCut {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    (hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j)) :
    @SimplePoly (K - 1) ⟨by omega⟩ :=
  letI : NeZero (K - 1) := ⟨by omega⟩
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  let ι : Fin (K - 1) → Fin K := fun i ↦ ⟨i.val + 1, by omega⟩
  have hι_inj : Function.Injective ι := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [ι] at this; omega)
  have hι_0 : ι 0 = 1 := Fin.ext (by
    change (0 : Fin (K - 1)).val + 1 = (1 : Fin K).val; rw [h1v]; rfl)
  have hι_last : ∀ i : Fin (K - 1), i.val = K - 2 → ι i = 0 - 1 := fun i hi ↦
    Fin.ext (by dsimp [ι]; omega)
  have hι_succ : ∀ i : Fin (K - 1), i.val < K - 2 → ι (i + 1) = ι i + 1 := fun i hi ↦
    Fin.ext (by
      dsimp [ι]
      rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - 1),
          fin_add_one_val_of_lt (by dsimp [ι]; omega)])
  have hι_wrap : ∀ i : Fin (K - 1), i.val = K - 2 → ι (i + 1) = 1 := fun i hi ↦ by
    rw [fin_add_one_eq_zero (by omega : i.val + 1 = K - 1), hι_0]
  have hDne : det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) ≠ 0 := ne_of_gt hD
  have hchord_tri : ∀ z ∈ closedSeg (P.v (0 - 1)) (P.v 1),
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) z := by
    rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hz' : P.v (0 - 1) + t • (P.v 1 - P.v (0 - 1)) = (1 - t) • P.v (0 - 1) + t • P.v 1 := by
      ext <;> simp <;> ring
    dsimp only; rw [hz']
    refine ⟨?_, ?_, ?_⟩
    · rw [baryA_affine, (bary_self_p2 hDne).1, (bary_self_p1 hDne).1]; linarith
    · rw [baryB_affine, (bary_self_p2 hDne).2.1, (bary_self_p1 hDne).2.1]; linarith
    · rw [baryC_affine, (bary_self_p2 hDne).2.2, (bary_self_p1 hDne).2.2]; linarith
  ofInjectiveAndInter (by omega) (fun i ↦ P.v (ι i)) (P.injective_v.comp hι_inj)
    (fun i j hij ↦ by
      by_cases hi : i.val < K - 2 <;> by_cases hj : j.val < K - 2
      · -- Both non-chord edges: directly from `P.hinter (ι i) (ι j)`!
        rw [hι_succ i hi, hι_succ j hj]
        have hne : ι i ≠ ι j := fun h ↦ hij (hι_inj h)
        rw [P.hinter (ι i) (ι j) hne]
        have h1 : (ι j = ι i + 1) ↔ (j = i + 1) := by
          rw [← hι_succ i hi]; exact hι_inj.eq_iff
        have h2 : (ι i = ι j + 1) ↔ (i = j + 1) := by
          rw [← hι_succ j hj]; exact hι_inj.eq_iff
        simp only [h1, h2]
      · -- `i` non-chord, `j` chord (`j.val = K - 2`):
        have hj' : j.val = K - 2 := by omega
        rw [hι_succ i hi, hι_last j hj', hι_wrap j hj']
        have hne1 : j ≠ i + 1 ↔ i.val ≠ K - 3 := by
          constructor
          · intro h heq; apply h; apply Fin.ext
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - 1)]; omega
          · intro h heq; apply h
            have := congrArg Fin.val heq
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - 1)] at this; omega
        have hne2 : i ≠ j + 1 ↔ i.val ≠ 0 := by
          rw [fin_add_one_eq_zero (by omega : j.val + 1 = K - 1)]
          exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩
        ext z
        simp only [Set.mem_inter_iff]
        constructor
        · rintro ⟨hzi, hzj⟩
          have hz12 := earCut_edge_inter_tri P hK hD hno (j := ι i)
            (by dsimp [ι]; omega) (by dsimp [ι]; omega) z hzi (hchord_tri z hzj)
          rcases hz12 with rfl | rfl
          · -- `z = P.v 1`: must have `i.val = 0` (`i = j + 1`)!
            have hi0 : i.val = 0 := by
              by_contra hne0
              have hmem0 : P.v 1 ∈ closedSeg (P.v 0) (P.v 1) :=
                ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
              have hinter := P.hinter 0 (ι i)
                (fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega)
              have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
              rw [h01] at hinter
              have hsub := Set.mem_inter hmem0 hzi
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · have := congrArg Fin.val ha; rw [h1v] at this; dsimp [ι] at this; omega
              · have : ι i = 0 - 1 := by rw [hb]; abel
                have := congrArg Fin.val this; dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j ≠ i + 1 := hne1.mpr (by omega)
            have hi1 : i = j + 1 := not_ne_iff.mp (mt hne2.mp (not_not.mpr hi0))
            rw [ite_eq_right hj1, ite_eq_left hi1]
            have hi_eq0 : i = 0 := Fin.ext hi0
            rw [hi_eq0, hι_0]; rfl
          · -- `z = P.v (0 - 1)`: must have `i.val = K - 3` (`j = i + 1`)!
            have hi3 : i.val = K - 3 := by
              by_contra hne3
              have hmem2 : P.v (0 - 1) ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hinter := P.hinter (0 - 1) (ι i)
                (fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega)
              have hsub := Set.mem_inter hmem2 hzi
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [sub_add_cancel] at ha
                have := congrArg Fin.val ha; dsimp [ι] at this; omega
              · have := congrArg Fin.val hb
                rw [fin_add_one_val_of_lt (by dsimp [ι]; omega)] at this
                dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j = i + 1 := not_ne_iff.mp (mt hne1.mp (not_not.mpr hi3))
            rw [ite_eq_left hj1]; rfl
        · intro hz
          split_ifs at hz with h1 h2
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h1' : ι i + 1 = 0 - 1 := by rw [← hι_succ i hi, ← h1, hι_last j hj']
            exact ⟨by rw [← h1']; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩,
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩⟩
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h2' : ι i = 1 := by
              rw [h2, fin_add_one_eq_zero (by omega : j.val + 1 = K - 1), hι_0]
            rw [h2']
            exact ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩,
              ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩⟩
          · exact False.elim (Set.notMem_empty _ hz)
      · -- `i` chord (`i.val = K - 2`), `j` non-chord: symmetric to above!
        have hi' : i.val = K - 2 := by omega
        rw [hι_last i hi', hι_wrap i hi', hι_succ j hj]
        have hne1 : j ≠ i + 1 ↔ j.val ≠ 0 := by
          rw [fin_add_one_eq_zero (by omega : i.val + 1 = K - 1)]
          exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩
        have hne2 : i ≠ j + 1 ↔ j.val ≠ K - 3 := by
          constructor
          · intro h heq; apply h; apply Fin.ext
            rw [fin_add_one_val_of_lt (by omega : j.val + 1 < K - 1)]; omega
          · intro h heq; apply h
            have := congrArg Fin.val heq
            rw [fin_add_one_val_of_lt (by omega : j.val + 1 < K - 1)] at this; omega
        ext z
        simp only [Set.mem_inter_iff]
        constructor
        · rintro ⟨hzi, hzj⟩
          have hz12 := earCut_edge_inter_tri P hK hD hno (j := ι j)
            (by dsimp [ι]; omega) (by dsimp [ι]; omega) z hzj (hchord_tri z hzi)
          rcases hz12 with rfl | rfl
          · have hj0 : j.val = 0 := by
              by_contra hne0
              have hmem0 : P.v 1 ∈ closedSeg (P.v 0) (P.v 1) :=
                ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
              have hinter := P.hinter 0 (ι j)
                (fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega)
              have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
              rw [h01] at hinter
              have hsub := Set.mem_inter hmem0 hzj
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · have := congrArg Fin.val ha; rw [h1v] at this; dsimp [ι] at this; omega
              · have : ι j = 0 - 1 := by rw [hb]; abel
                have := congrArg Fin.val this; dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j = i + 1 := not_ne_iff.mp (mt hne1.mp (not_not.mpr hj0))
            rw [ite_eq_left hj1]
            have hj_eq0 : j = 0 := Fin.ext hj0
            rw [hj_eq0, hι_0]; rfl
          · have hj3 : j.val = K - 3 := by
              by_contra hne3
              have hmem2 : P.v (0 - 1) ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hinter := P.hinter (0 - 1) (ι j)
                (fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega)
              have hsub := Set.mem_inter hmem2 hzj
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [sub_add_cancel] at ha
                have := congrArg Fin.val ha; dsimp [ι] at this; omega
              · have := congrArg Fin.val hb
                rw [fin_add_one_val_of_lt (by dsimp [ι]; omega)] at this
                dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j ≠ i + 1 := hne1.mpr (by omega)
            have hi1 : i = j + 1 := not_ne_iff.mp (mt hne2.mp (not_not.mpr hj3))
            rw [ite_eq_right hj1, ite_eq_left hi1]; rfl
        · intro hz
          split_ifs at hz with h1 h2
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h1' : ι j = 1 := by
              rw [h1, fin_add_one_eq_zero (by omega : i.val + 1 = K - 1), hι_0]
            rw [h1']
            exact ⟨⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩,
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩⟩
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h2' : ι j + 1 = 0 - 1 := by rw [← hι_succ j hj, ← h2, hι_last i hi']
            exact ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩,
              by rw [← h2']; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩⟩
          · exact False.elim (Set.notMem_empty _ hz)
      · -- Both `i, j` have `.val = K - 2`, contradicting `i ≠ j`!
        exact False.elim (hij (Fin.ext (by omega))))

/-- Helper: `P.v m ≠ P.v 0` and `baryB, baryC > 0` at `P.v m` when `2 ≤ m ≤ K - 2` and
`P.v m ∈ T`. -/
lemma diag_bary_pos {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m)) :
    0 < baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) ∧
    0 < baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) := by
  have hDne : det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) ≠ 0 := ne_of_gt hD
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  have hm_ne0 : m ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hm_ne1 : m ≠ 1 := fun h ↦ by have := congrArg Fin.val h; rw [h1v] at this; omega
  have hm_nem1 : m ≠ 0 - 1 := fun h ↦ by have := congrArg Fin.val h; rw [hm1v] at this; omega
  have hm_in : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
    ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
  have hB : 0 < baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) := by
    refine lt_of_le_of_ne hm_tri.2.1 fun h0 ↦ ?_
    have hmem := mem_closedSeg_of_baryB_zero hDne hm_tri h0.symm
    have hinter := P.hinter (0 - 1) m hm_nem1.symm
    rw [sub_add_cancel] at hinter
    have hsub := Set.mem_inter hmem hm_in
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · exact hm_ne0 h1
    · rw [Set.mem_singleton_iff] at hsub; exact hm_nem1 (P.injective_v hsub)
    · exact Set.notMem_empty _ hsub
  have hC : 0 < baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) := by
    refine lt_of_le_of_ne hm_tri.2.2 fun h0 ↦ ?_
    have hmem := mem_closedSeg_of_baryC_zero hDne hm_tri h0.symm
    have hinter := P.hinter 0 m hm_ne0.symm
    have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
    rw [h01] at hinter
    have hsub := Set.mem_inter hmem hm_in
    rw [hinter] at hsub
    split_ifs at hsub with h1 h2
    · exact hm_ne1 h1
    · exact hm_nem1 (by rw [h2]; abel)
    · exact Set.notMem_empty _ hsub
  exact ⟨hB, hC⟩

/-- Construct the left sub-polygon `P₁ = (P.v 0, P.v 1, ..., P.v m)` of size `m + 1`. -/
def splitLeft {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m)) :
    @SimplePoly (m.val + 1) ⟨by omega⟩ :=
  letI : NeZero (m.val + 1) := ⟨by omega⟩
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  let ι : Fin (m.val + 1) → Fin K := fun i ↦ ⟨i.val, by omega⟩
  have hι_inj : Function.Injective ι := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [ι] at this; omega)
  have hι_0 : ι 0 = 0 := Fin.ext rfl
  have hι_last : ∀ i : Fin (m.val + 1), i.val = m.val → ι i = m := fun i hi ↦
    Fin.ext (by dsimp [ι]; omega)
  have hι_succ : ∀ i : Fin (m.val + 1), i.val < m.val → ι (i + 1) = ι i + 1 := fun i hi ↦
    Fin.ext (by
      dsimp [ι]
      rw [fin_add_one_val_of_lt (by omega : i.val + 1 < m.val + 1),
          fin_add_one_val_of_lt (by dsimp [ι]; omega)])
  have hι_wrap : ∀ i : Fin (m.val + 1), i.val = m.val → ι (i + 1) = 0 := fun i hi ↦ by
    rw [fin_add_one_eq_zero (by omega : i.val + 1 = m.val + 1), hι_0]
  have hdiag := closedSeg_diag_disjoint_of_max_baryA P hK hD hm2 hmhi hm_tri hm_max
  ofInjectiveAndInter (by omega) (fun i ↦ P.v (ι i)) (P.injective_v.comp hι_inj)
    (fun i j hij ↦ by
      by_cases hi : i.val < m.val <;> by_cases hj : j.val < m.val
      · rw [hι_succ i hi, hι_succ j hj, P.hinter (ι i) (ι j) (fun h ↦ hij (hι_inj h))]
        have h1 : (ι j = ι i + 1) ↔ (j = i + 1) := by rw [← hι_succ i hi]; exact hι_inj.eq_iff
        have h2 : (ι i = ι j + 1) ↔ (i = j + 1) := by rw [← hι_succ j hj]; exact hι_inj.eq_iff
        simp only [h1, h2]
      · -- `i` non-diagonal, `j` diagonal (`j.val = m.val`):
        have hj' : j.val = m.val := by omega
        rw [hι_succ i hi, hι_last j hj', hι_wrap j hj']
        have hne1 : j ≠ i + 1 ↔ i.val + 1 ≠ m.val := by
          constructor
          · intro h heq; apply h; apply Fin.ext
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < m.val + 1)]; omega
          · intro h heq; apply h
            have := congrArg Fin.val heq
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < m.val + 1)] at this; omega
        have hne2 : i ≠ j + 1 ↔ i.val ≠ 0 := by
          rw [fin_add_one_eq_zero (by omega : j.val + 1 = m.val + 1)]
          exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩
        ext z; simp only [Set.mem_inter_iff]; constructor
        · rintro ⟨hzi, hzj⟩
          rw [closedSeg_comm] at hzj
          rcases hdiag (ι i) z hzj hzi with rfl | rfl
          · have hi0 : i.val = 0 := by
              by_contra hne0
              have h0in : P.v 0 ∈ closedSeg (P.v 0) (P.v 1) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hinter := P.hinter 0 (ι i) fun h ↦ by
                have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp [ι] at this; omega
              have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
              rw [h01] at hinter
              have hsub := Set.mem_inter h0in hzi
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [Set.mem_singleton_iff] at hsub
                have := congrArg Fin.val (P.injective_v hsub)
                rw [Fin.val_zero] at this; dsimp [ι] at this; omega
              · have := congrArg Fin.val hb
                rw [Fin.val_zero, fin_add_one_val_of_lt (by dsimp [ι]; omega)] at this
                dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j ≠ i + 1 := hne1.mpr (by omega)
            have hi1 : i = j + 1 := not_ne_iff.mp (mt hne2.mp (not_not.mpr hi0))
            rw [ite_eq_right hj1, ite_eq_left hi1]
            have : i = 0 := Fin.ext hi0
            rw [this, hι_0]; rfl
          · have hi_m1 : i.val + 1 = m.val := by
              by_contra hne
              have hmin : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hinter := P.hinter m (ι i) fun h ↦ by
                have := congrArg Fin.val h; dsimp [ι] at this; omega
              have hsub := Set.mem_inter hmin hzi
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · have := congrArg Fin.val ha
                rw [fin_add_one_val_of_lt (by omega)] at this; dsimp [ι] at this; omega
              · have := congrArg Fin.val hb
                rw [fin_add_one_val_of_lt (by dsimp [ι]; omega)] at this; dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j = i + 1 := not_ne_iff.mp (mt hne1.mp (not_not.mpr hi_m1))
            rw [ite_eq_left hj1]; rfl
        · intro hz; split_ifs at hz with h1 h2
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h1' : ι i + 1 = m := by rw [← hι_succ i hi, ← h1, hι_last j hj']
            exact ⟨by rw [← h1']; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩,
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩⟩
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h2' : ι i = 0 := by
              rw [h2, fin_add_one_eq_zero (by omega : j.val + 1 = m.val + 1), hι_0]
            rw [h2']
            exact ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩,
              ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩⟩
          · exact False.elim (Set.notMem_empty _ hz)
      · -- `i` diagonal (`i.val = m.val`), `j` non-diagonal:
        have hi' : i.val = m.val := by omega
        rw [hι_last i hi', hι_wrap i hi', hι_succ j hj]
        have hne1 : j ≠ i + 1 ↔ j.val ≠ 0 := by
          rw [fin_add_one_eq_zero (by omega : i.val + 1 = m.val + 1)]
          exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩
        have hne2 : i ≠ j + 1 ↔ j.val + 1 ≠ m.val := by
          constructor
          · intro h heq; apply h; apply Fin.ext
            rw [fin_add_one_val_of_lt (by omega : j.val + 1 < m.val + 1)]; omega
          · intro h heq; apply h
            have := congrArg Fin.val heq
            rw [fin_add_one_val_of_lt (by omega : j.val + 1 < m.val + 1)] at this; omega
        ext z; simp only [Set.mem_inter_iff]; constructor
        · rintro ⟨hzi, hzj⟩
          rw [closedSeg_comm] at hzi
          rcases hdiag (ι j) z hzi hzj with rfl | rfl
          · have hj0 : j.val = 0 := by
              by_contra hne0
              have h0in : P.v 0 ∈ closedSeg (P.v 0) (P.v 1) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hinter := P.hinter 0 (ι j) fun h ↦ by
                have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp [ι] at this; omega
              have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
              rw [h01] at hinter
              have hsub := Set.mem_inter h0in hzj
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [Set.mem_singleton_iff] at hsub
                have := congrArg Fin.val (P.injective_v hsub)
                rw [Fin.val_zero] at this; dsimp [ι] at this; omega
              · have := congrArg Fin.val hb
                rw [Fin.val_zero, fin_add_one_val_of_lt (by dsimp [ι]; omega)] at this
                dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j = i + 1 := not_ne_iff.mp (mt hne1.mp (not_not.mpr hj0))
            rw [ite_eq_left hj1]
            have : j = 0 := Fin.ext hj0
            rw [this, hι_0]; rfl
          · have hj_m1 : j.val + 1 = m.val := by
              by_contra hne
              have hmin : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hinter := P.hinter m (ι j) fun h ↦ by
                have := congrArg Fin.val h; dsimp [ι] at this; omega
              have hsub := Set.mem_inter hmin hzj
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · have := congrArg Fin.val ha
                rw [fin_add_one_val_of_lt (by omega)] at this; dsimp [ι] at this; omega
              · have := congrArg Fin.val hb
                rw [fin_add_one_val_of_lt (by dsimp [ι]; omega)] at this; dsimp [ι] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j ≠ i + 1 := hne1.mpr (by omega)
            have hi1 : i = j + 1 := not_ne_iff.mp (mt hne2.mp (not_not.mpr hj_m1))
            rw [ite_eq_right hj1, ite_eq_left hi1]; rfl
        · intro hz; split_ifs at hz with h1 h2
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h1' : ι j = 0 := by
              rw [h1, fin_add_one_eq_zero (by omega : i.val + 1 = m.val + 1), hι_0]
            rw [h1']
            exact ⟨⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩,
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩⟩
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h2' : ι j + 1 = m := by rw [← hι_succ j hj, ← h2, hι_last i hi']
            exact ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩,
              by rw [← h2']; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩⟩
          · exact False.elim (Set.notMem_empty _ hz)
      · exact False.elim (hij (Fin.ext (by omega))))

/-- Construct the right sub-polygon `P₂ = (P.v 0, P.v m, P.v (m+1), ..., P.v (K-1))`
of size `K - m + 1`. -/
def splitRight {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m)) :
    @SimplePoly (K - m.val + 1) ⟨by omega⟩ :=
  letI : NeZero (K - m.val + 1) := ⟨by omega⟩
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  let κ : Fin (K - m.val + 1) → Fin K := fun i ↦
    if h : i.val = 0 then 0 else ⟨m.val + i.val - 1, by omega⟩
  have hκ_inj : Function.Injective κ := fun a b h ↦ by
    dsimp [κ] at h
    split_ifs at h with ha hb hb
    · exact Fin.ext (by omega)
    · have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp at this; omega
    · have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
  have hκ_0 : κ 0 = 0 := by simp [κ]
  have hκ_1 : κ 1 = m := by
    have h1' := fin_one_val (K := K - m.val + 1) (by omega)
    have h1ne : (1 : Fin (K - m.val + 1)).val ≠ 0 := by omega
    change (if (1 : Fin (K - m.val + 1)).val = 0 then (0 : Fin K)
      else ⟨m.val + (1 : Fin (K - m.val + 1)).val - 1, _⟩) = m
    rw [ite_eq_right h1ne]; exact Fin.ext (by dsimp only; omega)
  have hκ_last : ∀ i : Fin (K - m.val + 1), i.val = K - m.val → κ i = 0 - 1 := fun i hi ↦ by
    dsimp [κ]; rw [ite_eq_right (by omega)]; exact Fin.ext (by dsimp; omega)
  have hκ_succ : ∀ i : Fin (K - m.val + 1), 0 < i.val → κ (i + 1) = κ i + 1 := fun i hi ↦ by
    by_cases hlast : i.val = K - m.val
    · rw [fin_add_one_eq_zero (by omega : i.val + 1 = K - m.val + 1), hκ_0, hκ_last i hlast,
        sub_add_cancel]
    · have hi1 : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
      dsimp [κ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      apply Fin.ext
      have h1 : ((⟨m.val + i.val - 1, by omega⟩ : Fin K) + 1).val = m.val + i.val := by
        rw [fin_add_one_val_of_lt (by dsimp only; omega)]; dsimp only; omega
      rw [h1]; dsimp only; omega
  have hdiag := closedSeg_diag_disjoint_of_max_baryA P hK hD hm2 hmhi hm_tri hm_max
  ofInjectiveAndInter (by omega) (fun i ↦ P.v (κ i)) (P.injective_v.comp hκ_inj)
    (fun i j hij ↦ by
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact False.elim (hij (Fin.ext (by omega)))
      · -- `i = 0` (diagonal `[P.v 0, P.v m]`), `j` non-diagonal (`0 < j.val`):
        have hi0 : i = 0 := Fin.ext hi
        rw [hi0, zero_add, hκ_0, hκ_1, hκ_succ j (by omega)]
        have hne1 : j ≠ 1 ↔ j.val ≠ 1 := by
          have h1' := fin_one_val (K := K - m.val + 1) (by omega)
          exact ⟨fun h h1 ↦ h (Fin.ext (by rw [h1, h1'])),
                 fun h h1 ↦ h (by have := congrArg Fin.val h1; rw [h1'] at this; exact this)⟩
        have hne2 : (0 : Fin (K - m.val + 1)) ≠ j + 1 ↔ j.val ≠ K - m.val := by
          constructor
          · intro h heq; apply h; exact (fin_add_one_eq_zero (by omega)).symm
          · intro h heq; apply h
            by_contra hne
            have := congrArg Fin.val heq
            rw [Fin.val_zero, fin_add_one_val_of_lt (by omega)] at this; omega
        ext z; simp only [Set.mem_inter_iff]; constructor
        · rintro ⟨hzi, hzj⟩
          rcases hdiag (κ j) z hzi hzj with rfl | rfl
          · have hj_last : j.val = K - m.val := by
              by_contra hne
              have h0in : P.v 0 ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) := by
                rw [sub_add_cancel]; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
              have hne_m1 : (0 : Fin K) - 1 ≠ κ j := fun h ↦ by
                have := congrArg Fin.val h; rw [hm1v] at this
                dsimp [κ] at this; rw [ite_eq_right (by omega)] at this; dsimp at this; omega
              have hinter := P.hinter (0 - 1) (κ j) hne_m1
              have hsub := Set.mem_inter h0in hzj
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [sub_add_cancel] at ha
                have := congrArg Fin.val ha; rw [Fin.val_zero] at this
                dsimp [κ] at this; rw [ite_eq_right (by omega)] at this; dsimp at this; omega
              · rw [Set.mem_singleton_iff] at hsub
                have := congrArg Fin.val (P.injective_v hsub)
                rw [Fin.val_zero, hm1v] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j ≠ 1 := hne1.mpr (by omega)
            have hi1 : (0 : Fin (K - m.val + 1)) = j + 1 :=
              not_ne_iff.mp (mt hne2.mp (not_not.mpr hj_last))
            rw [ite_eq_right hj1, ite_eq_left hi1]; rfl
          · have hj_1 : j.val = 1 := by
              by_contra hne
              have hmin : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hne_m : m ≠ κ j := fun h ↦ by
                have := congrArg Fin.val h
                dsimp [κ] at this; rw [ite_eq_right (by omega)] at this; dsimp at this; omega
              have hinter := P.hinter m (κ j) hne_m
              have hsub := Set.mem_inter hmin hzj
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [Set.mem_singleton_iff] at hsub
                exact hne_m (P.injective_v hsub)
              · have := congrArg Fin.val hb
                dsimp [κ] at this; rw [ite_eq_right (by omega)] at this
                by_cases hkl : j.val = K - m.val
                · have hwrap : (⟨m.val + j.val - 1, by omega⟩ : Fin K) + 1 = 0 :=
                    fin_add_one_eq_zero (by dsimp; omega)
                  rw [hwrap, Fin.val_zero] at this; omega
                · rw [fin_add_one_val_of_lt (by dsimp; omega)] at this; dsimp at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : j = 1 := not_ne_iff.mp (mt hne1.mp (not_not.mpr hj_1))
            rw [ite_eq_left hj1, hj1, hκ_1]; rfl
        · intro hz; split_ifs at hz with h1 h2
          · rw [Set.mem_singleton_iff] at hz; subst hz
            rw [h1, hκ_1]
            exact ⟨⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩,
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩⟩
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h2' : κ j + 1 = 0 := by rw [← hκ_succ j (by omega), ← h2, hκ_0]
            exact ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩,
              by rw [h2']; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩⟩
          · exact False.elim (Set.notMem_empty _ hz)
      · -- `i` non-diagonal (`0 < i.val`), `j = 0` (diagonal `[P.v 0, P.v m]`):
        have hj0 : j = 0 := Fin.ext hj
        rw [hj0, zero_add, hκ_0, hκ_1, hκ_succ i (by omega)]
        have hne1 : (0 : Fin (K - m.val + 1)) ≠ i + 1 ↔ i.val ≠ K - m.val := by
          constructor
          · intro h heq; apply h; exact (fin_add_one_eq_zero (by omega)).symm
          · intro h heq; apply h
            by_contra hne
            have := congrArg Fin.val heq
            rw [Fin.val_zero, fin_add_one_val_of_lt (by omega)] at this; omega
        have hne2 : i ≠ 1 ↔ i.val ≠ 1 := by
          have h1' := fin_one_val (K := K - m.val + 1) (by omega)
          exact ⟨fun h h1 ↦ h (Fin.ext (by rw [h1, h1'])),
                 fun h h1 ↦ h (by have := congrArg Fin.val h1; rw [h1'] at this; exact this)⟩
        ext z; simp only [Set.mem_inter_iff]; constructor
        · rintro ⟨hzi, hzj⟩
          rcases hdiag (κ i) z hzj hzi with rfl | rfl
          · have hi_last : i.val = K - m.val := by
              by_contra hne
              have h0in : P.v 0 ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) := by
                rw [sub_add_cancel]; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
              have hne_m1 : (0 : Fin K) - 1 ≠ κ i := fun h ↦ by
                have := congrArg Fin.val h; rw [hm1v] at this
                dsimp [κ] at this; rw [ite_eq_right (by omega)] at this; dsimp at this; omega
              have hinter := P.hinter (0 - 1) (κ i) hne_m1
              have hsub := Set.mem_inter h0in hzi
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [sub_add_cancel] at ha
                have := congrArg Fin.val ha; rw [Fin.val_zero] at this
                dsimp [κ] at this; rw [ite_eq_right (by omega)] at this; dsimp at this; omega
              · rw [Set.mem_singleton_iff] at hsub
                have := congrArg Fin.val (P.injective_v hsub)
                rw [Fin.val_zero, hm1v] at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : (0 : Fin (K - m.val + 1)) = i + 1 :=
              not_ne_iff.mp (mt hne1.mp (not_not.mpr hi_last))
            rw [ite_eq_left hj1]; rfl
          · have hi_1 : i.val = 1 := by
              by_contra hne
              have hmin : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
                ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
              have hne_m : m ≠ κ i := fun h ↦ by
                have := congrArg Fin.val h
                dsimp [κ] at this; rw [ite_eq_right (by omega)] at this; dsimp at this; omega
              have hinter := P.hinter m (κ i) hne_m
              have hsub := Set.mem_inter hmin hzi
              rw [hinter] at hsub
              split_ifs at hsub with ha hb
              · rw [Set.mem_singleton_iff] at hsub
                exact hne_m (P.injective_v hsub)
              · have := congrArg Fin.val hb
                dsimp [κ] at this; rw [ite_eq_right (by omega)] at this
                by_cases hkl : i.val = K - m.val
                · have hwrap : (⟨m.val + i.val - 1, by omega⟩ : Fin K) + 1 = 0 :=
                    fin_add_one_eq_zero (by dsimp; omega)
                  rw [hwrap, Fin.val_zero] at this; omega
                · rw [fin_add_one_val_of_lt (by dsimp; omega)] at this; dsimp at this; omega
              · exact Set.notMem_empty _ hsub
            have hj1 : (0 : Fin (K - m.val + 1)) ≠ i + 1 := hne1.mpr (by omega)
            have hi1 : i = 1 := not_ne_iff.mp (mt hne2.mp (not_not.mpr hi_1))
            rw [ite_eq_right hj1, ite_eq_left hi1, hi1, hκ_1]; rfl
        · intro hz; split_ifs at hz with h1 h2
          · rw [Set.mem_singleton_iff] at hz; subst hz
            have h1' : κ i + 1 = 0 := by rw [← hκ_succ i (by omega), ← h1, hκ_0]
            exact ⟨by rw [h1']; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩,
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩⟩
          · rw [Set.mem_singleton_iff] at hz; subst hz
            rw [h2, hκ_1]
            exact ⟨⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩,
              ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩⟩
          · exact False.elim (Set.notMem_empty _ hz)
      · -- Both non-diagonal (`0 < i.val`, `0 < j.val`):
        rw [hκ_succ i (by omega), hκ_succ j (by omega),
          P.hinter (κ i) (κ j) (fun h ↦ hij (hκ_inj h))]
        have h1 : (κ j = κ i + 1) ↔ (j = i + 1) := by
          rw [← hκ_succ i (by omega)]; exact hκ_inj.eq_iff
        have h2 : (κ i = κ j + 1) ↔ (i = j + 1) := by
          rw [← hκ_succ j (by omega)]; exact hκ_inj.eq_iff
        simp only [h1, h2])


lemma rev_add_one (P : SimplePoly K) (i : Fin K) : (i + 1).rev = i.rev - 1 := by
  have hK := P.hK
  apply Fin.ext
  by_cases ha : i.val + 1 < K
  · rw [Fin.val_rev, fin_add_one_val_of_lt ha,
      fin_sub_one_val_of_pos (by rw [Fin.val_rev]; omega), Fin.val_rev]
    omega
  · have ha' : i.val + 1 = K := by omega
    rw [fin_add_one_eq_zero ha']
    have hirev : i.rev = 0 := Fin.ext (by rw [Fin.val_rev, Fin.val_zero]; omega)
    rw [hirev, fin_zero_sub_one_val (K := K) (by omega), Fin.val_rev, Fin.val_zero]

lemma rev_sub_one (P : SimplePoly K) (i : Fin K) : (i - 1).rev = i.rev + 1 := by
  have h := P.rev_add_one (i - 1)
  rw [sub_add_cancel] at h
  calc
    (i - 1).rev = (i - 1).rev - 1 + 1 := by abel
    _ = i.rev + 1 := (congrArg (fun x : Fin K => x + 1) h).symm

lemma edge_reverse (P : SimplePoly K) (i : Fin K) :
    P.reverse.edge i = -P.edge (i.rev - 1) := by
  simp only [reverse, edge, P.rev_add_one, sub_add_cancel, neg_sub]

lemma det2_reverse_at_rev (P : SimplePoly K) (i : Fin K) :
    det2 (P.reverse.edge (i.rev - 1)) (P.reverse.edge i.rev) =
      -det2 (P.edge (i - 1)) (P.edge i) := by
  rw [P.edge_reverse, P.edge_reverse, P.rev_sub_one, Fin.rev_rev, add_sub_cancel_right,
    det2_neg_left, det2_neg_right, neg_neg, det2_swap]

lemma lexMin_reverse (P : SimplePoly K) {i : Fin K}
    (hmin : ∀ j, lexLe (P.v i) (P.v j)) :
    ∀ j, lexLe (P.reverse.v i.rev) (P.reverse.v j) := by
  intro j
  simpa only [reverse, Fin.rev_rev] using hmin j.rev

end SimplePoly

end Rwd
