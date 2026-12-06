/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.ConeComplementSingleton

/-!
# General Multi-Gap Cone-Complement Core Bound (`L₀ ≥ 1`) on `StepList.treatProb`

Generalizes `ConeComplementSingleton.treatProb_le_coneComplement_singleton` from singleton gaps
(`L₀ = 1`) to arbitrary multi-step gaps `1 ≤ L ≤ L₀` (`L₀ ≥ 1`):

If every dust step `a ∉ H` has `0 < -(s.steps a).2 ≤ y_max` with `(L₀ : ℝ) * y_max ≤ y₀` (and
`|(s.steps a).1| ≤ α * (-(s.steps a).2)`), then every interior gap of length `1 ≤ L ≤ L₀` has
total vertical drop `≤ L * y_max ≤ y₀` and therefore qualifies as a `goodLinearGap`.

Combining `ConeComplementCore.treatProb_le_fewGaps_add_pow`, `ConeComplementSingleton.subsetToComp`,
and `ConeGapComposition.card_weakComp_smallGaps_le` at general `L₀ ≥ 1` yields, unconditionally on
`StepList.treatProb`:
$$s.\mathrm{treatProb}
  \le (n + 1)(n + 2) \exp\!\left(-\frac{\delta^2 (m + 1) \rho(L_0)}{2}\right)
    + \left(1 - \frac{2(|B| - 2k)(|C| - 2k)}{m(m - 1)}\right)^k,$$
where `p = (m + 1) / (n + 1)` and `ρ(L₀) = ∑ ℓ ∈ Icc 1 L₀, p * (1 - p) ^ ℓ
= (1 - p) * (1 - (1 - p) ^ L₀)`.
-/

@[expose] public section

namespace Rwd

namespace ConeComplementMultiGap

open StepList ConeGapComposition ConeComplementCore ConeComplementSingleton

/-- Sum of `-(s.steps (π u)).2` over `u ∈ [a, b)` equals `-(s.waypoint π b - s.waypoint π a).2`. -/
private lemma neg_waypoint_sub_snd_le_mul {n : ℕ} (s : StepList n) (π : Equiv.Perm (Fin n))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) {y_max : ℝ}
    (hstep : ∀ u : ℕ, a ≤ u → ∀ hu : u < b,
      -(s.steps (π ⟨u, by omega⟩)).2 ≤ y_max) :
    -(s.waypoint π b - s.waypoint π a).2 ≤ ((b - a : ℕ) : ℝ) * y_max := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega) (fun u hu1 hu2 => hstep u hu1 (by omega))
    have hlast : -(s.steps (π ⟨a + d, by omega⟩)).2 ≤ y_max :=
      hstep (a + d) (by omega) (by omega)
    have hws := s.waypoint_succ_sub π ⟨a + d, by omega⟩
    have hsplit : s.waypoint π (a + (d + 1)) - s.waypoint π a =
        (s.waypoint π (a + d + 1) - s.waypoint π (a + d)) +
          (s.waypoint π (a + d) - s.waypoint π a) := by
      have h1 : a + (d + 1) = a + d + 1 := by omega
      rw [h1]; abel
    rw [hsplit, Prod.snd_add, hws]
    push_cast
    linarith

/-- Closed-form geometric sum:
`∑ ℓ ∈ Finset.Icc 1 L₀, p * (1 - p) ^ ℓ = (1 - p) * (1 - (1 - p) ^ L₀)`. -/
lemma sum_Icc_geom_eq (p : ℝ) (L₀ : ℕ) :
    (∑ ℓ ∈ Finset.Icc 1 L₀, p * (1 - p) ^ ℓ) = (1 - p) * (1 - (1 - p) ^ L₀) := by
  induction L₀ with
  | zero => simp
  | succ L₀ ih =>
    have hIcc : Finset.Icc 1 (L₀ + 1) = insert (L₀ + 1) (Finset.Icc 1 L₀) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L₀ + 1 ∉ Finset.Icc 1 L₀ := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    ring

/-- **General Multi-Gap Cone-Complement Core Bound (`L₀ ≥ 1`) on `StepList.treatProb`**:
For any `s : StepList n`, core `H ⊆ Fin n` of size `m ≥ 4`, `N = n - m ≥ 1`, disjoint flanking
sets `B, C ⊆ H`, and narrow-cone dust `Hᶜ` where every `a ∉ H` satisfies
`0 < -(s.steps a).2 ≤ y_max` with `(L₀ : ℝ) * y_max ≤ y₀`: for any `L₀ ≥ 1`, `k` with
`2 * k ≤ min B.card C.card`, and `δ ≥ 0` with
`2 * k + 2 ≤ (1 - δ) * (m + 1) * ((1 - p) * (1 - (1 - p) ^ L₀))` (`p = (m + 1) / (n + 1)`):
$$s.\mathrm{treatProb}
  \le (n + 1)(n + 2) \exp\!\left(-\frac{\delta^2 (m + 1) \rho(L_0)}{2}\right)
    + \left(1 - \frac{2(|B| - 2k)(|C| - 2k)}{m(m - 1)}\right)^k.$$ -/
theorem treatProb_le_coneComplement_multiGap {n m L₀ : ℕ} (hm4 : 4 ≤ m) (hmn : m < n)
    (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (B C : Finset (Fin n)) (hBH : B ⊆ H) (hCH : C ⊆ H) (hBC : Disjoint B C)
    {α y₀ y_max : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀) (hymax_nonneg : 0 ≤ y_max)
    (hL₀_ymax : (L₀ : ℝ) * y_max ≤ y₀)
    (hB : ∀ b ∈ B, y₀ ≤ (s.steps b).2 ∧ α * (s.steps b).2 < (s.steps b).1)
    (hC : ∀ c ∈ C, y₀ ≤ (s.steps c).2 ∧ (s.steps c).1 < -α * (s.steps c).2)
    (hcone : ∀ a : Fin n, a ∉ H →
      0 < -(s.steps a).2 ∧ -(s.steps a).2 ≤ y_max ∧ |(s.steps a).1| ≤ α * (-(s.steps a).2))
    (k : ℕ) (hkB : 2 * k ≤ B.card) (hkC : 2 * k ≤ C.card)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hthresh : (2 * k + 2 : ℝ) ≤
      (1 - δ) * ((m + 1 : ℕ) : ℝ) *
        ((1 - ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (1 - (1 - ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ L₀))) :
    let p : ℝ := ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    let ρ : ℝ := (1 - p) * (1 - (1 - p) ^ L₀)
    s.treatProb ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          Real.exp (-(δ ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2) +
        (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ^ k := by
  intro p ρ
  have hcone_y₀ : ∀ a : Fin n, a ∉ H →
      (s.steps a).2 < 0 ∧ |(s.steps a).1| ≤ α * (-(s.steps a).2) :=
    fun a ha => ⟨by linarith [(hcone a ha).1], (hcone a ha).2.2⟩
  have : NeZero m := ⟨by omega⟩
  have hmain := treatProb_le_coneComplement s H B C hH hm4 hBH hCH hBC hkB hkC hα.le hy₀ hB
    (fun c hc => ⟨(hC c hc).1, by linarith [(hC c hc).2]⟩) hcone_y₀
  refine hmain.trans (add_le_add ?_ le_rfl)
  let N : ℕ := n - m
  have hN : 1 ≤ N := by omega
  have hn_eq : N + (m + 1) = n + 1 := by omega
  let BadP : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard m).filter fun P =>
      ∃ hP : P.card = m,
        (Finset.univ.filter fun r : Fin (m + 1) =>
          1 ≤ (subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hP r).val ∧
          (subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hP r).val ≤ L₀).card ≤
          2 * k + 2
  have hbad_perm_sub :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (goodLinearGaps s H hH y₀ π).card < 2 * k + 1) ⊆
        BadP.biUnion (fun P =>
          Finset.univ.filter fun π : Equiv.Perm (Fin n) => corePositions H π = P) := by
    intro π hπ
    have hlt : (goodLinearGaps s H hH y₀ π).card < 2 * k + 1 := (Finset.mem_filter.mp hπ).2
    let P := corePositions H π
    have hP : P.card = m := card_corePositions H hH π
    refine Finset.mem_biUnion.mpr ⟨P, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hP⟩, hP, ?_⟩
    let S1 : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun r : Fin (m + 1) =>
        1 ≤ (subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hP r).val ∧
        (subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hP r).val ≤ L₀
    let S1_int : Finset (Fin (m + 1)) := S1.filter fun r => r.val ≠ 0 ∧ r.val ≠ m
    have hS1_diff : S1.card ≤ S1_int.card + 2 := by
      have hsub : S1 \ S1_int ⊆ {⟨0, by omega⟩, ⟨m, by omega⟩} := by
        intro r hr
        have hnot := (Finset.mem_sdiff.mp hr).2
        have hmem := (Finset.mem_sdiff.mp hr).1
        simp only [S1_int, Finset.mem_filter, hmem, true_and, not_and_or, not_not] at hnot
        rcases hnot with h0 | hm'
        · exact Finset.mem_insert_self _ _ |> fun h => by
            convert h using 1; exact Fin.ext h0
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hm'))
      have h2 : (S1 \ S1_int).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      have hcard_le : S1_int.card ≤ S1.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hpart : S1_int.card + (S1 \ S1_int).card = S1.card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        change S1_int.card + (S1.card - S1_int.card) = S1.card
        omega
      omega
    have hint_le : S1_int.card ≤ (goodLinearGaps s H hH y₀ π).card := by
      refine Finset.card_le_card_of_injOn
        (fun r : Fin (m + 1) => ⟨r.val - 1, by have := r.isLt; omega⟩) ?_ ?_
      · intro r hr
        have hr_mem := Finset.mem_coe.mp hr
        have hrS1 := (Finset.mem_filter.mp hr_mem).1
        have hr0 : r.val ≠ 0 := (Finset.mem_filter.mp hr_mem).2.1
        have hrm : r.val ≠ m := (Finset.mem_filter.mp hr_mem).2.2
        have hLrange := (Finset.mem_filter.mp hrS1).2
        rw [subsetToComp_mid (by omega) (by omega) P hP hr0 hrm] at hLrange
        have hj_lt : (r.val - 1) + 1 < m := by have := r.isLt; omega
        have hcast1 : (⟨r.val - 1 + 1, hj_lt⟩ : Fin m) = ⟨r.val, by omega⟩ := by
          ext; change r.val - 1 + 1 = r.val; omega
        have hlt_ord : (P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val <
            (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val :=
          (P.orderIsoOfFin hP).strictMono (Fin.mk_lt_mk.mpr (by omega))
        refine Finset.mem_coe.mpr ((mem_goodLinearGaps_iff s H hH y₀ π _).mpr ⟨hj_lt, ?_, ?_⟩)
        · change (corePos H hH π ⟨r.val - 1, by omega⟩).val + 1 <
            (corePos H hH π ⟨r.val - 1 + 1, hj_lt⟩).val
          rw [hcast1]
          change (P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val + 1 <
            (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val
          omega
        · change -(s.waypoint π (corePos H hH π ⟨r.val - 1 + 1, hj_lt⟩).val -
            s.waypoint π ((corePos H hH π ⟨r.val - 1, by omega⟩).val + 1)).2 ≤ y₀
          rw [hcast1]
          let a : ℕ := (corePos H hH π ⟨r.val - 1, by omega⟩).val + 1
          let b : ℕ := (corePos H hH π ⟨r.val, by omega⟩).val
          have hab : a ≤ b := by
            change (P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val + 1 ≤
              (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val
            omega
          have hbn : b ≤ n := le_of_lt (corePos H hH π ⟨r.val, by omega⟩).isLt
          have hstep : ∀ u : ℕ, a ≤ u → ∀ hu : u < b,
              -(s.steps (π ⟨u, by omega⟩)).2 ≤ y_max := by
            intro u hu1 hu2
            have hu_notH : π ⟨u, by omega⟩ ∉ H :=
              notMem_H_between_corePos H hH π (j := ⟨r.val - 1, by omega⟩) hj_lt
                (by dsimp only [a] at hu1; dsimp only; omega)
                (by dsimp only [b] at hu2; rw [hcast1]; exact hu2)
            exact (hcone (π ⟨u, by omega⟩) hu_notH).2.1
          have hmul := neg_waypoint_sub_snd_le_mul s π hab hbn hstep
          have hba_le : b - a ≤ L₀ := by
            change (P.orderIsoOfFin hP ⟨r.val, by omega⟩).val.val -
              ((P.orderIsoOfFin hP ⟨r.val - 1, by omega⟩).val.val + 1) ≤ L₀
            omega
          have hba_R : ((b - a : ℕ) : ℝ) * y_max ≤ (L₀ : ℝ) * y_max :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hba_le) hymax_nonneg
          exact (hmul.trans hba_R).trans hL₀_ymax
      · intro r₁ hr₁ r₂ hr₂ hEq
        have hr1_0 : r₁.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2.1
        have hr2_0 : r₂.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2.1
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        exact Fin.ext (by omega)
    change S1.card ≤ 2 * k + 2
    omega
  have hcard_bad_perm :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card ≤
        BadP.card * (m.factorial * N.factorial) := by
    calc (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card
        ≤ (BadP.biUnion fun P =>
            Finset.univ.filter fun π : Equiv.Perm (Fin n) => corePositions H π = P).card :=
          Finset.card_le_card hbad_perm_sub
      _ ≤ ∑ P ∈ BadP,
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) => corePositions H π = P).card :=
          Finset.card_biUnion_le
      _ = ∑ _P ∈ BadP, (m.factorial * N.factorial) := by
          refine Finset.sum_congr rfl fun P hP => ?_
          have hPcard : P.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
          exact card_perm_corePositions_eq H P hH hPcard
      _ = BadP.card * (m.factorial * N.factorial) := by simp
  have hcomp_bound := card_weakComp_smallGaps_le (m := m + 1) (N := N) (L₀ := L₀) (by omega) hN hδ
  have hcast_n1 : (N + ((m + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
    have : (N + (m + 1) : ℕ) = n + 1 := hn_eq
    exact_mod_cast this
  have hρ_eq :
      (∑ ℓ ∈ Finset.Icc 1 L₀,
        (((m + 1 : ℕ) : ℝ) / (N + (m + 1 : ℕ) : ℝ)) *
          (1 - ((m + 1 : ℕ) : ℝ) / (N + (m + 1 : ℕ) : ℝ)) ^ ℓ) = ρ := by
    rw [hcast_n1]
    exact sum_Icc_geom_eq p L₀
  have hBadP_le_comp :
      BadP.card ≤
        (Finset.univ.filter fun L : Fin (m + 1) → Fin (N + 1) =>
          (∑ j : Fin (m + 1), (L j).val) = N ∧
          (((Finset.univ.filter fun j : Fin (m + 1) => 1 ≤ (L j).val ∧ (L j).val ≤ L₀).card : ℝ) ≤
            (1 - δ) * ((m + 1 : ℕ) : ℝ) * ρ)).card := by
    let fComp : Finset (Fin n) → (Fin (m + 1) → Fin (N + 1)) := fun P =>
      if h : P.card = m then subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P h
      else fun _ => ⟨0, by omega⟩
    refine Finset.card_le_card_of_injOn fComp ?_ ?_
    · intro P hP
      obtain ⟨_, hPcard, hPcnt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hP)
      have hfP : fComp P = subsetToComp (by omega : 1 ≤ m) (by omega : m ≤ n) P hPcard := by
        simp only [fComp, hPcard, ↓reduceDIte]
      rw [hfP]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        sum_subsetToComp (by omega) (by omega) P hPcard, ?_⟩)
      have hPcntR :
          ((Finset.univ.filter fun r : Fin (m + 1) =>
            1 ≤ (subsetToComp (by omega) (by omega) P hPcard r).val ∧
            (subsetToComp (by omega) (by omega) P hPcard r).val ≤ L₀).card : ℝ) ≤
              (2 * k + 2 : ℝ) := by exact_mod_cast hPcnt
      exact hPcntR.trans hthresh
    · intro P₁ hP₁ P₂ hP₂ hEq
      have hP₁c : P₁.card = m :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hP₁)).1).2
      have hP₂c : P₂.card = m :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hP₂)).1).2
      simp only [fComp, hP₁c, hP₂c, ↓reduceDIte] at hEq
      exact subsetToComp_injective (by omega) (by omega) hP₁c hP₂c hEq
  have hchoose_fact : (n.choose m : ℝ) * ((m.factorial * N.factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) := by
    have hN' : n.choose m * (m.factorial * (n - m).factorial) = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
      linarith
    exact_mod_cast hN'
  have hsub_choose : N + (m + 1) - 1 = n := by omega
  have hsub_m : m + 1 - 1 = m := by omega
  dsimp only at hcomp_bound
  rw [hρ_eq, hsub_choose, hsub_m, hcast_n1] at hcomp_bound
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hn_pos]
  calc ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          (goodLinearGaps s H hH y₀ π).card < 2 * k + 1).card : ℝ)
      ≤ (BadP.card : ℝ) * ((m.factorial * N.factorial : ℕ) : ℝ) := by exact_mod_cast hcard_bad_perm
    _ ≤ (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * ((n.choose m : ℕ) : ℝ) *
          Real.exp (-(δ ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2)) *
          ((m.factorial * N.factorial : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact (Nat.cast_le.mpr hBadP_le_comp).trans hcomp_bound
    _ = ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          Real.exp (-(δ ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2) *
          ((n.choose m : ℝ) * ((m.factorial * N.factorial : ℕ) : ℝ)) := by
        push_cast; ring
    _ = ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          Real.exp (-(δ ^ 2 * (((m + 1 : ℕ) : ℝ) * ρ)) / 2) *
          (n.factorial : ℝ) := by rw [hchoose_fact]

/-- **Constant-Density Lower Bound for Multi-Gap `ρ(L₀)`**:
If `0 < p ≤ 1 / 2` and `1 ≤ L₀ * p`, then `(1 - p) * (1 - (1 - p) ^ L₀) ≥ 1 / 4`. -/
lemma rho_multiGap_ge_quarter {p : ℝ} {L₀ : ℕ} (hp1 : p ≤ 1 / 2)
    (hLp : 1 ≤ (L₀ : ℝ) * p) :
    (1 / 4 : ℝ) ≤ (1 - p) * (1 - (1 - p) ^ L₀) := by
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have hle_exp : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p); linarith
  have hpow_le : (1 - p) ^ L₀ ≤ Real.exp (-1) := by
    calc (1 - p) ^ L₀ ≤ (Real.exp (-p)) ^ L₀ := pow_le_pow_left₀ h1p_nonneg hle_exp L₀
      _ = Real.exp ((L₀ : ℝ) * (-p)) := (Real.exp_natCast_mul L₀ (-p)).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hexp_le_half : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hfactor2 : (1 / 2 : ℝ) ≤ 1 - (1 - p) ^ L₀ := by linarith
  nlinarith

/-- **Explicit Closed-Form Multi-Gap Step 3 Bound on `StepList.treatProb`**:
When `2 * (m + 1) ≤ n + 1`, `n + 1 ≤ L₀ * (m + 1)`, `(L₀ : ℝ) * y_max ≤ y₀`, and
`16 * k + 16 ≤ m + 1`, setting `δ = 1 / 2` in `treatProb_le_coneComplement_multiGap` yields:
$$s.\mathrm{treatProb}
  \le (n + 1)(n + 2)\exp\!\left(-\frac{m + 1}{32}\right)
    + \left(1 - \frac{2(|B| - 2k)(|C| - 2k)}{m(m - 1)}\right)^k.$$ -/
theorem treatProb_le_coneComplement_multiGap_explicit {n m L₀ : ℕ} (hm4 : 4 ≤ m)
    (h2m : 2 * (m + 1) ≤ n + 1) (hL₀m : n + 1 ≤ L₀ * (m + 1))
    (s : StepList n) (H : Finset (Fin n)) (hH : H.card = m)
    (B C : Finset (Fin n)) (hBH : B ⊆ H) (hCH : C ⊆ H) (hBC : Disjoint B C)
    {α y₀ y_max : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀) (hymax_nonneg : 0 ≤ y_max)
    (hL₀_ymax : (L₀ : ℝ) * y_max ≤ y₀)
    (hB : ∀ b ∈ B, y₀ ≤ (s.steps b).2 ∧ α * (s.steps b).2 < (s.steps b).1)
    (hC : ∀ c ∈ C, y₀ ≤ (s.steps c).2 ∧ (s.steps c).1 < -α * (s.steps c).2)
    (hcone : ∀ a : Fin n, a ∉ H →
      0 < -(s.steps a).2 ∧ -(s.steps a).2 ≤ y_max ∧ |(s.steps a).1| ≤ α * (-(s.steps a).2))
    (k : ℕ) (hkB : 2 * k ≤ B.card) (hkC : 2 * k ≤ C.card)
    (hkm : 16 * k + 16 ≤ m + 1) :
    s.treatProb ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) / 32)) +
        (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ^ k := by
  let p : ℝ := ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  let ρ : ℝ := (1 - p) * (1 - (1 - p) ^ L₀)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp1 : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ hn1_pos (by norm_num)]
    have h2mR : 2 * ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h2m
    linarith
  have hLp : 1 ≤ (L₀ : ℝ) * p := by
    dsimp only [p]
    rw [← mul_div_assoc, one_le_div hn1_pos]
    exact_mod_cast hL₀m
  have hρ : (1 / 4 : ℝ) ≤ ρ := rho_multiGap_ge_quarter hp1 hLp
  have hthresh : (2 * k + 2 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((m + 1 : ℕ) : ℝ) * ρ := by
    have hkmR : 16 * (k : ℝ) + 16 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hkm
    nlinarith
  have hbase := treatProb_le_coneComplement_multiGap hm4 (by omega) s H hH B C hBH hCH hBC
    hα hy₀ hymax_nonneg hL₀_ymax hB hC hcone k hkB hkC (δ := 1 / 2) (by norm_num) hthresh
  refine hbase.trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hm1_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end ConeComplementMultiGap

end Rwd
