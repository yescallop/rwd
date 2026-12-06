/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module
public import Rwd.Umlaufsatz.EarCut

/-!
# Diagonal-Split Step and Discrete Hopf Umlaufsatz

This file constructs the two sub-polygons `splitLeft` (`m + 1` vertices) and `splitRight`
(`K - m + 1` vertices) along an internal diagonal `(P.v 0, P.v m)` maximizing `baryA`,
proves the XOR parity identity and open-chain exterior constancy, completes the strong induction
`turningSum_and_rightExt`, and establishes the discrete Hopf Umlaufsatz:
- `Rwd.SimplePoly.turningSum_eq_two_pi_of_lexMin_pos`
- `Rwd.SimplePoly.turningSum_eq_neg_two_pi_of_lexMin_neg`
- `Rwd.SimplePoly.turningSum_eq_pm_two_pi`
-/

@[expose] public section

namespace Rwd

open scoped BigOperators

namespace SimplePoly

/-! ### Section 1: Left and right diagonal-split sub-polygons -/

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
  have hm_ne0 : m ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hdiag := closedSeg_diag_disjoint_of_max_baryA P hK hD hm2 hmhi hm_tri hm_max
  { hK := by omega
    v := fun i ↦ P.v (ι i)
    hstep := fun i ↦ by
      by_cases hi : i.val < m.val
      · rw [hι_succ i hi]; exact P.hstep (ι i)
      · have hi' : i.val = m.val := by omega
        rw [hι_wrap i hi', hι_last i hi']; exact fun h ↦ hm_ne0 (P.injective_v h).symm
    hno_back := fun i c hc heq ↦ by
      by_cases hi1 : i.val + 1 < m.val
      · rw [hι_succ i (by omega), hι_succ (i + 1) (by
          rw [fin_add_one_val_of_lt (by omega : i.val + 1 < m.val + 1)]; omega),
          hι_succ i (by omega)] at heq
        exact P.hno_back (ι i) c hc heq
      · by_cases hi2 : i.val + 1 = m.val
        · -- Vertex `i + 1` is `m`, incoming `P.v (m - 1) → P.v m`, outgoing `P.v m → P.v 0`!
          have hi1_val : (i + 1).val = m.val := by
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < m.val + 1)]; omega
          rw [hι_wrap (i + 1) hi1_val, hι_last (i + 1) hi1_val] at heq
          have hsucc : ι i + 1 = m := by
            rw [← hι_succ i (by omega), hι_last (i + 1) hi1_val]
          by_cases hc1 : c ≤ 1
          · -- `P.v 0 ∈ closedSeg (P.v (ι i)) (P.v (ι i + 1))`:
            have hmem : P.v 0 ∈ closedSeg (P.v (ι i)) (P.v (ι i + 1)) := by
              rw [hsucc, closedSeg_comm]
              refine ⟨c, ⟨le_of_lt hc, hc1⟩, ?_⟩
              dsimp only; rw [← heq]; abel
            have h0in : P.v 0 ∈ closedSeg (P.v 0) (P.v 1) :=
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
            have hne0 : (0 : Fin K) ≠ ι i := fun h ↦ by
              have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp [ι] at this; omega
            have hinter := P.hinter 0 (ι i) hne0
            have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
            rw [h01] at hinter
            have hsub := Set.mem_inter h0in hmem
            rw [hinter] at hsub
            split_ifs at hsub with ha hb
            · rw [Set.mem_singleton_iff] at hsub
              have := congrArg Fin.val (P.injective_v hsub)
              rw [Fin.val_zero] at this; dsimp [ι] at this; omega
            · have : ι i + 1 = 0 := hb.symm
              rw [hsucc] at this; exact hm_ne0 this
            · exact Set.notMem_empty _ hsub
          · -- `P.v (ι i) ∈ closedSeg (P.v 0) (P.v m)`:
            have hmem : P.v (ι i) ∈ closedSeg (P.v 0) (P.v m) := by
              rw [closedSeg_comm]
              refine ⟨c⁻¹, ⟨le_of_lt (inv_pos.mpr hc),
                inv_le_one_of_one_le₀ (le_of_not_ge hc1)⟩, ?_⟩
              dsimp only
              rw [heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul, add_sub_cancel]
            have hmem2 : P.v (ι i) ∈ closedSeg (P.v (ι i)) (P.v (ι i + 1)) :=
              ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
            rcases hdiag (ι i) (P.v (ι i)) hmem hmem2 with h | h
            · have := congrArg Fin.val (P.injective_v h)
              rw [Fin.val_zero] at this; dsimp [ι] at this; omega
            · have := congrArg Fin.val (P.injective_v h); dsimp [ι] at this; omega
        · -- `i.val = m.val`: vertex `i + 1 = 0`, incoming `v m → v 0`, outgoing `v 0 → v 1`!
          have hi' : i.val = m.val := by omega
          have hi1_0 : i + 1 = 0 := fin_add_one_eq_zero (by omega)
          have h01' : (0 : Fin (m.val + 1)) + 1 = 1 := zero_add 1
          rw [hi1_0, h01', hι_0, hι_last i hi'] at heq
          have hι1 : ι 1 = 1 := Fin.ext (by
            change (1 : Fin (m.val + 1)).val = (1 : Fin K).val
            rw [fin_one_val (K := m.val + 1) (by omega), h1v])
          rw [hι1] at heq
          -- `v 1 - v 0 = c • (v m - v 0)` contradicts `0 < det2 (v 1 - v 0) (v m - v 0)`!
          have ⟨_, hmC⟩ := diag_bary_pos P hK hD hm2 hmhi hm_tri
          have hdet_pos : 0 < det2 (P.v 1 - P.v 0) (P.v m - P.v 0) := by
            have hC_eq : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) =
                det2 (P.v 1 - P.v 0) (P.v m - P.v 0) /
                  det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
              unfold baryC; congr 1; simp [det2]; ring
            rw [hC_eq] at hmC
            exact (div_pos_iff_of_pos_right hD).mp hmC
          have hdet0 : det2 (P.v 1 - P.v 0) (P.v m - P.v 0) = 0 := by
            rw [heq]; simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          linarith
    hinter := fun i j hij ↦ by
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
      · exact False.elim (hij (Fin.ext (by omega))) }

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
  have h1v := fin_one_val (K := K) (by omega)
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
  have hm_ne0 : m ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
  have hdiag := closedSeg_diag_disjoint_of_max_baryA P hK hD hm2 hmhi hm_tri hm_max
  { hK := by omega
    v := fun i ↦ P.v (κ i)
    hstep := fun i ↦ by
      by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        rw [hi0, zero_add, hκ_0, hκ_1]; exact fun h ↦ hm_ne0 (P.injective_v h)
      · rw [hκ_succ i (by omega)]; exact P.hstep (κ i)
    hno_back := fun i c hc heq ↦ by
      by_cases hi0 : i.val = 0
      · -- `i = 0`: vertex `1` (`P.v m`), incoming `P.v 0 → P.v m`, outgoing `P.v m → P.v (m + 1)`!
        have hi0' : i = 0 := Fin.ext hi0
        rw [hi0', zero_add, hκ_0, hκ_succ 1 (by
          rw [fin_one_val (K := K - m.val + 1) (by omega)]; omega), hκ_1] at heq
        by_cases hc1 : c ≤ 1
        · -- `P.v (m + 1) ∈ closedSeg (P.v 0) (P.v m)`:
          have hmem : P.v (m + 1) ∈ closedSeg (P.v 0) (P.v m) := by
            rw [closedSeg_comm]
            refine ⟨c, ⟨le_of_lt hc, hc1⟩, ?_⟩
            dsimp only; rw [← heq]; abel
          have hmem2 : P.v (m + 1) ∈ closedSeg (P.v m) (P.v (m + 1)) :=
            ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
          rcases hdiag m (P.v (m + 1)) hmem hmem2 with h | h
          · have := congrArg Fin.val (P.injective_v h)
            rw [Fin.val_zero, fin_add_one_val_of_lt (by omega)] at this; omega
          · exact P.hstep m h
        · -- `P.v 0 ∈ closedSeg (P.v m) (P.v (m + 1))`:
          have hmem : P.v 0 ∈ closedSeg (P.v m) (P.v (m + 1)) := by
            refine ⟨c⁻¹, ⟨le_of_lt (inv_pos.mpr hc),
              inv_le_one_of_one_le₀ (le_of_not_ge hc1)⟩, ?_⟩
            dsimp only
            rw [heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul, add_sub_cancel]
          have h0in : P.v 0 ∈ closedSeg (P.v 0) (P.v 1) :=
            ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
          have hinter := P.hinter 0 m hm_ne0.symm
          have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
          rw [h01] at hinter
          have hsub := Set.mem_inter h0in hmem
          rw [hinter] at hsub
          split_ifs at hsub with ha hb
          · have := congrArg Fin.val ha; rw [h1v] at this; omega
          · have := congrArg Fin.val hb
            rw [Fin.val_zero, fin_add_one_val_of_lt (by omega)] at this; omega
          · exact Set.notMem_empty _ hsub
      · by_cases hilast : i.val = K - m.val
        · -- `i = last`: vertex `i + 1 = 0`, incoming `P.v (0-1) → P.v 0`, outgoing `P.v 0 → P.v m`!
          have hi1_0 : i + 1 = 0 := fin_add_one_eq_zero (by omega)
          have h01' : (0 : Fin (K - m.val + 1)) + 1 = 1 := zero_add 1
          rw [hi1_0, h01', hκ_1, hκ_0, hκ_last i hilast] at heq
          -- `P.v m - P.v 0 = c • (P.v (0 - 1) - P.v 0)` contradicts `0 < baryB (P.v m)`!
          have ⟨hmB, _⟩ := diag_bary_pos P hK hD hm2 hmhi hm_tri
          have hdet_pos : 0 < det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) := by
            have hB_eq : baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) =
                det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) /
                  det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
              unfold baryB; congr 1; simp [det2]; ring
            rw [hB_eq] at hmB
            exact (div_pos_iff_of_pos_right hD).mp hmB
          have hdet0 : det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) = 0 := by
            rw [heq]; simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          linarith
        · -- Interior edge `0 < i.val < K - m.val`:
          rw [hκ_succ i (by omega), hκ_succ (i + 1) (by
            rw [fin_add_one_val_of_lt (by omega : i.val + 1 < K - m.val + 1)]; omega),
            hκ_succ i (by omega)] at heq
          exact P.hno_back (κ i) c hc heq
    hinter := fun i j hij ↦ by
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
        simp only [h1, h2] }

/-! ### Section 2: XOR parity identity and open-chain exterior constancy -/

/-- XOR parity identity for diagonal split:
`P.polyCross q = xor (P₁.polyCross q) (P₂.polyCross q)`. -/
lemma polyCross_split {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m)) (q : Plane) :
    let _ : NeZero (m.val + 1) := ⟨by omega⟩
    let _ : NeZero (K - m.val + 1) := ⟨by omega⟩
    P.polyCross q = xor ((splitLeft P hK hD hm2 hmhi hm_tri hm_max).polyCross q)
      ((splitRight P hK hD hm2 hmhi hm_tri hm_max).polyCross q) := by
  let _ : NeZero (m.val + 1) := ⟨by omega⟩
  let _ : NeZero (K - m.val + 1) := ⟨by omega⟩
  set P₁ := splitLeft P hK hD hm2 hmhi hm_tri hm_max
  set P₂ := splitRight P hK hD hm2 hmhi hm_tri hm_max
  -- Part 1: `chainCross P.seq q k = chainCross P₁.seq q k` for all `k ≤ m.val`.
  have hL : ∀ k : ℕ, k ≤ m.val → chainCross P.seq q k = chainCross P₁.seq q k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs1 : chainCross P.seq q (k + 1) =
          xor (chainCross P.seq q k) (segCross (P.seq k) (P.seq (k + 1)) q) := rfl
      have hs2 : chainCross P₁.seq q (k + 1) =
          xor (chainCross P₁.seq q k) (segCross (P₁.seq k) (P₁.seq (k + 1)) q) := rfl
      rw [hs1, hs2, ih (by omega), P.seq_of_lt (by omega), P.seq_of_lt (by omega),
        P₁.seq_of_lt (by omega), P₁.seq_of_lt (by omega)]
      rfl
  -- Part 2: `chainCross P₁.seq q (m + 1) = xor (chainCross P.seq q m) (segCross (v m) (v 0) q)`.
  have hP₁ : P₁.polyCross q = xor (chainCross P.seq q m.val) (segCross (P.v m) (P.v 0) q) := by
    change chainCross P₁.seq q (m.val + 1) = _
    have hs : chainCross P₁.seq q (m.val + 1) =
        xor (chainCross P₁.seq q m.val) (segCross (P₁.seq m.val) (P₁.seq (m.val + 1)) q) := rfl
    rw [hs, ← hL m.val (le_refl _), P₁.seq_of_lt (by omega), P₁.seq_closed,
      P₁.seq_of_lt (by omega)]
    rfl
  -- Part 3: for `k ≤ K - m.val`, `chainCross P.seq q (m.val + k) = xor (chainCross P.seq q m.val)
  -- (xor (segCross (P.v 0) (P.v m) q) (chainCross P₂.seq q (k + 1)))`!
  have hR : ∀ k : ℕ, k ≤ K - m.val →
      chainCross P.seq q (m.val + k) =
        xor (chainCross P.seq q m.val)
          (xor (segCross (P.v 0) (P.v m) q) (chainCross P₂.seq q (k + 1))) := by
    intro k hk
    induction k with
    | zero =>
      simp only [add_zero, zero_add]
      have h1 : chainCross P₂.seq q 1 = segCross (P.v 0) (P.v m) q := by
        simp only [chainCross, Bool.false_xor]
        rw [P₂.seq_of_lt (by omega), P₂.seq_of_lt (by omega)]
        have h0 : P₂.v ⟨0, by omega⟩ = P.v 0 := by simp [P₂, splitRight]
        have h1' : P₂.v ⟨1, by omega⟩ = P.v m := by
          dsimp [P₂, splitRight]
        rw [h0, h1']
      rw [h1, Bool.xor_self, Bool.xor_false]
    | succ k ih =>
      have hs1 : chainCross P.seq q (m.val + (k + 1)) =
          xor (chainCross P.seq q (m.val + k))
            (segCross (P.seq (m.val + k)) (P.seq (m.val + k + 1)) q) := rfl
      have hs2 : chainCross P₂.seq q (k + 1 + 1) =
          xor (chainCross P₂.seq q (k + 1))
            (segCross (P₂.seq (k + 1)) (P₂.seq (k + 1 + 1)) q) := rfl
      rw [hs1, hs2, ih (by omega)]
      have he1 : P.seq (m.val + k) = P₂.seq (k + 1) := by
        rw [P.seq_of_lt (by omega), P₂.seq_of_lt (by omega)]
        dsimp [P₂, splitRight]
      have he2 : P.seq (m.val + k + 1) = P₂.seq (k + 1 + 1) := by
        by_cases hlast : m.val + k + 1 = K
        · have hlast2 : k + 1 + 1 = K - m.val + 1 := by omega
          rw [hlast, hlast2, P.seq_closed, P₂.seq_closed, P.seq_of_lt (by omega),
            P₂.seq_of_lt (by omega)]
          simp [P₂, splitRight]
        · rw [P.seq_of_lt (by omega), P₂.seq_of_lt (by omega)]
          dsimp [P₂, splitRight]; congr 1
      rw [he1, he2]
      cases chainCross P.seq q m.val <;> cases segCross (P.v 0) (P.v m) q <;>
        cases chainCross P₂.seq q (k + 1) <;>
        cases segCross (P₂.seq (k + 1)) (P₂.seq (k + 1 + 1)) q <;> rfl
  have hP : P.polyCross q =
      xor (chainCross P.seq q m.val) (xor (segCross (P.v 0) (P.v m) q) (P₂.polyCross q)) := by
    have hKeq : K = m.val + (K - m.val) := by omega
    have h1 : P.polyCross q = chainCross P.seq q (m.val + (K - m.val)) := by
      unfold polyCross; congr 1
    rw [h1, hR (K - m.val) (le_refl _)]; rfl
  rw [hP, hP₁, segCross_comm (P.v m) (P.v 0) q]
  cases chainCross P.seq q m.val <;> cases segCross (P.v 0) (P.v m) q <;>
    cases P₂.polyCross q <;> rfl

/-- Any point `P.v i + t • (P.v (i + 1) - P.v i)` on edge `i` with `i.val < m.val`
(and `t > 0` if `i = 0`, `t < 1` if `i.val + 1 = m.val`) is disjoint from all edges of `splitRight`,
and has `P₂.polyCross = false`! -/
lemma splitRight_polyCross_openLeft {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    {i : Fin K} (hi : i.val < m.val) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht_left : i.val = 0 → 0 < t) (ht_right : i.val + 1 = m.val → t < 1) :
    let _ : NeZero (K - m.val + 1) := ⟨by omega⟩
    let P₂ := splitRight P hK hD hm2 hmhi hm_tri hm_max
    let z := P.v i + t • (P.v (i + 1) - P.v i)
    (∀ j : Fin (K - m.val + 1), z ∉ closedSeg (P₂.v j) (P₂.v (j + 1))) ∧
    P₂.polyCross z = false := by
  let _ : NeZero (K - m.val + 1) := ⟨by omega⟩
  set P₂ := splitRight P hK hD hm2 hmhi hm_tri hm_max
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  have hdiag := closedSeg_diag_disjoint_of_max_baryA P hK hD hm2 hmhi hm_tri hm_max
  -- Any point `P.v k + s • (P.v (k+1) - P.v k)` (`k < m`, not `v 0` or `v m`) avoids `P₂`.
  -- avoids EVERY edge of `P₂`!
  have havoid : ∀ (k : Fin K), k.val < m.val → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      (k.val = 0 → 0 < s) → (k.val + 1 = m.val → s < 1) →
      ∀ j : Fin (K - m.val + 1),
        P.v k + s • (P.v (k + 1) - P.v k) ∉ closedSeg (P₂.v j) (P₂.v (j + 1)) := by
    intro k hk s ⟨hs0, hs1⟩ hsL hsR j hmem
    set w : Plane := P.v k + s • (P.v (k + 1) - P.v k)
    have hw_k : w ∈ closedSeg (P.v k) (P.v (k + 1)) := ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hw_ne0 : w ≠ P.v 0 := by
      intro heq
      have h0in : P.v 0 ∈ closedSeg (P.v 0) (P.v 1) := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hspos : 0 < s := hsL rfl
        have : s • (P.v (0 + 1) - P.v 0) = 0 := by
          have := congrArg (fun x ↦ x - P.v 0) heq; simpa [w] using this
        rcases smul_eq_zero.mp this with h | h
        · linarith
        · exact P.hstep 0 (sub_eq_zero.mp h)
      · have hinter := P.hinter 0 k (Ne.symm hk0)
        have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
        rw [h01] at hinter
        have hsub := Set.mem_inter h0in (heq ▸ hw_k)
        rw [hinter] at hsub
        split_ifs at hsub with ha hb
        · rw [Set.mem_singleton_iff] at hsub
          exact hk0 (P.injective_v hsub).symm
        · have := congrArg Fin.val hb
          rw [Fin.val_zero, fin_add_one_val_of_lt (by omega)] at this; omega
        · exact Set.notMem_empty _ hsub
    have hw_nem : w ≠ P.v m := by
      intro heq
      have hmin' : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
      have hne_m : m ≠ k := fun h ↦ by have := congrArg Fin.val h; omega
      have hinter := P.hinter m k hne_m
      have hsub := Set.mem_inter hmin' (heq ▸ hw_k)
      rw [hinter] at hsub
      split_ifs at hsub with ha hb
      · have := congrArg Fin.val ha
        rw [fin_add_one_val_of_lt (by omega)] at this; omega
      · have hkm : k.val + 1 = m.val := by
          have := congrArg Fin.val hb; rw [fin_add_one_val_of_lt (by omega)] at this; omega
        have hslt : s < 1 := hsR hkm
        have hkp1 : k + 1 = m := hb.symm
        rw [← hkp1] at heq
        have : (1 - s) • (P.v (k + 1) - P.v k) = 0 := by
          have h1 : P.v k + s • (P.v (k + 1) - P.v k) - P.v (k + 1) =
              -(1 - s) • (P.v (k + 1) - P.v k) := by ext <;> simp <;> ring
          have h2 := congrArg (fun x ↦ x - P.v (k + 1)) heq
          simp only [w, sub_self] at h2; rw [h1] at h2
          have h3 : -((1 - s) • (P.v (k + 1) - P.v k)) = 0 := by rwa [neg_smul] at h2
          exact neg_eq_zero.mp h3
        rcases smul_eq_zero.mp this with h | h
        · linarith
        · exact P.hstep k (sub_eq_zero.mp h)
      · exact Set.notMem_empty _ hsub
    by_cases hj0 : j.val = 0
    · have hj0' : j = 0 := Fin.ext hj0
      have hv0 : P₂.v j = P.v 0 := by rw [hj0']; simp [P₂, splitRight]
      have hv1 : P₂.v (j + 1) = P.v m := by
        rw [hj0', zero_add]
        have h1' := fin_one_val (K := K - m.val + 1) (by omega)
        have h1ne : (1 : Fin (K - m.val + 1)).val ≠ 0 := by omega
        change P.v (if (1 : Fin (K - m.val + 1)).val = 0 then (0 : Fin K)
          else ⟨m.val + (1 : Fin (K - m.val + 1)).val - 1, _⟩) = P.v m
        rw [ite_eq_right h1ne]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hv0, hv1] at hmem
      rcases hdiag k w hmem hw_k with h | h
      · exact hw_ne0 h
      · exact hw_nem h
    · -- Non-diagonal edge `j` of `P₂` is edge `r := ⟨m + j - 1, _⟩` of `P` (`m ≤ r < K`)!
      set r : Fin K := ⟨m.val + j.val - 1, by omega⟩
      have hvr : P₂.v j = P.v r := by
        dsimp [P₂, splitRight]; rw [ite_eq_right hj0]
      have hvr1 : P₂.v (j + 1) = P.v (r + 1) := by
        by_cases hjl : j.val = K - m.val
        · rw [fin_add_one_eq_zero (by omega : j.val + 1 = K - m.val + 1)]
          have hr1 : r + 1 = 0 := fin_add_one_eq_zero (by dsimp [r]; omega)
          rw [hr1]; simp [P₂, splitRight]
        · have hj1 : (j + 1).val = j.val + 1 := fin_add_one_val_of_lt (by omega)
          dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]
          congr 1; apply Fin.ext
          have hr1 : (r + 1).val = r.val + 1 := fin_add_one_val_of_lt (by simp only [r]; omega)
          rw [hr1]; simp only [r]; omega
      rw [hvr, hvr1] at hmem
      have hne : k ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega
      have hinter := P.hinter k r hne
      have hsub := Set.mem_inter hw_k hmem
      rw [hinter] at hsub
      split_ifs at hsub with ha hb
      · rw [Set.mem_singleton_iff] at hsub
        have hr_m : r = m := Fin.ext (by
          have := congrArg Fin.val ha; rw [fin_add_one_val_of_lt (by omega)] at this
          dsimp [r] at this ⊢; omega)
        rw [hr_m] at hsub; exact hw_nem hsub
      · rw [Set.mem_singleton_iff] at hsub
        have hk_0 : k = 0 := Fin.ext (by
          have := congrArg Fin.val hb
          by_cases hrl : r.val + 1 = K
          · rw [fin_add_one_eq_zero hrl, Fin.val_zero] at this; exact this
          · rw [fin_add_one_val_of_lt (by omega)] at this; dsimp [r] at this; omega)
        rw [hk_0] at hsub; exact hw_ne0 hsub
      · exact Set.notMem_empty _ hsub
  refine ⟨havoid i hi t ⟨ht0, ht1⟩ ht_left ht_right, ?_⟩
  -- Step 1: get small `ε₀ ∈ (0, 1)` so `P₂.polyCross (P.v 0 + ε₀ • (P.v 1 - P.v 0)) = false`!
  have ⟨hmB, hmC⟩ := diag_bary_pos P hK hD hm2 hmhi hm_tri
  have hP₂_min : ∀ j : Fin (K - m.val + 1), lexLe (P₂.v 0) (P₂.v j) := fun j ↦ by
    have h0 : P₂.v 0 = P.v 0 := by simp [P₂, splitRight]
    rw [h0]; dsimp [P₂, splitRight]; split_ifs
    · exact hmin 0
    · exact hmin _
  have hP₂_v0 : P₂.v 0 = P.v 0 := by simp [P₂, splitRight]
  have hP₂_v1 : P₂.v 1 = P.v m := by
    have h1' := fin_one_val (K := K - m.val + 1) (by omega)
    have h1ne : (1 : Fin (K - m.val + 1)).val ≠ 0 := by omega
    change P.v (if (1 : Fin (K - m.val + 1)).val = 0 then (0 : Fin K)
      else ⟨m.val + (1 : Fin (K - m.val + 1)).val - 1, _⟩) = P.v m
    rw [ite_eq_right h1ne]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hP₂_vm1 : P₂.v (0 - 1) = P.v (0 - 1) := by
    have hlast := fin_zero_sub_one_val (K := K - m.val + 1) (by omega)
    dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have hlex_w : lexLe (0, 0) (P.v 1 - P.v 0) := by
    rcases hmin 1 with h | ⟨heq, hle⟩
    · left; simp; linarith
    · right; exact ⟨by simp [heq], by simp; linarith⟩
  have hdet_1m : 0 < det2 (P.v 1 - P.v 0) (P.v m - P.v 0) := by
    have hC_eq : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) =
        det2 (P.v 1 - P.v 0) (P.v m - P.v 0) /
          det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
      unfold baryC; congr 1; simp [det2]; ring
    rw [hC_eq] at hmC; exact (div_pos_iff_of_pos_right hD).mp hmC
  obtain ⟨r₁, hr₁, hP₂_ray⟩ := polyCross_eq_false_of_lexMin_ray P₂ hP₂_min
    (w := P.v 1 - P.v 0) hlex_w (Or.inl ⟨by rw [hP₂_v0, hP₂_v1]; exact hdet_1m,
      by rw [hP₂_v0, hP₂_vm1]; exact hD⟩)
  set ε₀ : ℝ := min (r₁ / 2) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hstart : P₂.polyCross (P.v 0 + ε₀ • (P.v 1 - P.v 0)) = false := by
    have := hP₂_ray ε₀ hε₀_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rwa [hP₂_v0] at this
  -- Step 2: Walk along edges `0, 1, ..., i` of `P` showing `P₂.polyCross` stays `false`!
  have hseg_eq : ∀ (k : Fin K) (hk : k.val < m.val) (s₁ s₂ : ℝ),
      0 ≤ s₁ → s₁ ≤ 1 → 0 ≤ s₂ → s₂ ≤ 1 →
      (k.val = 0 → 0 < s₁ ∧ 0 < s₂) → (k.val + 1 = m.val → s₁ < 1 ∧ s₂ < 1) →
      P₂.polyCross (P.v k + s₁ • (P.v (k + 1) - P.v k)) =
        P₂.polyCross (P.v k + s₂ • (P.v (k + 1) - P.v k)) := by
    intro k hk s₁ s₂ hs10 hs11 hs20 hs21 hL' hR'
    apply P₂.polyCross_eq_of_seg_disjoint
    intro j
    apply Set.disjoint_left.mpr
    intro z hz_seg hz_j
    rcases hz_seg with ⟨u, ⟨hu0, hu1⟩, rfl⟩
    set s : ℝ := (1 - u) * s₁ + u * s₂
    have hzeq : (P.v k + s₁ • (P.v (k + 1) - P.v k)) +
        u • ((P.v k + s₂ • (P.v (k + 1) - P.v k)) - (P.v k + s₁ • (P.v (k + 1) - P.v k))) =
        P.v k + s • (P.v (k + 1) - P.v k) := by ext <;> simp [s] <;> ring
    dsimp only at hz_j; rw [hzeq] at hz_j
    exact havoid k hk s ⟨by nlinarith, by nlinarith⟩
      (fun hk0 ↦ by have := hL' hk0; rcases eq_or_lt_of_le hu0 with rfl | hu0' <;> nlinarith)
      (fun hkm ↦ by have := hR' hkm; rcases eq_or_lt_of_le hu0 with rfl | hu0' <;> nlinarith)
      j hz_j
  have hwalk : ∀ n : ℕ, 1 ≤ n → (hnm : n < m.val) →
      P₂.polyCross (P.v ⟨n, lt_trans hnm m.isLt⟩) = false := by
    intro n hn1 hnm
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        have h := hseg_eq 0 (by rw [Fin.val_zero]; omega) ε₀ 1 (le_of_lt hε₀_pos) (le_of_lt hε₀_lt1)
          zero_le_one (le_refl 1) (fun _ ↦ ⟨hε₀_pos, one_pos⟩)
          (fun h ↦ by rw [Fin.val_zero] at h; omega)
        have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
        rw [h01, hstart] at h
        have h1eq : (⟨1, lt_trans hnm m.isLt⟩ : Fin K) = 1 :=
          Fin.ext (by change 1 = (1 : Fin K).val; rw [h1v])
        rw [h1eq]; simpa using h.symm
      · have hprev := ih (by omega) (by omega)
        have hn_lt : n < K := by omega
        have h := hseg_eq ⟨n, lt_trans (by omega : n < m.val) m.isLt⟩
          (by dsimp only; omega) 0 1 (le_refl 0) zero_le_one
          zero_le_one (le_refl 1) (fun h ↦ by dsimp at h; omega) (fun h ↦ by dsimp at h; omega)
        have hsucc : (⟨n, lt_trans (by omega : n < m.val) m.isLt⟩ : Fin K) + 1 =
            ⟨n + 1, lt_trans hnm m.isLt⟩ :=
          Fin.ext (by rw [fin_add_one_val_of_lt (by dsimp only; omega)])
        rw [hsucc, zero_smul, add_zero, hprev] at h
        simpa using h.symm
  by_cases hi0 : i.val = 0
  · have hi0' : i = 0 := Fin.ext hi0
    subst hi0'
    have h := hseg_eq 0 (by rw [Fin.val_zero]; omega)
      ε₀ t (le_of_lt hε₀_pos) (le_of_lt hε₀_lt1) ht0 ht1
      (fun _ ↦ ⟨hε₀_pos, ht_left rfl⟩) (fun h ↦ by rw [Fin.val_zero] at h; omega)
    have h01 : (0 : Fin K) + 1 = 1 := zero_add 1
    rw [h01] at h ⊢; rw [hstart] at h; exact h.symm
  · have hv := hwalk i.val (by omega) hi
    have h := hseg_eq i hi 0 t (le_refl 0) zero_le_one ht0 ht1
      (fun h0 ↦ by omega) (fun hm ↦ ⟨one_pos, ht_right hm⟩)
    rw [zero_smul, add_zero] at h
    have hi_eq : (⟨i.val, lt_trans hi m.isLt⟩ : Fin K) = i := rfl
    rw [hi_eq] at hv; rw [← h, hv]

/-- Symmetrically, any point `P.v i + t • (P.v (i + 1) - P.v i)` on edge `i` with `m.val ≤ i.val`
(and `t > 0` if `i = m`, `t < 1` if `i = 0 - 1`) is disjoint from all edges of `splitLeft`,
and has `P₁.polyCross = false`! -/
lemma splitLeft_polyCross_openRight {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    {i : Fin K} (hi : m.val ≤ i.val) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht_left : i.val = m.val → 0 < t) (ht_right : i.val = K - 1 → t < 1) :
    let _ : NeZero (m.val + 1) := ⟨by omega⟩
    let P₁ := splitLeft P hK hD hm2 hmhi hm_tri hm_max
    let z := P.v i + t • (P.v (i + 1) - P.v i)
    (∀ j : Fin (m.val + 1), z ∉ closedSeg (P₁.v j) (P₁.v (j + 1))) ∧
    P₁.polyCross z = false := by
  let _ : NeZero (m.val + 1) := ⟨by omega⟩
  set P₁ := splitLeft P hK hD hm2 hmhi hm_tri hm_max
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  have hdiag := closedSeg_diag_disjoint_of_max_baryA P hK hD hm2 hmhi hm_tri hm_max
  have havoid : ∀ (k : Fin K), m.val ≤ k.val → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      (k.val = m.val → 0 < s) → (k.val = K - 1 → s < 1) →
      ∀ j : Fin (m.val + 1),
        P.v k + s • (P.v (k + 1) - P.v k) ∉ closedSeg (P₁.v j) (P₁.v (j + 1)) := by
    intro k hk s ⟨hs0, hs1⟩ hsL hsR j hmem
    set w : Plane := P.v k + s • (P.v (k + 1) - P.v k)
    have hw_k : w ∈ closedSeg (P.v k) (P.v (k + 1)) := ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hw_ne0 : w ≠ P.v 0 := by
      intro heq
      have h0in : P.v 0 ∈ closedSeg (P.v (0 - 1)) (P.v ((0 - 1) + 1)) := by
        rw [sub_add_cancel]; exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
      by_cases hkl : k = 0 - 1
      · subst hkl
        have hslt : s < 1 := hsR hm1v
        have hkp1 : (0 : Fin K) - 1 + 1 = 0 := sub_add_cancel 0 1
        have : (1 - s) • (P.v 0 - P.v (0 - 1)) = 0 := by
          have h1 : P.v (0 - 1) + s • (P.v 0 - P.v (0 - 1)) - P.v 0 =
              -(1 - s) • (P.v 0 - P.v (0 - 1)) := by ext <;> simp <;> ring
          have h2 := congrArg (fun x ↦ x - P.v 0) heq
          simp only [w, hkp1, sub_self] at h2; rw [h1] at h2
          have h3 : -((1 - s) • (P.v 0 - P.v (0 - 1))) = 0 := by rwa [neg_smul] at h2
          exact neg_eq_zero.mp h3
        rcases smul_eq_zero.mp this with h | h
        · linarith
        · exact P.hstep (0 - 1) (by rw [sub_add_cancel]; exact sub_eq_zero.mp h)
      · have hinter := P.hinter (0 - 1) k (Ne.symm hkl)
        have hsub := Set.mem_inter h0in (heq ▸ hw_k)
        rw [hinter] at hsub
        split_ifs at hsub with ha hb
        · rw [sub_add_cancel] at ha
          have := congrArg Fin.val ha; rw [Fin.val_zero] at this; omega
        · have := congrArg Fin.val hb
          rw [hm1v, fin_add_one_val_of_lt (by
            have hkn : k.val ≠ K - 1 := fun h ↦ hkl (Fin.ext (by rw [h, hm1v]))
            omega)] at this
          rw [Set.mem_singleton_iff] at hsub
          have := congrArg Fin.val (P.injective_v hsub)
          rw [Fin.val_zero, hm1v] at this; omega
        · exact Set.notMem_empty _ hsub
    have hw_nem : w ≠ P.v m := by
      intro heq
      by_cases hkm : k = m
      · have hspos : 0 < s := hsL (by rw [hkm])
        have : s • (P.v (m + 1) - P.v m) = 0 := by
          have := congrArg (fun x ↦ x - P.v m) heq
          dsimp only [w] at this; rw [hkm] at this; simpa using this
        rcases smul_eq_zero.mp this with h | h
        · linarith
        · exact P.hstep m (sub_eq_zero.mp h)
      · have hmin' : P.v m ∈ closedSeg (P.v m) (P.v (m + 1)) :=
          ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
        have hinter := P.hinter m k (Ne.symm hkm)
        have hsub := Set.mem_inter hmin' (heq ▸ hw_k)
        rw [hinter] at hsub
        split_ifs at hsub with ha hb
        · rw [Set.mem_singleton_iff] at hsub
          exact hkm (P.injective_v hsub).symm
        · have := congrArg Fin.val hb
          by_cases hkl : k.val + 1 = K
          · rw [fin_add_one_eq_zero hkl, Fin.val_zero] at this; omega
          · rw [fin_add_one_val_of_lt (by omega)] at this; omega
        · exact Set.notMem_empty _ hsub
    by_cases hj : j.val = m.val
    · have hv1 : P₁.v j = P.v m := by
        change P.v ⟨j.val, _⟩ = P.v m; congr 1; exact Fin.ext hj
      have hv2 : P₁.v (j + 1) = P.v 0 := by
        rw [fin_add_one_eq_zero (by omega : j.val + 1 = m.val + 1)]; rfl
      rw [hv1, hv2, closedSeg_comm] at hmem
      rcases hdiag k w hmem hw_k with h | h
      · exact hw_ne0 h
      · exact hw_nem h
    · set r : Fin K := ⟨j.val, by omega⟩
      have hvr : P₁.v j = P.v r := rfl
      have hvr1 : P₁.v (j + 1) = P.v (r + 1) := by
        have hj1 : (j + 1).val = j.val + 1 := fin_add_one_val_of_lt (by omega)
        change P.v ⟨(j + 1).val, _⟩ = P.v (r + 1)
        congr 1; apply Fin.ext
        have hr1 : (r + 1).val = r.val + 1 := fin_add_one_val_of_lt (by simp only [r]; omega)
        rw [hr1]; simp only [r]; omega
      rw [hvr, hvr1] at hmem
      have hne : k ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega
      have hinter := P.hinter k r hne
      have hsub := Set.mem_inter hw_k hmem
      rw [hinter] at hsub
      split_ifs at hsub with ha hb
      · rw [Set.mem_singleton_iff] at hsub
        have hr0 : r = 0 := Fin.ext (by
          have := congrArg Fin.val ha
          by_cases hkl : k.val + 1 = K
          · rw [fin_add_one_eq_zero hkl, Fin.val_zero] at this; dsimp [r] at this ⊢; omega
          · rw [fin_add_one_val_of_lt (by omega)] at this; dsimp [r] at this; omega)
        rw [hr0] at hsub; exact hw_ne0 hsub
      · rw [Set.mem_singleton_iff] at hsub
        have hkm : k = m := Fin.ext (by
          have := congrArg Fin.val hb
          have hr1 : (r + 1).val = r.val + 1 := fin_add_one_val_of_lt (by dsimp [r]; omega)
          rw [hr1] at this; dsimp [r] at this; omega)
        rw [hkm] at hsub; exact hw_nem hsub
      · exact Set.notMem_empty _ hsub
  refine ⟨havoid i hi t ⟨ht0, ht1⟩ ht_left ht_right, ?_⟩
  -- Step 1: get small `ε₀ ∈ (0, 1)` so `P₁.polyCross (P.v 0 + ε₀ • (P.v (0-1) - P.v 0)) = false`!
  have ⟨hmB, _⟩ := diag_bary_pos P hK hD hm2 hmhi hm_tri
  have hP₁_min : ∀ j : Fin (m.val + 1), lexLe (P₁.v 0) (P₁.v j) := fun j ↦ hmin ⟨j.val, by omega⟩
  have hP₁_v0 : P₁.v 0 = P.v 0 := rfl
  have hP₁_v1 : P₁.v 1 = P.v 1 := by
    change P.v ⟨(1 : Fin (m.val + 1)).val, _⟩ = P.v 1
    congr 1; exact Fin.ext (by
      change (1 : Fin (m.val + 1)).val = (1 : Fin K).val
      rw [fin_one_val (K := m.val + 1) (by omega), h1v])
  have hP₁_vm1 : P₁.v (0 - 1) = P.v m := by
    have hlast := fin_zero_sub_one_val (K := m.val + 1) (by omega)
    change P.v ⟨(0 - 1 : Fin (m.val + 1)).val, _⟩ = P.v m
    congr 1; exact Fin.ext (by dsimp; omega)
  have hlex_w : lexLe (0, 0) (P.v (0 - 1) - P.v 0) := by
    rcases hmin (0 - 1) with h | ⟨heq, hle⟩
    · left; simp only [Prod.fst_sub]; linarith
    · right; exact ⟨by simp only [Prod.fst_sub, heq, sub_self],
        by simp only [Prod.snd_sub]; linarith⟩
  have hdet_m2 : 0 < det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) := by
    have hB_eq : baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) =
        det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) /
          det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
      unfold baryB; congr 1; simp [det2]; ring
    rw [hB_eq] at hmB; exact (div_pos_iff_of_pos_right hD).mp hmB
  obtain ⟨r₁, hr₁, hP₁_ray⟩ := polyCross_eq_false_of_lexMin_ray P₁ hP₁_min
    (w := P.v (0 - 1) - P.v 0) hlex_w (Or.inr ⟨by rw [hP₁_v0, hP₁_v1]; exact hD,
      by rw [hP₁_v0, hP₁_vm1]; exact hdet_m2⟩)
  set ε₀ : ℝ := min (r₁ / 2) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hstart : P₁.polyCross (P.v (0 - 1) + (1 - ε₀) • (P.v 0 - P.v (0 - 1))) = false := by
    have hpt : P.v (0 - 1) + (1 - ε₀) • (P.v 0 - P.v (0 - 1)) =
        P₁.v 0 + ε₀ • (P.v (0 - 1) - P.v 0) := by rw [hP₁_v0]; ext <;> simp <;> ring
    rw [hpt]
    exact hP₁_ray ε₀ hε₀_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  -- Step 2: Walk backwards along edges `K - 1, K - 2, ..., m` showing `P₁.polyCross` stays `false`!
  have hseg_eq : ∀ (k : Fin K) (hk : m.val ≤ k.val) (s₁ s₂ : ℝ),
      0 ≤ s₁ → s₁ ≤ 1 → 0 ≤ s₂ → s₂ ≤ 1 →
      (k.val = m.val → 0 < s₁ ∧ 0 < s₂) → (k.val = K - 1 → s₁ < 1 ∧ s₂ < 1) →
      P₁.polyCross (P.v k + s₁ • (P.v (k + 1) - P.v k)) =
        P₁.polyCross (P.v k + s₂ • (P.v (k + 1) - P.v k)) := by
    intro k hk s₁ s₂ hs10 hs11 hs20 hs21 hL' hR'
    apply P₁.polyCross_eq_of_seg_disjoint
    intro j; apply Set.disjoint_left.mpr
    intro z hz_seg hz_j
    rcases hz_seg with ⟨u, ⟨hu0, hu1⟩, rfl⟩
    set s : ℝ := (1 - u) * s₁ + u * s₂
    have hzeq : (P.v k + s₁ • (P.v (k + 1) - P.v k)) +
        u • ((P.v k + s₂ • (P.v (k + 1) - P.v k)) - (P.v k + s₁ • (P.v (k + 1) - P.v k))) =
        P.v k + s • (P.v (k + 1) - P.v k) := by ext <;> simp [s] <;> ring
    dsimp only at hz_j; rw [hzeq] at hz_j
    exact havoid k hk s ⟨by nlinarith, by nlinarith⟩
      (fun hkm ↦ by have := hL' hkm; rcases eq_or_lt_of_le hu0 with rfl | hu0' <;> nlinarith)
      (fun hkl ↦ by have := hR' hkl; rcases eq_or_lt_of_le hu0 with rfl | hu0' <;> nlinarith)
      j hz_j
  -- Induct on `d = K - 1 - n` for `m.val < n ≤ K - 1`:
  have hwalk : ∀ d : ℕ, d < K - 1 - m.val →
      P₁.polyCross (P.v ⟨K - 1 - d, by omega⟩) = false := by
    intro d hd
    induction d with
    | zero =>
      have h := hseg_eq (0 - 1) (by rw [hm1v]; omega) (1 - ε₀) 0 (by linarith) (by linarith)
        (le_refl 0) zero_le_one (fun h ↦ by rw [hm1v] at h; omega) (fun _ ↦ ⟨by linarith, one_pos⟩)
      rw [sub_add_cancel, hstart, zero_smul, add_zero] at h
      have heq : (⟨K - 1 - 0, by omega⟩ : Fin K) = 0 - 1 := Fin.ext (by dsimp; omega)
      rw [heq]; exact h.symm
    | succ d ih =>
      have hprev := ih (by omega)
      set k : Fin K := ⟨K - 1 - (d + 1), by omega⟩
      have h := hseg_eq k (by dsimp [k]; omega) 0 1 (le_refl 0) zero_le_one zero_le_one (le_refl 1)
        (fun h ↦ by dsimp [k] at h; omega) (fun h ↦ by dsimp [k] at h; omega)
      have hsucc : k + 1 = ⟨K - 1 - d, by omega⟩ :=
        Fin.ext (by rw [fin_add_one_val_of_lt (by dsimp [k]; omega)]; dsimp [k]; omega)
      rw [hsucc, zero_smul, add_zero, one_smul, add_sub_cancel, hprev] at h
      exact h
  by_cases hil : i.val = K - 1
  · have hil' : i = 0 - 1 := Fin.ext (by rw [hm1v]; exact hil)
    subst hil'
    have h := hseg_eq (0 - 1) (by rw [hm1v]; omega) (1 - ε₀) t (by linarith) (by linarith) ht0 ht1
      (fun h ↦ by rw [hm1v] at h; omega) (fun _ ↦ ⟨by linarith, ht_right hm1v⟩)
    rw [sub_add_cancel] at h ⊢; rw [hstart] at h; exact h.symm
  · -- `m.val ≤ i.val < K - 1`, so `i + 1` is one of `m + 1, ..., K - 1`!
    have hv := hwalk (K - 1 - (i.val + 1)) (by omega)
    have hsucc : (⟨K - 1 - (K - 1 - (i.val + 1)), by omega⟩ : Fin K) = i + 1 :=
      Fin.ext (by rw [fin_add_one_val_of_lt (by omega)]; dsimp; omega)
    rw [hsucc] at hv
    have h := hseg_eq i hi t 1 ht0 ht1 zero_le_one (le_refl 1)
      (fun hkm ↦ ⟨ht_left hkm, one_pos⟩) (fun hkl ↦ by omega)
    rw [one_smul, add_sub_cancel, hv] at h; exact h

/-! ### Section 3: Diagonal-split inductive step and the Discrete Hopf Umlaufsatz -/

/-- **Diagonal-split inductive step**: Given IH for all polygons of size `< K`, proves
`P.turningSum = 2π ∧ P.HasRightExt` in the diagonal-split case. -/
lemma turningSum_and_rightExt_of_diagSplit {K : ℕ} [NeZero K] (P : SimplePoly K)
    (hK : 4 ≤ K) (hmin : ∀ j : Fin K, lexLe (P.v 0) (P.v j))
    (hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0))
    {m : Fin K} (hm2 : 2 ≤ m.val) (hmhi : m.val ≤ K - 2)
    (hm_tri : InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (hm_max : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
      InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) →
      baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) ≤
        baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m))
    (ih : ∀ {M : ℕ} [NeZero M], M < K → ∀ Q : SimplePoly M,
      (∀ j, lexLe (Q.v 0) (Q.v j)) →
      0 < det2 (Q.edge (0 - 1)) (Q.edge 0) → Q.turningSum = 2 * Real.pi ∧ Q.HasRightExt) :
    P.turningSum = 2 * Real.pi ∧ P.HasRightExt := by
  let _ : NeZero (m.val + 1) := ⟨by omega⟩
  let _ : NeZero (K - m.val + 1) := ⟨by omega⟩
  set P₁ := splitLeft P hK hD hm2 hmhi hm_tri hm_max
  set P₂ := splitRight P hK hD hm2 hmhi hm_tri hm_max
  have h1v := fin_one_val (K := K) (by omega)
  have hm1v := fin_zero_sub_one_val (K := K) (by omega)
  have ⟨hmB, hmC⟩ := diag_bary_pos P hK hD hm2 hmhi hm_tri
  have hDne : det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) ≠ 0 := ne_of_gt hD
  have hdet_1m : 0 < det2 (P.v 1 - P.v 0) (P.v m - P.v 0) := by
    have hC_eq : baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) =
        det2 (P.v 1 - P.v 0) (P.v m - P.v 0) /
          det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
      unfold baryC; congr 1; simp [det2]; ring
    rw [hC_eq] at hmC; exact (div_pos_iff_of_pos_right hD).mp hmC
  have hdet_m2 : 0 < det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) := by
    have hB_eq : baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) =
        det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) /
          det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
      unfold baryB; congr 1; simp [det2]; ring
    rw [hB_eq] at hmB; exact (div_pos_iff_of_pos_right hD).mp hmB
  -- Vertex/edge identifications for `P₁` and `P₂`:
  have hP₁_v0 : P₁.v 0 = P.v 0 := rfl
  have hP₁_v1 : P₁.v 1 = P.v 1 := by
    change P.v ⟨(1 : Fin (m.val + 1)).val, _⟩ = P.v 1
    congr 1; exact Fin.ext (by
      change (1 : Fin (m.val + 1)).val = (1 : Fin K).val
      rw [fin_one_val (K := m.val + 1) (by omega), h1v])
  have hP₁_vm1 : P₁.v (0 - 1) = P.v m := by
    have hl := fin_zero_sub_one_val (K := m.val + 1) (by omega)
    change P.v ⟨(0 - 1 : Fin (m.val + 1)).val, _⟩ = P.v m
    congr 1; exact Fin.ext (by dsimp; omega)
  have hP₂_v0 : P₂.v 0 = P.v 0 := by simp [P₂, splitRight]
  have hP₂_v1 : P₂.v 1 = P.v m := by
    have h1' := fin_one_val (K := K - m.val + 1) (by omega)
    have h1ne : (1 : Fin (K - m.val + 1)).val ≠ 0 := by omega
    change P.v (if (1 : Fin (K - m.val + 1)).val = 0 then (0 : Fin K)
      else ⟨m.val + (1 : Fin (K - m.val + 1)).val - 1, _⟩) = P.v m
    rw [ite_eq_right h1ne]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hP₂_vm1 : P₂.v (0 - 1) = P.v (0 - 1) := by
    have hl := fin_zero_sub_one_val (K := K - m.val + 1) (by omega)
    dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  -- Step 1: Apply IH to BOTH `P₁` and `P₂`!
  have hIH₁ : P₁.turningSum = 2 * Real.pi ∧ P₁.HasRightExt :=
    ih (by omega) P₁ (fun j ↦ hmin ⟨j.val, by omega⟩) (by
      simp only [edge, sub_add_cancel, zero_add, hP₁_v0, hP₁_v1, hP₁_vm1]
      have : det2 (P.v 0 - P.v m) (P.v 1 - P.v 0) = det2 (P.v 1 - P.v 0) (P.v m - P.v 0) := by
        simp [det2]; ring
      linarith)
  have hIH₂ : P₂.turningSum = 2 * Real.pi ∧ P₂.HasRightExt :=
    ih (by omega) P₂ (fun j ↦ by
      rw [hP₂_v0]; dsimp [P₂, splitRight]; split_ifs
      · exact hmin 0
      · exact hmin _) (by
      simp only [edge, sub_add_cancel, zero_add, hP₂_v0, hP₂_v1, hP₂_vm1]
      have : det2 (P.v 0 - P.v (0 - 1)) (P.v m - P.v 0) =
          det2 (P.v m - P.v 0) (P.v (0 - 1) - P.v 0) := by simp [det2]; ring
      linarith)
  -- Step 2: Turning sum `P₁.turningSum + P₂.turningSum = P.turningSum + 2π`!
  have hturn : P.turningSum = 2 * Real.pi := by
    set d := P.v m - P.v 0
    have hd_ne : d ≠ 0 := fun h ↦ by simp [d, det2, h] at hdet_1m
    -- Corner split at `P.v 0`: `e_in = P.edge (0 - 1)`, `e_out = P.edge 0`, `d = P.v m - P.v 0`.
    have hcorner : turnAngle (P.edge (0 - 1)) d + turnAngle (-d) (P.edge 0) =
        turnAngle (P.edge (0 - 1)) (P.edge 0) + Real.pi := by
      have hdet0 : 0 < det2 (P.edge (0 - 1)) (P.edge 0) := by
        simp only [edge, sub_add_cancel, zero_add]
        have : det2 (P.v 0 - P.v (0 - 1)) (P.v 1 - P.v 0) =
            det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by simp [det2]; ring
        linarith
      have hd_comb : d = baryC (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) • (-P.edge (0 - 1)) +
          baryB (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v m) • P.edge 0 := by
        have hrec := bary_reconstruct hDne (p := P.v m)
        have hsum := bary_sum_eq_one hDne (p := P.v m)
        have he1 : -P.edge (0 - 1) = P.v (0 - 1) - P.v 0 := by simp [edge]
        have he2 : P.edge 0 = P.v 1 - P.v 0 := by simp [edge]
        rw [he1, he2]
        have hx := congrArg Prod.fst hrec; have hy := congrArg Prod.snd hrec
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy
        ext <;> simp only [d, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · linear_combination -hx + (P.v 0).1 * hsum
        · linear_combination -hy + (P.v 0).2 * hsum
      exact turnAngle_split_corner hdet0 hmC hmB hd_comb
    -- Far split at `P.v m`: use `ccwAngle_lt_of_rightExt` on `P₁` at `last₁ = 0 - 1`!
    have hP₁_e_last : P₁.edge (0 - 1) = -d := by
      simp only [edge, sub_add_cancel, hP₁_v0, hP₁_vm1, d]; abel
    have hP₁_e_prev : P₁.edge (0 - 1 - 1) = P.edge (m - 1) := by
      have hl := fin_zero_sub_one_val (K := m.val + 1) (by omega)
      have hl1 : ((0 : Fin (m.val + 1)) - 1 - 1).val = m.val - 1 := by
        rw [fin_sub_one_val_of_pos (by omega), hl]; omega
      have hm_sub : (m - 1).val = m.val - 1 := fin_sub_one_val_of_pos (by omega)
      simp only [edge, sub_add_cancel, hP₁_vm1]
      congr 1; change P.v ⟨((0 : Fin (m.val + 1)) - 1 - 1).val, _⟩ = P.v (m - 1)
      congr 1; exact Fin.ext (by dsimp; omega)
    have hccw_far : ccwAngle (-d) (-P.edge (m - 1)) < ccwAngle (-d) (P.edge m) := by
      have hlt := ccwAngle_lt_of_rightExt P₁ hIH₁.2 (0 - 1) (w := P.edge m)
        (P.edge_ne_zero m)
        (by
          intro c hc heq
          rw [hP₁_e_last] at heq
          -- `P.v (m + 1) - P.v m = c • (P.v 0 - P.v m)` contradicts `P₂.hno_back 0`!
          have hback := P₂.hno_back 0 c hc
          rw [zero_add, hP₂_v0, hP₂_v1] at hback
          have hP₂_v2 : P₂.v (1 + 1) = P.v (m + 1) := by
            have h1' := fin_one_val (K := K - m.val + 1) (by omega)
            have h12 : ((1 : Fin (K - m.val + 1)) + 1).val = 2 := by
              rw [fin_add_one_val_of_lt (by omega), h1']
            dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]
            have hm1 : (m + 1).val = m.val + 1 := fin_add_one_val_of_lt (by omega)
            congr 1; exact Fin.ext (by dsimp only; rw [hm1, h12]; omega)
          rw [hP₂_v2] at hback; exact hback (by simpa [edge, d] using heq))
        (by
          intro c hc heq
          rw [hP₁_e_prev] at heq
          have hback := P.hno_back (m - 1) c hc
          rw [sub_add_cancel] at hback; exact hback (by simpa [edge, sub_add_cancel] using heq))
        ⟨1, one_pos, fun ε hε0 hε1 ↦ by
          rw [hP₁_vm1]
          exact (splitLeft_polyCross_openRight P hK hmin hD hm2 hmhi hm_tri hm_max
            (i := m) (le_refl _) (le_of_lt hε0) (le_of_lt hε1)
            (fun _ ↦ hε0) (fun h ↦ by omega)).2⟩
      rwa [hP₁_e_last, hP₁_e_prev] at hlt
    have hfar : turnAngle d (P.edge m) + turnAngle (P.edge (m - 1)) (-d) =
        turnAngle (P.edge (m - 1)) (P.edge m) + Real.pi :=
      turnAngle_split_far hd_ne (P.edge_ne_zero (m - 1)) (P.edge_ne_zero m)
        (by
          intro c hc heq
          have hback := P₁.hno_back (0 - 1 - 1) c⁻¹ (inv_pos.mpr hc)
          rw [sub_add_cancel] at hback; apply hback
          have h1 : P₁.v (0 - 1 - 1) - P₁.v (0 - 1) = -P.edge (m - 1) := by
            rw [← hP₁_e_prev]; simp [edge, sub_add_cancel]
          have h2 : P₁.v (0 - 1 + 1) - P₁.v (0 - 1) = -d := by
            rw [← hP₁_e_last]; rfl
          rw [h1, h2, heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul])
        (by
          intro c hc heq
          have hback := P₂.hno_back 0 c hc
          rw [zero_add, hP₂_v0, hP₂_v1] at hback
          have hP₂_v2 : P₂.v (1 + 1) = P.v (m + 1) := by
            have h1' := fin_one_val (K := K - m.val + 1) (by omega)
            have h12 : ((1 : Fin (K - m.val + 1)) + 1).val = 2 := by
              rw [fin_add_one_val_of_lt (by omega), h1']
            dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]
            have hm1 : (m + 1).val = m.val + 1 := fin_add_one_val_of_lt (by omega)
            congr 1; exact Fin.ext (by dsimp only; rw [hm1, h12]; omega)
          rw [hP₂_v2] at hback; exact hback (by simpa [edge, d] using heq))
        (by
          intro c hc heq
          have hback := P.hno_back (m - 1) c hc
          rw [sub_add_cancel] at hback; exact hback (by simpa [edge, sub_add_cancel] using heq))
        hccw_far
    -- Now compare `P₁.turningSum + P₂.turningSum` with `P.turningSum`!
    have hreidx : ∀ {N : ℕ} [NeZero N] (Q : SimplePoly N),
        Q.turningSum = ∑ i : Fin N, turnAngle (Q.edge (i - 1)) (Q.edge i) := by
      intro N _ Q
      unfold turningSum
      refine (Equiv.sum_comp (Equiv.subRight (1 : Fin N))
        (fun i ↦ turnAngle (Q.edge i) (Q.edge (i + 1)))).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Equiv.subRight_apply, sub_add_cancel]
    have hP_split : P.turningSum =
        turnAngle (P.edge (0 - 1)) (P.edge 0) + turnAngle (P.edge (m - 1)) (P.edge m) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ i.val < m.val),
          turnAngle (P.edge (i - 1)) (P.edge i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ m.val < i.val),
          turnAngle (P.edge (i - 1)) (P.edge i) := by
      rw [hreidx P]
      have hm_ne0 : m ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm_ne0, Finset.mem_univ m⟩)]
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ i.val < m.val))
          (Finset.univ.filter (fun i : Fin K ↦ m.val < i.val)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion : (Finset.univ.erase (0 : Fin K)).erase m =
          Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ i.val < m.val) ∪
          Finset.univ.filter (fun i : Fin K ↦ m.val < i.val) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        constructor
        · rintro ⟨him, hi0⟩
          have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have him' : i.val ≠ m.val := fun h ↦ him (Fin.ext h)
          omega
        · rintro (⟨h1, h2⟩ | h1)
          · exact ⟨fun h ↦ by have := congrArg Fin.val h; omega,
                   fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega⟩
          · exact ⟨fun h ↦ by have := congrArg Fin.val h; omega,
                   fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega⟩
      rw [hunion, Finset.sum_union hdisj]; ring
    have hP₁_split : P₁.turningSum =
        turnAngle (-d) (P.edge 0) + turnAngle (P.edge (m - 1)) (-d) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ i.val < m.val),
          turnAngle (P.edge (i - 1)) (P.edge i) := by
      rw [hreidx P₁]
      have hlast_ne0 : (0 : Fin (m.val + 1)) - 1 ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h
        rw [fin_zero_sub_one_val (K := m.val + 1) (by omega), Fin.val_zero] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m.val + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlast_ne0, Finset.mem_univ (0 - 1)⟩)]
      have hP₁_e0 : P₁.edge 0 = P.edge 0 := by
        simp only [edge, zero_add, hP₁_v0, hP₁_v1]
      rw [hP₁_e_last, hP₁_e0, hP₁_e_prev]
      suffices hrest :
          ∑ i ∈ (Finset.univ.erase (0 : Fin (m.val + 1))).erase (0 - 1),
            turnAngle (P₁.edge (i - 1)) (P₁.edge i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ i.val < m.val),
            turnAngle (P.edge (i - 1)) (P.edge i) by rw [hrest]; ring
      refine Finset.sum_bij (fun (i : Fin (m.val + 1)) _ ↦ (⟨i.val, by omega⟩ : Fin K))
        ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and] at hi ⊢
        have hi0 : i.val ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
        have him : i.val ≠ m.val := fun h ↦ hi.1 (Fin.ext (by
          rw [h, fin_zero_sub_one_val (K := m.val + 1) (by omega)]; omega))
        omega
      · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ by
            have := congrArg Fin.val h
            rw [fin_zero_sub_one_val (K := m.val + 1) (by omega)] at this; dsimp at this; omega,
          fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp at this; omega⟩
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have hi0 : i.val ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
        have him : i.val ≠ m.val := fun h ↦ hi.1 (Fin.ext (by
          rw [h, fin_zero_sub_one_val (K := m.val + 1) (by omega)]; omega))
        have he1 : P₁.edge i = P.edge ⟨i.val, by omega⟩ := by
          simp only [edge]
          have h1 : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
          have h2 : (⟨i.val, by omega⟩ : Fin K) + 1 = ⟨i.val + 1, by omega⟩ :=
            Fin.ext (by rw [fin_add_one_val_of_lt (by dsimp; omega)])
          rw [h2]; change P.v ⟨(i + 1).val, _⟩ - P.v ⟨i.val, _⟩ = _
          congr 2; exact Fin.ext (by dsimp; omega)
        have he2 : P₁.edge (i - 1) = P.edge (⟨i.val, by omega⟩ - 1) := by
          have h1 : (i - 1).val = i.val - 1 := fin_sub_one_val_of_pos (by omega)
          have h2 : ((⟨i.val, by omega⟩ : Fin K) - 1).val = i.val - 1 := by
            rw [fin_sub_one_val_of_pos (by dsimp; omega)]
          simp only [edge, sub_add_cancel]
          change P.v ⟨i.val, _⟩ - P.v ⟨(i - 1).val, _⟩ = P.v ⟨i.val, _⟩ - P.v (⟨i.val, _⟩ - 1)
          congr 2; exact Fin.ext (by dsimp; omega)
        rw [he1, he2]
    have hP₂_split : P₂.turningSum =
        turnAngle (P.edge (0 - 1)) d + turnAngle d (P.edge m) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ m.val < i.val),
          turnAngle (P.edge (i - 1)) (P.edge i) := by
      rw [hreidx P₂]
      have h1_ne0 : (1 : Fin (K - m.val + 1)) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h
        rw [fin_one_val (K := K - m.val + 1) (by omega), Fin.val_zero] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K - m.val + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1_ne0, Finset.mem_univ 1⟩)]
      have hP₂_e0 : P₂.edge 0 = d := by simp only [edge, zero_add, hP₂_v0, hP₂_v1, d]
      have hP₂_em1 : P₂.edge (0 - 1) = P.edge (0 - 1) := by
        simp only [edge, sub_add_cancel, hP₂_v0, hP₂_vm1]
      have hP₂_e1 : P₂.edge 1 = P.edge m := by
        have h1' := fin_one_val (K := K - m.val + 1) (by omega)
        have h12 : ((1 : Fin (K - m.val + 1)) + 1).val = 2 := by
          rw [fin_add_one_val_of_lt (by omega), h1']
        simp only [edge, hP₂_v1]
        congr 1; dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]
        have hm1 : (m + 1).val = m.val + 1 := fin_add_one_val_of_lt (by omega)
        congr 1; exact Fin.ext (by dsimp only; rw [hm1, h12]; omega)
      have h1sub : (1 : Fin (K - m.val + 1)) - 1 = 0 := sub_self 1
      rw [h1sub, hP₂_e0, hP₂_em1, hP₂_e1]
      suffices hrest :
          ∑ i ∈ (Finset.univ.erase (0 : Fin (K - m.val + 1))).erase 1,
            turnAngle (P₂.edge (i - 1)) (P₂.edge i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ m.val < i.val),
            turnAngle (P.edge (i - 1)) (P.edge i) by rw [hrest]; ring
      refine Finset.sum_bij (fun (i : Fin (K - m.val + 1)) _ ↦
        (⟨m.val + i.val - 1, by omega⟩ : Fin K)) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and] at hi ⊢
        have hi0 : i.val ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
        have hi1 : i.val ≠ 1 := fun h ↦ hi.1 (Fin.ext (by
          rw [h, fin_one_val (K := K - m.val + 1) (by omega)]))
        omega
      · intro a ha b hb h
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
        have ha0 : a.val ≠ 0 := fun h' ↦ ha.2 (Fin.ext h')
        have hb0 : b.val ≠ 0 := fun h' ↦ hb.2 (Fin.ext h')
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val - m.val + 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ by
            have := congrArg Fin.val h
            rw [fin_one_val (K := K - m.val + 1) (by omega)] at this; dsimp at this; omega,
          fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp at this; omega⟩
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have hi0 : i.val ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
        have hi1 : i.val ≠ 1 := fun h ↦ hi.1 (Fin.ext (by
          rw [h, fin_one_val (K := K - m.val + 1) (by omega)]))
        have hvi : P₂.v i = P.v ⟨m.val + i.val - 1, by omega⟩ := by
          dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]
        have he1 : P₂.edge i = P.edge ⟨m.val + i.val - 1, by omega⟩ := by
          simp only [edge, hvi]
          congr 1
          by_cases hil : i.val = K - m.val
          · rw [fin_add_one_eq_zero (by omega : i.val + 1 = K - m.val + 1), hP₂_v0]
            have hwrap : (⟨m.val + i.val - 1, by omega⟩ : Fin K) + 1 = 0 :=
              fin_add_one_eq_zero (by dsimp; omega)
            rw [hwrap]
          · have h1 : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
            dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]
            have hs : ((⟨m.val + i.val - 1, by omega⟩ : Fin K) + 1).val = m.val + i.val := by
              rw [fin_add_one_val_of_lt (by dsimp only; omega)]; dsimp only; omega
            congr 1; exact Fin.ext (by dsimp only; rw [hs, h1]; omega)
        have he2 : P₂.edge (i - 1) = P.edge (⟨m.val + i.val - 1, by omega⟩ - 1) := by
          have h1 : (i - 1).val = i.val - 1 := fin_sub_one_val_of_pos (by omega)
          have h2 : ((⟨m.val + i.val - 1, by omega⟩ : Fin K) - 1).val = m.val + i.val - 2 := by
            rw [fin_sub_one_val_of_pos (by dsimp; omega)]; dsimp; omega
          simp only [edge, sub_add_cancel, hvi]
          congr 1; dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [he1, he2]
    linarith [hIH₁.1, hIH₂.1, hP_split, hP₁_split, hP₂_split, hcorner, hfar]
  -- Step 3: `P.HasRightExt` via `polyCross_split` and open-chain exterior constancy!
  refine ⟨hturn, fun i ↦ ?_⟩
  have hmid_repr : P.midEdge i = P.v i + (1 / 2 : ℝ) • (P.v (i + 1) - P.v i) := by
    simp only [midEdge]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
  by_cases hi : i.val < m.val
  · -- Edge `i` belongs to `P₁` and `P.midEdge i` avoids `P₂` with `P₂.polyCross = false`!
    have ⟨hmid_avoid, hmid_false⟩ := splitRight_polyCross_openLeft P hK hmin hD hm2 hmhi hm_tri
      hm_max hi (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    rw [← hmid_repr] at hmid_avoid hmid_false
    have hdisj : ∀ j ∈ (Finset.univ : Finset (Fin (K - m.val + 1))),
        Disjoint ({P.midEdge i} : Set Plane) (closedSeg (P₂.v j) (P₂.v (j + 1))) :=
      fun j _ ↦ Set.disjoint_singleton_left.mpr (hmid_avoid j)
    obtain ⟨r₀, hr₀, hr₀_avoid⟩ :=
      P₂.exists_margin_avoiding_edges isCompact_singleton Finset.univ hdisj
    set k : Fin (m.val + 1) := ⟨i.val, by omega⟩
    obtain ⟨δ₁, hδ₁, hExt₁⟩ := hIH₁.2 k
    have hmid_eq : P.midEdge i = P₁.midEdge k := by
      simp only [midEdge]
      have hk1 : (k + 1).val = k.val + 1 := fin_add_one_val_of_lt (by dsimp [k]; omega)
      have hi1 : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
      change (1 / 2 : ℝ) • (P.v i + P.v (i + 1)) =
        (1 / 2 : ℝ) • (P.v ⟨k.val, _⟩ + P.v ⟨(k + 1).val, _⟩)
      congr 1; congr 1; congr 1; exact Fin.ext (by dsimp only; rw [hi1, hk1])
    have hedge_eq : P.edge i = P₁.edge k := by
      simp only [edge]
      have hk1 : (k + 1).val = k.val + 1 := fin_add_one_val_of_lt (by dsimp [k]; omega)
      have hi1 : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
      change P.v (i + 1) - P.v i = P.v ⟨(k + 1).val, _⟩ - P.v ⟨k.val, _⟩
      congr 1; · congr 1; exact Fin.ext (by dsimp only; rw [hi1, hk1])
    set Nu : ℝ := max ‖rightNormal (P.edge i)‖ 1
    have hNu : 0 < Nu := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨min δ₁ (r₀ / (2 * Nu)), lt_min hδ₁ (div_pos hr₀ (by positivity)), fun ε hε hε_lt ↦ ?_⟩
    have hε₁ : ε < δ₁ := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hP₂_near : ∀ sgn : ℝ, |sgn| = 1 →
        P₂.polyCross (P.midEdge i + (sgn * ε) • rightNormal (P.edge i)) = false := by
      intro sgn hsgn
      rw [← hmid_false]; symm
      apply P₂.polyCross_eq_of_seg_disjoint
      intro j; apply Set.disjoint_left.mpr
      intro z hz_seg hz_j
      rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, hzt⟩
      have hdist : dist z (P.midEdge i) < r₀ := by
        have h1 : z - P.midEdge i = (t * (sgn * ε)) • rightNormal (P.edge i) := by
          rw [← hzt]; ext <;> simp <;> ring
        rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hsgn, one_mul,
          abs_of_nonneg ht0, abs_of_pos hε]
        have hεr : ε * Nu < r₀ := by
          have hlt1 : ε < r₀ / (2 * Nu) := lt_of_lt_of_le hε_lt (min_le_right _ _)
          have := (lt_div_iff₀ (by positivity : 0 < 2 * Nu)).mp hlt1; nlinarith
        have hnr : ‖rightNormal (P.edge i)‖ ≤ Nu := le_max_left _ _
        have hte : t * ε ≤ ε := by nlinarith
        have := mul_le_mul hte hnr (norm_nonneg _) (le_of_lt hε)
        linarith
      exact hr₀_avoid (P.midEdge i) (Set.mem_singleton _) z hdist j (Finset.mem_univ j) hz_j
    constructor
    · rw [polyCross_split P hK hD hm2 hmhi hm_tri hm_max]
      have h1 := hP₂_near 1 (by norm_num); simp only [one_mul] at h1
      rw [h1, Bool.xor_false, hmid_eq, hedge_eq]; exact (hExt₁ ε hε hε₁).1
    · rw [polyCross_split P hK hD hm2 hmhi hm_tri hm_max]
      have h1 := hP₂_near (-1) (by norm_num)
      rw [neg_one_mul, neg_smul, ← sub_eq_add_neg] at h1
      rw [h1, Bool.xor_false, hmid_eq, hedge_eq]; exact (hExt₁ ε hε hε₁).2
  · -- Edge `i` (`m.val ≤ i.val`) belongs to `P₂` and `P.midEdge i` avoids all edges of `P₁`!
    push Not at hi
    have ⟨hmid_avoid, hmid_false⟩ := splitLeft_polyCross_openRight P hK hmin hD hm2 hmhi hm_tri
      hm_max hi (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    rw [← hmid_repr] at hmid_avoid hmid_false
    have hdisj : ∀ j ∈ (Finset.univ : Finset (Fin (m.val + 1))),
        Disjoint ({P.midEdge i} : Set Plane) (closedSeg (P₁.v j) (P₁.v (j + 1))) :=
      fun j _ ↦ Set.disjoint_singleton_left.mpr (hmid_avoid j)
    obtain ⟨r₀, hr₀, hr₀_avoid⟩ :=
      P₁.exists_margin_avoiding_edges isCompact_singleton Finset.univ hdisj
    set k : Fin (K - m.val + 1) := ⟨i.val - m.val + 1, by omega⟩
    obtain ⟨δ₂, hδ₂, hExt₂⟩ := hIH₂.2 k
    have hvk : P₂.v k = P.v i := by
      dsimp [P₂, splitRight]; rw [ite_eq_right (by dsimp [k]; omega)]
      congr 1; exact Fin.ext (by dsimp [k]; omega)
    have hvk1 : P₂.v (k + 1) = P.v (i + 1) := by
      by_cases hil : i.val = K - 1
      · rw [fin_add_one_eq_zero (by dsimp [k]; omega : k.val + 1 = K - m.val + 1),
          fin_add_one_eq_zero (by omega : i.val + 1 = K), hP₂_v0]
      · have hk1 : (k + 1).val = k.val + 1 := fin_add_one_val_of_lt (by dsimp [k]; omega)
        dsimp [P₂, splitRight]; rw [ite_eq_right (by omega)]
        have hi1 : (i + 1).val = i.val + 1 := fin_add_one_val_of_lt (by omega)
        congr 1; exact Fin.ext (by dsimp only; rw [hi1, hk1]; dsimp [k]; omega)
    have hmid_eq : P.midEdge i = P₂.midEdge k := by simp only [midEdge, hvk, hvk1]
    have hedge_eq : P.edge i = P₂.edge k := by simp only [edge, hvk, hvk1]
    set Nu : ℝ := max ‖rightNormal (P.edge i)‖ 1
    have hNu : 0 < Nu := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨min δ₂ (r₀ / (2 * Nu)), lt_min hδ₂ (div_pos hr₀ (by positivity)), fun ε hε hε_lt ↦ ?_⟩
    have hε₂ : ε < δ₂ := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hP₁_near : ∀ sgn : ℝ, |sgn| = 1 →
        P₁.polyCross (P.midEdge i + (sgn * ε) • rightNormal (P.edge i)) = false := by
      intro sgn hsgn
      rw [← hmid_false]; symm
      apply P₁.polyCross_eq_of_seg_disjoint
      intro j; apply Set.disjoint_left.mpr
      intro z hz_seg hz_j
      rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, hzt⟩
      have hdist : dist z (P.midEdge i) < r₀ := by
        have h1 : z - P.midEdge i = (t * (sgn * ε)) • rightNormal (P.edge i) := by
          rw [← hzt]; ext <;> simp <;> ring
        rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hsgn, one_mul,
          abs_of_nonneg ht0, abs_of_pos hε]
        have hεr : ε * Nu < r₀ := by
          have hlt1 : ε < r₀ / (2 * Nu) := lt_of_lt_of_le hε_lt (min_le_right _ _)
          have := (lt_div_iff₀ (by positivity : 0 < 2 * Nu)).mp hlt1; nlinarith
        have hnr : ‖rightNormal (P.edge i)‖ ≤ Nu := le_max_left _ _
        have hte : t * ε ≤ ε := by nlinarith
        have := mul_le_mul hte hnr (norm_nonneg _) (le_of_lt hε)
        linarith
      exact hr₀_avoid (P.midEdge i) (Set.mem_singleton _) z hdist j (Finset.mem_univ j) hz_j
    constructor
    · rw [polyCross_split P hK hD hm2 hmhi hm_tri hm_max]
      have h1 := hP₁_near 1 (by norm_num); simp only [one_mul] at h1
      rw [h1, Bool.false_xor, hmid_eq, hedge_eq]; exact (hExt₂ ε hε hε₂).1
    · rw [polyCross_split P hK hD hm2 hmhi hm_tri hm_max]
      have h1 := hP₁_near (-1) (by norm_num)
      rw [neg_one_mul, neg_smul, ← sub_eq_add_neg] at h1
      rw [h1, Bool.false_xor, hmid_eq, hedge_eq]; exact (hExt₂ ε hε hε₂).2

/-- **Discrete Hopf Umlaufsatz (strong induction on `K ≥ 3`)**:
If `P : SimplePoly K` has lex-min vertex `0` with `0 < det2 (P.edge (0 - 1)) (P.edge 0)`,
then `P.turningSum = 2 * Real.pi ∧ P.HasRightExt`. -/
theorem turningSum_and_rightExt : ∀ {K : ℕ} [NeZero K] (P : SimplePoly K),
    (∀ j : Fin K, lexLe (P.v 0) (P.v j)) →
    0 < det2 (P.edge (0 - 1)) (P.edge 0) →
    P.turningSum = 2 * Real.pi ∧ P.HasRightExt := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro _ P hmin hpos
    have hK3 := P.hK
    by_cases hK_eq : K = 3
    · subst hK_eq
      have hD3 : 0 < det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) := by
        simp only [edge, sub_add_cancel, zero_add] at hpos
        have h2 : (0 : Fin 3) - 1 = 2 := rfl
        rw [h2] at hpos
        have : det2 (P.v 0 - P.v 2) (P.v 1 - P.v 0) = det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) := by
          simp [det2]; ring
        linarith
      exact turningSum_and_rightExt_three P hD3
    · have hK4 : 4 ≤ K := by omega
      have hD : 0 < det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by
        simp only [edge, sub_add_cancel, zero_add] at hpos
        have : det2 (P.v 0 - P.v (0 - 1)) (P.v 1 - P.v 0) =
            det2 (P.v 1 - P.v 0) (P.v (0 - 1) - P.v 0) := by simp [det2]; ring
        linarith
      -- Check if any vertex `P.v j` (`2 ≤ j ≤ K - 2`) lies in the ear triangle `T`:
      classical
      let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦
        2 ≤ j.val ∧ j.val ≤ K - 2 ∧ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j)
      by_cases hS : S.Nonempty
      · -- Case 2: Diagonal split at vertex `m ∈ S` maximizing `baryA`!
        obtain ⟨m, hmS, hm_max⟩ := S.exists_max_image
          (fun j ↦ baryA (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j)) hS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
        exact turningSum_and_rightExt_of_diagSplit P hK4 hmin hD hmS.1 hmS.2.1 hmS.2.2
          (fun j hj2 hjhi hjtri ↦ hm_max j (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hj2, hjhi, hjtri⟩))
          (fun {M} _ hM Q hQmin hQpos ↦ ih M hM Q hQmin hQpos)
      · -- Case 1: Ear cut!
        have hno : ∀ j : Fin K, 2 ≤ j.val → j.val ≤ K - 2 →
            ¬ InClosedTri (P.v 0) (P.v 1) (P.v (0 - 1)) (P.v j) := fun j hj2 hjhi htri ↦
          hS ⟨j, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨hj2, hjhi, htri⟩⟩
        exact turningSum_and_rightExt_of_earCut P hK4 hmin hD hno
          (by
            let _ : NeZero (K - 1) := ⟨by omega⟩
            exact fun Q hQmin hQpos ↦ ih (K - 1) (by omega) Q hQmin hQpos)

/-- If `P : SimplePoly K` has lex-min vertex `i₀` with `0 < det2 (P.edge (i₀ - 1)) (P.edge i₀)`,
then `P.turningSum = 2 * Real.pi`. -/
theorem turningSum_eq_two_pi_of_lexMin_pos {K : ℕ} [NeZero K] (P : SimplePoly K) {i₀ : Fin K}
    (hmin : ∀ j : Fin K, lexLe (P.v i₀) (P.v j))
    (hpos : 0 < det2 (P.edge (i₀ - 1)) (P.edge i₀)) :
    P.turningSum = 2 * Real.pi := by
  have h := turningSum_and_rightExt (P.shift i₀)
    (fun j ↦ by simp only [shift, zero_add]; exact hmin (j + i₀))
    (by
      have h1 : (P.shift i₀).edge (0 - 1) = P.edge (i₀ - 1) := by
        simp only [shift, edge, sub_add_cancel, zero_add]; congr 2; abel
      have h2 : (P.shift i₀).edge 0 = P.edge i₀ := by
        simp only [shift, edge, zero_add]; congr 2; abel
      rw [h1, h2]; exact hpos)
  rw [← P.turningSum_shift i₀]; exact h.1

/-- If `P : SimplePoly K` has lex-min vertex `i₀` with `det2 (P.edge (i₀ - 1)) (P.edge i₀) < 0`,
then `P.turningSum = -(2 * Real.pi)`. -/
theorem turningSum_eq_neg_two_pi_of_lexMin_neg {K : ℕ} [NeZero K] (P : SimplePoly K) {i₀ : Fin K}
    (hmin : ∀ j : Fin K, lexLe (P.v i₀) (P.v j))
    (hneg : det2 (P.edge (i₀ - 1)) (P.edge i₀) < 0) :
    P.turningSum = -(2 * Real.pi) := by
  have hK := P.hK
  set R := P.reverse
  set j₀ : Fin K := i₀.rev
  have hrev_add : ∀ a : Fin K, (a + 1).rev = a.rev - 1 := fun a ↦ by
    apply Fin.ext
    by_cases ha : a.val + 1 < K
    · rw [Fin.val_rev, fin_add_one_val_of_lt ha,
          fin_sub_one_val_of_pos (by rw [Fin.val_rev]; omega), Fin.val_rev]; omega
    · have ha' : a.val + 1 = K := by omega
      rw [fin_add_one_eq_zero ha']
      have harev : a.rev = 0 := Fin.ext (by rw [Fin.val_rev, Fin.val_zero]; omega)
      rw [harev, fin_zero_sub_one_val (K := K) (by omega), Fin.val_rev, Fin.val_zero]
  have hrev_sub : ∀ a : Fin K, (a - 1).rev = a.rev + 1 := fun a ↦ by
    have h := hrev_add (a - 1); rw [sub_add_cancel] at h
    have := congrArg (· + 1) h; simpa using this.symm
  have hj₀_pos : 0 < det2 (R.edge (j₀ - 1)) (R.edge j₀) := by
    have hrev_e1 : R.edge (j₀ - 1) = -P.edge i₀ := by
      simp only [R, reverse, edge, j₀, sub_add_cancel, Fin.rev_rev, hrev_sub, neg_sub]
    have hrev_e2 : R.edge j₀ = -P.edge (i₀ - 1) := by
      simp only [R, reverse, edge, j₀, Fin.rev_rev, hrev_add, sub_add_cancel, neg_sub]
    rw [hrev_e1, hrev_e2]
    have : det2 (-P.edge i₀) (-P.edge (i₀ - 1)) = -det2 (P.edge (i₀ - 1)) (P.edge i₀) := by
      simp [det2]; ring
    linarith
  have hR := turningSum_eq_two_pi_of_lexMin_pos R (i₀ := j₀)
    (fun j ↦ by simp only [R, reverse, j₀, Fin.rev_rev]; exact hmin j.rev) hj₀_pos
  have hrev := turningSum_reverse P
  change R.turningSum = -P.turningSum at hrev
  linarith

/-- **Discrete Hopf Umlaufsatz**: Every simple closed polygon `P : SimplePoly K` has
`P.turningSum = 2 * Real.pi ∨ P.turningSum = -(2 * Real.pi)`. -/
theorem turningSum_eq_pm_two_pi {K : ℕ} [NeZero K] (P : SimplePoly K) :
    P.turningSum = 2 * Real.pi ∨ P.turningSum = -(2 * Real.pi) := by
  obtain ⟨i₀, hi₀⟩ := P.exists_lexMin
  rcases lt_or_gt_of_ne (P.det2_ne_zero_of_lexMin hi₀) with hneg | hpos
  · exact Or.inr (turningSum_eq_neg_two_pi_of_lexMin_neg P hi₀ hneg)
  · exact Or.inl (turningSum_eq_two_pi_of_lexMin_pos P hi₀ hpos)

end SimplePoly

end Rwd
