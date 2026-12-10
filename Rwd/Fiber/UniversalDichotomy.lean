/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Fiber.PeriodicLift
public import Rwd.Fiber.RayCast
public import Rwd.Symmetries

/-!
# Theorem 1: Universal Planar Fiber Dichotomy (`n ≥ 4`, JCT-Free)

For any `m ≥ 3` (`n = m + 1 ≥ 4`) and any planar step list `e : Fin m → Plane` with
`S = ∑ i, e i ≠ 0` (representing `x = -S`) whose lifted vertices `P_0, …, P_{m-1}` have a unique
minimum `kMin` and unique maximum `kMax` of the height functional `p ↦ det2 S p`:

1. `not_isSimpleGap_of_both_extrema_simple`: if both extremal gaps `Q^(kMin)` and `Q^(kMax)` are
   simple, then NO other gap `k ∈ Fin m \ {kMin, kMax}` is simple.
2. `fiber_dichotomy_card`: the number of simple `x`-insertion gaps `f_x(C)` satisfies:
   - `f_x(C) ≤ m - 1 = n - 2` unconditionally, and
   - if both `Q^(kMin)` and `Q^(kMax)` are simple, then `f_x(C) = 2`.

The proof is 100% elementary and Jordan-Curve-Theorem-free, using `Rwd.Fiber.RayCast.chainWind`
on the open horizontal strip `(yMin, yMax)` after normalizing `S ↦ (1, 0)` via `GL₂(ℝ)`.
-/

@[expose] public section

namespace Rwd

namespace Fiber

section Normalized

variable {m : ℕ} (e : Fin m → Plane)

/-- Step 1 (near `P_0`): for small `ε > 0`, `p_ε = (1 - ε) P_0 + ε P_1` has
`chainWind β p_ε = -1`. -/
private lemma chainWind_near_min (hm : 3 ≤ m)
    (hS : periodSum e = (1, 0))
    {kMax : ℕ} (hkMax1 : 2 ≤ kMax) (hkMax2 : kMax < m)
    (hMin : ∀ j, 0 < j → j < m → 0 < (liftVert e (by omega) j).2)
    :
    let hm0 : 0 < m := by omega
    let V : ℕ → Plane := fun i => liftVert e hm0 (kMax + i)
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      let p : Plane := liftVert e hm0 0 + ε • (liftVert e hm0 1 - liftVert e hm0 0)
      0 < p.2 ∧ p.2 < (liftVert e hm0 kMax).2 ∧ chainWind V (m - kMax) p = -1 := by
  have hm0 : 0 < m := by omega
  let V : ℕ → Plane := fun i => liftVert e hm0 (kMax + i)
  let L : ℕ := m - kMax
  have hL : 1 ≤ L := by omega
  -- Positive lower bound `yLo` on `.2` of `P_1, ..., P_{m-1}`
  have hpos_set : (Finset.Ico 1 m).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let yLo : ℝ := (Finset.Ico 1 m).inf' hpos_set (fun j => (liftVert e hm0 j).2)
  have hyLo_pos : 0 < yLo := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact hMin j hj.1 hj.2
  have hyLo_le : ∀ j, 1 ≤ j → j < m → yLo ≤ (liftVert e hm0 j).2 := fun j hj1 hj2 =>
    Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)
  have hP1 : 0 < (liftVert e hm0 1).2 := hMin 1 (by omega) (by omega)
  have hPm1 : 0 < (liftVert e hm0 (m - 1)).2 := hMin (m - 1) (by omega) (by omega)
  have hPm : liftVert e hm0 m = (1, 0) := by rw [liftVert_m, hS]
  have hP0 : liftVert e hm0 0 = 0 := liftVert_zero e hm0
  -- Choose `ε ∈ (0, 1)` small enough that `ε * P_1.2 < yLo` and `det2 < 0`
  let D : ℝ := |det2 (liftVert e hm0 1) (liftVert e hm0 m - liftVert e hm0 (m - 1))| + 1
  have hD : 0 < D := by positivity
  let ε : ℝ := min (1 / 2) (min (yLo / (2 * (liftVert e hm0 1).2))
    ((liftVert e hm0 (m - 1)).2 / (2 * D)))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num)
      (lt_min (div_pos hyLo_pos (by linarith)) (div_pos hPm1 (by linarith)))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_y : ε * (liftVert e hm0 1).2 < yLo := by
    have h1 : ε ≤ yLo / (2 * (liftVert e hm0 1).2) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : ε * (2 * (liftVert e hm0 1).2) ≤ yLo := (le_div_iff₀ (by linarith)).mp h1
    linarith
  have hε_det : ε * D < (liftVert e hm0 (m - 1)).2 := by
    have h1 : ε ≤ (liftVert e hm0 (m - 1)).2 / (2 * D) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : ε * (2 * D) ≤ (liftVert e hm0 (m - 1)).2 := (le_div_iff₀ (by linarith)).mp h1
    linarith
  let p : Plane := liftVert e hm0 0 + ε • (liftVert e hm0 1 - liftVert e hm0 0)
  have hp_eq : p = ε • liftVert e hm0 1 := by simp [p, hP0]
  have hp2 : p.2 = ε * (liftVert e hm0 1).2 := by simp [hp_eq]
  have hp2_pos : 0 < p.2 := by rw [hp2]; positivity
  have hp2_lt_yLo : p.2 < yLo := by rw [hp2]; exact hε_y
  have hp2_lt_max : p.2 < (liftVert e hm0 kMax).2 :=
    lt_of_lt_of_le hp2_lt_yLo (hyLo_le kMax (by omega) hkMax2)
  refine ⟨ε, hε_pos, hε_lt1, hp2_pos, hp2_lt_max, ?_⟩
  -- Evaluate `chainWind V L p`: only the last term `i = L - 1` is nonzero (`= -1`)
  have hsum : chainWind V L p =
      ∑ i ∈ Finset.range (L - 1), edgeWind (V i) (V (i + 1)) p +
        edgeWind (V (L - 1)) (V L) p := by
    have hL_eq : L = (L - 1) + 1 := by omega
    conv_lhs => rw [chainWind, hL_eq, Finset.sum_range_succ, ← hL_eq]
  rw [hsum]
  have hzeros : ∑ i ∈ Finset.range (L - 1), edgeWind (V i) (V (i + 1)) p = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    unfold edgeWind
    apply segCross0_eq_zero_of_pos
    · have h1 : yLo ≤ (V i).2 := hyLo_le (kMax + i) (by omega) (by omega)
      simp only [Prod.snd_sub]; linarith
    · have h2 : yLo ≤ (V (i + 1)).2 := hyLo_le (kMax + (i + 1)) (by omega) (by omega)
      simp only [Prod.snd_sub]; linarith
  rw [hzeros, zero_add]
  have hV_last1 : V (L - 1) = liftVert e hm0 (m - 1) := by
    dsimp [V, L]; congr 1; omega
  have hV_last2 : V L = liftVert e hm0 m := by
    dsimp [V, L]; congr 1; omega
  rw [hV_last1, hV_last2]
  have hu : 0 < (liftVert e hm0 (m - 1) - p).2 := by
    have h1 : yLo ≤ (liftVert e hm0 (m - 1)).2 := hyLo_le (m - 1) (by omega) (by omega)
    simp only [Prod.snd_sub]; linarith
  have hv : (liftVert e hm0 m - p).2 ≤ 0 := by
    simp only [Prod.snd_sub, hPm]; linarith
  have hdet_neg : det2 (liftVert e hm0 (m - 1) - p) (liftVert e hm0 m - p) < 0 := by
    have hexpand : det2 (liftVert e hm0 (m - 1) - p) (liftVert e hm0 m - p) =
        -(liftVert e hm0 (m - 1)).2 -
          ε * det2 (liftVert e hm0 1) (liftVert e hm0 m - liftVert e hm0 (m - 1)) := by
      rw [hp_eq]
      simp only [det2, hPm, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hexpand]
    have habs :
        -ε * det2 (liftVert e hm0 1) (liftVert e hm0 m - liftVert e hm0 (m - 1)) ≤ ε * D := by
      have hle : -det2 (liftVert e hm0 1) (liftVert e hm0 m - liftVert e hm0 (m - 1)) ≤ D :=
        le_trans (neg_le_abs _) (by linarith)
      nlinarith
    linarith
  unfold edgeWind segCross0
  split_ifs with h1 h2
  · exact (not_le.mpr hu h1.1).elim
  · rfl
  · exact (h2 ⟨hv, hu, hdet_neg⟩).elim

/-- Step 2 (near `P_{kMax + m}`): for small `ε > 0`,
`q_ε = (1 - ε) P_{kMax + m} + ε P_{kMax + m - 1}` has `chainWind β q_ε = 0`. -/
private lemma chainWind_near_max_shift (hm : 3 ≤ m)
    (hS : periodSum e = (1, 0))
    {kMax : ℕ} (hkMax1 : 2 ≤ kMax) (hkMax2 : kMax < m)
    (hMin : ∀ j, 0 < j → j < m → 0 < (liftVert e (by omega) j).2)
    (hMax : ∀ j, j < m → j ≠ kMax →
      (liftVert e (by omega) j).2 < (liftVert e (by omega) kMax).2) :
    let hm0 : 0 < m := by omega
    let V : ℕ → Plane := fun i => liftVert e hm0 (kMax + i)
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      let q : Plane := liftVert e hm0 (kMax + m) +
        ε • (liftVert e hm0 (kMax - 1 + m) - liftVert e hm0 (kMax + m))
      0 < q.2 ∧ q.2 < (liftVert e hm0 kMax).2 ∧ chainWind V (m - kMax) q = 0 := by
  have hm0 : 0 < m := by omega
  let V : ℕ → Plane := fun i => liftVert e hm0 (kMax + i)
  let L : ℕ := m - kMax
  have hL : 1 ≤ L := by omega
  let yMax : ℝ := (liftVert e hm0 kMax).2
  have hyMax_pos : 0 < yMax := hMin kMax (by omega) hkMax2
  -- Strict upper bound `yHi < yMax` on `.2` of `P_0, ..., P_m` excluding `kMax`
  have hset_ne : ((Finset.range m).erase kMax).Nonempty :=
    ⟨0, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
  let yHi : ℝ := ((Finset.range m).erase kMax).sup' hset_ne (fun j => (liftVert e hm0 j).2)
  have hyHi_lt : yHi < yMax := by
    rw [Finset.sup'_lt_iff]
    intro j hj
    rw [Finset.mem_erase, Finset.mem_range] at hj
    exact hMax j hj.2 hj.1
  have hyHi_le : ∀ j, j < m → j ≠ kMax → (liftVert e hm0 j).2 ≤ yHi := fun j hj1 hj2 =>
    Finset.le_sup' (fun r => (liftVert e hm0 r).2)
      (Finset.mem_erase.mpr ⟨hj2, Finset.mem_range.mpr hj1⟩)
  have hPk1_lt : (liftVert e hm0 (kMax - 1)).2 < yMax := hMax (kMax - 1) (by omega) (by omega)
  have hPkp1_lt : (liftVert e hm0 (kMax + 1)).2 < yMax := by
    by_cases hkm : kMax + 1 < m
    · exact hMax (kMax + 1) hkm (by omega)
    · have heq : kMax + 1 = m := by omega
      rw [heq, liftVert_m, hS]; exact hyMax_pos
  have hdiff_pos : 0 < yMax - (liftVert e hm0 (kMax - 1)).2 := by linarith
  have hgap_pos : 0 < yMax - (liftVert e hm0 (kMax + 1)).2 := by linarith
  -- Displacement vector `w = P_{kMax-1} - P_{kMax}`
  let w : Plane := liftVert e hm0 (kMax - 1) - liftVert e hm0 kMax
  have hw2 : w.2 = (liftVert e hm0 (kMax - 1)).2 - yMax := rfl
  let D : ℝ := |det2 w (liftVert e hm0 (kMax + 1) - liftVert e hm0 kMax)| + 1
  have hD : 0 < D := by positivity
  let ε : ℝ := min (1 / 2) (min ((yMax - max 0 yHi) / (2 * (yMax - (liftVert e hm0 (kMax - 1)).2)))
    ((yMax - (liftVert e hm0 (kMax + 1)).2) / (2 * D)))
  have hymax_gt : 0 < yMax - max 0 yHi := by
    have : max 0 yHi < yMax := max_lt hyMax_pos hyHi_lt
    linarith
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (lt_min (div_pos hymax_gt (by linarith)) (div_pos hgap_pos (by linarith)))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_y : ε * (yMax - (liftVert e hm0 (kMax - 1)).2) < yMax - max 0 yHi := by
    have h1 : ε ≤ (yMax - max 0 yHi) / (2 * (yMax - (liftVert e hm0 (kMax - 1)).2)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : ε * (2 * (yMax - (liftVert e hm0 (kMax - 1)).2)) ≤ yMax - max 0 yHi :=
      (le_div_iff₀ (by linarith)).mp h1
    linarith
  have hε_det : ε * D < yMax - (liftVert e hm0 (kMax + 1)).2 := by
    have h1 : ε ≤ (yMax - (liftVert e hm0 (kMax + 1)).2) / (2 * D) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : ε * (2 * D) ≤ yMax - (liftVert e hm0 (kMax + 1)).2 :=
      (le_div_iff₀ (by linarith)).mp h1
    linarith
  let q : Plane := liftVert e hm0 (kMax + m) +
    ε • (liftVert e hm0 (kMax - 1 + m) - liftVert e hm0 (kMax + m))
  have hq_eq : q = liftVert e hm0 kMax + (1, 0) + ε • w := by
    dsimp [q, w]
    rw [liftVert_add_m, liftVert_add_m, hS]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hq2 : q.2 = yMax - ε * (yMax - (liftVert e hm0 (kMax - 1)).2) := by
    rw [hq_eq]; simp only [w, yMax, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
  have hq2_gt_max : max 0 yHi < q.2 := by rw [hq2]; linarith
  have hq2_pos : 0 < q.2 := lt_of_le_of_lt (le_max_left _ _) hq2_gt_max
  have hq2_gt_yHi : yHi < q.2 := lt_of_le_of_lt (le_max_right _ _) hq2_gt_max
  have hq2_lt_yMax : q.2 < yMax := by rw [hq2]; nlinarith
  refine ⟨ε, hε_pos, hε_lt1, hq2_pos, hq2_lt_yMax, ?_⟩
  -- Every term of `chainWind V L q` is `0`!
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0
    change edgeWind (V 0) (V 1) q = 0
    have hV0 : V 0 = liftVert e hm0 kMax := by simp [V]
    have hV1 : V 1 = liftVert e hm0 (kMax + 1) := by simp [V]
    rw [hV0, hV1]
    have hdet_pos : 0 < det2 (liftVert e hm0 kMax - q) (liftVert e hm0 (kMax + 1) - q) := by
      have hexpand : det2 (liftVert e hm0 kMax - q) (liftVert e hm0 (kMax + 1) - q) =
          (yMax - (liftVert e hm0 (kMax + 1)).2) -
            ε * det2 w (liftVert e hm0 (kMax + 1) - liftVert e hm0 kMax) := by
        rw [hq_eq]
        simp only [det2, yMax, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hexpand]
      have habs : ε * det2 w (liftVert e hm0 (kMax + 1) - liftVert e hm0 kMax) ≤ ε * D := by
        have hle : det2 w (liftVert e hm0 (kMax + 1) - liftVert e hm0 kMax) ≤ D :=
          le_trans (le_abs_self _) (by linarith)
        nlinarith
      linarith
    have hu_pos : 0 < (liftVert e hm0 kMax - q).2 := by
      simp only [Prod.snd_sub]; exact sub_pos.mpr hq2_lt_yMax
    unfold edgeWind segCross0
    split_ifs with h1 h2
    · exact (not_le.mpr hu_pos h1.1).elim
    · exact (not_lt.mpr hdet_pos.le h2.2.2).elim
    · rfl
  · unfold edgeWind
    apply segCross0_eq_zero_of_le
    · have hle : (V i).2 ≤ yHi := hyHi_le (kMax + i) (by omega) (by omega)
      simp only [Prod.snd_sub]; linarith
    · by_cases hlt : kMax + (i + 1) < m
      · have hle : (V (i + 1)).2 ≤ yHi := hyHi_le (kMax + (i + 1)) hlt (by omega)
        simp only [Prod.snd_sub]; linarith
      · have heq : kMax + (i + 1) = m := by omega
        have h0 : (V (i + 1)).2 = 0 := by dsimp [V]; rw [heq, liftVert_m, hS]
        simp only [Prod.snd_sub]; linarith

/-- **Core Normalized Theorem (Left Arc `0 < k < kMax`)**: under `periodSum e = (1, 0)` with
strict minimum at `0` and strict maximum at `kMax`, if `Q^(0)` and `Q^(kMax)` are both simple,
then no gap `0 < k < kMax` is simple. -/
theorem not_isSimpleGap_of_lt_kMax (he : ∀ i, e i ≠ 0) (hm : 3 ≤ m)
    (hS : periodSum e = (1, 0))
    {kMax : ℕ} (hkMax1 : 0 < kMax) (hkMax2 : kMax < m)
    (hMin : ∀ j, 0 < j → j < m → 0 < (liftVert e (by omega) j).2)
    (hMax : ∀ j, j < m → j ≠ kMax →
      (liftVert e (by omega) j).2 < (liftVert e (by omega) kMax).2)
    (hSimp0 : IsSimpleGap e he (by rw [hS]; simp) (by omega) 0)
    (hSimpMax : IsSimpleGap e he (by rw [hS]; simp) (by omega) kMax)
    {k : ℕ} (hk1 : 0 < k) (hk2 : k < kMax) :
    ¬ IsSimpleGap e he (by rw [hS]; simp) (by omega) k := by
  have hm0 : 0 < m := by omega
  have hSne : periodSum e ≠ 0 := by rw [hS]; simp
  have hkMax_ge2 : 2 ≤ kMax := by omega
  let V : ℕ → Plane := fun i => liftVert e hm0 (kMax + i)
  let L : ℕ := m - kMax
  let yMax : ℝ := (liftVert e hm0 kMax).2
  have hV0 : (V 0).2 ≤ 0 ∨ yMax ≤ (V 0).2 := Or.inr (by simp [V, yMax])
  have hVL : (V L).2 ≤ 0 ∨ yMax ≤ (V L).2 := Or.inl (by
    have h : kMax + L = m := by omega
    dsimp [V]; rw [h, liftVert_m, hS])
  -- 1. `chainWind V L P_k = -1`
  obtain ⟨ε₁, hε₁0, hε₁1, hp2_0, hp2_max, hwind_p⟩ :=
    chainWind_near_min e hm hS hkMax_ge2 hkMax2 hMin
  set p : Plane := liftVert e hm0 0 + ε₁ • (liftVert e hm0 1 - liftVert e hm0 0)
  have hwind_P1 : chainWind V L (liftVert e hm0 1) = -1 := by
    have hdisj_p1 : ∀ i < L,
        Disjoint (closedSeg p (liftVert e hm0 1)) (closedSeg (V i) (V (i + 1))) := by
      intro i hi
      have hsub : closedSeg p (liftVert e hm0 1) ⊆ liftEdge e hm0 0 := by
        rintro z ⟨t, ht, rfl⟩
        refine ⟨ε₁ + t * (1 - ε₁), ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, ?_⟩
        ext <;> simp only [p, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hd : Disjoint (liftEdge e hm0 0) (liftEdge e hm0 (kMax + i)) := by
        simpa using disjoint_liftEdge_of_isSimpleGap e he hSne (by omega) hSimp0
          (i := 0) (j := kMax + i) (by omega) (by omega) (by omega)
      exact Disjoint.mono_left hsub hd
    have hP1_strip : 0 < (liftVert e hm0 1).2 ∧ (liftVert e hm0 1).2 < yMax :=
      ⟨hMin 1 (by omega) (by omega), hMax 1 (by omega) (by omega)⟩
    rw [chainWind_eq_of_strip ⟨hp2_0, hp2_max⟩ hP1_strip hV0 hVL hdisj_p1, hwind_p]
  have hwind_Pk : ∀ r, 1 ≤ r → r < kMax → chainWind V L (liftVert e hm0 r) = -1 := by
    intro r hr1 hr2
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; exact hwind_P1
      · have hprev := ih (by omega) (by omega)
        have hr_strip : 0 < (liftVert e hm0 r).2 ∧ (liftVert e hm0 r).2 < yMax :=
          ⟨hMin r (by omega) (by omega), hMax r (by omega) (by omega)⟩
        have hr1_strip : 0 < (liftVert e hm0 (r + 1)).2 ∧ (liftVert e hm0 (r + 1)).2 < yMax :=
          ⟨hMin (r + 1) (by omega) (by omega), hMax (r + 1) (by omega) (by omega)⟩
        have hdisj_r : ∀ i < L, Disjoint (liftEdge e hm0 r) (closedSeg (V i) (V (i + 1))) := by
          intro i hi
          have hd := disjoint_liftEdge_of_isSimpleGap e he hSne (by omega)
            hSimp0 (i := r) (j := kMax + i) (by omega) (by omega) (by omega)
          simpa [V, liftEdge, Nat.add_assoc] using hd
        rw [chainWind_eq_of_strip hr_strip hr1_strip hV0 hVL hdisj_r, hprev]
  -- 2. `chainWind V L P_{k + m} = 0`
  obtain ⟨ε₂, hε₂0, hε₂1, hq2_0, hq2_max, hwind_q⟩ :=
    chainWind_near_max_shift e hm hS hkMax_ge2 hkMax2 hMin hMax
  set q : Plane := liftVert e hm0 (kMax + m) +
    ε₂ • (liftVert e hm0 (kMax - 1 + m) - liftVert e hm0 (kMax + m))
  have hwind_Pm1 : chainWind V L (liftVert e hm0 (kMax - 1 + m)) = 0 := by
    have hdisj_q : ∀ i < L, Disjoint (closedSeg q (liftVert e hm0 (kMax - 1 + m)))
        (closedSeg (V i) (V (i + 1))) := by
      intro i hi
      have hsub : closedSeg q (liftVert e hm0 (kMax - 1 + m)) ⊆ liftEdge e hm0 (kMax - 1 + m) := by
        rintro z ⟨t, ht, rfl⟩
        have heq_idx : kMax - 1 + m + 1 = kMax + m := by omega
        rw [liftEdge, heq_idx]
        refine ⟨(1 - ε₂) * (1 - t), ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, ?_⟩
        ext <;> simp only [q, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hd : Disjoint (liftEdge e hm0 (kMax + i)) (liftEdge e hm0 (kMax - 1 + m)) := by
        have h1 : kMax + (m - 1) = kMax - 1 + m := by omega
        rw [← h1]
        exact disjoint_liftEdge_of_isSimpleGap e he hSne (by omega) hSimpMax
          (i := i) (j := m - 1) (by omega) (by omega) (by omega)
      exact Disjoint.mono_left hsub hd.symm
    have hstrip : 0 < (liftVert e hm0 (kMax - 1 + m)).2 ∧
        (liftVert e hm0 (kMax - 1 + m)).2 < yMax := by
      rw [liftVert_add_m, hS]
      exact ⟨by simpa using hMin (kMax - 1) (by omega) (by omega),
        by simpa using hMax (kMax - 1) (by omega) (by omega)⟩
    rw [chainWind_eq_of_strip ⟨hq2_0, hq2_max⟩ hstrip hV0 hVL hdisj_q, hwind_q]
  have hwind_Pkm : ∀ d, d ≤ kMax - 1 - k →
      chainWind V L (liftVert e hm0 (kMax - 1 - d + m)) = 0 := by
    intro d hd
    induction d with
    | zero => simpa using hwind_Pm1
    | succ d ih =>
      have hprev := ih (by omega)
      set r : ℕ := kMax - 1 - (d + 1)
      have hr_eq : kMax - 1 - d = r + 1 := by omega
      have hstrip1 :
          0 < (liftVert e hm0 (r + 1 + m)).2 ∧ (liftVert e hm0 (r + 1 + m)).2 < yMax := by
        rw [liftVert_add_m, hS]
        exact ⟨by simpa using hMin (r + 1) (by omega) (by omega),
          by simpa using hMax (r + 1) (by omega) (by omega)⟩
      have hstrip2 : 0 < (liftVert e hm0 (r + m)).2 ∧ (liftVert e hm0 (r + m)).2 < yMax := by
        rw [liftVert_add_m, hS]
        exact ⟨by simpa using hMin r (by omega) (by omega),
          by simpa using hMax r (by omega) (by omega)⟩
      have hdisj_r : ∀ i < L, Disjoint (closedSeg (liftVert e hm0 (r + 1 + m))
          (liftVert e hm0 (r + m))) (closedSeg (V i) (V (i + 1))) := by
        intro i hi
        rw [closedSeg_symm]
        have heq_idx : r + 1 + m = r + m + 1 := by omega
        rw [heq_idx]
        have h1 : kMax + (m - kMax + r) = r + m := by omega
        have hd' : Disjoint (liftEdge e hm0 (kMax + i)) (liftEdge e hm0 (kMax + (m - kMax + r))) :=
          disjoint_liftEdge_of_isSimpleGap e he hSne (by omega) hSimpMax
            (i := i) (j := m - kMax + r) (by omega) (by omega) (by omega)
        rw [h1] at hd'
        exact hd'.symm
      rw [hr_eq] at hprev
      exact (chainWind_eq_of_strip hstrip1 hstrip2 hV0 hVL hdisj_r).trans hprev
  -- 3. Compare `chainWind` at `P_k` (`-1`) and `P_{k+m}` (`0`) to force a crossing with `X_k`
  intro hSimpK
  have hw1 : chainWind V L (liftVert e hm0 k) = -1 := hwind_Pk k hk1 hk2
  have hw2 : chainWind V L (liftVert e hm0 (k + m)) = 0 := by
    have h := hwind_Pkm (kMax - 1 - k) le_rfl
    have heq : kMax - 1 - (kMax - 1 - k) + m = k + m := by omega
    rwa [heq] at h
  have hPk_strip : 0 < (liftVert e hm0 k).2 ∧ (liftVert e hm0 k).2 < yMax :=
    ⟨hMin k hk1 (by omega), hMax k (by omega) (by omega)⟩
  have hPkm_strip : 0 < (liftVert e hm0 (k + m)).2 ∧ (liftVert e hm0 (k + m)).2 < yMax := by
    rw [liftVert_add_m, hS]
    exact ⟨by simpa using hPk_strip.1, by simpa using hPk_strip.2⟩
  obtain ⟨i, hi, hinter⟩ := exists_inter_of_chainWind_ne hPkm_strip hPk_strip hV0 hVL (by omega)
  have hdisj_k : Disjoint (liftEdge e hm0 (k + (kMax - k + i))) (chord e hm0 k) :=
    disjoint_liftEdge_chord_of_isSimpleGap e he hSne (by omega) hSimpK (by omega) (by omega)
  have hidx : k + (kMax - k + i) = kMax + i := by omega
  rw [hidx] at hdisj_k
  exact hinter hdisj_k.symm

end Normalized

/-! ### Symmetry Reductions (Vertical Reflection, Cyclic Shift, and `GL₂(ℝ)` Normalization) -/

/-- Vertical reflection `(x, y) ↦ (x, -y)` as a `GL₂(ℝ)` linear equivalence. -/
def reflYEquiv : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma liftVert_mapLinear {m : ℕ} (e : Fin m → Plane) (A : Plane ≃ₗ[ℝ] Plane) (hm : 0 < m)
    (j : ℕ) :
    liftVert (fun i => A (e i)) hm j = A (liftVert e hm j) := by
  induction j with
  | zero => simp [liftVert]
  | succ k ih => simp [liftVert_succ, periodicStep, ih, map_add]

lemma periodSum_mapLinear {m : ℕ} (e : Fin m → Plane) (A : Plane ≃ₗ[ℝ] Plane) :
    periodSum (fun i => A (e i)) = A (periodSum e) := by
  simp [periodSum, map_sum]

private lemma stepList_ext {n : ℕ} {s₁ s₂ : StepList n} (h : s₁.steps = s₂.steps) : s₁ = s₂ := by
  cases s₁; cases s₂; congr

/-- `IsSimpleGap` is invariant under any invertible linear map `A : Plane ≃ₗ[ℝ] Plane`. -/
lemma isSimpleGap_mapLinear_iff {m : ℕ} (e : Fin m → Plane) (he : ∀ i, e i ≠ 0)
    (hS : periodSum e ≠ 0) (hm : 0 < m) (A : Plane ≃ₗ[ℝ] Plane)
    (he' : ∀ i, A (e i) ≠ 0) (hS' : periodSum (fun i => A (e i)) ≠ 0) (k : ℕ) :
    IsSimpleGap (fun i => A (e i)) he' hS' hm k ↔ IsSimpleGap e he hS hm k := by
  have heq : insertStepList (fun i => A (e i)) he' hS' =
      (insertStepList e he hS).mapLinear A := by
    apply stepList_ext
    ext i
    · refine Fin.lastCases ?_ ?_ i
      · simp [insertStepList, StepList.mapLinear, periodSum_mapLinear]
      · intro j; simp [insertStepList, StepList.mapLinear]
    · refine Fin.lastCases ?_ ?_ i
      · simp [insertStepList, StepList.mapLinear, periodSum_mapLinear]
      · intro j; simp [insertStepList, StepList.mapLinear]
  unfold IsSimpleGap
  rw [heq]
  exact (insertStepList e he hS).isSimpleWalk_mapLinear A (insertPerm hm k)

/-- Cyclically shifted step list `i ↦ e ((i + shift) mod m)`. -/
def shiftSteps {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) (shift : ℕ) : Fin m → Plane :=
  fun i => e ⟨(shift + i.val) % m, Nat.mod_lt _ hm⟩

lemma periodSum_shiftSteps {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) (shift : ℕ) :
    periodSum (shiftSteps e hm shift) = periodSum e := by
  unfold periodSum shiftSteps
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun i => ⟨(shift + i.val) % m, Nat.mod_lt _ hm⟩
      invFun := fun j => ⟨(j.val + m - shift % m) % m, Nat.mod_lt _ hm⟩
      left_inv := fun i => by
        ext; dsimp only
        have hsh : shift % m < m := Nat.mod_lt shift hm
        have h1 : (shift + i.val) % m = (shift % m + i.val) % m := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
        rw [h1]
        by_cases hlt : shift % m + i.val < m
        · rw [Nat.mod_eq_of_lt hlt, show shift % m + i.val + m - shift % m = i.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have h2 : (shift % m + i.val) % m = shift % m + i.val - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h2, show shift % m + i.val - m + m - shift % m = i.val by omega,
            Nat.mod_eq_of_lt i.isLt]
      right_inv := fun j => by
        ext; dsimp only
        have hsh : shift % m < m := Nat.mod_lt shift hm
        have h1 : (shift + (j.val + m - shift % m) % m) % m =
            (shift % m + (j.val + m - shift % m)) % m := by
          calc (shift + (j.val + m - shift % m) % m) % m
              = (shift % m + (j.val + m - shift % m) % m % m) % m := Nat.add_mod _ _ _
            _ = (shift % m % m + (j.val + m - shift % m) % m) % m := by
              rw [Nat.mod_mod, Nat.mod_mod]
            _ = (shift % m + (j.val + m - shift % m)) % m := (Nat.add_mod _ _ _).symm
        rw [h1, show shift % m + (j.val + m - shift % m) = j.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
  exact Equiv.sum_comp σ e

lemma liftVert_shiftSteps {m : ℕ} (e : Fin m → Plane) (hm : 0 < m) (shift j : ℕ) :
    liftVert (shiftSteps e hm shift) hm j = liftVert e hm (shift + j) - liftVert e hm shift := by
  induction j with
  | zero => simp [liftVert]
  | succ k ih =>
    rw [liftVert_succ, ih, Nat.add_succ, liftVert_succ]
    have hstep : periodicStep (shiftSteps e hm shift) hm k = periodicStep e hm (shift + k) := by
      simp [periodicStep, shiftSteps, Nat.add_mod]
    rw [hstep]
    abel

lemma isSimpleGap_shiftSteps_iff {m : ℕ} (e : Fin m → Plane) (he : ∀ i, e i ≠ 0)
    (hS : periodSum e ≠ 0) (hm : 0 < m) (shift : ℕ)
    (he' : ∀ i, shiftSteps e hm shift i ≠ 0) (hS' : periodSum (shiftSteps e hm shift) ≠ 0) (k : ℕ) :
    IsSimpleGap (shiftSteps e hm shift) he' hS' hm k ↔ IsSimpleGap e he hS hm (shift + k) := by
  let τ : Equiv.Perm (Fin (m + 1)) := insertPerm hm shift
  have hrelabel : insertStepList (shiftSteps e hm shift) he' hS' =
      (insertStepList e he hS).relabel τ := by
    apply stepList_ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [insertStepList, StepList.relabel, τ, insertPerm, periodSum_shiftSteps]
    · intro j
      have hτ : τ j.castSucc = Fin.castSucc ⟨(shift + j.val) % m, Nat.mod_lt _ hm⟩ := by
        simp [τ, insertPerm, j.isLt]
      simp only [insertStepList, StepList.relabel, hτ, Fin.snoc_castSucc, shiftSteps]
  have hcomp : τ * insertPerm hm k = insertPerm hm (shift + k) := by
    ext i
    change (τ (insertPerm hm k i)).val = (insertPerm hm (shift + k) i).val
    by_cases hi : i.val < m
    · have h1 : (insertPerm hm k i).val = (k + i.val) % m := by
        simp [insertPerm, hi]
      have h2 : (τ (insertPerm hm k i)).val = (shift + (k + i.val) % m) % m := by
        simp [τ, insertPerm, hi, Nat.mod_lt _ hm]
      have h3 : (insertPerm hm (shift + k) i).val = (shift + k + i.val) % m := by
        simp [insertPerm, hi]
      rw [h2, h3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    · have hil : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hil
      simp [τ, insertPerm]
  unfold IsSimpleGap
  rw [hrelabel, StepList.isSimpleWalk_relabel, hcomp]

/-- **Theorem 1 (Coordinate-Free Universal Planar Fiber Dichotomy, `n ≥ 4`, JCT-Free)**:
For any `m ≥ 3` (`n = m + 1 ≥ 4`) and any planar step list `e : Fin m → Plane` with
`S = ∑ i, e i ≠ 0`, suppose `kMin, kMax < m` (`kMin ≠ kMax`) are the unique minimizer and
maximizer of `j ↦ det2 S (P_j)` on `{0, …, m - 1}`. If both extremal gaps `Q^(kMin)` and
`Q^(kMax)` are simple, then NO other gap `k < m` (`k ≠ kMin`, `k ≠ kMax`) is simple. -/
theorem not_isSimpleGap_of_both_extrema_simple {m : ℕ} (e : Fin m → Plane) (he : ∀ i, e i ≠ 0)
    (hS : periodSum e ≠ 0) (hm : 3 ≤ m)
    {kMin kMax : ℕ} (hkMin : kMin < m) (hkMax : kMax < m) (hne_ext : kMin ≠ kMax)
    (hMin : ∀ j, j < m → j ≠ kMin →
      det2 (periodSum e) (liftVert e (by omega) kMin) <
        det2 (periodSum e) (liftVert e (by omega) j))
    (hMax : ∀ j, j < m → j ≠ kMax →
      det2 (periodSum e) (liftVert e (by omega) j) <
        det2 (periodSum e) (liftVert e (by omega) kMax))
    (hSimpMin : IsSimpleGap e he hS (by omega) kMin)
    (hSimpMax : IsSimpleGap e he hS (by omega) kMax)
    {k : ℕ} (hk : k < m) (hk1 : k ≠ kMin) (hk2 : k ≠ kMax) :
    ¬ IsSimpleGap e he hS (by omega) k := by
  have hm0 : 0 < m := by omega
  -- 1. Build `A ∈ GL₂(ℝ)` sending `S ↦ (1, 0)` and `p ↦ (·, det2 S p / ‖S‖²)`
  set S : Plane := periodSum e
  let w : Plane := (-S.2, S.1)
  have hdet_pos : 0 < det2 S w := by
    have hsq : S.1 ^ 2 + S.2 ^ 2 ≠ 0 := fun h0 =>
      hS (Prod.ext (by simp; nlinarith) (by simp; nlinarith))
    have : det2 S w = S.1 ^ 2 + S.2 ^ 2 := by unfold det2 w; ring
    rw [this]; exact lt_of_le_of_ne (by positivity) hsq.symm
  let A : Plane ≃ₗ[ℝ] Plane := (linearEquivOfDet2 S w hdet_pos.ne').symm
  have hAS : A S = (1, 0) := by
    apply (linearEquivOfDet2 S w hdet_pos.ne').injective
    simp [A]
  have hAy : ∀ p : Plane, (A p).2 = det2 S p / det2 S w := fun _ => rfl
  -- 2. Apply `A` and shift by `kMin` so `S' = (1, 0)` and `0` is the unique minimum
  let e1 : Fin m → Plane := shiftSteps (fun i => A (e i)) hm0 kMin
  have he1 : ∀ i, e1 i ≠ 0 := fun i => A.map_ne_zero_iff.mpr (he _)
  have hS1 : periodSum e1 = (1, 0) := by
    rw [periodSum_shiftSteps, periodSum_mapLinear, hAS]
  have hS1ne : periodSum e1 ≠ 0 := by rw [hS1]; simp
  have hy1 : ∀ r, (liftVert e1 hm0 r).2 =
      (det2 S (liftVert e hm0 (kMin + r)) - det2 S (liftVert e hm0 kMin)) / det2 S w := by
    intro r
    rw [liftVert_shiftSteps, liftVert_mapLinear, liftVert_mapLinear]
    simp only [Prod.snd_sub, hAy, sub_div]
  have hdet_mod : ∀ j, det2 S (liftVert e hm0 (j + m)) = det2 S (liftVert e hm0 j) := by
    intro j
    rw [liftVert_add_m, det2_add_right, det2_self, add_zero]
  have hdet_wrap : ∀ j, det2 S (liftVert e hm0 j) = det2 S (liftVert e hm0 (j % m)) := by
    intro j
    have hdiv := Nat.div_add_mod j m
    conv_lhs => rw [← hdiv]
    generalize j / m = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_right_comm, hdet_mod, ih]
  -- Indices in the shifted frame
  let kMax' : ℕ := (kMax + m - kMin) % m
  let k' : ℕ := (k + m - kMin) % m
  have hkMax'_pos : 0 < kMax' := by
    have : kMax' ≠ 0 := by
      dsimp [kMax']
      by_cases hlt : kMin < kMax
      · rw [show kMax + m - kMin = (kMax - kMin) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    omega
  have hkMax'_lt : kMax' < m := Nat.mod_lt _ hm0
  have hk'_pos : 0 < k' := by
    have : k' ≠ 0 := by
      dsimp [k']
      by_cases hlt : kMin < k
      · rw [show k + m - kMin = (k - kMin) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    omega
  have hk'_lt : k' < m := Nat.mod_lt _ hm0
  have hkMax'_mod : (kMin + kMax') % m = kMax := by
    dsimp [kMax']
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show kMin + (kMax + m - kMin) = kMax + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hkMax]
  have hk'_mod : (kMin + k') % m = k := by
    dsimp [k']
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show kMin + (k + m - kMin) = k + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hk'_ne : k' ≠ kMax' := fun h => hk2 (by rw [← hk'_mod, h, hkMax'_mod])
  have hMin1 : ∀ j, 0 < j → j < m → 0 < (liftVert e1 hm0 j).2 := by
    intro j hj1 hj2
    rw [hy1, hdet_wrap (kMin + j)]
    have hne : (kMin + j) % m ≠ kMin := by
      by_cases hlt : kMin + j < m
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    exact div_pos (sub_pos.mpr (hMin _ (Nat.mod_lt _ hm0) hne)) hdet_pos
  have hMax1 : ∀ j, j < m → j ≠ kMax' → (liftVert e1 hm0 j).2 < (liftVert e1 hm0 kMax').2 := by
    intro j hj1 hj2
    rw [hy1, hy1, hdet_wrap (kMin + j), hdet_wrap (kMin + kMax'), hkMax'_mod]
    have hne : (kMin + j) % m ≠ kMax := by
      intro heq
      apply hj2
      have h1 : (kMin + j) % m = (kMin + kMax') % m := heq.trans hkMax'_mod.symm
      by_cases hlt1 : kMin + j < m <;> by_cases hlt2 : kMin + kMax' < m
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt2] at h1
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hMax _ (Nat.mod_lt _ hm0) hne) _) hdet_pos
  have hgap_mod : ∀ r, IsSimpleGap e he hS hm0 (r % m) ↔ IsSimpleGap e he hS hm0 r := by
    intro r
    have hperm : insertPerm hm0 (r % m) = insertPerm hm0 r := by
      ext i
      by_cases hi : i.val < m
      · have h1 : (insertPerm hm0 (r % m) i).val = (r % m + i.val) % m := by simp [insertPerm, hi]
        have h2 : (insertPerm hm0 r i).val = (r + i.val) % m := by simp [insertPerm, hi]
        rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      · have hil : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hil; simp [insertPerm]
    simp [IsSimpleGap, hperm]
  have hAe : ∀ i, A (e i) ≠ 0 := fun i => A.map_ne_zero_iff.mpr (he i)
  have hASne : periodSum (fun i => A (e i)) ≠ 0 := by
    rw [periodSum_mapLinear]; exact A.map_ne_zero_iff.mpr hS
  have hSimp1_0 : IsSimpleGap e1 he1 hS1ne hm0 0 := by
    rw [isSimpleGap_shiftSteps_iff (fun i => A (e i)) hAe hASne hm0 kMin he1 hS1ne 0,
      isSimpleGap_mapLinear_iff e he hS hm0 A hAe hASne]; simpa using hSimpMin
  have hSimp1_Max : IsSimpleGap e1 he1 hS1ne hm0 kMax' := by
    rw [isSimpleGap_shiftSteps_iff (fun i => A (e i)) hAe hASne hm0 kMin he1 hS1ne kMax',
      isSimpleGap_mapLinear_iff e he hS hm0 A hAe hASne, ← hgap_mod, hkMax'_mod]
    exact hSimpMax
  -- 3. Split on `k' < kMax'` (direct) vs `kMax' < k'` (reflect `y ↦ -y` and shift by `kMax'`)
  intro hSimpK
  have hSimp1_k : IsSimpleGap e1 he1 hS1ne hm0 k' := by
    rw [isSimpleGap_shiftSteps_iff (fun i => A (e i)) hAe hASne hm0 kMin he1 hS1ne k',
      isSimpleGap_mapLinear_iff e he hS hm0 A hAe hASne, ← hgap_mod, hk'_mod]
    exact hSimpK
  rcases lt_or_gt_of_ne hk'_ne with hlt | hgt
  · exact not_isSimpleGap_of_lt_kMax e1 he1 hm hS1 hkMax'_pos hkMax'_lt hMin1 hMax1
      hSimp1_0 hSimp1_Max hk'_pos hlt hSimp1_k
  · -- Reflect `y ↦ -y` and shift by `kMax'`: `kMax' ↦ 0`, `0 ↦ m - kMax'`, `k' ↦ k' - kMax'`
    let e2 : Fin m → Plane := shiftSteps (fun i => reflYEquiv (e1 i)) hm0 kMax'
    have he2 : ∀ i, e2 i ≠ 0 := fun i => reflYEquiv.map_ne_zero_iff.mpr (he1 _)
    have hS2 : periodSum e2 = (1, 0) := by
      rw [periodSum_shiftSteps, periodSum_mapLinear, hS1]; simp [reflYEquiv]
    have hS2ne : periodSum e2 ≠ 0 := by rw [hS2]; simp
    have hy2 : ∀ r, (liftVert e2 hm0 r).2 =
        (liftVert e1 hm0 kMax').2 - (liftVert e1 hm0 ((kMax' + r) % m)).2 := by
      intro r
      rw [liftVert_shiftSteps, liftVert_mapLinear, liftVert_mapLinear]
      have hper : (liftVert e1 hm0 (kMax' + r)).2 = (liftVert e1 hm0 ((kMax' + r) % m)).2 := by
        have hdiv := Nat.div_add_mod (kMax' + r) m
        conv_lhs => rw [← hdiv]
        generalize (kMax' + r) / m = q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, Nat.add_right_comm, liftVert_add_m, hS1]; simpa using ih
      simp only [reflYEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.snd_sub, hper]
      ring
    have hMin2 : ∀ j, 0 < j → j < m → 0 < (liftVert e2 hm0 j).2 := by
      intro j hj1 hj2
      rw [hy2]
      have hne : (kMax' + j) % m ≠ kMax' := by
        by_cases hlt' : kMax' + j < m
        · rw [Nat.mod_eq_of_lt hlt']; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      linarith [hMax1 _ (Nat.mod_lt _ hm0) hne]
    have hMax2 : ∀ j, j < m → j ≠ m - kMax' →
        (liftVert e2 hm0 j).2 < (liftVert e2 hm0 (m - kMax')).2 := by
      intro j hj1 hj2
      rw [hy2, hy2]
      have h0 : (kMax' + (m - kMax')) % m = 0 := by
        rw [show kMax' + (m - kMax') = m by omega, Nat.mod_self]
      rw [h0, liftVert_zero]
      simp only [Prod.snd_zero]
      have hpos : 0 < (kMax' + j) % m := by
        have hne : (kMax' + j) % m ≠ 0 := by
          by_cases hlt' : kMax' + j < m
          · rw [Nat.mod_eq_of_lt hlt']; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        omega
      linarith [hMin1 _ hpos (Nat.mod_lt _ hm0)]
    have hgap1_mod : ∀ r,
        IsSimpleGap e1 he1 hS1ne hm0 (r % m) ↔ IsSimpleGap e1 he1 hS1ne hm0 r := by
      intro r
      have hperm : insertPerm hm0 (r % m) = insertPerm hm0 r := by
        ext i
        by_cases hi : i.val < m
        · have h1 : (insertPerm hm0 (r % m) i).val = (r % m + i.val) % m := by simp [insertPerm, hi]
          have h2 : (insertPerm hm0 r i).val = (r + i.val) % m := by simp [insertPerm, hi]
          rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        · have hil : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hil; simp [insertPerm]
      simp [IsSimpleGap, hperm]
    have hRe1 : ∀ i, reflYEquiv (e1 i) ≠ 0 := fun i => reflYEquiv.map_ne_zero_iff.mpr (he1 i)
    have hRS1ne : periodSum (fun i => reflYEquiv (e1 i)) ≠ 0 := by
      rw [periodSum_mapLinear]; exact reflYEquiv.map_ne_zero_iff.mpr hS1ne
    have hSimp2_0 : IsSimpleGap e2 he2 hS2ne hm0 0 := by
      rw [isSimpleGap_shiftSteps_iff (fun i => reflYEquiv (e1 i)) hRe1 hRS1ne hm0 kMax' he2 hS2ne 0,
        isSimpleGap_mapLinear_iff e1 he1 hS1ne hm0 reflYEquiv hRe1 hRS1ne]
      simpa using hSimp1_Max
    have hSimp2_Max : IsSimpleGap e2 he2 hS2ne hm0 (m - kMax') := by
      rw [isSimpleGap_shiftSteps_iff (fun i => reflYEquiv (e1 i)) hRe1 hRS1ne hm0 kMax' he2 hS2ne _,
        isSimpleGap_mapLinear_iff e1 he1 hS1ne hm0 reflYEquiv hRe1 hRS1ne, ← hgap1_mod]
      rw [show (kMax' + (m - kMax')) % m = 0 by
        rw [show kMax' + (m - kMax') = m by omega, Nat.mod_self]]
      exact hSimp1_0
    have hSimp2_k : IsSimpleGap e2 he2 hS2ne hm0 (k' - kMax') := by
      rw [isSimpleGap_shiftSteps_iff (fun i => reflYEquiv (e1 i)) hRe1 hRS1ne hm0 kMax' he2 hS2ne _,
        isSimpleGap_mapLinear_iff e1 he1 hS1ne hm0 reflYEquiv hRe1 hRS1ne]
      rw [show kMax' + (k' - kMax') = k' by omega]
      exact hSimp1_k
    exact not_isSimpleGap_of_lt_kMax e2 he2 hm hS2 (by omega) (by omega) hMin2 hMax2
      hSimp2_0 hSimp2_Max (by omega) (by omega) hSimp2_k

/-- **Theorem 1 (Cardinality Form)**: under the unique-extrema hypothesis (`m ≥ 3`, `n ≥ 4`),
the number of simple `x`-insertion gaps in `Fin m` is at most `m - 1` (`= n - 2`), and equals
`2` whenever both extremal gaps `kMin` and `kMax` are simple. -/
theorem fiber_card_le_and_dichotomy {m : ℕ} (e : Fin m → Plane) (he : ∀ i, e i ≠ 0)
    (hS : periodSum e ≠ 0) (hm : 3 ≤ m)
    {kMin kMax : ℕ} (hkMin : kMin < m) (hkMax : kMax < m) (hne_ext : kMin ≠ kMax)
    (hMin : ∀ j, j < m → j ≠ kMin →
      det2 (periodSum e) (liftVert e (by omega) kMin) <
        det2 (periodSum e) (liftVert e (by omega) j))
    (hMax : ∀ j, j < m → j ≠ kMax →
      det2 (periodSum e) (liftVert e (by omega) j) <
        det2 (periodSum e) (liftVert e (by omega) kMax)) :
    letI : DecidablePred (fun k : Fin m => IsSimpleGap e he hS (by omega) k.val) :=
      Classical.decPred _
    (Finset.univ.filter (fun k : Fin m => IsSimpleGap e he hS (by omega) k.val)).card ≤ m - 1 ∧
      (IsSimpleGap e he hS (by omega) kMin → IsSimpleGap e he hS (by omega) kMax →
        (Finset.univ.filter (fun k : Fin m => IsSimpleGap e he hS (by omega) k.val)).card = 2) := by
  classical
  set S_fin := Finset.univ.filter (fun k : Fin m => IsSimpleGap e he hS (by omega) k.val)
  have h2 : IsSimpleGap e he hS (by omega) kMin → IsSimpleGap e he hS (by omega) kMax →
      S_fin.card = 2 := by
    intro h1 h2
    have heq : S_fin = {⟨kMin, hkMin⟩, ⟨kMax, hkMax⟩} := by
      ext k
      simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      constructor
      · intro hk
        by_contra hneither
        push Not at hneither
        exact not_isSimpleGap_of_both_extrema_simple e he hS hm hkMin hkMax hne_ext hMin hMax
          h1 h2 k.isLt hneither.1 hneither.2 hk
      · rintro (rfl | rfl)
        · exact h1
        · exact h2
    rw [heq, Finset.card_pair]
    intro h; exact hne_ext (congrArg Fin.val h)
  refine ⟨?_, h2⟩
  by_cases h1 : IsSimpleGap e he hS (by omega) kMin
  · by_cases h2' : IsSimpleGap e he hS (by omega) kMax
    · rw [h2 h1 h2']; omega
    · have hsub : S_fin ⊆ Finset.univ.erase ⟨kMax, hkMax⟩ := by
        intro k hk
        rw [Finset.mem_erase]
        refine ⟨fun heq => h2' (by simpa [S_fin, heq] using hk), Finset.mem_univ k⟩
      calc S_fin.card ≤ (Finset.univ.erase (⟨kMax, hkMax⟩ : Fin m)).card :=
            Finset.card_le_card hsub
        _ = m - 1 := by simp [Finset.card_erase_of_mem]
  · have hsub : S_fin ⊆ Finset.univ.erase ⟨kMin, hkMin⟩ := by
      intro k hk
      rw [Finset.mem_erase]
      refine ⟨fun heq => h1 (by simpa [S_fin, heq] using hk), Finset.mem_univ k⟩
    calc S_fin.card ≤ (Finset.univ.erase (⟨kMin, hkMin⟩ : Fin m)).card :=
          Finset.card_le_card hsub
      _ = m - 1 := by simp [Finset.card_erase_of_mem]

end Fiber

end Rwd
