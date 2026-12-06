/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.Eight
public import Rwd.ConicalTail.DeterministicMarkovCoreGeom
public import Rwd.ConicalTail.StrictTripleExactDecomp
public import Rwd.ConicalTail.SparseConeDichotomy
public import Rwd.ConicalTail.GeneralConicalTailLinear
public import Rwd.ConicalTail.ThreeConeUpperBoundedLinear

/-!
# General-Position `x`-Separated Structural Reduction of `MainConjecture`

Combines the verified unconditional regimes (`SmallCases`, `Seven`, `Eight`, `DepthTwo`,
`HighDepth`, `RangeRetaining`, `DeterministicMarkovCoreGeom`, `StrictTripleExactDecomp`,
`PosStepRankSpread`, `SparseConeDichotomy`, `GeneralConicalTailLinear`, and
`ThreeConeUpperBoundedLinear`) into a single sharp equivalence for `Rwd.MainConjecture`:

1. `StepList.exists_exact_closedDepth`: every `s : StepList n` with `¬ s.HasClosedDepthTwo` and
   `s.HasClosedDepth k` admits an exact closed Tukey depth `3 ≤ d ≤ k`.
2. `exists_gp_xsep_exactDepth_ge`: every `s : StepList n` (`n ≥ 3`) with `s.HasClosedDepth k`
   admits an `x`-separated general-position list `s'` with `s.treatProb ≤ s'.treatProb` and exact
   closed Tukey depth `1 ≤ d ≤ k` (`2 * d ≤ n`).
3. `mainConjecture_iff_gp_xsep_no_sharp_conicalTail`: `Rwd.MainConjecture` holds if and only if
   every `x`-separated general-position `s : StepList n` (`9 ≤ n`, `3 ≤ d ≤ ⌊4 √(n log n)⌋`,
   `2 * d ≤ n`, exact closed Tukey depth `d`) avoiding all verified triple-rich, rank-energy,
   sparse-cone dichotomy, heavy-core, parameter-free linear-`K` conical-tail, and `K`-free
   lower-bound-free `n^{1/3} (log n)^{2/3}` 3-cone obstructions satisfies
   `s.treatProb ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators
open StepList DeterministicMarkovCore HeavyCoreTightGap PosStepRankEnergy PosStepRankSpread
  StrictTripleExactDecomp SparseConeDichotomy GeneralConicalTailLinear
  ThreeConeUpperBoundedLinear

/-- Linear functional `ℓ(x, y) = x`. -/
private def fstLin : Plane →ₗ[ℝ] ℝ where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear functional `ℓ(x, y) = -x`. -/
private def negFstLin : Plane →ₗ[ℝ] ℝ where
  toFun p := -p.1
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp

/-- An `x`-separated `StepList n` (`1 ≤ d < n`) has both `HasClosedDepth d` and
`HasClosedDepth (n - d)`. -/
private lemma hasClosedDepth_of_xsep {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (s : StepList n)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    s.HasClosedDepth d ∧ s.HasClosedDepth (n - d) := by
  constructor
  · refine ⟨posIndices n d, fstLin, (card_posIndices (by omega)).le,
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        hup ⟨0, by omega⟩ (by dsimp; omega)⟩, fun j hj => ?_⟩
    have hge : d ≤ j.val := by
      by_contra hlt; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    exact (hdown j hge).le
  · refine ⟨negIndices n d, negFstLin, (card_negIndices (by omega)).le,
      ⟨⟨d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩,
      fun j hj => ?_⟩
    · change 0 < -(s.steps ⟨d, by omega⟩).1
      linarith [hdown ⟨d, by omega⟩ (by dsimp; omega)]
    · have hlt : j.val < d := by
        by_contra hge; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      change -(s.steps j).1 ≤ 0
      linarith [hup j hlt]

/-- Every `s : StepList n` with `¬ s.HasClosedDepthTwo` and `s.HasClosedDepth k` admits an exact
closed Tukey depth `d` with `3 ≤ d ≤ k`, `s.HasClosedDepth d`, and `¬ s.HasClosedDepth (d - 1)`. -/
theorem StepList.exists_exact_closedDepth {n k : ℕ} (s : StepList n)
    (hnd2 : ¬ s.HasClosedDepthTwo) (hk : s.HasClosedDepth k) :
    ∃ d : ℕ, 3 ≤ d ∧ d ≤ k ∧ s.HasClosedDepth d ∧ ¬ s.HasClosedDepth (d - 1) := by
  classical
  have hex : ∃ m : ℕ, s.HasClosedDepth m := ⟨k, hk⟩
  let d : ℕ := Nat.find hex
  have hd : s.HasClosedDepth d := Nat.find_spec hex
  have hdk : d ≤ k := Nat.find_min' hex hk
  have hd3 : 3 ≤ d := by
    by_contra hlt
    have hd2 : d ≤ 2 := by omega
    exact hnd2 (s.hasClosedDepth_two_iff.mp (hd.mono hd2))
  have hnot : ¬ s.HasClosedDepth (d - 1) := Nat.find_min hex (by omega)
  exact ⟨d, hd3, hdk, hd, hnot⟩

/-- **General-Position `x`-Separated Exact-Depth Reduction**:
For any `s : StepList n` (`3 ≤ n`) with `s.HasClosedDepth k`, there exist `d` (`1 ≤ d ≤ k`,
`2 * d ≤ n`) and `s' : StepList n` with `s.treatProb ≤ s'.treatProb`, `s'.IsGeneralPosition`,
`x > 0` on `i < d`, `x < 0` on `d ≤ i`, `s'.HasClosedDepth d`, and `¬ s'.HasClosedDepth (d - 1)`. -/
theorem exists_gp_xsep_exactDepth_ge {n k : ℕ} (hn : 3 ≤ n) (s : StepList n)
    (hk : s.HasClosedDepth k) :
    ∃ (d : ℕ) (s' : StepList n),
      1 ≤ d ∧ d ≤ k ∧ 2 * d ≤ n ∧
      s.treatProb ≤ s'.treatProb ∧
      s'.IsGeneralPosition ∧
      (∀ i : Fin n, i.val < d → 0 < (s'.steps i).1) ∧
      (∀ i : Fin n, d ≤ i.val → (s'.steps i).1 < 0) ∧
      s'.HasClosedDepth d ∧ ¬ s'.HasClosedDepth (d - 1) := by
  classical
  have hex : ∃ m : ℕ, ∃ t : StepList n, s.treatProb ≤ t.treatProb ∧ t.HasClosedDepth m :=
    ⟨k, s, le_rfl, hk⟩
  let d : ℕ := Nat.find hex
  have ⟨s₀, hs₀_prob, hs₀_d⟩ := Nat.find_spec hex
  have hdk : d ≤ k := Nat.find_min' hex ⟨s, le_rfl, hk⟩
  obtain ⟨d', s', hd'1, hd'd, hd'n, hs'_prob, hgp, hup, hdown⟩ :=
    exists_generalPosition_openDepth_of_hasClosedDepth hn s₀ hs₀_d
  have hprob : s.treatProb ≤ s'.treatProb := hs₀_prob.trans hs'_prob
  have ⟨hd'_has, hnd'_has⟩ := hasClosedDepth_of_xsep hd'1 hd'n s' hup hdown
  have hd_le_d' : d ≤ d' := Nat.find_min' hex ⟨s', hprob, hd'_has⟩
  have hdeq : d' = d := by omega
  subst hdeq
  have hd_le_nd : d ≤ n - d := Nat.find_min' hex ⟨s', hprob, hnd'_has⟩
  have hnd : ¬ s'.HasClosedDepth (d - 1) := fun hlt =>
    Nat.find_min hex (by omega : d - 1 < d) ⟨s', hprob, hlt⟩
  exact ⟨d, s', hd'1, hdk, by omega, hprob, hgp, hup, hdown, hd'_has, hnd⟩

/-- **Sharpest General-Position `x`-Separated Reduction of `MainConjecture`**:
`Rwd.MainConjecture` holds if and only if every `x`-separated general-position `s : StepList n`
(`9 ≤ n`, `3 ≤ d ≤ ⌊4 √(n log n)⌋`, `2 * d ≤ n`, exact closed Tukey depth `d`) obeying all
verified sparse-triple, rank-energy, rank-spread, sparse-cone dichotomy, no-heavy-core,
parameter-free linear-`K` conical-tail, and `K`-free lower-bound-free `n^{1/3} (log n)^{2/3}`
3-cone obstructions satisfies `s.treatProb ≤ 2 / (n - 1)`. -/
theorem mainConjecture_iff_gp_xsep_no_sharp_conicalTail :
    MainConjecture ↔
      ∀ (n : ℕ) [NeZero n], 9 ≤ n → ∀ (s : StepList n) (d : ℕ),
        3 ≤ d →
        d ≤ ⌊4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌋₊ →
        2 * d ≤ n →
        s.IsGeneralPosition →
        (∀ i : Fin n, i.val < d → 0 < (s.steps i).1) →
        (∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) →
        s.HasClosedDepth d →
        ¬ s.HasClosedDepth (d - 1) →
        (24 ≤ n →
          let L := Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))))
          let t := (n - d) / 4
          (((∑ p ∈ posIndices n d, (negLeft s d p).card * (negRight s d p).card) +
            (∑ u ∈ negIndices n d, (posLeft s d u).card * (posRight s d u).card) : ℕ) : ℝ) <
              20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * L ∧
          ((∑ p ∈ posIndices n d, min (negLeft s d p).card (negRight s d p).card : ℕ) : ℝ) <
              80 * (n : ℝ) * L ∧
          (((d / 2) * (d - d / 2 - 1) : ℕ) : ℝ) < 80 * (n : ℝ) * L ∧
          ((∑ u ∈ negIndices n d, min (posLeft s d u).card (posRight s d u).card : ℕ) : ℝ) <
              (40 * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (d : ℝ)) * L ∧
          (posLow s d t).card + (posMid s d t).card + (posHigh s d t).card = d ∧
          ((posLow s d t).card : ℝ) * ((posHigh s d t).card : ℝ) < 80 * (n : ℝ) * L ∧
          ((t * t * (posMid s d t).card : ℕ) : ℝ) < 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * L) →
        (∀ (m : ℕ) [NeZero m] (H : Finset (Fin n)) (hH : H.card = m), 4 ≤ m →
          ∀ τ : ℝ, 0 < τ →
            ((robustBadTriples s H hH τ).card : ℝ) / (((m - 1) * (m - 2) : ℕ) : ℝ) <
              max (44 * Real.log ((n : ℝ) - 1))
                (8 * Real.log 2 * ((∑ j ∈ Finset.univ \ H, l1Norm (s.steps j)) / τ))) →
        (3 * d ≤ n →
          ∀ (R : ℕ), 1 ≤ R →
          ∀ (L : Plane ≃ₗ[ℝ] Plane) (α y₀ y_max : ℝ), 0 < α → 0 < y₀ → 0 ≤ y_max →
          ∀ (H B C : Finset (Fin n)), B ⊆ H → C ⊆ H → Disjoint B C →
            C.card ≤ B.card →
            H.card ≤ 2 * (Finset.univ \ H).card →
            16 * (2 * R ^ 2 + 1) ≤ C.card →
            120 * ((2 * R ^ 2 + 1 : ℕ) : ℝ) * ((H.card : ℝ) ^ 2) *
              Real.log ((n : ℝ) + 2) ≤ (B.card : ℝ) * (C.card : ℝ) ^ 2 →
            ((Finset.univ \ H).card : ℝ) * y_max ≤ (R : ℝ) ^ 2 * (H.card : ℝ) * y₀ →
            (∀ b ∈ B, y₀ ≤ (L (s.steps b)).2 ∧ α * (L (s.steps b)).2 < (L (s.steps b)).1) →
            (∀ c ∈ C, y₀ ≤ (L (s.steps c)).2 ∧ (L (s.steps c)).1 < -α * (L (s.steps c)).2) →
            ¬ ∀ a : Fin n, a ∉ H →
              0 < -(L (s.steps a)).2 ∧ -(L (s.steps a)).2 ≤ y_max ∧
              |(L (s.steps a)).1| ≤ α * (-(L (s.steps a)).2)) →
        (∀ (R M : ℕ), 1 ≤ R → 1 ≤ M →
          ∀ (L : Plane ≃ₗ[ℝ] Plane) (α : ℝ), 0 < α →
          ∀ (A B C : Finset (Fin n)), A ∪ B ∪ C = Finset.univ →
            C.card ≤ B.card → B.card ≤ A.card →
            32 * R * (2 * (M + R) ^ 2 + 1) ≤ C.card →
            460800 * (R : ℝ) ^ 3 * ((2 * (M + R) ^ 2 + 1 : ℕ) : ℝ) * (n : ℝ) *
              (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (C.card : ℝ) ^ 3 →
            (∀ b ∈ B, 0 < (L (s.steps b)).2 ∧ α * (L (s.steps b)).2 < (L (s.steps b)).1) →
            (∀ c ∈ C, 0 < (L (s.steps c)).2 ∧ (L (s.steps c)).1 < -α * (L (s.steps c)).2) →
            (∀ a ∈ A, 0 < -(L (s.steps a)).2 ∧
              |(L (s.steps a)).1| ≤ α * (-(L (s.steps a)).2)) →
            (∀ a ∈ A, -(L (s.steps a)).2 ≤
              (R : ℝ) * ((∑ x ∈ A, -(L (s.steps x)).2) / (A.card : ℝ))) →
            (∀ b ∈ B, (L (s.steps b)).2 ≤
              (R : ℝ) * ((∑ x ∈ B, (L (s.steps x)).2) / (B.card : ℝ))) →
            (∀ c ∈ C, (L (s.steps c)).2 ≤
              (R : ℝ) * ((∑ x ∈ C, (L (s.steps x)).2) / (C.card : ℝ))) →
            ¬ (∑ x ∈ A, -(L (s.steps x)).2 ≤ (M : ℝ) * ∑ x ∈ B, (L (s.steps x)).2 ∧
               ∑ x ∈ A, -(L (s.steps x)).2 ≤ (M : ℝ) * ∑ x ∈ C, (L (s.steps x)).2)) →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  rw [mainConjecture_iff_ge_nine_intermediate_depth]
  constructor
  · intro h n _ hn s d hd3 hdhi _ _ _ _ hd hnd _ _ _ _
    have hnd2 : ¬ s.HasClosedDepthTwo := fun h2 =>
      hnd ((s.hasClosedDepth_two_iff.mpr h2).mono (by omega))
    exact h n hn s hnd2 (hd.mono hdhi)
  · intro h n hn s _ hdepth_hi
    have : NeZero n := ⟨by omega⟩
    obtain ⟨d, s', hd1, hdhi, h2d, hprob, hgp, hup, hdown, hd, hnd⟩ :=
      exists_gp_xsep_exactDepth_ge (by omega) s hdepth_hi
    by_cases hd2 : d ≤ 2
    · exact hprob.trans (s'.treatProb_le_of_closedDepthTwo (by omega)
        (s'.hasClosedDepth_two_iff.mp (hd.mono hd2)))
    have hd3 : 3 ≤ d := by omega
    by_contra hgt_s
    push Not at hgt_s
    have hgt : 2 / ((n : ℝ) - 1) < s'.treatProb := lt_of_lt_of_le hgt_s hprob
    have hle : s'.treatProb ≤ 2 / ((n : ℝ) - 1) := by
      refine h n hn s' d hd3 hdhi h2d hgp hup hdown hd hnd ?_ ?_ ?_ ?_
      · intro hn24
        dsimp only
        have hposNeg_lt :
            (((∑ p ∈ posIndices n d, (negLeft s' d p).card * (negRight s' d p).card) +
              (∑ u ∈ negIndices n d, (posLeft s' d u).card * (posRight s' d u).card) : ℕ) : ℝ) <
            20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
              Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
          by_contra hge; push Not at hge
          exact not_le_of_gt hgt (treatProb_le_two_div_of_posNegEnergy hn24 hd3 s' hup hdown hd hge)
        have hminPos_raw := sum_min_negRank_lt_of_gt_two_div hn24 hd3 h2d hgp hd hup hdown hgt
        have hminPos :
            ((∑ p ∈ posIndices n d, min (negLeft s' d p).card (negRight s' d p).card : ℕ) : ℝ) <
            80 * (n : ℝ) *
              Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
          simpa [Nat.cast_sum, Nat.cast_min] using hminPos_raw
        have hspread : (((d / 2) * (d - d / 2 - 1) : ℕ) : ℝ) ≤
            ((∑ p ∈ posIndices n d, min (negLeft s' d p).card (negRight s' d p).card : ℕ) : ℝ) := by
          exact_mod_cast sum_min_negRank_ge (by omega) (by omega) h2d s' hgp hnd hup hdown
        have hminNeg := sum_min_posRank_lt_of_gt_two_div hn24 hd3 (by omega) s' hgp hup hdown hd hgt
        have ⟨hpart, hLH, hM⟩ :=
          sparse_cone_dichotomy_of_gt_two_div hn24 hd3 h2d s' hgp hup hdown hd hgt
        exact ⟨hposNeg_lt, hminPos, lt_of_le_of_lt hspread hminPos, hminNeg, hpart, hLH, hM⟩
      · intro m hmNe H hH hm4 τ hτ
        have : NeZero m := hmNe
        by_contra hge; push Not at hge
        have h1 := treatProb_le_one_div_robustBadTriples (by omega) hm4 s' H hH hτ
          ((le_max_left _ _).trans hge) ((le_max_right _ _).trans hge)
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact not_le_of_gt hgt (h1.trans (div_le_div_of_nonneg_right (by norm_num) hn1_pos.le))
      · intro h3d R hR1 L α y₀ y_max hα hy₀ hymax H B C hBH hCH hBC hCB hA2
          hCmin hsharp hscale hB hC hA
        exact not_le_of_gt hgt
          (treatProb_le_two_div_of_conicalTail_sharp hd3 h3d hR1 s' hd L hα hy₀ hymax
            H B C hBH hCH hBC hCB hA2 hCmin hsharp hscale hB hC hA)
      · intro R M hR1 hM1 L α hα A B C hcover hCB hBA hCmin hCcube hBc hCc hAc hAh hBh hCh
          ⟨hMB, hMC⟩
        exact not_le_of_gt hgt
          (treatProb_le_two_div_of_threeCone_upperBounded_polyBand hR1 hM1 s' L hα A B C hcover
            hCB hBA hCmin hCcube hBc hCc hAc hAh hBh hCh hMB hMC)
    exact not_le_of_gt hgt hle

end Rwd
