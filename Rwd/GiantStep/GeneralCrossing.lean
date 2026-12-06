/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.GiantStep.GeneralModel
public import Rwd.GiantStep.Crossing
public import Rwd.GiantStep.CaseA

/-!
# General-Weight Crossing Dichotomy, Forbidden Patterns, and Cyclic-Shift Uniqueness

Generalizes `Rwd.GiantStepCrossing` and the cyclic-shift half of `Rwd.GiantStepCaseA` from uniform
step lengths to arbitrary positive ray weights `a : Fin m → ℝ`, `b : Fin (d - 1) → ℝ`,
`c : Fin d → ℝ` with one giant `B`-step `b0 > 0`:

1. **Lemma A1 (`generalGiantStep_caseB_of_mid_zero`)**: If any point on the mid-chain
   `[cFirst + 1, cLast)` has `y = 0`, then `c_min < ∑ b`, and either at least
   `⌊c_min / b_max⌋ + 1` small `B`-steps have `< ⌈(∑ b) / a_min⌉ + ⌈(∑ b) / c_min⌉ - 1`
   `(A ∪ C)`-steps before them, or at least that many have `< g_max` `(A ∪ C)`-steps after them.
2. **Lemma A2 (`generalGiantStep_mid_sign_dichotomy`)**: Absence of mid-chain `y = 0` splits
   strictly into Case A+ (`y > 0` on `[cFirst + 1, cLast]`) or Case A- (`y < 0`).
3. **Lemma A3 (`generalGiantStep_caseA_pos_endSpill`)**: In Case A+ with `c_max ≤ b0`, if
   `s_post := m - countA π (cLast + 1) ≥ 1`, then
   `⌊s_post * a_min / b_max⌋ + 1 ≤ (d - 1) - countB π cLast`.
4. **Lemma A4 (`generalGiantStep_not_shortGapCapture`)**: For `b ≥ 1`, if `b * a_max ≤ c_min` and
   `b * a_max ≤ b_min`, a `C`-step followed by `b` `A`-steps and a small `B`-step is not simple.
5. **Lemma A5 (`generalGiantStep_not_singletonB_CA`, `generalGiantStep_not_CA_B_of_le`)**:
   Pointwise forbidden-pair elimination for ANY `(C_k, A_r, B_q)` with `a_r ≤ c_k` and `b_q ≤ c_k`:
   - `b_q ≤ a_r` forbids `(C_k, B_q, A_r)` (Gap 0 singleton),
   - `a_r ≤ b_q` forbids `(C_k, A_r, B_q)` (Gap 0 empty, Gap 1 non-empty).
6. **General-Weight Cyclic-Shift Uniqueness (`card_shift_caseA_pos_w_le_one`,
   `card_perm_caseA_pos_w_le`, `isCaseAPosAC_w_of_buildRootedPerm`)**: Weighted height
   `acHeight_w a c σ k` has a strict unique global minimum under `IsCaseAPosAC_w`, yielding at most
   `(m + d - 1)!` Case A+ `A ∪ C` orderings for each `s_post = s`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepGeneralCrossing

open StepList GiantStepModel GiantStepGeneralModel GiantStepCrossing GiantStepCombinatorics
open GiantStepFiber GiantStepCaseA

/-! ### Weighted Prefix-Sum Helpers -/

lemma tA_w_mono {m d : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (π : Equiv.Perm (Fin (m + 2 * d))) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    tA_w a π k₁ ≤ tA_w a π k₂ := by
  unfold tA_w
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => ?_)
  · rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2, h3⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2, h3⟩
  · split_ifs with hlt
    · exact (ha _).le
    · exact le_rfl

lemma tB_w_mono {m d : ℕ} {b : Fin (d - 1) → ℝ} (hb : ∀ j, 0 < b j)
    (π : Equiv.Perm (Fin (m + 2 * d))) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    tB_w b π k₁ ≤ tB_w b π k₂ := by
  unfold tB_w
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => ?_)
  · rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2, h3⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2, h3⟩
  · split_ifs with hlt
    · exact (hb _).le
    · exact le_rfl

lemma tC_w_mono {m d : ℕ} {c : Fin d → ℝ} (hc : ∀ k, 0 < c k)
    (π : Equiv.Perm (Fin (m + 2 * d))) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    tC_w c π k₁ ≤ tC_w c π k₂ := by
  unfold tC_w
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => ?_)
  · rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩
  · split_ifs with hlt
    · exact (hc _).le
    · exact le_rfl

lemma tA_w_ge_mul {m d : ℕ} {a : Fin m → ℝ} {a_min : ℝ} (ha_ge : ∀ i, a_min ≤ a i)
    (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) :
    (countA π k : ℝ) * a_min ≤ tA_w a π k := by
  unfold tA_w countA
  calc (Finset.univ.filter fun j : Fin (m + 2 * d) =>
        j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m).card * a_min
      = ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m), a_min := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
          rcases (Finset.mem_filter.mp hj).2 with ⟨_, h1, h2⟩
          simp only [show (π j).val - d < m by omega, ↓reduceDIte]
          exact ha_ge _

lemma tA_w_le_mul {m d : ℕ} {a : Fin m → ℝ} {a_max : ℝ} (ha_le : ∀ i, a i ≤ a_max)
    (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) :
    tA_w a π k ≤ (countA π k : ℝ) * a_max := by
  unfold tA_w countA
  calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m), a_max :=
          Finset.sum_le_sum fun j hj => by
            rcases (Finset.mem_filter.mp hj).2 with ⟨_, h1, h2⟩
            simp only [show (π j).val - d < m by omega, ↓reduceDIte]
            exact ha_le _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma tB_w_ge_mul {m d : ℕ} {b : Fin (d - 1) → ℝ} {b_min : ℝ} (hb_ge : ∀ j, b_min ≤ b j)
    (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) :
    (countB π k : ℝ) * b_min ≤ tB_w b π k := by
  unfold tB_w countB
  calc (Finset.univ.filter fun j : Fin (m + 2 * d) =>
        j.val < k ∧ 0 < (π j).val ∧ (π j).val < d).card * b_min
      = ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ 0 < (π j).val ∧ (π j).val < d), b_min := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
          rcases (Finset.mem_filter.mp hj).2 with ⟨_, h1, h2⟩
          simp only [show (π j).val - 1 < d - 1 by omega, ↓reduceDIte]
          exact hb_ge _

lemma tB_w_le_mul {m d : ℕ} {b : Fin (d - 1) → ℝ} {b_max : ℝ} (hb_le : ∀ j, b j ≤ b_max)
    (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) :
    tB_w b π k ≤ (countB π k : ℝ) * b_max := by
  unfold tB_w countB
  calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ 0 < (π j).val ∧ (π j).val < d), b_max :=
          Finset.sum_le_sum fun j hj => by
            rcases (Finset.mem_filter.mp hj).2 with ⟨_, h1, h2⟩
            simp only [show (π j).val - 1 < d - 1 by omega, ↓reduceDIte]
            exact hb_le _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma tC_w_ge_mul {m d : ℕ} {c : Fin d → ℝ} {c_min : ℝ} (hc_ge : ∀ k, c_min ≤ c k)
    (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) :
    (countC π k : ℝ) * c_min ≤ tC_w c π k := by
  unfold tC_w countC
  calc (Finset.univ.filter fun j : Fin (m + 2 * d) =>
        j.val < k ∧ d + m ≤ (π j).val).card * c_min
      = ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ d + m ≤ (π j).val), c_min := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
          have h1 := (Finset.mem_filter.mp hj).2.2
          have h2 := (π j).isLt
          simp only [show (π j).val - (d + m) < d by omega, ↓reduceDIte]
          exact hc_ge _

lemma tC_w_le_mul {m d : ℕ} {c : Fin d → ℝ} {c_max : ℝ} (hc_le : ∀ k, c k ≤ c_max)
    (π : Equiv.Perm (Fin (m + 2 * d))) (k : ℕ) :
    tC_w c π k ≤ (countC π k : ℝ) * c_max := by
  unfold tC_w countC
  calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + 2 * d) =>
          j.val < k ∧ d + m ≤ (π j).val), c_max :=
          Finset.sum_le_sum fun j hj => by
            have h1 := (Finset.mem_filter.mp hj).2.2
            have h2 := (π j).isLt
            simp only [show (π j).val - (d + m) < d by omega, ↓reduceDIte]
            exact hc_le _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma tA_w_at_last {m d : ℕ} (hd : 3 ≤ d) (a : Fin m → ℝ)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩) :
    tA_w a π (m + 2 * d - 1) = ∑ i : Fin m, a i := by
  unfold tA_w
  refine Finset.sum_bij (fun j hj => ⟨(π j).val - d, by
      have := (Finset.mem_filter.mp hj).2.2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have h1 := (Finset.mem_filter.mp hj₁).2.2
      have h2 := (Finset.mem_filter.mp hj₂).2.2
      have hv : (π j₁).val - d = (π j₂).val - d := congrArg Fin.val heq
      exact π.injective (Fin.ext (by omega)))
    (fun i _ => by
      refine ⟨π.symm ⟨d + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · have hlt := (π.symm ⟨d + i.val, by omega⟩).isLt
        by_contra hge
        have heq : π.symm ⟨d + i.val, by omega⟩ = ⟨m + 2 * d - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h0 := congrArg π heq
        rw [Equiv.apply_symm_apply, hroot] at h0
        have := congrArg Fin.val h0; dsimp only at this; omega
      · simp [Equiv.apply_symm_apply]
      · ext; simp [Equiv.apply_symm_apply])
    (fun j hj => by
      have h := (Finset.mem_filter.mp hj).2.2
      simp only [show (π j).val - d < m by omega, ↓reduceDIte])

lemma tB_w_at_last {m d : ℕ} (hd : 3 ≤ d) (b : Fin (d - 1) → ℝ)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩) :
    tB_w b π (m + 2 * d - 1) = ∑ j : Fin (d - 1), b j := by
  unfold tB_w
  refine Finset.sum_bij (fun j hj => ⟨(π j).val - 1, by
      have := (Finset.mem_filter.mp hj).2.2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have h1 := (Finset.mem_filter.mp hj₁).2.2
      have h2 := (Finset.mem_filter.mp hj₂).2.2
      have hv : (π j₁).val - 1 = (π j₂).val - 1 := congrArg Fin.val heq
      exact π.injective (Fin.ext (by omega)))
    (fun i _ => by
      refine ⟨π.symm ⟨i.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · have hlt := (π.symm ⟨i.val + 1, by omega⟩).isLt
        by_contra hge
        have heq : π.symm ⟨i.val + 1, by omega⟩ = ⟨m + 2 * d - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h0 := congrArg π heq
        rw [Equiv.apply_symm_apply, hroot] at h0
        have := congrArg Fin.val h0; dsimp only at this; omega
      · simp [Equiv.apply_symm_apply]; omega
      · ext; simp [Equiv.apply_symm_apply])
    (fun j hj => by
      have h := (Finset.mem_filter.mp hj).2.2
      simp only [show (π j).val - 1 < d - 1 by omega, ↓reduceDIte])

lemma tC_w_at_last {m d : ℕ} (hd : 3 ≤ d) (c : Fin d → ℝ)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩) :
    tC_w c π (m + 2 * d - 1) = ∑ k : Fin d, c k := by
  unfold tC_w
  refine Finset.sum_bij (fun j hj => ⟨(π j).val - (d + m), by
      have := (Finset.mem_filter.mp hj).2.2; have := (π j).isLt; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have h1 := (Finset.mem_filter.mp hj₁).2.2
      have h2 := (Finset.mem_filter.mp hj₂).2.2
      have hv : (π j₁).val - (d + m) = (π j₂).val - (d + m) := congrArg Fin.val heq
      exact π.injective (Fin.ext (by omega)))
    (fun i _ => by
      refine ⟨π.symm ⟨d + m + i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · have hlt := (π.symm ⟨d + m + i.val, by omega⟩).isLt
        by_contra hge
        have heq : π.symm ⟨d + m + i.val, by omega⟩ = ⟨m + 2 * d - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h0 := congrArg π heq
        rw [Equiv.apply_symm_apply, hroot] at h0
        have := congrArg Fin.val h0; dsimp only at this; omega
      · simp [Equiv.apply_symm_apply]
      · ext; simp [Equiv.apply_symm_apply])
    (fun j hj => by
      have h := (Finset.mem_filter.mp hj).2.2; have := (π j).isLt
      simp only [show (π j).val - (d + m) < d by omega, ↓reduceDIte])

/-- Tail sum bounds: `(∑ a) - tA_w a π k ≥ (m - countA π k) * a_min` (and `≤ ... * a_max`),
and similarly for `B` and `C`. -/
lemma tail_tA_w_ge_mul {m d : ℕ} (hd : 3 ≤ d) {a : Fin m → ℝ} {a_min : ℝ}
    (ha_ge : ∀ i, a_min ≤ a i) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    {k : ℕ} (hk : k ≤ m + 2 * d - 1) :
    ((m - countA π k : ℕ) : ℝ) * a_min ≤ (∑ i : Fin m, a i) - tA_w a π k := by
  rw [← tA_w_at_last hd a π hroot]
  let S1 := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < k ∧ d ≤ (π j).val ∧ (π j).val < d + m)
  let S2 := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    k ≤ j.val ∧ j.val < m + 2 * d - 1 ∧ d ≤ (π j).val ∧ (π j).val < d + m)
  let Stall := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < m + 2 * d - 1 ∧ d ≤ (π j).val ∧ (π j).val < d + m)
  have hun : S1 ∪ S2 = Stall := by
    ext j; simp only [S1, S2, Stall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hcard : S2.card = m - countA π k := by
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have htot : Stall.card = m := (count_at_last hd π hroot).1
    change countA π k + S2.card = Stall.card at hc
    omega
  have hsub : tA_w a π (m + 2 * d - 1) - tA_w a π k =
      ∑ j ∈ S2, (if h : (π j).val - d < m then a ⟨(π j).val - d, h⟩ else 0) := by
    change (∑ j ∈ Stall, _) - (∑ j ∈ S1, _) = _
    rw [← hun, Finset.sum_union hdisj]; ring
  rw [hsub, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => by
    rcases (Finset.mem_filter.mp hj).2 with ⟨_, _, h1, h2⟩
    simp only [show (π j).val - d < m by omega, ↓reduceDIte]
    exact ha_ge _

lemma tail_tB_w_le_mul {m d : ℕ} (hd : 3 ≤ d) {b : Fin (d - 1) → ℝ} {b_max : ℝ}
    (hb_le : ∀ j, b j ≤ b_max) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    {k : ℕ} (hk : k ≤ m + 2 * d - 1) :
    (∑ j : Fin (d - 1), b j) - tB_w b π k ≤ (((d - 1) - countB π k : ℕ) : ℝ) * b_max := by
  rw [← tB_w_at_last hd b π hroot]
  let S1 := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < k ∧ 0 < (π j).val ∧ (π j).val < d)
  let S2 := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    k ≤ j.val ∧ j.val < m + 2 * d - 1 ∧ 0 < (π j).val ∧ (π j).val < d)
  let Stall := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < m + 2 * d - 1 ∧ 0 < (π j).val ∧ (π j).val < d)
  have hun : S1 ∪ S2 = Stall := by
    ext j; simp only [S1, S2, Stall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hcard : S2.card = (d - 1) - countB π k := by
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have htot : Stall.card = d - 1 := (count_at_last hd π hroot).2.1
    change countB π k + S2.card = Stall.card at hc
    omega
  have hsub : tB_w b π (m + 2 * d - 1) - tB_w b π k =
      ∑ j ∈ S2, (if h : (π j).val - 1 < d - 1 then b ⟨(π j).val - 1, h⟩ else 0) := by
    change (∑ j ∈ Stall, _) - (∑ j ∈ S1, _) = _
    rw [← hun, Finset.sum_union hdisj]; ring
  rw [hsub, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => by
    rcases (Finset.mem_filter.mp hj).2 with ⟨_, _, h1, h2⟩
    simp only [show (π j).val - 1 < d - 1 by omega, ↓reduceDIte]
    exact hb_le _

lemma tail_tC_w_ge_mul {m d : ℕ} (hd : 3 ≤ d) {c : Fin d → ℝ} {c_min : ℝ}
    (hc_ge : ∀ k, c_min ≤ c k) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    {k : ℕ} (hk : k ≤ m + 2 * d - 1) :
    ((d - countC π k : ℕ) : ℝ) * c_min ≤ (∑ i : Fin d, c i) - tC_w c π k := by
  rw [← tC_w_at_last hd c π hroot]
  let S1 := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < k ∧ d + m ≤ (π j).val)
  let S2 := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    k ≤ j.val ∧ j.val < m + 2 * d - 1 ∧ d + m ≤ (π j).val)
  let Stall := Finset.univ.filter (fun j : Fin (m + 2 * d) =>
    j.val < m + 2 * d - 1 ∧ d + m ≤ (π j).val)
  have hun : S1 ∪ S2 = Stall := by
    ext j; simp only [S1, S2, Stall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hcard : S2.card = d - countC π k := by
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have htot : Stall.card = d := (count_at_last hd π hroot).2.2
    change countC π k + S2.card = Stall.card at hc
    omega
  have hsub : tC_w c π (m + 2 * d - 1) - tC_w c π k =
      ∑ j ∈ S2, (if h : (π j).val - (d + m) < d then c ⟨(π j).val - (d + m), h⟩ else 0) := by
    change (∑ j ∈ Stall, _) - (∑ j ∈ S1, _) = _
    rw [← hun, Finset.sum_union hdisj]; ring
  rw [hsub, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => by
    have h1 := (Finset.mem_filter.mp hj).2.2.2
    have h2 := (π j).isLt
    simp only [show (π j).val - (d + m) < d by omega, ↓reduceDIte]
    exact hc_ge _

lemma tB_w_succ_of_not_B {m d : ℕ} (b : Fin (d - 1) → ℝ) (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hnot : ¬ (0 < (π j).val ∧ (π j).val < d)) :
    tB_w b π (j.val + 1) = tB_w b π j.val := by
  unfold tB_w; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨h1 | heq, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso; exact hnot (by rwa [← Fin.ext heq])
  · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩

lemma tA_w_succ_of_not_A {m d : ℕ} (a : Fin m → ℝ) (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hnot : ¬ (d ≤ (π j).val ∧ (π j).val < d + m)) :
    tA_w a π (j.val + 1) = tA_w a π j.val := by
  unfold tA_w; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨h1 | heq, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso; exact hnot (by rwa [← Fin.ext heq])
  · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩

lemma tC_w_succ_of_not_C {m d : ℕ} (c : Fin d → ℝ) (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hnot : ¬ (d + m ≤ (π j).val)) :
    tC_w c π (j.val + 1) = tC_w c π j.val := by
  unfold tC_w; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨h1 | heq, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso; exact hnot (by rwa [← Fin.ext heq])
  · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩

lemma tA_w_succ_of_A {m d : ℕ} (a : Fin m → ℝ) (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hA : d ≤ (π j).val ∧ (π j).val < d + m) :
    tA_w a π (j.val + 1) = tA_w a π j.val + a ⟨(π j).val - d, by omega⟩ := by
  unfold tA_w
  have hfil : (Finset.univ.filter fun i : Fin (m + 2 * d) =>
      i.val < j.val + 1 ∧ d ≤ (π i).val ∧ (π i).val < d + m) =
      insert j (Finset.univ.filter fun i : Fin (m + 2 * d) =>
        i.val < j.val ∧ d ≤ (π i).val ∧ (π i).val < d + m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    constructor
    · rintro ⟨h1 | heq, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl heq
    · rintro (heq | ⟨h1, h2⟩)
      · exact ⟨Or.inr heq, by rwa [Fin.ext heq]⟩
      · exact ⟨Or.inl h1, h2⟩
  rw [hfil, Finset.sum_insert (by simp), dite_eq_left (by omega), add_comm]

lemma tB_w_succ_of_B {m d : ℕ} (b : Fin (d - 1) → ℝ) (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hB : 0 < (π j).val ∧ (π j).val < d) :
    tB_w b π (j.val + 1) = tB_w b π j.val + b ⟨(π j).val - 1, by omega⟩ := by
  unfold tB_w
  have hfil : (Finset.univ.filter fun i : Fin (m + 2 * d) =>
      i.val < j.val + 1 ∧ 0 < (π i).val ∧ (π i).val < d) =
      insert j (Finset.univ.filter fun i : Fin (m + 2 * d) =>
        i.val < j.val ∧ 0 < (π i).val ∧ (π i).val < d) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    constructor
    · rintro ⟨h1 | heq, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl heq
    · rintro (heq | ⟨h1, h2⟩)
      · exact ⟨Or.inr heq, by rwa [Fin.ext heq]⟩
      · exact ⟨Or.inl h1, h2⟩
  rw [hfil, Finset.sum_insert (by simp), dite_eq_left (by omega), add_comm]

lemma tC_w_succ_of_C {m d : ℕ} (c : Fin d → ℝ) (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hC : d + m ≤ (π j).val) :
    tC_w c π (j.val + 1) =
      tC_w c π j.val + c ⟨(π j).val - (d + m), by have := (π j).isLt; omega⟩ := by
  unfold tC_w
  have hfil : (Finset.univ.filter fun i : Fin (m + 2 * d) =>
      i.val < j.val + 1 ∧ d + m ≤ (π i).val) =
      insert j (Finset.univ.filter fun i : Fin (m + 2 * d) =>
        i.val < j.val ∧ d + m ≤ (π i).val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    constructor
    · rintro ⟨h1 | heq, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl heq
    · rintro (heq | ⟨h1, h2⟩)
      · exact ⟨Or.inr heq, by rwa [Fin.ext heq]⟩
      · exact ⟨Or.inl h1, h2⟩
  rw [hfil, Finset.sum_insert (by simp), dite_eq_left (by have := (π j).isLt; omega), add_comm]

/-! ### Lemma A1: General-Weight Case B Crossing Implies Extreme `B`-Concentration -/

/-- **Lemma A1 (General-Weight Case B)**: If any point `P = waypoint(j) + θ • step(π j)` on the
mid-chain (`cFirst + 1 ≤ j < cLast`, `0 ≤ θ ≤ 1`) has `P.2 = 0`, then:
- `c_min < ∑ b` (so Case B is **empty** whenever `∑ b ≤ c_min`), and
- either at least `⌊c_min / b_max⌋ + 1` small `B`-steps have `< g_max` `(A ∪ C)`-steps before them,
  or at least `⌊c_min / b_max⌋ + 1` small `B`-steps have `< g_max` `(A ∪ C)`-steps after them,
  where `g_max = ⌈(∑ b) / a_min⌉₊ + ⌈(∑ b) / c_min⌉₊ - 1`. -/
theorem generalGiantStep_caseB_of_mid_zero {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_min b_max c_min : ℝ} (hamin : 0 < a_min) (hbmax : 0 < b_max) (hcmin : 0 < c_min)
    (ha_ge : ∀ i, a_min ≤ a i) (hb_le : ∀ j, b j ≤ b_max) (hc_ge : ∀ k, c_min ≤ c k)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π)
    (j : Fin (m + 2 * d))
    (hj1 : (cFirst hd π).val + 1 ≤ j.val) (hj2 : j.val < (cLast hd π).val)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy0 : ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint π j.val +
      θ • (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).steps (π j)).2 = 0) :
    let SB := ∑ q : Fin (d - 1), b q
    let tstar := Nat.floor (c_min / b_max) + 1
    let gmax := Nat.ceil (SB / a_min) + Nat.ceil (SB / c_min) - 1
    c_min < SB ∧
    (tstar ≤ (Finset.univ.filter fun i : Fin (m + 2 * d) =>
        0 < (π i).val ∧ (π i).val < d ∧ countA π i.val + countC π i.val < gmax).card ∨
     tstar ≤ (Finset.univ.filter fun i : Fin (m + 2 * d) =>
        0 < (π i).val ∧ (π i).val < d ∧
        (m + d) - (countA π i.val + countC π i.val) < gmax).card) := by
  intro SB tstar gmax
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  have hclast_lt := cLast_lt_last hd π hroot
  have hj_lt : j.val < m + 2 * d - 1 := by omega
  have hj1_le : j.val + 1 ≤ m + 2 * d - 1 := by omega
  have hwp := generalGiantStep_waypoint_eq hm hd a b c b0 ha hb hc hb0 hsumA hsumB π hroot
    (le_of_lt hj_lt)
  have hno0 : (π j).val ≠ 0 := by
    intro h0
    have heq : π j = π ⟨m + 2 * d - 1, by omega⟩ := by rw [hroot]; exact Fin.ext h0
    have := congrArg Fin.val (π.injective heq); dsimp only at this; omega
  have hfl := cFirst_lt_cLast hd π
  have havoid := generalGiantStep_avoid_giant_seg hm hd a b c b0 ha hb hc hb0 hsumA hsumB
    π hroot hsimp j hj_lt hθ0 hθ1 (fun h0 => by omega) (fun h1 => by omega) hy0
  -- Express `P.1` and `P.2 = 0` bounds uniformly across the three step types `B`, `A`, `C`
  let P : Plane := s.waypoint π j.val + θ • s.steps (π j)
  have hP_lo : tC_w c π j.val - tB_w b π (j.val + 1) ≤ P.1 := by
    change (s.waypoint π j.val).1 + θ * (s.steps (π j)).1 ≥ _
    rw [hwp]; dsimp only
    change _ ≤ (tC_w c π j.val - tB_w b π j.val) + θ * (genGiantVec a b c b0 (π j)).1
    unfold genGiantVec
    split_ifs with h0 h1 h2
    · exact absurd h0 hno0
    · have hB : 0 < (π j).val ∧ (π j).val < d := ⟨by omega, h1⟩
      rw [tB_w_succ_of_B b π j hB]
      have hpos : 0 < b ⟨(π j).val - 1, by omega⟩ := hb _
      nlinarith
    · rw [tB_w_succ_of_not_B b π j (by omega)]; linarith
    · rw [tB_w_succ_of_not_B b π j (by omega)]
      have hpos : 0 < c ⟨(π j).val - (d + m), by have := (π j).isLt; omega⟩ := hc _
      nlinarith
  have hP_hi : P.1 ≤ tC_w c π (j.val + 1) - tB_w b π j.val := by
    change (s.waypoint π j.val).1 + θ * (s.steps (π j)).1 ≤ _
    rw [hwp]; dsimp only
    change (tC_w c π j.val - tB_w b π j.val) + θ * (genGiantVec a b c b0 (π j)).1 ≤ _
    unfold genGiantVec
    split_ifs with h0 h1 h2
    · exact absurd h0 hno0
    · rw [tC_w_succ_of_not_C c π j (by omega)]
      have hpos : 0 < b ⟨(π j).val - 1, by omega⟩ := hb _
      nlinarith
    · rw [tC_w_succ_of_not_C c π j (by omega)]; linarith
    · have hC : d + m ≤ (π j).val := by omega
      rw [tC_w_succ_of_C c π j hC]
      have hpos : 0 < c ⟨(π j).val - (d + m), by have := (π j).isLt; omega⟩ := hc _
      nlinarith
  have htA_le_tB_of_neg : P.1 < 0 → tA_w a π j.val < SB := by
    intro hneg
    have htB_le_SB : tB_w b π (j.val + 1) ≤ SB := by
      dsimp only [SB]; rw [← tB_w_at_last hd b π hroot]; exact tB_w_mono hb π hj1_le
    have hy0' : (tA_w a π j.val - tC_w c π j.val) + θ * (genGiantVec a b c b0 (π j)).2 = 0 := by
      have h := hy0; rw [hwp] at h; exact h
    have hP1' : (tC_w c π j.val - tB_w b π j.val) + θ * (genGiantVec a b c b0 (π j)).1 < 0 := by
      have h := hneg; dsimp only [P, s] at h; rw [hwp] at h; exact h
    unfold genGiantVec at hy0' hP1'
    split_ifs at hy0' hP1' with h0 h1 h2
    · exact absurd h0 hno0
    · have htB' := tB_w_mono hb π (by omega : j.val ≤ j.val + 1)
      have : tC_w c π j.val < tB_w b π (j.val + 1) := by linarith [hP_lo, hneg]
      linarith
    · have hpos : 0 < a ⟨(π j).val - d, by omega⟩ := ha _
      have htB' : tB_w b π j.val ≤ SB := le_trans (tB_w_mono hb π (by omega)) htB_le_SB
      nlinarith
    · have htB' : tB_w b π j.val ≤ SB := le_trans (tB_w_mono hb π (by omega)) htB_le_SB
      linarith
  have htA_tail_of_gt : b0 < P.1 → (∑ i : Fin m, a i) - tA_w a π (j.val + 1) < SB := by
    intro hgt
    have htB_nn : 0 ≤ tB_w b π j.val := by
      calc (0 : ℝ) = (countB π j.val : ℝ) * 0 := by ring
        _ ≤ tB_w b π j.val := tB_w_ge_mul (fun q => (hb q).le) π j.val
    have hy0' : (tA_w a π j.val - tC_w c π j.val) + θ * (genGiantVec a b c b0 (π j)).2 = 0 := by
      have h := hy0; rw [hwp] at h; exact h
    have hP1' : b0 < (tC_w c π j.val - tB_w b π j.val) + θ * (genGiantVec a b c b0 (π j)).1 := by
      have h := hgt; dsimp only [P, s] at h; rw [hwp] at h; exact h
    have hCtail : (∑ k : Fin d, c k) - tC_w c π (j.val + 1) < SB := by
      have : b0 < tC_w c π (j.val + 1) - tB_w b π j.val := lt_of_lt_of_le hgt hP_hi
      linarith
    unfold genGiantVec at hy0' hP1'
    split_ifs at hy0' hP1' with h0 h1 h2
    · exact absurd h0 hno0
    · rw [tA_w_succ_of_not_A a π j (by omega)]
      rw [tC_w_succ_of_not_C c π j (by omega)] at hCtail
      linarith
    · have hA : d ≤ (π j).val ∧ (π j).val < d + m := ⟨by omega, h2⟩
      rw [tA_w_succ_of_A a π j hA]
      rw [tC_w_succ_of_not_C c π j (by omega)] at hCtail
      have hpos : 0 < a ⟨(π j).val - d, by omega⟩ := ha _
      nlinarith
    · rw [tA_w_succ_of_not_A a π j (by omega)]
      linarith
  have hmidC := countC_mid_bounds hd π hroot hj1 (le_of_lt hj2)
  have hSB_pos : 0 < SB := Finset.sum_pos (fun q _ => hb q) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rcases havoid with hneg | hgt
  · -- Case 1: `P.1 < 0`
    have hC_lt_B : tC_w c π j.val < tB_w b π (j.val + 1) := by linarith
    have htB_le_SB : tB_w b π (j.val + 1) ≤ SB := by
      dsimp only [SB]; rw [← tB_w_at_last hd b π hroot]; exact tB_w_mono hb π hj1_le
    have hcmin_le_tC : c_min ≤ tC_w c π j.val := by
      have h1 := tC_w_ge_mul hc_ge π j.val
      have h2 : (1 : ℝ) ≤ (countC π j.val : ℝ) := by exact_mod_cast hmidC.1
      nlinarith
    have hcmin_lt_SB : c_min < SB := by linarith
    refine ⟨hcmin_lt_SB, Or.inl ?_⟩
    have htB_le_mul := tB_w_le_mul hb_le π (j.val + 1)
    have hcountB_ge : tstar ≤ countB π (j.val + 1) := by
      dsimp only [tstar]
      have hlt : c_min / b_max < (countB π (j.val + 1) : ℝ) := by
        rw [div_lt_iff₀ hbmax]; linarith
      exact Nat.floor_lt (by positivity) |>.mpr hlt
    have hcountA_lt : countA π j.val < Nat.ceil (SB / a_min) := by
      have h1 := tA_w_ge_mul ha_ge π j.val
      have h2 := htA_le_tB_of_neg hneg
      have h3 : (countA π j.val : ℝ) < SB / a_min := by rw [lt_div_iff₀ hamin]; linarith
      exact Nat.lt_ceil.mpr h3
    have hcountC_lt : countC π j.val < Nat.ceil (SB / c_min) := by
      have h1 := tC_w_ge_mul hc_ge π j.val
      have h3 : (countC π j.val : ℝ) < SB / c_min := by rw [lt_div_iff₀ hcmin]; linarith
      exact Nat.lt_ceil.mpr h3
    have hsub : (Finset.univ.filter fun i : Fin (m + 2 * d) =>
        i.val < j.val + 1 ∧ 0 < (π i).val ∧ (π i).val < d) ⊆
        (Finset.univ.filter fun i : Fin (m + 2 * d) =>
          0 < (π i).val ∧ (π i).val < d ∧ countA π i.val + countC π i.val < gmax) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, ?_⟩
      have hA_le : countA π i.val ≤ countA π j.val := countA_mono π (by omega)
      have hC_le : countC π i.val ≤ countC π j.val := countC_mono π (by omega)
      have hceilC : 1 ≤ Nat.ceil (SB / c_min) := by
        have : (0 : ℝ) < SB / c_min := div_pos hSB_pos hcmin
        exact Nat.ceil_pos.mpr this
      have hceilA : 1 ≤ Nat.ceil (SB / a_min) := by
        have : (0 : ℝ) < SB / a_min := div_pos hSB_pos hamin
        exact Nat.ceil_pos.mpr this
      dsimp only [gmax]; omega
    exact le_trans hcountB_ge (Finset.card_le_card hsub)
  · -- Case 2: `b0 < P.1`
    have hCtail_lt_Btail : (∑ k : Fin d, c k) - tC_w c π (j.val + 1) <
        SB - tB_w b π j.val := by linarith
    have htB_nn : 0 ≤ tB_w b π j.val := by
      calc (0 : ℝ) = (countB π j.val : ℝ) * 0 := by ring
        _ ≤ tB_w b π j.val := tB_w_ge_mul (fun q => (hb q).le) π j.val
    have hC_lt_d : countC π (j.val + 1) ≤ d - 1 :=
      (countC_mid_bounds hd π hroot (by omega) (by omega)).2
    have hcmin_le_tail : c_min ≤ (∑ k : Fin d, c k) - tC_w c π (j.val + 1) := by
      have h1 := tail_tC_w_ge_mul hd hc_ge π hroot hj1_le
      have h2 : (1 : ℝ) ≤ ((d - countC π (j.val + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ d - countC π (j.val + 1))
      nlinarith
    have hcmin_lt_SB : c_min < SB := by linarith
    refine ⟨hcmin_lt_SB, Or.inr ?_⟩
    have hBtail_le := tail_tB_w_le_mul hd hb_le π hroot (le_of_lt hj_lt)
    have hcountB_tail_ge : tstar ≤ (d - 1) - countB π j.val := by
      dsimp only [tstar]
      have hlt : c_min / b_max < (((d - 1) - countB π j.val : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hbmax]; linarith
      exact Nat.floor_lt (by positivity) |>.mpr hlt
    have hAtail_lt : m - countA π (j.val + 1) < Nat.ceil (SB / a_min) := by
      have h1 := tail_tA_w_ge_mul hd ha_ge π hroot hj1_le
      have h2 := htA_tail_of_gt hgt
      have h3 : ((m - countA π (j.val + 1) : ℕ) : ℝ) < SB / a_min := by
        rw [lt_div_iff₀ hamin]; linarith
      exact Nat.lt_ceil.mpr h3
    have hCtail_lt : d - countC π (j.val + 1) < Nat.ceil (SB / c_min) := by
      have h1 := tail_tC_w_ge_mul hd hc_ge π hroot hj1_le
      have h3 : ((d - countC π (j.val + 1) : ℕ) : ℝ) < SB / c_min := by
        rw [lt_div_iff₀ hcmin]; linarith
      exact Nat.lt_ceil.mpr h3
    let S2 := Finset.univ.filter fun i : Fin (m + 2 * d) =>
      j.val ≤ i.val ∧ i.val < m + 2 * d - 1 ∧ 0 < (π i).val ∧ (π i).val < d
    have hS2_card : S2.card = (d - 1) - countB π j.val := by
      let S1 := Finset.univ.filter fun i : Fin (m + 2 * d) =>
        i.val < j.val ∧ 0 < (π i).val ∧ (π i).val < d
      let Stall := Finset.univ.filter fun i : Fin (m + 2 * d) =>
        i.val < m + 2 * d - 1 ∧ 0 < (π i).val ∧ (π i).val < d
      have hun : S1 ∪ S2 = Stall := by
        ext i; simp only [S1, S2, Stall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; omega
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have htot : Stall.card = d - 1 := (count_at_last hd π hroot).2.1
      change countB π j.val + S2.card = Stall.card at hc; omega
    have hsub : S2 ⊆ Finset.univ.filter fun i : Fin (m + 2 * d) =>
        0 < (π i).val ∧ (π i).val < d ∧
        (m + d) - (countA π i.val + countC π i.val) < gmax := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hlt, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, ?_⟩
      -- Note: if `i = j`, then `π j` is a `B`-step, so `countA/C` at `j` equal `countA/C` at `j+1`
      have hA_ge : countA π (j.val + 1) ≤ countA π i.val := by
        by_cases heq : i.val = j.val
        · have hji : i = j := Fin.ext heq
          rw [heq]; unfold countA
          refine Finset.card_le_card fun r hr => ?_
          rcases (Finset.mem_filter.mp hr).2 with ⟨hr1, hr2, hr3⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hr2, hr3⟩
          by_contra hnot
          have hrj : r = j := Fin.ext (by omega)
          rw [hrj, ← hji] at hr2; omega
        · exact countA_mono π (by omega)
      have hC_ge : countC π (j.val + 1) ≤ countC π i.val := by
        by_cases heq : i.val = j.val
        · have hji : i = j := Fin.ext heq
          rw [heq]; unfold countC
          refine Finset.card_le_card fun r hr => ?_
          rcases (Finset.mem_filter.mp hr).2 with ⟨hr1, hr2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hr2⟩
          by_contra hnot
          have hrj : r = j := Fin.ext (by omega)
          rw [hrj, ← hji] at hr2; omega
        · exact countC_mono π (by omega)
      have hA_le_m : countA π (j.val + 1) ≤ m :=
        le_trans (countA_mono π hj1_le) (le_of_eq (count_at_last hd π hroot).1)
      have hC_le_d : countC π (j.val + 1) ≤ d :=
        le_trans (countC_mono π hj1_le) (le_of_eq (count_at_last hd π hroot).2.2)
      have hceilC : 1 ≤ Nat.ceil (SB / c_min) := Nat.ceil_pos.mpr (div_pos hSB_pos hcmin)
      have hceilA : 1 ≤ Nat.ceil (SB / a_min) := Nat.ceil_pos.mpr (div_pos hSB_pos hamin)
      dsimp only [gmax]; omega
    exact le_trans hcountB_tail_ge (by rw [← hS2_card]; exact Finset.card_le_card hsub)

/-! ### Lemma A2: Mid-Chain Sign Dichotomy -/

/-- **Lemma A2 (General-Weight Mid-Chain Sign Dichotomy)**: If no point on the mid-chain
`[cFirst + 1, cLast)` has `y = 0`, then either every vertex `k ∈ [cFirst + 1, cLast]` has `y > 0`
or every such vertex has `y < 0`. -/
theorem generalGiantStep_mid_sign_dichotomy {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hno0 : ∀ (j : Fin (m + 2 * d)),
      (cFirst hd π).val + 1 ≤ j.val → j.val < (cLast hd π).val →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint π j.val +
          θ • (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).steps (π j)).2 ≠ 0) :
    (∀ k : ℕ, (cFirst hd π).val + 1 ≤ k → k ≤ (cLast hd π).val →
      0 < ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint π k).2) ∨
    (∀ k : ℕ, (cFirst hd π).val + 1 ≤ k → k ≤ (cLast hd π).val →
      ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint π k).2 < 0) := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  have hlt_fl := cFirst_lt_cLast hd π
  have hne_start : (s.waypoint π ((cFirst hd π).val + 1)).2 ≠ 0 := by
    have h0 := hno0 ⟨(cFirst hd π).val + 1, by have := (cLast hd π).isLt; omega⟩
      le_rfl hlt_fl 0 le_rfl zero_le_one
    simpa [s] using h0
  have hstep_same_sign : ∀ (k : ℕ) (hk1 : (cFirst hd π).val + 1 ≤ k) (hk2 : k < (cLast hd π).val),
      (0 < (s.waypoint π k).2 ↔ 0 < (s.waypoint π (k + 1)).2) ∧
      ((s.waypoint π k).2 < 0 ↔ (s.waypoint π (k + 1)).2 < 0) := by
    intro k hk1 hk2
    let j : Fin (m + 2 * d) := ⟨k, by have := (cLast hd π).isLt; omega⟩
    have hsucc : (s.waypoint π (k + 1)).2 = (s.waypoint π k).2 + (s.steps (π j)).2 := by
      have := congrArg Prod.snd (s.waypoint_succ π j); simpa [j] using this
    have hne0 : (s.waypoint π k).2 ≠ 0 := by
      have := hno0 j hk1 hk2 0 le_rfl zero_le_one; simpa [s, j] using this
    have hne1 : (s.waypoint π (k + 1)).2 ≠ 0 := by
      have := hno0 j hk1 hk2 1 zero_le_one le_rfl
      rw [one_smul, ← s.waypoint_succ π j] at this; exact this
    have hno_cross : ¬ ((0 < (s.waypoint π k).2 ∧ (s.waypoint π (k + 1)).2 < 0) ∨
        ((s.waypoint π k).2 < 0 ∧ 0 < (s.waypoint π (k + 1)).2)) := by
      intro hcross
      have hdiff_ne : (s.steps (π j)).2 ≠ 0 := by
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      let θ : ℝ := -(s.waypoint π k).2 / (s.steps (π j)).2
      have hθ0 : 0 ≤ θ := by
        dsimp only [θ]
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · exact div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := by
        dsimp only [θ]
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [div_le_iff_of_neg (by linarith)]; linarith
        · rw [div_le_one (by linarith)]; linarith
      have hzero : (s.waypoint π j.val + θ • s.steps (π j)).2 = 0 := by
        change (s.waypoint π k).2 +
          (-(s.waypoint π k).2 / (s.steps (π j)).2) * (s.steps (π j)).2 = 0
        field_simp [hdiff_ne]; ring
      exact hno0 j hk1 hk2 θ hθ0 hθ1 hzero
    constructor
    · constructor <;> intro h <;> by_contra h' <;>
        (have : (s.waypoint π _).2 < 0 := lt_of_le_of_ne (not_lt.mp h') (by assumption)) <;>
        exact hno_cross (by tauto)
    · constructor <;> intro h <;> by_contra h' <;>
        (have : 0 < (s.waypoint π _).2 :=
          lt_of_le_of_ne (not_lt.mp h') (Ne.symm (by assumption))) <;>
        exact hno_cross (by tauto)
  rcases lt_or_gt_of_ne hne_start with hneg | hpos
  · right
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact hneg
    | succ k hk1' ih =>
      exact (hstep_same_sign k hk1' (by omega)).2.mp (ih (by omega))
  · left
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact hpos
    | succ k hk1' ih =>
      exact (hstep_same_sign k hk1' (by omega)).1.mp (ih (by omega))

/-! ### Lemma A3: General-Weight End-Spill -/

/-- **Lemma A3 (General-Weight End-Spill)**: In Case A+ with `c_max ≤ b0`, if
`s_post := m - countA π (cLast + 1) ≥ 1`, then
`⌊s_post * a_min / b_max⌋ + 1 ≤ (d - 1) - countB π cLast`. -/
theorem generalGiantStep_caseA_pos_endSpill {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_min b_max c_max : ℝ} (hamin : 0 < a_min) (hbmax : 0 < b_max)
    (ha_ge : ∀ i, a_min ≤ a i) (hb_le : ∀ j, b j ≤ b_max) (hc_le : ∀ k, c k ≤ c_max)
    (hcmax_b0 : c_max ≤ b0)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π)
    (hy_pos : 0 < ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint π
      (cLast hd π).val).2)
    (hs_pos : 1 ≤ m - countA π ((cLast hd π).val + 1)) :
    Nat.floor ((((m - countA π ((cLast hd π).val + 1) : ℕ) : ℝ) * a_min) / b_max) + 1 ≤
      (d - 1) - countB π (cLast hd π).val := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  let j := cLast hd π
  have hj_lt : j.val < m + 2 * d - 1 := cLast_lt_last hd π hroot
  have hC : d + m ≤ (π j).val :=
    (Finset.mem_filter.mp (Finset.max'_mem (cPosSet π) (cPosSet_nonempty hd π))).2
  let c_idx : Fin d := ⟨(π j).val - (d + m), by have := (π j).isLt; omega⟩
  have hst : s.steps (π j) = (c c_idx, -c c_idx) := by
    change genGiantVec a b c b0 (π j) = _
    simp only [genGiantVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega,
      show ¬ (π j).val < d + m by omega, ↓reduceDIte, c_idx]
  have hwp := generalGiantStep_waypoint_eq hm hd a b c b0 ha hb hc hb0 hsumA hsumB π hroot
    (le_of_lt hj_lt)
  have htC_succ : tC_w c π (j.val + 1) = ∑ k : Fin d, c k := by
    rw [← tC_w_at_last hd c π hroot]; unfold tC_w; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨_, hiC⟩
      have hle : i.val ≤ (cLast hd π).val :=
        Finset.le_max' (cPosSet π) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩)
      exact ⟨by omega, hiC⟩
    · intro ⟨_, hiC⟩
      have hle : i.val ≤ (cLast hd π).val :=
        Finset.le_max' (cPosSet π) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩)
      exact ⟨by omega, hiC⟩
  have htC_j : tC_w c π j.val = (∑ k : Fin d, c k) - c c_idx := by
    have := tC_w_succ_of_C c π j hC; rw [htC_succ] at this; linarith
  have htA_succ : tA_w a π (j.val + 1) = tA_w a π j.val := tA_w_succ_of_not_A a π j (by omega)
  have htailA := tail_tA_w_ge_mul hd ha_ge π hroot (by omega : j.val + 1 ≤ m + 2 * d - 1)
  rw [htA_succ] at htailA
  have hs_real : (1 : ℝ) ≤ ((m - countA π (j.val + 1) : ℕ) : ℝ) := by exact_mod_cast hs_pos
  have htailA_pos : 0 < (∑ i : Fin m, a i) - tA_w a π j.val := by nlinarith
  have hy_val : (s.waypoint π j.val).2 = tA_w a π j.val - tC_w c π j.val := by
    rw [hwp]
  have hc_pos : 0 < c c_idx := hc c_idx
  let θ : ℝ := (tA_w a π j.val - tC_w c π j.val) / c c_idx
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hc_pos.le
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]; rw [div_le_one hc_pos]; linarith
  have hy0 : (s.waypoint π j.val + θ • s.steps (π j)).2 = 0 := by
    rw [hwp, hst]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, θ]
    field_simp [hc_pos.ne']; ring
  have hfl := cFirst_lt_cLast hd π
  have havoid := generalGiantStep_avoid_giant_seg hm hd a b c b0 ha hb hc hb0 hsumA hsumB
    π hroot hsimp j hj_lt hθ0 hθ1 (fun h0 => by omega)
    (fun _ => by dsimp only [θ]; rw [div_lt_one hc_pos]; linarith) hy0
  have hx_val : (s.waypoint π j.val + θ • s.steps (π j)).1 = tA_w a π j.val - tB_w b π j.val := by
    rw [hwp, hst]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, θ]
    field_simp [hc_pos.ne']; ring
  have htB_le : tB_w b π j.val ≤ ∑ q : Fin (d - 1), b q := by
    rw [← tB_w_at_last hd b π hroot]; exact tB_w_mono hb π (le_of_lt hj_lt)
  have hx_pos : 0 < (s.waypoint π j.val + θ • s.steps (π j)).1 := by
    rw [hx_val]
    have hck_le : c c_idx ≤ c_max := hc_le c_idx
    linarith
  have hx_gt : b0 < tA_w a π j.val - tB_w b π j.val := by
    rcases havoid with hneg | hgt
    · linarith
    · rwa [hx_val] at hgt
  have hBtail_le := tail_tB_w_le_mul hd hb_le π hroot (le_of_lt hj_lt)
  have hlt : (((m - countA π (j.val + 1) : ℕ) : ℝ) * a_min) / b_max <
      (((d - 1) - countB π j.val : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hbmax]; linarith
  exact Nat.floor_lt (by positivity) |>.mpr hlt

/-! ### Lemma A4 & Lemma A5: General-Weight Short-Gap Capture & Unified Forbidden Pairs -/

/-- **Lemma A4 (General-Weight Short-Gap Capture)**:
If `b ≥ 1`, `b * a_max ≤ c_min`, and `b * a_max ≤ b_min`, then a `C`-step at `j` cannot be
followed immediately by `b` `A`-steps and then a small `B`-step at `j + 1 + b`. -/
theorem generalGiantStep_not_shortGapCapture {m d b_len : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_max b_min c_min : ℝ}
    (ha_le : ∀ i, a i ≤ a_max) (hb_ge : ∀ j, b_min ≤ b j) (hc_ge : ∀ k, c_min ≤ c k)
    (hb1 : 1 ≤ b_len)
    (hbc : (b_len : ℝ) * a_max ≤ c_min) (hbb : (b_len : ℝ) * a_max ≤ b_min)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hsimp : (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π)
    (j : Fin (m + 2 * d)) (hjB : j.val + 1 + b_len < m + 2 * d - 1)
    (hC : d + m ≤ (π j).val)
    (hAs : ∀ (r : ℕ) (_ : r < b_len),
      d ≤ (π ⟨j.val + 1 + r, by omega⟩).val ∧ (π ⟨j.val + 1 + r, by omega⟩).val < d + m)
    (hB : 0 < (π ⟨j.val + 1 + b_len, by omega⟩).val ∧
      (π ⟨j.val + 1 + b_len, by omega⟩).val < d) :
    False := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  let jB : Fin (m + 2 * d) := ⟨j.val + 1 + b_len, by omega⟩
  have hB' : 0 < (π jB).val ∧ (π jB).val < d := hB
  let SA : ℝ := ∑ r : Fin b_len,
    a ⟨(π ⟨j.val + 1 + r.val, by omega⟩).val - d, by have := hAs r.val r.isLt; omega⟩
  have hSA_pos : 0 < SA :=
    Finset.sum_pos (fun r _ => ha _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSA_le : SA ≤ (b_len : ℝ) * a_max := by
    calc SA ≤ ∑ _r : Fin b_len, a_max := Finset.sum_le_sum fun r _ => ha_le _
      _ = (b_len : ℝ) * a_max := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hwp_B : s.waypoint π jB.val = s.waypoint π (j.val + 1) + (0, SA) := by
    have hind : ∀ (t : ℕ) (ht : t ≤ b_len),
        s.waypoint π (j.val + 1 + t) = s.waypoint π (j.val + 1) +
          (0, ∑ r ∈ Finset.univ.filter (fun r : Fin b_len => r.val < t),
            a ⟨(π ⟨j.val + 1 + r.val, by omega⟩).val - d, by have := hAs r.val r.isLt; omega⟩) := by
      intro t
      induction t with
      | zero => intro _; ext <;> simp
      | succ t ih =>
        intro ht
        rw [show j.val + 1 + (t + 1) = (j.val + 1 + t) + 1 by omega,
          s.waypoint_succ π ⟨j.val + 1 + t, by omega⟩, ih (by omega)]
        have ⟨hA1, hA2⟩ := hAs t (by omega)
        have hst : s.steps (π ⟨j.val + 1 + t, by omega⟩) =
            (0, a ⟨(π ⟨j.val + 1 + t, by omega⟩).val - d, by omega⟩) := by
          change genGiantVec a b c b0 _ = _
          simp only [genGiantVec, show (π ⟨j.val + 1 + t, by omega⟩).val ≠ 0 by omega,
            show ¬ (π ⟨j.val + 1 + t, by omega⟩).val < d by omega, hA2,
            ↓reduceDIte]
        have hfil : Finset.univ.filter (fun r : Fin b_len => r.val < t + 1) =
            insert ⟨t, by omega⟩ (Finset.univ.filter (fun r : Fin b_len => r.val < t)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]; tauto
        rw [hst, hfil, Finset.sum_insert (by simp)]
        ext <;> simp; ring
    have hfull : Finset.univ.filter (fun r : Fin b_len => r.val < b_len) = Finset.univ := by
      ext r; simp
    simpa [jB, SA, hfull] using hind b_len le_rfl
  let c_idx : Fin d := ⟨(π j).val - (d + m), by have := (π j).isLt; omega⟩
  let b_idx : Fin (d - 1) := ⟨(π jB).val - 1, by have := hB'.1; have := hB'.2; omega⟩
  have hst_j : s.steps (π j) = (c c_idx, -c c_idx) := by
    change genGiantVec a b c b0 (π j) = _
    simp only [genGiantVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega,
      show ¬ (π j).val < d + m by omega, ↓reduceDIte, c_idx]
  have hst_jB : s.steps (π jB) = (-b b_idx, 0) := by
    change genGiantVec a b c b0 (π jB) = _
    simp only [genGiantVec, show (π jB).val ≠ 0 by omega, hB'.2, ↓reduceDIte, b_idx]
  have hc_pos : 0 < c c_idx := hc c_idx
  have hb_pos : 0 < b b_idx := hb b_idx
  have hSA_c : SA ≤ c c_idx := le_trans hSA_le (le_trans hbc (hc_ge c_idx))
  have hSA_b : SA ≤ b b_idx := le_trans hSA_le (le_trans hbb (hb_ge b_idx))
  let P : Plane := s.waypoint π (j.val + 1) + (-SA, SA)
  have hP_j : P ∈ s.closedStepSeg π j := by
    refine ⟨1 - SA / c c_idx, ⟨sub_nonneg.mpr ((div_le_one hc_pos).mpr hSA_c), by
      have : 0 ≤ SA / c c_idx := by positivity
      linarith⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_j]
    have hsucc := s.waypoint_succ π j
    rw [hst_j] at hsucc
    ext
    · have h1 := congrArg Prod.fst hsucc
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, P] at h1 ⊢
      field_simp [hc_pos.ne']; linarith
    · have h2 := congrArg Prod.snd hsucc
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, P] at h2 ⊢
      field_simp [hc_pos.ne']; linarith
  have hP_jB : P ∈ s.closedStepSeg π jB := by
    refine ⟨SA / b b_idx, ⟨by positivity, (div_le_one hb_pos).mpr hSA_b⟩, ?_⟩
    rw [s.waypoint_succ_sub, hwp_B, hst_jB]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero, P]
      field_simp [hb_pos.ne']
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, P]
  have hinter := ((s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp) j jB
    (by change j.val < j.val + 1 + b_len; omega)
  have hmem : P ∈ s.closedStepSeg π j ∩ s.closedStepSeg π jB := ⟨hP_j, hP_jB⟩
  rw [hinter, ite_eq_right (by change j.val + 1 + b_len ≠ j.val + 1; omega),
    ite_eq_right (by change ¬ (j.val = 0 ∧ j.val + 1 + b_len + 1 = m + 2 * d); omega)] at hmem
  exact Set.notMem_empty P hmem

/-- **Lemma A5a (Pointwise Forbidden `C-B-A` when `b_q ≤ a_r` and `b_q ≤ c_k`)**:
No small `B`-step `jB` with weight `b_q ≤ a_r` and `b_q ≤ c_k` can sit immediately between
`C_k` at `jB - 1` and `A_r` at `jB + 1`. -/
theorem generalGiantStep_not_singletonB_CA {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hsimp : (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π)
    (jB : Fin (m + 2 * d)) (hjB1 : 1 ≤ jB.val) (hjB2 : jB.val + 1 < m + 2 * d - 1)
    (hC : d + m ≤ (π ⟨jB.val - 1, by omega⟩).val)
    (hB : 0 < (π jB).val ∧ (π jB).val < d)
    (hA : d ≤ (π ⟨jB.val + 1, by omega⟩).val ∧ (π ⟨jB.val + 1, by omega⟩).val < d + m)
    (hba : b ⟨(π jB).val - 1, by omega⟩ ≤ a ⟨(π ⟨jB.val + 1, by omega⟩).val - d, by omega⟩)
    (hbc : b ⟨(π jB).val - 1, by omega⟩ ≤
      c ⟨(π ⟨jB.val - 1, by omega⟩).val - (d + m),
        by have := (π ⟨jB.val - 1, by omega⟩).isLt; omega⟩) :
    False := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  let jC : Fin (m + 2 * d) := ⟨jB.val - 1, by omega⟩
  let jA : Fin (m + 2 * d) := ⟨jB.val + 1, by omega⟩
  have hC' : d + m ≤ (π jC).val := hC
  have hA' : d ≤ (π jA).val ∧ (π jA).val < d + m := hA
  have hB' : 0 < (π jB).val ∧ (π jB).val < d := hB
  let c_idx : Fin d := ⟨(π jC).val - (d + m), by have := (π jC).isLt; omega⟩
  let b_idx : Fin (d - 1) := ⟨(π jB).val - 1, by have := hB'.1; have := hB'.2; omega⟩
  let a_idx : Fin m := ⟨(π jA).val - d, by have := hA'.1; have := hA'.2; omega⟩
  have hc_pos : 0 < c c_idx := hc c_idx
  have hb_pos : 0 < b b_idx := hb b_idx
  have ha_pos : 0 < a a_idx := ha a_idx
  have hst_C : s.steps (π jC) = (c c_idx, -c c_idx) := by
    change genGiantVec a b c b0 (π jC) = _
    simp only [genGiantVec, show (π jC).val ≠ 0 by omega, show ¬ (π jC).val < d by omega,
      show ¬ (π jC).val < d + m by omega, ↓reduceDIte, c_idx]
  have hst_B : s.steps (π jB) = (-b b_idx, 0) := by
    change genGiantVec a b c b0 (π jB) = _
    simp only [genGiantVec, show (π jB).val ≠ 0 by omega, hB'.2, ↓reduceDIte, b_idx]
  have hst_A : s.steps (π jA) = (0, a a_idx) := by
    change genGiantVec a b c b0 (π jA) = _
    simp only [genGiantVec, show (π jA).val ≠ 0 by omega, show ¬ (π jA).val < d by omega,
      hA'.2, ↓reduceDIte, a_idx]
  let P : Plane := s.waypoint π jB.val + (-b b_idx, b b_idx)
  have hP_C : P ∈ s.closedStepSeg π jC := by
    refine ⟨1 - b b_idx / c c_idx, ⟨sub_nonneg.mpr ((div_le_one hc_pos).mpr hbc), by
      have : 0 ≤ b b_idx / c c_idx := by positivity
      linarith⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_C]
    have hsucc : s.waypoint π jB.val = s.waypoint π jC.val + (c c_idx, -c c_idx) := by
      have := s.waypoint_succ π jC
      rw [show jC.val + 1 = jB.val by dsimp only [jC]; omega, hst_C] at this; exact this
    ext
    · have h1 := congrArg Prod.fst hsucc
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, P] at h1 ⊢
      field_simp [hc_pos.ne']; linarith
    · have h2 := congrArg Prod.snd hsucc
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, P] at h2 ⊢
      field_simp [hc_pos.ne']; linarith
  have hP_A : P ∈ s.closedStepSeg π jA := by
    refine ⟨b b_idx / a a_idx, ⟨by positivity, (div_le_one ha_pos).mpr hba⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_A]
    have hsucc : s.waypoint π jA.val = s.waypoint π jB.val + (-b b_idx, 0) := by
      have := s.waypoint_succ π jB; rw [hst_B] at this; exact this
    rw [hsucc]; ext
    · simp [P]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_zero, P]
      field_simp [ha_pos.ne']
  have hinter := ((s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp) jC jA
    (by change jB.val - 1 < jB.val + 1; omega)
  have hmem : P ∈ s.closedStepSeg π jC ∩ s.closedStepSeg π jA := ⟨hP_C, hP_A⟩
  rw [hinter, ite_eq_right (by change jB.val + 1 ≠ jB.val - 1 + 1; omega),
    ite_eq_right (by change ¬ (jB.val - 1 = 0 ∧ jB.val + 1 + 1 = m + 2 * d); omega)] at hmem
  exact Set.notMem_empty P hmem

/-- **Lemma A5c (Pointwise Forbidden `C-A-B` when `a_r ≤ b_q` and `a_r ≤ c_k`)**:
No `C_k` at `j`, `A_r` at `j + 1`, and small `B_q` at `j + 2` can appear consecutively when
`a_r ≤ b_q` and `a_r ≤ c_k`. -/
theorem generalGiantStep_not_CA_B_of_le {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hsimp : (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π)
    (j : Fin (m + 2 * d)) (hjB : j.val + 2 < m + 2 * d - 1)
    (hC : d + m ≤ (π j).val)
    (hA : d ≤ (π ⟨j.val + 1, by omega⟩).val ∧ (π ⟨j.val + 1, by omega⟩).val < d + m)
    (hB : 0 < (π ⟨j.val + 2, by omega⟩).val ∧ (π ⟨j.val + 2, by omega⟩).val < d)
    (hab : a ⟨(π ⟨j.val + 1, by omega⟩).val - d, by omega⟩ ≤
      b ⟨(π ⟨j.val + 2, by omega⟩).val - 1, by omega⟩)
    (hac : a ⟨(π ⟨j.val + 1, by omega⟩).val - d, by omega⟩ ≤
      c ⟨(π j).val - (d + m), by have := (π j).isLt; omega⟩) :
    False := by
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  let jA : Fin (m + 2 * d) := ⟨j.val + 1, by omega⟩
  let jB : Fin (m + 2 * d) := ⟨j.val + 2, by omega⟩
  have hA' : d ≤ (π jA).val ∧ (π jA).val < d + m := hA
  have hB' : 0 < (π jB).val ∧ (π jB).val < d := hB
  let c_idx : Fin d := ⟨(π j).val - (d + m), by have := (π j).isLt; omega⟩
  let a_idx : Fin m := ⟨(π jA).val - d, by have := hA'.1; have := hA'.2; omega⟩
  let b_idx : Fin (d - 1) := ⟨(π jB).val - 1, by have := hB'.1; have := hB'.2; omega⟩
  have hc_pos : 0 < c c_idx := hc c_idx
  have ha_pos : 0 < a a_idx := ha a_idx
  have hb_pos : 0 < b b_idx := hb b_idx
  have hst_C : s.steps (π j) = (c c_idx, -c c_idx) := by
    change genGiantVec a b c b0 (π j) = _
    simp only [genGiantVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega,
      show ¬ (π j).val < d + m by omega, ↓reduceDIte, c_idx]
  have hst_A : s.steps (π jA) = (0, a a_idx) := by
    change genGiantVec a b c b0 (π jA) = _
    simp only [genGiantVec, show (π jA).val ≠ 0 by omega, show ¬ (π jA).val < d by omega,
      hA'.2, ↓reduceDIte, a_idx]
  have hst_B : s.steps (π jB) = (-b b_idx, 0) := by
    change genGiantVec a b c b0 (π jB) = _
    simp only [genGiantVec, show (π jB).val ≠ 0 by omega, hB'.2, ↓reduceDIte, b_idx]
  let P : Plane := s.waypoint π jA.val + (-a a_idx, a a_idx)
  have hP_C : P ∈ s.closedStepSeg π j := by
    refine ⟨1 - a a_idx / c c_idx, ⟨sub_nonneg.mpr ((div_le_one hc_pos).mpr hac), by
      have : 0 ≤ a a_idx / c c_idx := by positivity
      linarith⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_C]
    have hsucc : s.waypoint π jA.val = s.waypoint π j.val + (c c_idx, -c c_idx) := by
      have := s.waypoint_succ π j; rw [hst_C] at this; exact this
    ext
    · have h1 := congrArg Prod.fst hsucc
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, P] at h1 ⊢
      field_simp [hc_pos.ne']; linarith
    · have h2 := congrArg Prod.snd hsucc
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, P] at h2 ⊢
      field_simp [hc_pos.ne']; linarith
  have hP_B : P ∈ s.closedStepSeg π jB := by
    refine ⟨a a_idx / b b_idx, ⟨by positivity, (div_le_one hb_pos).mpr hab⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_B]
    have hsucc : s.waypoint π jB.val = s.waypoint π jA.val + (0, a a_idx) := by
      have := s.waypoint_succ π jA; rw [hst_A] at this; exact this
    rw [hsucc]; ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero, P]
      field_simp [hb_pos.ne']
    · simp [P]
  have hinter := ((s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp) j jB
    (by change j.val < j.val + 2; omega)
  have hmem : P ∈ s.closedStepSeg π j ∩ s.closedStepSeg π jB := ⟨hP_C, hP_B⟩
  rw [hinter, ite_eq_right (by change j.val + 2 ≠ j.val + 1; omega),
    ite_eq_right (by change ¬ (j.val = 0 ∧ j.val + 2 + 1 = m + 2 * d); omega)] at hmem
  exact Set.notMem_empty P hmem

/-! ### General-Weight Cyclic-Shift Uniqueness on `A ∪ C` -/

/-- Weighted `A`-sum strictly before index `k` in `σ : Equiv.Perm (Fin (m + d))`. -/
def acSumA_w {m d : ℕ} (a : Fin m → ℝ) (σ : Equiv.Perm (Fin (m + d))) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < k ∧ (σ i).val < m),
    if h : (σ i).val < m then a ⟨(σ i).val, h⟩ else 0

/-- Weighted `C`-sum strictly before index `k` in `σ : Equiv.Perm (Fin (m + d))`. -/
def acSumC_w {m d : ℕ} (c : Fin d → ℝ) (σ : Equiv.Perm (Fin (m + d))) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < k ∧ m ≤ (σ i).val),
    if h : (σ i).val - m < d then c ⟨(σ i).val - m, h⟩ else 0

/-- Weighted `y`-height of vertex `k` (`0 ≤ k ≤ m + d`) in the `A ∪ C` walk of `σ`. -/
def acHeight_w {m d : ℕ} (a : Fin m → ℝ) (c : Fin d → ℝ)
    (σ : Equiv.Perm (Fin (m + d))) (k : ℕ) : ℝ :=
  acSumA_w a σ k - acSumC_w c σ k

lemma acSumA_w_total {m d : ℕ} (a : Fin m → ℝ) (σ : Equiv.Perm (Fin (m + d))) :
    acSumA_w a σ (m + d) = ∑ i : Fin m, a i := by
  unfold acSumA_w
  refine Finset.sum_bij (fun i hi => ⟨(σ i).val, (Finset.mem_filter.mp hi).2.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ heq => σ.injective (Fin.ext (Fin.mk.inj heq)))
    (fun r _ => ⟨σ.symm ⟨r.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (σ.symm _).isLt, by simp [Equiv.apply_symm_apply]⟩,
      by ext; simp [Equiv.apply_symm_apply]⟩)
    (fun i hi => by simp only [(Finset.mem_filter.mp hi).2.2, ↓reduceDIte])

lemma acSumC_w_total {m d : ℕ} (c : Fin d → ℝ) (σ : Equiv.Perm (Fin (m + d))) :
    acSumC_w c σ (m + d) = ∑ k : Fin d, c k := by
  unfold acSumC_w
  refine Finset.sum_bij (fun i hi => ⟨(σ i).val - m, by
      have := (Finset.mem_filter.mp hi).2.2; have := (σ i).isLt; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have h1 := (Finset.mem_filter.mp hi₁).2.2
      have h2 := (Finset.mem_filter.mp hi₂).2.2
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact σ.injective (Fin.ext (by omega)))
    (fun r _ => ⟨σ.symm ⟨m + r.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (σ.symm _).isLt, by simp [Equiv.apply_symm_apply]⟩,
      by ext; simp [Equiv.apply_symm_apply]⟩)
    (fun i hi => by
      have := (Finset.mem_filter.mp hi).2.2; have := (σ i).isLt
      simp only [show (σ i).val - m < d by omega, ↓reduceDIte])

lemma acHeight_w_zero {m d : ℕ} (a : Fin m → ℝ) (c : Fin d → ℝ)
    (σ : Equiv.Perm (Fin (m + d))) : acHeight_w a c σ 0 = 0 := by
  unfold acHeight_w acSumA_w acSumC_w; simp

lemma acHeight_w_total {m d : ℕ} {a : Fin m → ℝ} {c : Fin d → ℝ}
    (hsumA : ∑ i, a i = ∑ k, c k) (σ : Equiv.Perm (Fin (m + d))) :
    acHeight_w a c σ (m + d) = 0 := by
  unfold acHeight_w; rw [acSumA_w_total, acSumC_w_total, hsumA, sub_self]

/-- General-weight Case A+ predicate purely on `σ : Equiv.Perm (Fin (m + d))`. -/
def IsCaseAPosAC_w {m d : ℕ} (hd : 3 ≤ d) (a : Fin m → ℝ) (c : Fin d → ℝ)
    (σ : Equiv.Perm (Fin (m + d))) : Prop :=
  ∀ k : ℕ, (acCFirst hd σ).val + 1 ≤ k → k ≤ (acCLast hd σ).val → 0 < acHeight_w a c σ k

private lemma acSumC_w_after_last {m d : ℕ} (hd : 3 ≤ d) (c : Fin d → ℝ)
    (σ : Equiv.Perm (Fin (m + d))) {k : ℕ} (hk1 : (acCLast hd σ).val + 1 ≤ k) :
    acSumC_w c σ k = ∑ r : Fin d, c r := by
  rw [← acSumC_w_total c σ]; unfold acSumC_w; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨_, h2⟩; exact ⟨i.isLt, h2⟩
  · intro ⟨_, h2⟩
    have hle : i.val ≤ (acCLast hd σ).val :=
      Finset.le_max' (acCPosSet σ) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    exact ⟨by omega, h2⟩

private lemma acSumC_w_before_first {m d : ℕ} (hd : 3 ≤ d) (c : Fin d → ℝ)
    (σ : Equiv.Perm (Fin (m + d))) {k : ℕ} (hk : k ≤ (acCFirst hd σ).val) :
    acSumC_w c σ k = 0 := by
  unfold acSumC_w
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
  have hge : (acCFirst hd σ).val ≤ i.val :=
    Finset.min'_le (acCPosSet σ) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  omega

private lemma acSumA_w_strictMono_outside {m d : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin (m + d))) {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk2 : k₂ ≤ m + d)
    (hA : ∀ i : Fin (m + d), k₁ ≤ i.val → i.val < k₂ → (σ i).val < m) :
    acSumA_w a σ k₁ < acSumA_w a σ k₂ := by
  unfold acSumA_w
  let S1 := Finset.univ.filter fun i : Fin (m + d) => i.val < k₁ ∧ (σ i).val < m
  let S2 := Finset.univ.filter fun i : Fin (m + d) => i.val < k₂ ∧ (σ i).val < m
  have hsub : S1 ⊂ S2 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi => ?_, fun heq => ?_⟩
    · rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩
    · have hmem : (⟨k₁, by omega⟩ : Fin (m + d)) ∈ S2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, hA ⟨k₁, by omega⟩ le_rfl h12⟩
      rw [← heq] at hmem
      have := (Finset.mem_filter.mp hmem).2.1; dsimp only at this; omega
  have hpos : ∀ i ∈ S2 \ S1, 0 < if h : (σ i).val < m then a ⟨(σ i).val, h⟩ else 0 := fun i hi => by
    have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2
    simp only [h2, ↓reduceDIte]; exact ha _
  have hne : (S2 \ S1).Nonempty := Finset.sdiff_nonempty.mpr (Finset.not_subset.mpr
    ⟨⟨k₁, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, hA ⟨k₁, by omega⟩ le_rfl h12⟩,
      by simp [S1]⟩)
  have hsum_sdiff : 0 < ∑ i ∈ S2 \ S1, (if h : (σ i).val < m then a ⟨(σ i).val, h⟩ else 0) :=
    Finset.sum_pos hpos hne
  have hun := Finset.sum_sdiff hsub.subset (f := fun i : Fin (m + d) =>
    if h : (σ i).val < m then a ⟨(σ i).val, h⟩ else 0)
  linarith

/-- Under `IsCaseAPosAC_w a c σ`, the vertex `v_min := ((acCLast σ).val + 1) % (m + d)` is the
**strict unique global minimum** of `acHeight_w a c σ` on `Fin (m + d)`. -/
theorem acHeight_w_strict_unique_min_of_caseAPos {m d : ℕ} (hd : 3 ≤ d)
    {a : Fin m → ℝ} {c : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (hsumA : ∑ i, a i = ∑ k, c k)
    (σ : Equiv.Perm (Fin (m + d))) (hpos : IsCaseAPosAC_w hd a c σ) :
    let vmin : Fin (m + d) := ⟨((acCLast hd σ).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
    ∀ k : Fin (m + d), k ≠ vmin → acHeight_w a c σ vmin.val < acHeight_w a c σ k.val := by
  intro vmin k hne
  have hA_before : ∀ i : Fin (m + d),
      i.val < (acCFirst hd σ).val → (σ i).val < m := fun i hi => by
    by_contra hge
    have hge : (acCFirst hd σ).val ≤ i.val :=
      Finset.min'_le (acCPosSet σ) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    omega
  have hA_after : ∀ i : Fin (m + d),
      (acCLast hd σ).val + 1 ≤ i.val → (σ i).val < m := fun i hi => by
    by_contra hge
    have hle : i.val ≤ (acCLast hd σ).val :=
      Finset.le_max' (acCPosSet σ) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    omega
  by_cases hs0 : (acCLast hd σ).val + 1 = m + d
  · have hvmin0 : vmin.val = 0 := by dsimp only [vmin]; rw [hs0, Nat.mod_self]
    rw [hvmin0, acHeight_w_zero]
    have hk_pos : 0 < k.val := by by_contra h0; exact hne (Fin.ext (by omega))
    by_cases hk1 : k.val ≤ (acCFirst hd σ).val
    · unfold acHeight_w; rw [acSumC_w_before_first hd c σ hk1, sub_zero]
      have h0 : acSumA_w a σ 0 = 0 := by unfold acSumA_w; simp
      rw [← h0]
      exact acSumA_w_strictMono_outside ha σ hk_pos (le_of_lt k.isLt)
        (fun i _ hi => hA_before i (by omega))
    · exact hpos k.val (by omega) (by have := k.isLt; omega)
  · have hlt_md : (acCLast hd σ).val + 1 < m + d := by have := (acCLast hd σ).isLt; omega
    have hvmin_val : vmin.val = (acCLast hd σ).val + 1 := by
      dsimp only [vmin]; exact Nat.mod_eq_of_lt hlt_md
    have hvmin_neg : acHeight_w a c σ vmin.val < 0 := by
      rw [hvmin_val, ← acHeight_w_total hsumA σ]
      unfold acHeight_w
      rw [acSumC_w_after_last hd c σ le_rfl, acSumC_w_total]
      have hlt := acSumA_w_strictMono_outside ha σ hlt_md le_rfl (fun i hi _ => hA_after i hi)
      linarith
    by_cases hk1 : k.val ≤ (acCFirst hd σ).val
    · have hnn : 0 ≤ acHeight_w a c σ k.val := by
        unfold acHeight_w; rw [acSumC_w_before_first hd c σ hk1, sub_zero]
        unfold acSumA_w
        exact Finset.sum_nonneg fun i _ => by split_ifs with h <;> [exact (ha _).le; exact le_rfl]
      linarith
    · by_cases hk2 : k.val ≤ (acCLast hd σ).val
      · have := hpos k.val (by omega) hk2; linarith
      · have hk_gt : vmin.val < k.val := by
          have hne_val : k.val ≠ vmin.val := fun heq => hne (Fin.ext heq)
          omega
        unfold acHeight_w
        rw [acSumC_w_after_last hd c σ (by omega), acSumC_w_after_last hd c σ (by omega)]
        have hlt := acSumA_w_strictMono_outside ha σ hk_gt (le_of_lt k.isLt)
          (fun i hi _ => hA_after i (by omega))
        linarith

/-- Exact height translation under `shiftAC`:
`acHeight_w a c (shiftAC r σ) k = acHeight_w a c σ (k + r) - acHeight_w a c σ r`. -/
lemma acHeight_w_shiftAC {m d : ℕ} (hd : 3 ≤ d) {a : Fin m → ℝ} {c : Fin d → ℝ}
    (hsumA : ∑ i, a i = ∑ k, c k) (r : Fin (m + d))
    (σ : Equiv.Perm (Fin (m + d))) (k : Fin (m + d)) :
    acHeight_w a c (shiftAC hd r σ) k.val =
      acHeight_w a c σ (k + r).val - acHeight_w a c σ r.val := by
  let stepY : Fin (m + d) → ℝ := fun x =>
    if h : x.val < m then a ⟨x.val, h⟩
    else -(if h2 : x.val - m < d then c ⟨x.val - m, h2⟩ else 0)
  have hsum_eq : ∀ (τ : Equiv.Perm (Fin (m + d))) (j : ℕ), j ≤ m + d →
      acHeight_w a c τ j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < j), stepY (τ i) := by
    intro τ j _
    have hsplit : Finset.univ.filter (fun i : Fin (m + d) => i.val < j) =
        (Finset.univ.filter fun i : Fin (m + d) => i.val < j ∧ (τ i).val < m) ∪
        (Finset.univ.filter fun i : Fin (m + d) => i.val < j ∧ m ≤ (τ i).val) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (m + d) => i.val < j ∧ (τ i).val < m)
        (Finset.univ.filter fun i : Fin (m + d) => i.val < j ∧ m ≤ (τ i).val) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < j ∧ (τ i).val < m),
        stepY (τ i) = acSumA_w a τ j := by
      unfold acSumA_w
      exact Finset.sum_congr rfl fun i hi => by
        simp only [stepY, (Finset.mem_filter.mp hi).2.2, ↓reduceDIte]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < j ∧ m ≤ (τ i).val),
        stepY (τ i) = -acSumC_w c τ j := by
      unfold acSumC_w; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        have hge := (Finset.mem_filter.mp hi).2.2
        simp only [stepY, show ¬ (τ i).val < m by omega, ↓reduceDIte]
    rw [h1, h2]; unfold acHeight_w; ring
  have htot0 : ∑ i : Fin (m + d), stepY (σ i) = 0 := by
    have h := hsum_eq σ (m + d) le_rfl
    have hall : Finset.univ.filter (fun i : Fin (m + d) => i.val < m + d) = Finset.univ := by
      ext i; simp
    rw [hall, acHeight_w_total hsumA σ] at h; exact h.symm
  rw [hsum_eq (shiftAC hd r σ) k.val (le_of_lt k.isLt),
    hsum_eq σ (k + r).val (le_of_lt (k + r).isLt),
    hsum_eq σ r.val (le_of_lt r.isLt)]
  have hlhs : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + d) => i.val < k.val),
      stepY ((shiftAC hd r σ) i) =
      ∑ j ∈ (Finset.univ.filter fun i : Fin (m + d) => i.val < k.val).image (· + r),
        stepY (σ j) := by
    rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hlhs]
  by_cases hwrap : k.val + r.val < m + d
  · have hkr : (k + r).val = k.val + r.val := by rw [Fin.val_add]; exact Nat.mod_eq_of_lt hwrap
    have hun : Finset.univ.filter (fun j : Fin (m + d) => j.val < (k + r).val) =
        Finset.univ.filter (fun j : Fin (m + d) => j.val < r.val) ∪
        (Finset.univ.filter fun i : Fin (m + d) => i.val < k.val).image (· + r) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        by_cases hjr : j.val < r.val
        · exact Or.inl hjr
        · refine Or.inr ⟨⟨j.val - r.val, by omega⟩, by dsimp only; omega, ?_⟩
          ext; rw [Fin.val_add]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rintro (hjr | ⟨i, hi, rfl⟩)
        · omega
        · rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin (m + d) => j.val < r.val)
        ((Finset.univ.filter fun i : Fin (m + d) => i.val < k.val).image (· + r)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have hjr := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      have hi' := (Finset.mem_filter.mp hi).2
      rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)] at hjr; omega
    rw [hun, Finset.sum_union hdisj]; ring
  · push Not at hwrap
    have hkr : (k + r).val = k.val + r.val - (m + d) := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod hwrap,
        Nat.mod_eq_of_lt (by have := k.isLt; have := r.isLt; omega)]
    have himg : (Finset.univ.filter fun i : Fin (m + d) => i.val < k.val).image (· + r) =
        Finset.univ.filter (fun j : Fin (m + d) => j.val < (k + r).val) ∪
        Finset.univ.filter (fun j : Fin (m + d) => r.val ≤ j.val) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hir : i.val + r.val < m + d
        · right; rw [Fin.val_add, Nat.mod_eq_of_lt hir]; omega
        · left; rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by have := i.isLt; have := r.isLt; omega)]; omega
      · rintro (hj1 | hj2)
        · refine ⟨⟨j.val + (m + d) - r.val, by omega⟩, by dsimp only; omega, ?_⟩
          ext; rw [Fin.val_add]; dsimp only
          rw [show j.val + (m + d) - r.val + r.val = j.val + (m + d) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · refine ⟨⟨j.val - r.val, by have := j.isLt; omega⟩, by dsimp only; omega, ?_⟩
          ext; rw [Fin.val_add]; dsimp only
          rw [show j.val - r.val + r.val = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    have hdisj1 : Disjoint
        (Finset.univ.filter fun j : Fin (m + d) => j.val < (k + r).val)
        (Finset.univ.filter fun j : Fin (m + d) => r.val ≤ j.val) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      have := k.isLt; omega
    have hcomp : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + d) => j.val < r.val), stepY (σ j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + d) => r.val ≤ j.val), stepY (σ j) = 0 := by
      rw [← Finset.sum_union, ← htot0]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [himg, Finset.sum_union hdisj1]; linarith

open Classical in
/-- **General-Weight Cyclic-Shift Uniqueness of Case A+**:
For any `σ : Equiv.Perm (Fin (m + d))` and any `s : ℕ`, at most ONE cyclic shift `r : Fin (m + d)`
satisfies `IsCaseAPosAC_w hd a c (shiftAC hd r σ) ∧ sPostAC hd (shiftAC hd r σ) = s`. -/
theorem card_shift_caseA_pos_w_le_one {m d : ℕ} (hd : 3 ≤ d)
    {a : Fin m → ℝ} {c : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (hsumA : ∑ i, a i = ∑ k, c k)
    (σ : Equiv.Perm (Fin (m + d))) (s : ℕ) :
    (Finset.univ.filter fun r : Fin (m + d) =>
      IsCaseAPosAC_w hd a c (shiftAC hd r σ) ∧ sPostAC hd (shiftAC hd r σ) = s).card ≤ 1 := by
  have : NeZero (m + d) := ⟨by omega⟩
  rw [Finset.card_le_one]
  intro r₁ hr₁ r₂ hr₂
  rcases (Finset.mem_filter.mp hr₁).2 with ⟨hpos1, hs1⟩
  rcases (Finset.mem_filter.mp hr₂).2 with ⟨hpos2, hs2⟩
  let v1 : Fin (m + d) :=
    ⟨((acCLast hd (shiftAC hd r₁ σ)).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
  let v2 : Fin (m + d) :=
    ⟨((acCLast hd (shiftAC hd r₂ σ)).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
  have hv_eq : v1 + r₁ = v2 + r₂ := by
    by_contra hne
    have hlt1 : acHeight_w a c (shiftAC hd r₁ σ) v1.val <
        acHeight_w a c (shiftAC hd r₁ σ) (v2 + r₂ - r₁).val :=
      acHeight_w_strict_unique_min_of_caseAPos hd ha hsumA (shiftAC hd r₁ σ) hpos1 (v2 + r₂ - r₁)
        (fun heq => hne (by change v2 + r₂ - r₁ = v1 at heq; rw [← heq, sub_add_cancel]))
    have hlt2 : acHeight_w a c (shiftAC hd r₂ σ) v2.val <
        acHeight_w a c (shiftAC hd r₂ σ) (v1 + r₁ - r₂).val :=
      acHeight_w_strict_unique_min_of_caseAPos hd ha hsumA (shiftAC hd r₂ σ) hpos2 (v1 + r₁ - r₂)
        (fun heq => hne (by change v1 + r₁ - r₂ = v2 at heq; rw [← heq, sub_add_cancel]))
    rw [acHeight_w_shiftAC hd hsumA r₁ σ v1, acHeight_w_shiftAC hd hsumA r₁ σ (v2 + r₂ - r₁),
      sub_add_cancel (v2 + r₂) r₁] at hlt1
    rw [acHeight_w_shiftAC hd hsumA r₂ σ v2, acHeight_w_shiftAC hd hsumA r₂ σ (v1 + r₁ - r₂),
      sub_add_cancel (v1 + r₁) r₂] at hlt2
    linarith
  have hv12 : v1 = v2 := by
    dsimp only [v1, v2]; unfold sPostAC at hs1 hs2
    have h1 := (acCLast hd (shiftAC hd r₁ σ)).isLt
    have h2 := (acCLast hd (shiftAC hd r₂ σ)).isLt
    exact Fin.ext (by rw [show (acCLast hd (shiftAC hd r₁ σ)).val =
      (acCLast hd (shiftAC hd r₂ σ)).val by omega])
  rw [hv12] at hv_eq
  exact add_left_cancel hv_eq

open Classical in
/-- Double-counting consequence: for any `s : ℕ`, at most `(m + d - 1)!` permutations `σ` satisfy
`IsCaseAPosAC_w hd a c σ ∧ sPostAC hd σ = s`. -/
theorem card_perm_caseA_pos_w_le {m d : ℕ} (hd : 3 ≤ d)
    {a : Fin m → ℝ} {c : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (hsumA : ∑ i, a i = ∑ k, c k) (s : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + d)) =>
      IsCaseAPosAC_w hd a c σ ∧ sPostAC hd σ = s).card * (m + d) ≤ Nat.factorial (m + d) := by
  let P : Equiv.Perm (Fin (m + d)) → Prop := fun σ =>
    IsCaseAPosAC_w hd a c σ ∧ sPostAC hd σ = s
  have hconst : ∀ r : Fin (m + d),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + d)) => P (shiftAC hd r σ)).card =
      (Finset.univ.filter P).card := fun r => by
    have : NeZero (m + d) := ⟨by omega⟩
    refine Finset.card_bij (fun σ _ => shiftAC hd r σ)
      (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)
      (fun σ₁ _ σ₂ _ heq => Equiv.ext fun k => by
        have := Equiv.congr_fun heq (k - r)
        simpa [shiftAC, sub_add_cancel] using this)
      (fun τ hτ => by
        refine ⟨shiftAC hd (-r) τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have heq : shiftAC hd r (shiftAC hd (-r) τ) = τ := by
            ext k; simp [shiftAC, add_assoc]
          rw [heq]; exact (Finset.mem_filter.mp hτ).2
        · ext k; simp [shiftAC, add_assoc])
  have hdouble : (Finset.univ.filter P).card * (m + d) =
      ∑ σ : Equiv.Perm (Fin (m + d)), (Finset.univ.filter fun r => P (shiftAC hd r σ)).card := by
    calc (Finset.univ.filter P).card * (m + d)
        = ∑ _r : Fin (m + d), (Finset.univ.filter P).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ = ∑ r : Fin (m + d), (Finset.univ.filter fun σ => P (shiftAC hd r σ)).card :=
            Finset.sum_congr rfl fun r _ => (hconst r).symm
      _ = ∑ r : Fin (m + d), ∑ σ : Equiv.Perm (Fin (m + d)), if P (shiftAC hd r σ) then 1 else 0 :=
            Finset.sum_congr rfl fun r _ => Finset.card_filter _ _
      _ = ∑ σ : Equiv.Perm (Fin (m + d)), ∑ r : Fin (m + d), if P (shiftAC hd r σ) then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin (m + d)), (Finset.univ.filter fun r => P (shiftAC hd r σ)).card :=
            Finset.sum_congr rfl fun σ _ => (Finset.card_filter _ _).symm
  rw [hdouble]
  calc ∑ σ : Equiv.Perm (Fin (m + d)), (Finset.univ.filter fun r => P (shiftAC hd r σ)).card
      ≤ ∑ _σ : Equiv.Perm (Fin (m + d)), 1 :=
        Finset.sum_le_sum fun σ _ => card_shift_caseA_pos_w_le_one hd ha hsumA σ s
    _ = Nat.factorial (m + d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          smul_eq_mul, mul_one]

/-! ### Exact Translation Between `buildRootedPerm (σ, g, τ)` and `acHeight_w a c σ` -/

lemma buildRootedPerm_tA_w_posAC {m d : ℕ} (hd : 3 ≤ d) (a : Fin m → ℝ)
    (σ : Equiv.Perm (Fin (m + d))) (g : WeakComp (m + d + 1) (d - 1))
    (τ : Equiv.Perm (Fin (d - 1))) (k : Fin (m + d)) :
    tA_w a (buildRootedPerm hd (σ, g, τ)).val (posAC hd g k).val = acSumA_w a σ k.val := by
  let π := (buildRootedPerm hd (σ, g, τ)).val
  unfold tA_w acSumA_w
  refine Finset.sum_bij
    (fun i hi =>
      match (posEquiv hd g).symm ⟨i.val, by
        have := (Finset.mem_filter.mp hi).2.1; have := (posAC hd g k).isLt; omega⟩ with
      | Sum.inl k' => k'
      | Sum.inr _ => ⟨0, by omega⟩)
    (fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, h1, h2⟩
      have hi_lt : i.val < m + 2 * d - 1 := by have := (posAC hd g k).isLt; omega
      rcases hq : (posEquiv hd g).symm ⟨i.val, hi_lt⟩ with k' | j'
      · dsimp only
        have hi_eq : posAC hd g k' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq).symm
        have hi_fin : i = ⟨(posAC hd g k').val, by have := (posAC hd g k').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at h2
        have hAC := buildRootedPerm_posAC hd σ g τ k'
        change π ⟨(posAC hd g k').val, _⟩ = _ at hAC
        rw [hAC] at h2; dsimp only at h2
        have hk_lt : k'.val < k.val := by
          have hlt' : (posAC hd g k').val < (posAC hd g k).val := by rw [hi_eq]; exact hlt
          dsimp only [posAC] at hlt'
          by_contra hge; push Not at hge
          have := gapSum_mono g hge; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt, by omega⟩
      · have hi_eq : posB hd g j' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq).symm
        have hi_fin : i = ⟨(posB hd g j').val, by have := (posB hd g j').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at h1
        have hB := buildRootedPerm_posB hd σ g τ j'
        change π ⟨(posB hd g j').val, _⟩ = _ at hB
        rw [hB] at h1; dsimp only at h1; omega)
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have h1_lt : i₁.val < m + 2 * d - 1 := by
        have := (Finset.mem_filter.mp hi₁).2.1; have := (posAC hd g k).isLt; omega
      have h2_lt : i₂.val < m + 2 * d - 1 := by
        have := (Finset.mem_filter.mp hi₂).2.1; have := (posAC hd g k).isLt; omega
      rcases hq1 : (posEquiv hd g).symm ⟨i₁.val, h1_lt⟩ with k₁ | j₁
      · rcases hq2 : (posEquiv hd g).symm ⟨i₂.val, h2_lt⟩ with k₂ | j₂
        · simp only [hq1, hq2] at heq; subst heq
          have e1 := ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq1).symm
          have e2 := ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq2).symm
          exact Fin.ext (Fin.mk.inj (e1.symm.trans e2))
        · have h1 := (Finset.mem_filter.mp hi₂).2.2.1
          have hi_eq : posB hd g j₂ = ⟨i₂.val, h2_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq2).symm
          have : i₂ = ⟨(posB hd g j₂).val, by have := (posB hd g j₂).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hi_eq).symm
          rw [this] at h1; have hB := buildRootedPerm_posB hd σ g τ j₂
          change π ⟨(posB hd g j₂).val, _⟩ = _ at hB; rw [hB] at h1; dsimp only at h1; omega
      · have h1 := (Finset.mem_filter.mp hi₁).2.2.1
        have hi_eq : posB hd g j₁ = ⟨i₁.val, h1_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq1).symm
        have : i₁ = ⟨(posB hd g j₁).val, by have := (posB hd g j₁).isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [this] at h1; have hB := buildRootedPerm_posB hd σ g τ j₁
        change π ⟨(posB hd g j₁).val, _⟩ = _ at hB; rw [hB] at h1; dsimp only at h1; omega)
    (fun k' hk' => by
      rcases (Finset.mem_filter.mp hk').2 with ⟨hk_lt, hA⟩
      let i : Fin (m + 2 * d) := ⟨(posAC hd g k').val, by have := (posAC hd g k').isLt; omega⟩
      have hi_lt : i.val < (posAC hd g k).val := by
        dsimp only [i, posAC]; have := gapSum_mono g (le_of_lt hk_lt); omega
      have hAC := buildRootedPerm_posAC hd σ g τ k'
      change π i = _ at hAC
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, by rw [hAC]; dsimp; omega⟩, ?_⟩
      have hq : (posEquiv hd g).symm ⟨i.val, (posAC hd g k').isLt⟩ = Sum.inl k' :=
        (Equiv.symm_apply_eq (posEquiv hd g)).mpr rfl
      simp [hq])
    (fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, h1, h2⟩
      have hi_lt : i.val < m + 2 * d - 1 := by have := (posAC hd g k).isLt; omega
      rcases hq : (posEquiv hd g).symm ⟨i.val, hi_lt⟩ with k' | j'
      · dsimp only
        have hi_eq : posAC hd g k' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq).symm
        have hi_fin : i = ⟨(posAC hd g k').val, by have := (posAC hd g k').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        have hAC := buildRootedPerm_posAC hd σ g τ k'
        change π ⟨(posAC hd g k').val, _⟩ = _ at hAC
        have hval : (π i).val = d + (σ k').val := by rw [hi_fin, hAC]
        have h1' : d ≤ (π i).val := h1
        have h2' : (π i).val < d + m := h2
        have hlt_k' : (σ k').val < m := by omega
        change (if h : (π i).val - d < m then a ⟨(π i).val - d, h⟩ else 0) =
          (if h : (σ k').val < m then a ⟨(σ k').val, h⟩ else 0)
        rw [dite_eq_left (by omega), dite_eq_left hlt_k']
        congr 1; ext; dsimp only; omega
      · exfalso
        have hi_eq : posB hd g j' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq).symm
        have hi_fin : i = ⟨(posB hd g j').val, by have := (posB hd g j').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at h1
        have hB := buildRootedPerm_posB hd σ g τ j'
        change π ⟨(posB hd g j').val, _⟩ = _ at hB; rw [hB] at h1; dsimp only at h1; omega)

lemma buildRootedPerm_tC_w_posAC {m d : ℕ} (hd : 3 ≤ d) (c : Fin d → ℝ)
    (σ : Equiv.Perm (Fin (m + d))) (g : WeakComp (m + d + 1) (d - 1))
    (τ : Equiv.Perm (Fin (d - 1))) (k : Fin (m + d)) :
    tC_w c (buildRootedPerm hd (σ, g, τ)).val (posAC hd g k).val = acSumC_w c σ k.val := by
  let π := (buildRootedPerm hd (σ, g, τ)).val
  unfold tC_w acSumC_w
  refine Finset.sum_bij
    (fun i hi =>
      match (posEquiv hd g).symm ⟨i.val, by
        have := (Finset.mem_filter.mp hi).2.1; have := (posAC hd g k).isLt; omega⟩ with
      | Sum.inl k' => k'
      | Sum.inr _ => ⟨0, by omega⟩)
    (fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, h1⟩
      have hi_lt : i.val < m + 2 * d - 1 := by have := (posAC hd g k).isLt; omega
      rcases hq : (posEquiv hd g).symm ⟨i.val, hi_lt⟩ with k' | j'
      · dsimp only
        have hi_eq : posAC hd g k' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq).symm
        have hi_fin : i = ⟨(posAC hd g k').val, by have := (posAC hd g k').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at h1
        have hAC := buildRootedPerm_posAC hd σ g τ k'
        change π ⟨(posAC hd g k').val, _⟩ = _ at hAC
        rw [hAC] at h1; dsimp only at h1
        have hk_lt : k'.val < k.val := by
          have hlt' : (posAC hd g k').val < (posAC hd g k).val := by rw [hi_eq]; exact hlt
          dsimp only [posAC] at hlt'
          by_contra hge; push Not at hge
          have := gapSum_mono g hge; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt, by omega⟩
      · have hi_eq : posB hd g j' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq).symm
        have hi_fin : i = ⟨(posB hd g j').val, by have := (posB hd g j').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at h1
        have hB := buildRootedPerm_posB hd σ g τ j'
        change π ⟨(posB hd g j').val, _⟩ = _ at hB
        rw [hB] at h1; dsimp only at h1; omega)
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have h1_lt : i₁.val < m + 2 * d - 1 := by
        have := (Finset.mem_filter.mp hi₁).2.1; have := (posAC hd g k).isLt; omega
      have h2_lt : i₂.val < m + 2 * d - 1 := by
        have := (Finset.mem_filter.mp hi₂).2.1; have := (posAC hd g k).isLt; omega
      rcases hq1 : (posEquiv hd g).symm ⟨i₁.val, h1_lt⟩ with k₁ | j₁
      · rcases hq2 : (posEquiv hd g).symm ⟨i₂.val, h2_lt⟩ with k₂ | j₂
        · simp only [hq1, hq2] at heq; subst heq
          have e1 := ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq1).symm
          have e2 := ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq2).symm
          exact Fin.ext (Fin.mk.inj (e1.symm.trans e2))
        · have h1 := (Finset.mem_filter.mp hi₂).2.2
          have hi_eq : posB hd g j₂ = ⟨i₂.val, h2_lt⟩ :=
            ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq2).symm
          have : i₂ = ⟨(posB hd g j₂).val, by have := (posB hd g j₂).isLt; omega⟩ := by
            ext; exact (congrArg Fin.val hi_eq).symm
          rw [this] at h1; have hB := buildRootedPerm_posB hd σ g τ j₂
          change π ⟨(posB hd g j₂).val, _⟩ = _ at hB; rw [hB] at h1; dsimp only at h1; omega
      · have h1 := (Finset.mem_filter.mp hi₁).2.2
        have hi_eq : posB hd g j₁ = ⟨i₁.val, h1_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq1).symm
        have : i₁ = ⟨(posB hd g j₁).val, by have := (posB hd g j₁).isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [this] at h1; have hB := buildRootedPerm_posB hd σ g τ j₁
        change π ⟨(posB hd g j₁).val, _⟩ = _ at hB; rw [hB] at h1; dsimp only at h1; omega)
    (fun k' hk' => by
      rcases (Finset.mem_filter.mp hk').2 with ⟨hk_lt, hC⟩
      let i : Fin (m + 2 * d) := ⟨(posAC hd g k').val, by have := (posAC hd g k').isLt; omega⟩
      have hi_lt : i.val < (posAC hd g k).val := by
        dsimp only [i, posAC]; have := gapSum_mono g (le_of_lt hk_lt); omega
      have hAC := buildRootedPerm_posAC hd σ g τ k'
      change π i = _ at hAC
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, by rw [hAC]; dsimp; omega⟩, ?_⟩
      have hq : (posEquiv hd g).symm ⟨i.val, (posAC hd g k').isLt⟩ = Sum.inl k' :=
        (Equiv.symm_apply_eq (posEquiv hd g)).mpr rfl
      simp [hq])
    (fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, h1⟩
      have hi_lt : i.val < m + 2 * d - 1 := by have := (posAC hd g k).isLt; omega
      rcases hq : (posEquiv hd g).symm ⟨i.val, hi_lt⟩ with k' | j'
      · dsimp only
        have hi_eq : posAC hd g k' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq).symm
        have hi_fin : i = ⟨(posAC hd g k').val, by have := (posAC hd g k').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        have hAC := buildRootedPerm_posAC hd σ g τ k'
        change π ⟨(posAC hd g k').val, _⟩ = _ at hAC
        have hval : (π i).val = d + (σ k').val := by rw [hi_fin, hAC]
        have h1' : d + m ≤ (π i).val := h1
        have hlt' := (σ k').isLt
        change (if h : (π i).val - (d + m) < d then c ⟨(π i).val - (d + m), h⟩ else 0) =
          (if h : (σ k').val - m < d then c ⟨(σ k').val - m, h⟩ else 0)
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp only; omega
      · exfalso
        have hi_eq : posB hd g j' = ⟨i.val, hi_lt⟩ :=
          ((Equiv.symm_apply_eq (posEquiv hd g)).mp hq).symm
        have hi_fin : i = ⟨(posB hd g j').val, by have := (posB hd g j').isLt; omega⟩ := by
          ext; exact (congrArg Fin.val hi_eq).symm
        rw [hi_fin] at h1
        have hB := buildRootedPerm_posB hd σ g τ j'
        change π ⟨(posB hd g j').val, _⟩ = _ at hB; rw [hB] at h1; dsimp only at h1; omega)

/-- If `π = buildRootedPerm (σ, g, τ)` satisfies Case A+ (`y > 0` on `[cFirst + 1, cLast]`), then
`σ` satisfies `IsCaseAPosAC_w hd a c σ`. -/
lemma isCaseAPosAC_w_of_buildRootedPerm {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (σ : Equiv.Perm (Fin (m + d))) (g : WeakComp (m + d + 1) (d - 1))
    (τ : Equiv.Perm (Fin (d - 1)))
    (hpos : ∀ k : ℕ, (cFirst hd (buildRootedPerm hd (σ, g, τ)).val).val + 1 ≤ k →
      k ≤ (cLast hd (buildRootedPerm hd (σ, g, τ)).val).val →
      0 < ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint
        (buildRootedPerm hd (σ, g, τ)).val k).2) :
    IsCaseAPosAC_w hd a c σ := by
  let π := (buildRootedPerm hd (σ, g, τ)).val
  have hroot := (buildRootedPerm hd (σ, g, τ)).property
  have ⟨hfirst, hlast⟩ := buildRootedPerm_cFirst_cLast hd σ g τ
  intro k hk1 hk2
  have hk_lt : k < m + d := by have := (acCLast hd σ).isLt; omega
  let kf : Fin (m + d) := ⟨k, hk_lt⟩
  have hpos_ge : (cFirst hd π).val + 1 ≤ (posAC hd g kf).val := by
    rw [hfirst]; dsimp only [posAC, kf]
    have := gapSum_mono g (by omega : (acCFirst hd σ).val ≤ k); omega
  have hpos_le : (posAC hd g kf).val ≤ (cLast hd π).val := by
    rw [hlast]; dsimp only [posAC, kf]
    have := gapSum_mono g hk2; omega
  have hy := hpos (posAC hd g kf).val hpos_ge hpos_le
  have hwp := generalGiantStep_waypoint_eq hm hd a b c b0 ha hb hc hb0 hsumA hsumB π hroot
    (le_of_lt (posAC hd g kf).isLt)
  rw [hwp] at hy
  dsimp only at hy
  rw [buildRootedPerm_tA_w_posAC hd a σ g τ kf, buildRootedPerm_tC_w_posAC hd c σ g τ kf] at hy
  exact hy

end GiantStepGeneralCrossing

end Rwd
