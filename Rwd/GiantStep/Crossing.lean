/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.GiantStep.Model

/-!
# Universal `y = 0` Crossing Dichotomy for the Giant-Step Family (Lemma A)

Formalizes **Lemma A** of `notes/2026-12-04/022-three-ray-giant-step-joint-count.md` for every
simple rooted permutation `π` (`π (n - 1) = 0`) of `giantStepList m d δ` (`1 ≤ m`, `3 ≤ d`,
`0 < δ ≤ 1 - 1 / d`):

1. **`giantStep_caseB_of_mid_zero`**: If any point `P` on the mid-chain `W_mid` between the end of
   the first `C`-step (`cFirst π + 1`) and the start of the last `C`-step (`cLast π`) has `P.2 = 0`,
   then:
   - `1 / d < δ` (so Case B is **empty** for `δ ≤ 1 / d`), and
   - either at least `t_* = ⌊(d - 1) / (δ d)⌋ + 1` small `B`-steps have `< g_max` `(A ∪ C)`-steps
     before them, or at least `t_*` small `B`-steps have `< g_max` `(A ∪ C)`-steps after them,
     where `g_max = ⌈δ m⌉ + ⌈δ d⌉ - 1`.
2. **`giantStep_mid_sign_dichotomy`**: If Case B does not occur, then either every vertex `k` in
   `[cFirst π + 1, cLast π]` has `(waypoint π k).2 > 0` (**Case A+**) or every such vertex has
   `(waypoint π k).2 < 0` (**Case A-**).
3. **`giantStep_caseA_pos_endSpill`**: In Case A+, if `s_post := m - countA π (cLast + 1) ≥ 1`,
   then the number `t_post := (d - 1) - countB π cLast` of small `B`-steps after `C_d` satisfies
   `t_post ≥ ⌊(d - 1) * s_post / (δ * m)⌋ + 1`.
4. **`giantStep_not_shortGapCapture`**: For `1 ≤ b ≤ ⌊δ * m / (d - 1)⌋` (`δ ≤ 1 - 1 / d`), a
   `C`-step cannot be followed immediately by `b` `A`-steps and then a small `B`-step (forbids
   the Gap-0-aware event `A_j^+` in Case A+ with `s = 0`).
5. **`giantStep_not_singletonB_AC`** & **`giantStep_not_singletonB_CA`**: When `δ < (d - 1) / m`
   (`L = 0`) and `δ ≤ 1 - 1 / d`, no small `B`-step can be flanked immediately by an `A`-step and
   a `C`-step (in either order).
-/

@[expose] public section

namespace Rwd

namespace GiantStepCrossing

open StepList GiantStepModel

/-- Set of positions `j` in `π` carrying a `C`-step (`d + m ≤ (π j).val`). -/
def cPosSet {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) : Finset (Fin (m + 2 * d)) :=
  Finset.univ.filter fun j => d + m ≤ (π j).val

lemma card_cPosSet {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) : (cPosSet π).card = d := by
  trans (Finset.Ico (d + m) (m + 2 * d)).card
  · refine Finset.card_bij (fun j _ => (π j).val)
      (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, (π j).isLt⟩)
      (fun j₁ _ j₂ _ h => π.injective (Fin.ext h))
      (fun k hk => by
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        refine ⟨π.symm ⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [Equiv.apply_symm_apply, h1]
        · simp [Equiv.apply_symm_apply])
  · rw [Nat.card_Ico]; omega

lemma cPosSet_nonempty {m d : ℕ} (hd : 3 ≤ d) (π : Equiv.Perm (Fin (m + 2 * d))) :
    (cPosSet π).Nonempty := Finset.card_pos.mp (by rw [card_cPosSet]; omega)

/-- Position of the first `C`-step `C_1` in `π`. -/
def cFirst {m d : ℕ} (hd : 3 ≤ d) (π : Equiv.Perm (Fin (m + 2 * d))) : Fin (m + 2 * d) :=
  (cPosSet π).min' (cPosSet_nonempty hd π)

/-- Position of the last `C`-step `C_d` in `π`. -/
def cLast {m d : ℕ} (hd : 3 ≤ d) (π : Equiv.Perm (Fin (m + 2 * d))) : Fin (m + 2 * d) :=
  (cPosSet π).max' (cPosSet_nonempty hd π)

lemma cFirst_lt_cLast {m d : ℕ} (hd : 3 ≤ d) (π : Equiv.Perm (Fin (m + 2 * d))) :
    (cFirst hd π).val + 1 < (cLast hd π).val := by
  have hmem1 : cFirst hd π ∈ cPosSet π := Finset.min'_mem _ _
  have hmem2 : cLast hd π ∈ cPosSet π := Finset.max'_mem _ _
  have hle : cFirst hd π ≤ cLast hd π := Finset.min'_le _ _ hmem2
  by_contra hnot
  have hsub : cPosSet π ⊆ {cFirst hd π, cLast hd π} := fun j hj => by
    have h1 : (cFirst hd π).val ≤ j.val := Finset.min'_le _ j hj
    have h2 : j.val ≤ (cLast hd π).val := Finset.le_max' _ j hj
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases heq : j.val = (cFirst hd π).val
    · exact Or.inl (Fin.ext heq)
    · exact Or.inr (Fin.ext (by omega))
  have hc := Finset.card_le_card hsub
  rw [card_cPosSet] at hc
  have h2 : ({cFirst hd π, cLast hd π} : Finset (Fin (m + 2 * d))).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  omega

lemma cLast_lt_last {m d : ℕ} (hd : 3 ≤ d) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩) :
    (cLast hd π).val < m + 2 * d - 1 := by
  have hmem : cLast hd π ∈ cPosSet π := Finset.max'_mem _ _
  have hge : d + m ≤ (π (cLast hd π)).val := (Finset.mem_filter.mp hmem).2
  have hne : (cLast hd π).val ≠ m + 2 * d - 1 := fun heq => by
    have : cLast hd π = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext heq
    rw [this, hroot] at hge; dsimp only at hge; omega
  have hlt := (cLast hd π).isLt
  omega

/-- Helper: total `countA`, `countB`, `countC` at `n - 1`. -/
lemma count_at_last {m d : ℕ} (hd : 3 ≤ d) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩) :
    countA π (m + 2 * d - 1) = m ∧
    countB π (m + 2 * d - 1) = d - 1 ∧
    countC π (m + 2 * d - 1) = d := by
  have hno0 : ∀ j : Fin (m + 2 * d), j.val < m + 2 * d - 1 ↔ (π j).val ≠ 0 := fun j => by
    constructor
    · intro hlt h0
      have heq : π j = π ⟨m + 2 * d - 1, by omega⟩ := by rw [hroot]; exact Fin.ext h0
      have := congrArg Fin.val (π.injective heq); dsimp only at this; omega
    · intro hne
      have hlt := j.isLt
      by_contra hge
      have : j = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, hroot] at hne; exact hne rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold countA
    trans (Finset.Ico d (d + m)).card
    · refine Finset.card_bij (fun j _ => (π j).val)
        (fun j hj => Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2.2)
        (fun j₁ _ j₂ _ h => π.injective (Fin.ext h))
        (fun k hk => by
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          refine ⟨π.symm ⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [hno0]; simp; omega
          · simp [Equiv.apply_symm_apply, h1, h2]
          · simp [Equiv.apply_symm_apply])
    · rw [Nat.card_Ico]; omega
  · unfold countB
    trans (Finset.Ico 1 d).card
    · refine Finset.card_bij (fun j _ => (π j).val)
        (fun j hj => Finset.mem_Ico.mpr (by have := (Finset.mem_filter.mp hj).2.2; omega))
        (fun j₁ _ j₂ _ h => π.injective (Fin.ext h))
        (fun k hk => by
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          refine ⟨π.symm ⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [hno0]; simp; omega
          · simp [Equiv.apply_symm_apply]; omega
          · simp [Equiv.apply_symm_apply])
    · rw [Nat.card_Ico]
  · unfold countC
    trans (Finset.Ico (d + m) (m + 2 * d)).card
    · refine Finset.card_bij (fun j _ => (π j).val)
        (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2.2, (π j).isLt⟩)
        (fun j₁ _ j₂ _ h => π.injective (Fin.ext h))
        (fun k hk => by
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          refine ⟨π.symm ⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [hno0]; simp; omega
          · simp [Equiv.apply_symm_apply, h1]
          · simp [Equiv.apply_symm_apply])
    · rw [Nat.card_Ico]; omega

/-- Monotonicity of `countA`, `countB`, `countC`. -/
lemma countA_mono {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    countA π k₁ ≤ countA π k₂ :=
  Finset.card_le_card fun _ hj => by
    have := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, this.2.2⟩

lemma countB_mono {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    countB π k₁ ≤ countB π k₂ :=
  Finset.card_le_card fun _ hj => by
    have := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, this.2.2⟩

lemma countC_mono {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d))) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    countC π k₁ ≤ countC π k₂ :=
  Finset.card_le_card fun _ hj => by
    have := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, this.2.2⟩

private lemma countA_succ_of_mem {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hA : d ≤ (π j).val ∧ (π j).val < d + m) :
    countA π (j.val + 1) = countA π j.val + 1 := by
  unfold countA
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
  rw [hfil, Finset.card_insert_of_notMem (by simp)]

private lemma countB_succ_of_mem {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hB : 0 < (π j).val ∧ (π j).val < d) :
    countB π (j.val + 1) = countB π j.val + 1 := by
  unfold countB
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
  rw [hfil, Finset.card_insert_of_notMem (by simp)]

private lemma countC_succ_of_mem {m d : ℕ} (π : Equiv.Perm (Fin (m + 2 * d)))
    (j : Fin (m + 2 * d)) (hC : d + m ≤ (π j).val) :
    countC π (j.val + 1) = countC π j.val + 1 := by
  unfold countC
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
  rw [hfil, Finset.card_insert_of_notMem (by simp)]

/-- `1 ≤ countC π k ≤ d - 1` for every `k` with `cFirst + 1 ≤ k ≤ cLast`. -/
lemma countC_mid_bounds {m d : ℕ} (hd : 3 ≤ d) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    {k : ℕ} (hk1 : (cFirst hd π).val + 1 ≤ k) (hk2 : k ≤ (cLast hd π).val) :
    1 ≤ countC π k ∧ countC π k ≤ d - 1 := by
  have h1 : 1 ≤ countC π k := by
    refine Finset.card_pos.mpr
      ⟨cFirst hd π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem (cPosSet π) (cPosSet_nonempty hd π))).2
  have h2 : countC π k ≤ d - 1 := by
    have hlt : countC π k < countC π (m + 2 * d - 1) := by
      refine Finset.card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
      · have h := (Finset.mem_filter.mp hj).2
        have hlast := cLast_lt_last hd π hroot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h.2⟩
      · have hmem : cLast hd π ∈ Finset.univ.filter fun j : Fin (m + 2 * d) =>
            j.val < m + 2 * d - 1 ∧ d + m ≤ (π j).val :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, cLast_lt_last hd π hroot,
            (Finset.mem_filter.mp (Finset.max'_mem (cPosSet π) (cPosSet_nonempty hd π))).2⟩
        have hlt' := (Finset.mem_filter.mp (hsub hmem)).2.1
        omega
    have htot := (count_at_last hd π hroot).2.2
    omega
  exact ⟨h1, h2⟩

/-- **Lemma A1 (Case B: Mid-Chain `y = 0` Crossing)**:
If a simple rooted walk (`π (n - 1) = 0`) has a point `P` on the mid-chain `W_mid`
(`cFirst + 1 ≤ j < cLast`, `θ ∈ [0, 1]`) with `P.2 = 0`, then `1 / d < δ`, and either:
- (B1) at least `t_* := ⌊(d - 1) / (δ * d)⌋ + 1` small `B`-steps have
  `countA π q + countC π q ≤ ⌈δ * m⌉ + ⌈δ * d⌉ - 2` (first `g_max` gaps), OR
- (B2) at least `t_*` small `B`-steps have
  `(m - countA π q) + (d - countC π q) ≤ ⌈δ * m⌉ + ⌈δ * d⌉ - 2` (last `g_max` gaps).
In particular, **Case B is empty whenever `δ ≤ 1 / d`**. -/
theorem giantStep_caseB_of_mid_zero {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (giantStepList m d δ hm hd hδ0 hδ1).IsSimpleWalk π)
    (j : Fin (m + 2 * d)) (hj1 : (cFirst hd π).val + 1 ≤ j.val) (hj2 : j.val < (cLast hd π).val)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy0 : ((giantStepList m d δ hm hd hδ0 hδ1).waypoint π j.val +
      θ • (giantStepList m d δ hm hd hδ0 hδ1).steps (π j)).2 = 0) :
    let tStar : ℕ := ⌊((d : ℝ) - 1) / (δ * (d : ℝ))⌋₊ + 1
    let gMax : ℕ := ⌈δ * (m : ℝ)⌉₊ + ⌈δ * (d : ℝ)⌉₊ - 1
    1 / (d : ℝ) < δ ∧
    (tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
        0 < (π q).val ∧ (π q).val < d ∧ countA π q + countC π q < gMax).card ∨
     tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
        0 < (π q).val ∧ (π q).val < d ∧ (m - countA π q) + (d - countC π q) < gMax).card) := by
  let s := giantStepList m d δ hm hd hδ0 hδ1
  have hlast := cLast_lt_last hd π hroot
  have hj_lt : j.val < m + 2 * d - 1 := by omega
  have hnot0 : j.val = 0 → 0 < θ := fun h => by omega
  have hnotEnd : j.val + 1 = m + 2 * d - 1 → θ < 1 := fun h => by omega
  have havoid := giantStep_avoid_giant_seg hm hd hδ0 hδ1 π hroot hsimp j hj_lt hθ0 hθ1
    hnot0 hnotEnd hy0
  have hwp := giantStep_waypoint_eq hm hd hδ0 hδ1 π hroot (le_of_lt hj_lt)
  have hne0 : (π j).val ≠ 0 := fun h0 => by
    have heq : π j = π ⟨m + 2 * d - 1, by omega⟩ := by rw [hroot]; exact Fin.ext h0
    have := congrArg Fin.val (π.injective heq); dsimp only at this; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let dA : ℝ := if d ≤ (π j).val ∧ (π j).val < d + m then θ else 0
  let dB : ℝ := if 0 < (π j).val ∧ (π j).val < d then θ * (δ * (m : ℝ) / ((d : ℝ) - 1)) else 0
  let dC : ℝ := if d + m ≤ (π j).val then θ * ((m : ℝ) / (d : ℝ)) else 0
  let tA_P : ℝ := tA π j.val + dA
  let tB_P : ℝ := tB δ π j.val + dB
  let tC_P : ℝ := tC π j.val + dC
  have hP_eq : s.waypoint π j.val + θ • s.steps (π j) = (tC_P - tB_P, tA_P - tC_P) := by
    rw [hwp]
    change (tC π j.val - tB δ π j.val, tA π j.val - tC π j.val) +
      θ • giantStepVec m d δ (π j) = (tC_P - tB_P, tA_P - tC_P)
    unfold giantStepVec
    rw [ite_eq_right hne0]
    by_cases h1 : (π j).val < d
    · rw [ite_eq_left h1]
      have hdA : dA = 0 := by dsimp only [dA]; rw [ite_eq_right (by omega)]
      have hdB : dB = θ * (δ * (m : ℝ) / ((d : ℝ) - 1)) := by
        dsimp only [dB]; rw [ite_eq_left (by omega)]
      have hdC : dC = 0 := by dsimp only [dC]; rw [ite_eq_right (by omega)]
      ext <;> simp [tA_P, tB_P, tC_P, hdA, hdB, hdC] ; ring
    · rw [ite_eq_right h1]
      by_cases h2 : (π j).val < d + m
      · rw [ite_eq_left h2]
        have hdA : dA = θ := by dsimp only [dA]; rw [ite_eq_left (by omega)]
        have hdB : dB = 0 := by dsimp only [dB]; rw [ite_eq_right (by omega)]
        have hdC : dC = 0 := by dsimp only [dC]; rw [ite_eq_right (by omega)]
        ext <;> simp [tA_P, tB_P, tC_P, hdA, hdB, hdC] ; ring
      · rw [ite_eq_right h2]
        have hdA : dA = 0 := by dsimp only [dA]; rw [ite_eq_right (by omega)]
        have hdB : dB = 0 := by dsimp only [dB]; rw [ite_eq_right (by omega)]
        have hdC : dC = θ * ((m : ℝ) / (d : ℝ)) := by
          dsimp only [dC]; rw [ite_eq_left (by omega)]
        ext <;> simp [tA_P, tB_P, tC_P, hdA, hdB, hdC] <;> ring
  rw [hP_eq] at hy0 havoid
  dsimp only at hy0 havoid
  have htAC_eq : tA_P = tC_P := by linarith
  have ⟨hcC_lo, hcC_hi⟩ := countC_mid_bounds hd π hroot hj1 (le_of_lt hj2)
  have ⟨hcC_lo', hcC_hi'⟩ :=
    countC_mid_bounds hd π hroot (by omega) (by omega : j.val + 1 ≤ (cLast hd π).val)
  have hstep_C_le : tC_P ≤ tC π (j.val + 1) := by
    dsimp only [tC_P, dC]
    by_cases hC : d + m ≤ (π j).val
    · rw [ite_eq_left hC]
      unfold tC; rw [countC_succ_of_mem π j hC]; push_cast
      have : 0 ≤ (m : ℝ) / (d : ℝ) := by positivity
      nlinarith
    · rw [ite_eq_right hC, add_zero]
      unfold tC
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast countC_mono π (Nat.le_succ j.val))
        (by positivity)
  have hstep_B_le : tB_P ≤ tB δ π (j.val + 1) := by
    dsimp only [tB_P, dB]
    by_cases hB : 0 < (π j).val ∧ (π j).val < d
    · rw [ite_eq_left hB]
      unfold tB; rw [countB_succ_of_mem π j hB]; push_cast
      have : 0 ≤ δ * (m : ℝ) / ((d : ℝ) - 1) := by positivity
      nlinarith
    · rw [ite_eq_right hB, add_zero]
      unfold tB
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast countB_mono π (Nat.le_succ j.val))
        (by positivity)
  have hstep_A_le : tA_P ≤ tA π (j.val + 1) := by
    dsimp only [tA_P, dA]
    by_cases hA : d ≤ (π j).val ∧ (π j).val < d + m
    · rw [ite_eq_left hA]
      unfold tA; rw [countA_succ_of_mem π j hA]; push_cast; linarith
    · rw [ite_eq_right hA, add_zero]
      unfold tA; exact_mod_cast countA_mono π (Nat.le_succ j.val)
  have htC_lo : (m : ℝ) / (d : ℝ) ≤ tC_P := by
    have h1 : (m : ℝ) / (d : ℝ) ≤ tC π j.val := by
      unfold tC
      have : (1 : ℝ) ≤ (countC π j.val : ℝ) := by exact_mod_cast hcC_lo
      nlinarith [div_pos hm_pos hd_pos]
    have hdC_nn : 0 ≤ dC := by dsimp only [dC]; split_ifs <;> positivity
    linarith
  have htC_hi : tC_P ≤ (1 - 1 / (d : ℝ)) * (m : ℝ) := by
    have hhi2 : tC π (j.val + 1) ≤ (1 - 1 / (d : ℝ)) * (m : ℝ) := by
      unfold tC
      have hcast : (countC π (j.val + 1) : ℝ) ≤ (d : ℝ) - 1 := by
        have : ((countC π (j.val + 1) : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hcC_hi'
        rw [Nat.cast_sub (by omega : 1 ≤ d)] at this; simpa using this
      have heq : ((d : ℝ) - 1) * ((m : ℝ) / (d : ℝ)) = (1 - 1 / (d : ℝ)) * (m : ℝ) := by
        field_simp [hd_pos.ne']
      calc (countC π (j.val + 1) : ℝ) * ((m : ℝ) / (d : ℝ))
          ≤ ((d : ℝ) - 1) * ((m : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = (1 - 1 / (d : ℝ)) * (m : ℝ) := heq
    linarith
  have htB_hi : tB_P ≤ δ * (m : ℝ) := by
    have hle : countB π (j.val + 1) ≤ d - 1 :=
      le_trans (countB_mono π (by omega)) (le_of_eq (count_at_last hd π hroot).2.1)
    have hcast : (countB π (j.val + 1) : ℝ) ≤ (d : ℝ) - 1 := by
      have : ((countB π (j.val + 1) : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega : 1 ≤ d)] at this; simpa using this
    have hhi2 : tB δ π (j.val + 1) ≤ δ * (m : ℝ) := by
      unfold tB
      calc (countB π (j.val + 1) : ℝ) * (δ * (m : ℝ) / ((d : ℝ) - 1))
          ≤ ((d : ℝ) - 1) * (δ * (m : ℝ) / ((d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = δ * (m : ℝ) := by field_simp [hd1_pos.ne']
    linarith
  have htB_lo : 0 ≤ tB_P := by
    dsimp only [tB_P, tB, dB]; split_ifs <;> positivity
  rcases havoid with hB1 | hB2
  · -- Case (B1): `tC_P < tB_P`
    have hδ_gt : 1 / (d : ℝ) < δ := by
      have h1 : (m : ℝ) / (d : ℝ) < δ * (m : ℝ) := by linarith
      have h2 : (1 / (d : ℝ)) * (m : ℝ) < δ * (m : ℝ) := by rw [one_div_mul_eq_div]; exact h1
      exact lt_of_mul_lt_mul_right h2 hm_pos.le
    refine ⟨hδ_gt, Or.inl ?_⟩
    have hB_ge : ⌊((d : ℝ) - 1) / (δ * (d : ℝ))⌋₊ + 1 ≤ countB π (j.val + 1) := by
      have hgt_R : ((d : ℝ) - 1) / (δ * (d : ℝ)) < (countB π (j.val + 1) : ℝ) := by
        have h1 : (m : ℝ) / (d : ℝ) <
            (countB π (j.val + 1) : ℝ) * (δ * (m : ℝ) / ((d : ℝ) - 1)) :=
          lt_of_le_of_lt htC_lo (lt_of_lt_of_le (by linarith) hstep_B_le)
        rw [div_lt_iff₀ (by positivity)]
        have hmul : ((d : ℝ) - 1) * ((m : ℝ) / (d : ℝ)) <
            ((d : ℝ) - 1) * ((countB π (j.val + 1) : ℝ) * (δ * (m : ℝ) / ((d : ℝ) - 1))) :=
          mul_lt_mul_of_pos_left h1 hd1_pos
        have hl : ((d : ℝ) - 1) * ((countB π (j.val + 1) : ℝ) * (δ * (m : ℝ) / ((d : ℝ) - 1))) =
            (countB π (j.val + 1) : ℝ) * (δ * (m : ℝ)) := by field_simp [hd1_pos.ne']
        rw [hl] at hmul
        have hmul2 := mul_lt_mul_of_pos_right hmul hd_pos
        have hr1 : ((d : ℝ) - 1) * ((m : ℝ) / (d : ℝ)) * (d : ℝ) = ((d : ℝ) - 1) * (m : ℝ) := by
          field_simp [hd_pos.ne']
        have hr2 : (countB π (j.val + 1) : ℝ) * (δ * (m : ℝ)) * (d : ℝ) =
            ((countB π (j.val + 1) : ℝ) * (δ * (d : ℝ))) * (m : ℝ) := by ring
        rw [hr1, hr2] at hmul2
        exact lt_of_mul_lt_mul_right hmul2 hm_pos.le
      exact Nat.floor_lt (by positivity) |>.mpr hgt_R
    refine le_trans hB_ge (Finset.card_le_card fun q hq => ?_)
    rcases Finset.mem_filter.mp hq with ⟨_, hqj, hqB1, hqB2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB1, hqB2, ?_⟩
    have hAq_lt : (countA π q.val : ℝ) < δ * (m : ℝ) := by
      have h1 : (countA π q.val : ℝ) ≤ tA π j.val := by
        unfold tA; exact_mod_cast countA_mono π (by omega)
      have h2 : 0 ≤ dA := by dsimp only [dA]; split_ifs <;> linarith
      have h3 : tA π j.val ≤ tA_P := by dsimp only [tA_P]; linarith
      linarith
    have hCq_lt : (countC π q.val : ℝ) < δ * (d : ℝ) := by
      have h1 : tC π q.val ≤ tC π j.val := by
        unfold tC
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast countC_mono π (by omega))
          (by positivity)
      have h2 : 0 ≤ dC := by dsimp only [dC]; split_ifs <;> positivity
      have h2' : tC π j.val ≤ tC_P := by dsimp only [tC_P]; linarith
      have h3 : (countC π q.val : ℝ) * ((m : ℝ) / (d : ℝ)) < δ * (m : ℝ) := by
        unfold tC at h1 h2'; linarith
      have h4 := mul_lt_mul_of_pos_right h3 hd_pos
      have hl : (countC π q.val : ℝ) * ((m : ℝ) / (d : ℝ)) * (d : ℝ) =
          (countC π q.val : ℝ) * (m : ℝ) := by field_simp [hd_pos.ne']
      have hr : δ * (m : ℝ) * (d : ℝ) = (δ * (d : ℝ)) * (m : ℝ) := by ring
      rw [hl, hr] at h4
      exact lt_of_mul_lt_mul_right h4 hm_pos.le
    have hA_ceil : countA π q.val < ⌈δ * (m : ℝ)⌉₊ := Nat.lt_ceil.mpr hAq_lt
    have hC_ceil : countC π q.val < ⌈δ * (d : ℝ)⌉₊ := Nat.lt_ceil.mpr hCq_lt
    omega
  · -- Case (B2): `(1 - δ) * m < tC_P - tB_P`
    have hδ_gt : 1 / (d : ℝ) < δ := by
      have h1 : (m : ℝ) / (d : ℝ) < δ * (m : ℝ) := by
        have : (m : ℝ) - (1 - 1 / (d : ℝ)) * (m : ℝ) = (m : ℝ) / (d : ℝ) := by ring
        linarith
      have h2 : (1 / (d : ℝ)) * (m : ℝ) < δ * (m : ℝ) := by rw [one_div_mul_eq_div]; exact h1
      exact lt_of_mul_lt_mul_right h2 hm_pos.le
    refine ⟨hδ_gt, Or.inr ?_⟩
    let B_after := Finset.univ.filter fun q : Fin (m + 2 * d) =>
      j.val ≤ q.val ∧ 0 < (π q).val ∧ (π q).val < d
    have hB_after_card : B_after.card = (d - 1) - countB π j.val := by
      have htot := (count_at_last hd π hroot).2.1
      have hdisj : Disjoint (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          q.val < j.val ∧ 0 < (π q).val ∧ (π q).val < d) B_after := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
      have hun : (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          q.val < j.val ∧ 0 < (π q).val ∧ (π q).val < d) ∪ B_after =
          (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            q.val < m + 2 * d - 1 ∧ 0 < (π q).val ∧ (π q).val < d) := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B_after]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨by omega, h2⟩
          · refine ⟨?_, h2⟩
            have hlt := q.isLt
            by_contra hge
            have : q = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this, hroot] at h2; dsimp only at h2; omega
        · rintro ⟨h1, h2⟩
          by_cases hlt : q.val < j.val
          · exact Or.inl ⟨hlt, h2⟩
          · exact Or.inr ⟨by omega, h2⟩
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj] at hc
      change countB π j.val + B_after.card = countB π (m + 2 * d - 1) at hc
      omega
    have hB_ge : ⌊((d : ℝ) - 1) / (δ * (d : ℝ))⌋₊ + 1 ≤ B_after.card := by
      rw [hB_after_card]
      have hgt_R : ((d : ℝ) - 1) / (δ * (d : ℝ)) < (((d - 1) - countB π j.val : ℕ) : ℝ) := by
        have hle_B : countB π j.val ≤ d - 1 :=
          le_trans (countB_mono π (by omega)) (le_of_eq (count_at_last hd π hroot).2.1)
        have hdiff_cast : (((d - 1) - countB π j.val : ℕ) : ℝ) =
            ((d : ℝ) - 1) - (countB π j.val : ℝ) := by
          rw [Nat.cast_sub hle_B, Nat.cast_sub (by omega : 1 ≤ d)]; simp
        rw [hdiff_cast]
        have hdB_nn : 0 ≤ dB := by dsimp only [dB]; split_ifs <;> positivity
        have h1 : (m : ℝ) / (d : ℝ) < δ * (m : ℝ) - tB δ π j.val := by
          have : (m : ℝ) - (1 - 1 / (d : ℝ)) * (m : ℝ) = (m : ℝ) / (d : ℝ) := by ring
          linarith
        have h2 : δ * (m : ℝ) - tB δ π j.val =
            (((d : ℝ) - 1) - (countB π j.val : ℝ)) * (δ * (m : ℝ) / ((d : ℝ) - 1)) := by
          unfold tB; field_simp [hd1_pos.ne']
        rw [h2] at h1
        rw [div_lt_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_left h1 hd1_pos
        have hl : ((d : ℝ) - 1) * ((((d : ℝ) - 1) - (countB π j.val : ℝ)) *
            (δ * (m : ℝ) / ((d : ℝ) - 1))) =
            (((d : ℝ) - 1) - (countB π j.val : ℝ)) * (δ * (m : ℝ)) := by
          field_simp [hd1_pos.ne']
        rw [hl] at hmul
        have hmul2 := mul_lt_mul_of_pos_right hmul hd_pos
        have hr1 : ((d : ℝ) - 1) * ((m : ℝ) / (d : ℝ)) * (d : ℝ) = ((d : ℝ) - 1) * (m : ℝ) := by
          field_simp [hd_pos.ne']
        have hr2 : (((d : ℝ) - 1) - (countB π j.val : ℝ)) * (δ * (m : ℝ)) * (d : ℝ) =
            ((((d : ℝ) - 1) - (countB π j.val : ℝ)) * (δ * (d : ℝ))) * (m : ℝ) := by ring
        rw [hr1, hr2] at hmul2
        exact lt_of_mul_lt_mul_right hmul2 hm_pos.le
      exact Nat.floor_lt (by positivity) |>.mpr hgt_R
    refine le_trans hB_ge (Finset.card_le_card fun q hq => ?_)
    rcases Finset.mem_filter.mp hq with ⟨_, hqj, hqB1, hqB2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB1, hqB2, ?_⟩
    have hq_lt : q.val < m + 2 * d - 1 := by
      have := q.isLt; by_contra hge
      have : q = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, hroot] at hqB1; dsimp only at hqB1; omega
    have hAq_lt : ((m - countA π q.val : ℕ) : ℝ) < δ * (m : ℝ) := by
      have hle_A : countA π q.val ≤ m :=
        le_trans (countA_mono π (by omega)) (le_of_eq (count_at_last hd π hroot).1)
      rw [Nat.cast_sub hle_A]
      have h1 : tA_P ≤ (countA π q.val : ℝ) := by
        by_cases hqj_eq : q.val = j.val
        · have hneA : ¬ (d ≤ (π j).val ∧ (π j).val < d + m) := by
            have : q = j := Fin.ext hqj_eq; rw [← this]; omega
          dsimp only [tA_P, dA, tA]; rw [ite_eq_right hneA, add_zero, hqj_eq]
        · have hmono : tA π (j.val + 1) ≤ (countA π q.val : ℝ) := by
            unfold tA; exact_mod_cast countA_mono π (by omega)
          linarith
      linarith
    have hCq_lt : ((d - countC π q.val : ℕ) : ℝ) < δ * (d : ℝ) := by
      have hle_C : countC π q.val ≤ d :=
        le_trans (countC_mono π (by omega)) (le_of_eq (count_at_last hd π hroot).2.2)
      rw [Nat.cast_sub hle_C]
      have h1 : tC_P ≤ tC π q.val := by
        by_cases hqj_eq : q.val = j.val
        · have hneC : ¬ (d + m ≤ (π j).val) := by
            have : q = j := Fin.ext hqj_eq; rw [← this]; omega
          dsimp only [tC_P, dC]; rw [ite_eq_right hneC, add_zero, hqj_eq]
        · have hmono : tC π (j.val + 1) ≤ tC π q.val := by
            unfold tC
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast countC_mono π (by omega))
              (by positivity)
          linarith
      have h3 : ((d : ℝ) - (countC π q.val : ℝ)) * ((m : ℝ) / (d : ℝ)) < δ * (m : ℝ) := by
        have heq : ((d : ℝ) - (countC π q.val : ℝ)) * ((m : ℝ) / (d : ℝ)) =
            (m : ℝ) - tC π q.val := by
          unfold tC; field_simp [hd_pos.ne']
        rw [heq]; linarith
      have h4 := mul_lt_mul_of_pos_right h3 hd_pos
      have hl : ((d : ℝ) - (countC π q.val : ℝ)) * ((m : ℝ) / (d : ℝ)) * (d : ℝ) =
          ((d : ℝ) - (countC π q.val : ℝ)) * (m : ℝ) := by field_simp [hd_pos.ne']
      have hr : δ * (m : ℝ) * (d : ℝ) = (δ * (d : ℝ)) * (m : ℝ) := by ring
      rw [hl, hr] at h4
      exact lt_of_mul_lt_mul_right h4 hm_pos.le
    have hA_ceil : m - countA π q.val < ⌈δ * (m : ℝ)⌉₊ := Nat.lt_ceil.mpr hAq_lt
    have hC_ceil : d - countC π q.val < ⌈δ * (d : ℝ)⌉₊ := Nat.lt_ceil.mpr hCq_lt
    omega

/-- **Lemma A2 (Mid-Chain Sign Dichotomy)**:
If no point on `W_mid` (`cFirst + 1 ≤ j < cLast`, `θ ∈ [0, 1]`) has `y = 0`, then either every
vertex `k` in `[cFirst + 1, cLast]` has `y > 0` (**Case A+**) or every such vertex has `y < 0`
(**Case A-**). -/
theorem giantStep_mid_sign_dichotomy {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    (hno0 : ∀ (j : Fin (m + 2 * d)), (cFirst hd π).val + 1 ≤ j.val → j.val < (cLast hd π).val →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        ((giantStepList m d δ hm hd hδ0 hδ1).waypoint π j.val +
          θ • (giantStepList m d δ hm hd hδ0 hδ1).steps (π j)).2 ≠ 0) :
    (∀ k : ℕ, (cFirst hd π).val + 1 ≤ k → k ≤ (cLast hd π).val →
      0 < ((giantStepList m d δ hm hd hδ0 hδ1).waypoint π k).2) ∨
    (∀ k : ℕ, (cFirst hd π).val + 1 ≤ k → k ≤ (cLast hd π).val →
      ((giantStepList m d δ hm hd hδ0 hδ1).waypoint π k).2 < 0) := by
  let s := giantStepList m d δ hm hd hδ0 hδ1
  have hlt := cFirst_lt_cLast hd π
  have hlast := cLast_lt_last hd π hroot
  have hv_ne0 : ∀ k : ℕ, (cFirst hd π).val + 1 ≤ k → k ≤ (cLast hd π).val →
      (s.waypoint π k).2 ≠ 0 := fun k hk1 hk2 => by
    by_cases hlt_k : k < (cLast hd π).val
    · have h := hno0 ⟨k, by omega⟩ hk1 hlt_k 0 le_rfl (by norm_num)
      simpa using h
    · have hk_eq : k = (cLast hd π).val := by omega
      have h := hno0 ⟨k - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        1 (by norm_num) le_rfl
      have hsucc : s.waypoint π (k - 1) + (1 : ℝ) • s.steps (π ⟨k - 1, by omega⟩) =
          s.waypoint π k := by
        rw [one_smul, ← s.waypoint_succ π ⟨k - 1, by omega⟩, show k - 1 + 1 = k by omega]
      rw [hsucc] at h; exact h
  have hsame : ∀ k : ℕ, (cFirst hd π).val + 1 ≤ k → k < (cLast hd π).val →
      (0 < (s.waypoint π k).2 ↔ 0 < (s.waypoint π (k + 1)).2) := fun k hk1 hk2 => by
    have hyk_ne := hv_ne0 k hk1 (le_of_lt hk2)
    have hyk1_ne := hv_ne0 (k + 1) (by omega) (by omega)
    have hsucc := s.waypoint_succ π ⟨k, by omega⟩
    have hstep_y : (s.steps (π ⟨k, by omega⟩)).2 =
        (s.waypoint π (k + 1)).2 - (s.waypoint π k).2 := by
      have := congrArg Prod.snd hsucc; simp only [Prod.snd_add] at this; linarith
    constructor
    · intro hpos
      by_contra hnot
      have hneg : (s.waypoint π (k + 1)).2 < 0 := lt_of_le_of_ne (not_lt.mp hnot) hyk1_ne
      let θ : ℝ := (s.waypoint π k).2 / ((s.waypoint π k).2 - (s.waypoint π (k + 1)).2)
      have hden : 0 < (s.waypoint π k).2 - (s.waypoint π (k + 1)).2 := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg hpos.le hden.le
      have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
      refine hno0 ⟨k, by omega⟩ hk1 hk2 θ hθ0 hθ1 ?_
      change (s.waypoint π k + θ • s.steps (π ⟨k, by omega⟩)).2 = 0
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hstep_y, θ]
      field_simp [hden.ne']; ring
    · intro hpos
      by_contra hnot
      have hneg : (s.waypoint π k).2 < 0 := lt_of_le_of_ne (not_lt.mp hnot) hyk_ne
      let θ : ℝ := (-(s.waypoint π k).2) / ((s.waypoint π (k + 1)).2 - (s.waypoint π k).2)
      have hden : 0 < (s.waypoint π (k + 1)).2 - (s.waypoint π k).2 := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
      have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
      refine hno0 ⟨k, by omega⟩ hk1 hk2 θ hθ0 hθ1 ?_
      change (s.waypoint π k + θ • s.steps (π ⟨k, by omega⟩)).2 = 0
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hstep_y, θ]
      field_simp [hden.ne']; ring
  have hind : ∀ j : ℕ, (cFirst hd π).val + 1 + j ≤ (cLast hd π).val →
      (0 < (s.waypoint π ((cFirst hd π).val + 1)).2 ↔
       0 < (s.waypoint π ((cFirst hd π).val + 1 + j)).2) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hle
      rw [ih (by omega)]
      exact hsame ((cFirst hd π).val + 1 + j) (by omega) (by omega)
  rcases lt_or_gt_of_ne (hv_ne0 ((cFirst hd π).val + 1) le_rfl (by omega)) with hneg | hpos
  · refine Or.inr fun k hk1 hk2 => ?_
    have hiff := hind (k - ((cFirst hd π).val + 1)) (by omega)
    rw [show (cFirst hd π).val + 1 + (k - ((cFirst hd π).val + 1)) = k by omega] at hiff
    have hnot_pos : ¬ 0 < (s.waypoint π k).2 := fun hp => not_lt.mpr hneg.le (hiff.mpr hp)
    exact lt_of_le_of_ne (not_lt.mp hnot_pos) (hv_ne0 k hk1 hk2)
  · refine Or.inl fun k hk1 hk2 => ?_
    have hiff := hind (k - ((cFirst hd π).val + 1)) (by omega)
    rw [show (cFirst hd π).val + 1 + (k - ((cFirst hd π).val + 1)) = k by omega] at hiff
    exact hiff.mp hpos

/-- **Lemma A3 (Case A+ End-Spill Inequality, Eq. 2)**:
In Case A+ (`0 < (waypoint π cLast).2`) with `δ ≤ 1 - 1 / d`, letting
`s_post := m - countA π (cLast + 1)` and `t_post := (d - 1) - countB π cLast`, if `1 ≤ s_post`,
then `⌊((d : ℝ) - 1) * (s_post : ℝ) / (δ * (m : ℝ))⌋₊ + 1 ≤ t_post`. -/
theorem giantStep_caseA_pos_endSpill {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 - 1 / (d : ℝ)) (π : Equiv.Perm (Fin (m + 2 * d)))
    (hroot : π ⟨m + 2 * d - 1, by omega⟩ = ⟨0, by omega⟩)
    (hsimp : (giantStepList m d δ hm hd hδ0 (by
      have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
      linarith)).IsSimpleWalk π)
    (hy_last : 0 < ((giantStepList m d δ hm hd hδ0 (by
      have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
      linarith)).waypoint π (cLast hd π).val).2)
    (hs_pos : 1 ≤ m - countA π ((cLast hd π).val + 1)) :
    ⌊(((d : ℝ) - 1) * ((m - countA π ((cLast hd π).val + 1) : ℕ) : ℝ)) / (δ * (m : ℝ))⌋₊ + 1 ≤
      (d - 1) - countB π (cLast hd π).val := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ1 : δ < 1 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let s := giantStepList m d δ hm hd hδ0 hδ1
  let j := cLast hd π
  have hj_lt : j.val < m + 2 * d - 1 := cLast_lt_last hd π hroot
  have hj_gt0 : 0 < j.val := by have := cFirst_lt_cLast hd π; omega
  have hj_C : d + m ≤ (π j).val :=
    (Finset.mem_filter.mp (Finset.max'_mem (cPosSet π) (cPosSet_nonempty hd π))).2
  have hC_j : countC π j.val = d - 1 := by
    have h1 := (countC_mid_bounds hd π hroot (by have := cFirst_lt_cLast hd π; omega) le_rfl).2
    have hinc := countC_succ_of_mem π j hj_C
    have hall : countC π (j.val + 1) = d := by
      trans countC π (m + 2 * d - 1)
      · unfold countC; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · intro ⟨_, h2⟩
          have hi_mem : i ∈ cPosSet π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hi_le : i.val ≤ j.val := Finset.le_max' (cPosSet π) i hi_mem
          exact ⟨by omega, h2⟩
      · exact (count_at_last hd π hroot).2.2
    omega
  have hA_eq : countA π (j.val + 1) = countA π j.val := by
    unfold countA; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      by_contra hge
      have : i = j := Fin.ext (by omega)
      rw [this] at h3; omega
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  have hA_le_m : countA π j.val ≤ m :=
    le_trans (countA_mono π (by omega)) (le_of_eq (count_at_last hd π hroot).1)
  let s_post : ℕ := m - countA π j.val
  have hs_post_eq : m - countA π (j.val + 1) = s_post := by rw [hA_eq]
  rw [hs_post_eq] at hs_pos ⊢
  have hwp := giantStep_waypoint_eq hm hd hδ0 hδ1 π hroot (le_of_lt hj_lt)
  have hstep_j : s.steps (π j) = ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ)) := by
    change giantStepVec m d δ (π j) = _
    simp [giantStepVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega,
      show ¬ (π j).val < d + m by omega]
  have hy_val : (s.waypoint π j.val).2 = (m : ℝ) / (d : ℝ) - (s_post : ℝ) := by
    rw [hwp]; dsimp only [tA, tC]; rw [hC_j]
    have hcastA : (countA π j.val : ℝ) = (m : ℝ) - (s_post : ℝ) := by
      have : ((s_post : ℕ) : ℝ) = (m : ℝ) - (countA π j.val : ℝ) := by
        dsimp only [s_post]; rw [Nat.cast_sub hA_le_m]
      linarith
    have hcastC : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    rw [hcastA, hcastC]; field_simp [hd_pos.ne']; ring
  have hs_lt_md : (s_post : ℝ) < (m : ℝ) / (d : ℝ) := by linarith [hy_last, hy_val]
  have hs_pos_R : (0 : ℝ) < (s_post : ℝ) := by exact_mod_cast (by omega : 0 < s_post)
  let θ : ℝ := 1 - (s_post : ℝ) / ((m : ℝ) / (d : ℝ))
  have hmd_pos : 0 < (m : ℝ) / (d : ℝ) := div_pos hm_pos hd_pos
  have hθ0 : 0 < θ := by dsimp only [θ]; rw [sub_pos, div_lt_one hmd_pos]; exact hs_lt_md
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    have : 0 < (s_post : ℝ) / ((m : ℝ) / (d : ℝ)) := by positivity
    linarith
  have hy0 : (s.waypoint π j.val + θ • s.steps (π j)).2 = 0 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hy_val, hstep_j, θ]
    field_simp [hmd_pos.ne']; ring
  have havoid := giantStep_avoid_giant_seg hm hd hδ0 hδ1 π hroot hsimp j hj_lt hθ0.le hθ1.le
    (fun _ => hθ0) (fun _ => hθ1) hy0
  have hx_val : (s.waypoint π j.val + θ • s.steps (π j)).1 =
      ((m : ℝ) - (s_post : ℝ)) - tB δ π j.val := by
    rw [hwp, hstep_j]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, tC, θ]
    rw [hC_j]
    have hcastC : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    rw [hcastC]; field_simp [hd_pos.ne', hm_pos.ne']; ring
  have hB_le : countB π j.val ≤ d - 1 :=
    le_trans (countB_mono π (by omega)) (le_of_eq (count_at_last hd π hroot).2.1)
  have htB_le : tB δ π j.val ≤ δ * (m : ℝ) := by
    unfold tB
    have hcast : (countB π j.val : ℝ) ≤ (d : ℝ) - 1 := by
      have : ((countB π j.val : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hB_le
      rw [Nat.cast_sub (by omega : 1 ≤ d)] at this; simpa using this
    calc (countB π j.val : ℝ) * (δ * (m : ℝ) / ((d : ℝ) - 1))
        ≤ ((d : ℝ) - 1) * (δ * (m : ℝ) / ((d : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = δ * (m : ℝ) := by field_simp [hd1_pos.ne']
  have hx_pos : 0 < (s.waypoint π j.val + θ • s.steps (π j)).1 := by
    rw [hx_val]
    have h1 : (1 - 1 / (d : ℝ)) * (m : ℝ) = (m : ℝ) - (m : ℝ) / (d : ℝ) := by ring
    have h2 : δ * (m : ℝ) ≤ (m : ℝ) - (m : ℝ) / (d : ℝ) := by nlinarith
    linarith
  have hx_gt : (1 - δ) * (m : ℝ) < ((m : ℝ) - (s_post : ℝ)) - tB δ π j.val := by
    rcases havoid with hneg | hgt
    · linarith
    · rwa [hx_val] at hgt
  have htpost_gt : (((d : ℝ) - 1) * (s_post : ℝ)) / (δ * (m : ℝ)) <
      (((d - 1) - countB π j.val : ℕ) : ℝ) := by
    have hdiff : (((d - 1) - countB π j.val : ℕ) : ℝ) = ((d : ℝ) - 1) - (countB π j.val : ℝ) := by
      rw [Nat.cast_sub hB_le, Nat.cast_sub (by omega : 1 ≤ d)]; simp
    rw [hdiff, div_lt_iff₀ (by positivity)]
    have h1 : (s_post : ℝ) < δ * (m : ℝ) - tB δ π j.val := by linarith
    have h2 : δ * (m : ℝ) - tB δ π j.val =
        (((d : ℝ) - 1) - (countB π j.val : ℝ)) * (δ * (m : ℝ) / ((d : ℝ) - 1)) := by
      unfold tB; field_simp [hd1_pos.ne']
    rw [h2] at h1
    have hmul := mul_lt_mul_of_pos_left h1 hd1_pos
    have hl : ((d : ℝ) - 1) * ((((d : ℝ) - 1) - (countB π j.val : ℝ)) *
        (δ * (m : ℝ) / ((d : ℝ) - 1))) =
        (((d : ℝ) - 1) - (countB π j.val : ℝ)) * (δ * (m : ℝ)) := by
      field_simp [hd1_pos.ne']
    linarith
  exact Nat.floor_lt (by positivity) |>.mpr htpost_gt

/-- **Lemma A4 (Forbidden Gap-0-Aware Short-Gap Capture)**:
If `δ ≤ 1 - 1 / d` and `1 ≤ b ≤ ⌊δ * m / (d - 1)⌋`,
then on any simple rooted walk (`π (n - 1) = 0`),
a `C`-step at `j` cannot be followed immediately by `b` `A`-steps and then a small `B`-step at
`j + 1 + b`. -/
theorem giantStep_not_shortGapCapture {m d b : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 - 1 / (d : ℝ))
    (hb1 : 1 ≤ b) (hb_le : (b : ℝ) ≤ δ * (m : ℝ) / ((d : ℝ) - 1))
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hsimp : (giantStepList m d δ hm hd hδ0 (by
      have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
      linarith)).IsSimpleWalk π)
    (j : Fin (m + 2 * d)) (hjB : j.val + 1 + b < m + 2 * d - 1)
    (hC : d + m ≤ (π j).val)
    (hAs : ∀ (r : ℕ) (_ : r < b),
      d ≤ (π ⟨j.val + 1 + r, by omega⟩).val ∧ (π ⟨j.val + 1 + r, by omega⟩).val < d + m)
    (hB : 0 < (π ⟨j.val + 1 + b, by omega⟩).val ∧ (π ⟨j.val + 1 + b, by omega⟩).val < d) :
    False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ1 : δ < 1 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let s := giantStepList m d δ hm hd hδ0 hδ1
  let jB : Fin (m + 2 * d) := ⟨j.val + 1 + b, by omega⟩
  have hB' : 0 < (π jB).val ∧ (π jB).val < d := hB
  have hwp_B : s.waypoint π jB.val = s.waypoint π (j.val + 1) + (0, (b : ℝ)) := by
    have hind : ∀ r : ℕ, r ≤ b →
        s.waypoint π (j.val + 1 + r) = s.waypoint π (j.val + 1) + (0, (r : ℝ)) := by
      intro r
      induction r with
      | zero => intro _; ext <;> simp
      | succ r ih =>
        intro hr
        rw [show j.val + 1 + (r + 1) = (j.val + 1 + r) + 1 by omega,
          s.waypoint_succ π ⟨j.val + 1 + r, by omega⟩, ih (by omega)]
        have ⟨hA1, hA2⟩ := hAs r (by omega)
        have hst : s.steps (π ⟨j.val + 1 + r, by omega⟩) = (0, 1) := by
          change giantStepVec m d δ _ = _
          simp [giantStepVec, show (π ⟨j.val + 1 + r, by omega⟩).val ≠ 0 by omega,
            show ¬ (π ⟨j.val + 1 + r, by omega⟩).val < d by omega, hA2]
        rw [hst]; ext <;> simp; ring
    exact hind b le_rfl
  have hb_md : (b : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
    have h1 : δ * (m : ℝ) / ((d : ℝ) - 1) ≤ (m : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ hd1_pos hd_pos]
      have : δ * (d : ℝ) ≤ (d : ℝ) - 1 := by
        have := mul_le_mul_of_nonneg_right hδ_le hd_pos.le
        have hr : (1 - 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) - 1 := by field_simp [hd_pos.ne']
        linarith
      nlinarith
    linarith
  let P : Plane := s.waypoint π (j.val + 1) + (-(b : ℝ), (b : ℝ))
  have hst_j : s.steps (π j) = ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ)) := by
    change giantStepVec m d δ (π j) = _
    simp [giantStepVec, show (π j).val ≠ 0 by omega, show ¬ (π j).val < d by omega,
      show ¬ (π j).val < d + m by omega]
  have hst_jB : s.steps (π jB) = (-(δ * (m : ℝ) / ((d : ℝ) - 1)), 0) := by
    change giantStepVec m d δ (π jB) = _
    simp [giantStepVec, show (π jB).val ≠ 0 by omega, hB'.2]
  have hmd_pos : 0 < (m : ℝ) / (d : ℝ) := div_pos hm_pos hd_pos
  have hw_pos : 0 < δ * (m : ℝ) / ((d : ℝ) - 1) := by positivity
  have hP_j : P ∈ s.closedStepSeg π j := by
    let θC : ℝ := 1 - (b : ℝ) / ((m : ℝ) / (d : ℝ))
    have hθC0 : 0 ≤ θC := by dsimp only [θC]; rw [sub_nonneg, div_le_one hmd_pos]; exact hb_md
    have hθC1 : θC ≤ 1 := by
      dsimp only [θC]
      have : 0 ≤ (b : ℝ) / ((m : ℝ) / (d : ℝ)) := by positivity
      linarith
    refine ⟨θC, ⟨hθC0, hθC1⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_j]
    have hsucc := s.waypoint_succ π j
    rw [hst_j] at hsucc
    ext
    · have h1 := congrArg Prod.fst hsucc
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, P, θC] at h1 ⊢
      field_simp [hmd_pos.ne'] at h1 ⊢; linarith
    · have h2 := congrArg Prod.snd hsucc
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, P, θC] at h2 ⊢
      field_simp [hmd_pos.ne'] at h2 ⊢; linarith
  have hP_jB : P ∈ s.closedStepSeg π jB := by
    let θB : ℝ := (b : ℝ) / (δ * (m : ℝ) / ((d : ℝ) - 1))
    have hθB0 : 0 ≤ θB := by dsimp only [θB]; positivity
    have hθB1 : θB ≤ 1 := by dsimp only [θB]; rw [div_le_one hw_pos]; exact hb_le
    refine ⟨θB, ⟨hθB0, hθB1⟩, ?_⟩
    rw [s.waypoint_succ_sub, hwp_B, hst_jB]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero, P, θB]
      field_simp [hw_pos.ne']
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, P]
  have hinter := ((s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp) j jB
    (by change j.val < j.val + 1 + b; omega)
  have hmem : P ∈ s.closedStepSeg π j ∩ s.closedStepSeg π jB := ⟨hP_j, hP_jB⟩
  rw [hinter, ite_eq_right (by change j.val + 1 + b ≠ j.val + 1; omega),
    ite_eq_right (by change ¬ (j.val = 0 ∧ j.val + 1 + b + 1 = m + 2 * d); omega)] at hmem
  exact Set.notMem_empty P hmem

/-- **Lemma A5a (Forbidden Singleton-`B` in `A-C` Gap for `L = 0`)**:
When `δ < (d - 1) / m` and `δ ≤ 1 - 1 / d`, no small `B`-step `jB` (`0 < jB < n - 2`) can be
flanked immediately by an `A`-step at `jB - 1` and a `C`-step at `jB + 1`. -/
theorem giantStep_not_singletonB_AC {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 - 1 / (d : ℝ))
    (hL0 : δ * (m : ℝ) / ((d : ℝ) - 1) < 1)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hsimp : (giantStepList m d δ hm hd hδ0 (by
      have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
      linarith)).IsSimpleWalk π)
    (jB : Fin (m + 2 * d)) (hjB1 : 1 ≤ jB.val) (hjB2 : jB.val + 1 < m + 2 * d - 1)
    (hA : d ≤ (π ⟨jB.val - 1, by omega⟩).val ∧ (π ⟨jB.val - 1, by omega⟩).val < d + m)
    (hB : 0 < (π jB).val ∧ (π jB).val < d)
    (hC : d + m ≤ (π ⟨jB.val + 1, by omega⟩).val) :
    False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ1 : δ < 1 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let s := giantStepList m d δ hm hd hδ0 hδ1
  let jA : Fin (m + 2 * d) := ⟨jB.val - 1, by omega⟩
  let jC : Fin (m + 2 * d) := ⟨jB.val + 1, by omega⟩
  have hA' : d ≤ (π jA).val ∧ (π jA).val < d + m := hA
  have hC' : d + m ≤ (π jC).val := hC
  let w : ℝ := δ * (m : ℝ) / ((d : ℝ) - 1)
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hmd_pos : 0 < (m : ℝ) / (d : ℝ) := div_pos hm_pos hd_pos
  have hw_md : w ≤ (m : ℝ) / (d : ℝ) := by
    dsimp only [w]; rw [div_le_div_iff₀ hd1_pos hd_pos]
    have : δ * (d : ℝ) ≤ (d : ℝ) - 1 := by
      have := mul_le_mul_of_nonneg_right hδ_le hd_pos.le
      have hr : (1 - 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) - 1 := by field_simp [hd_pos.ne']
      linarith
    nlinarith
  have hst_A : s.steps (π jA) = (0, 1) := by
    change giantStepVec m d δ (π jA) = _
    simp [giantStepVec, show (π jA).val ≠ 0 by omega, show ¬ (π jA).val < d by omega, hA'.2]
  have hst_B : s.steps (π jB) = (-w, 0) := by
    change giantStepVec m d δ (π jB) = _
    simp [giantStepVec, show (π jB).val ≠ 0 by omega, hB.2, w]
  have hst_C : s.steps (π jC) = ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ)) := by
    change giantStepVec m d δ (π jC) = _
    simp [giantStepVec, show (π jC).val ≠ 0 by omega, show ¬ (π jC).val < d by omega,
      show ¬ (π jC).val < d + m by omega]
  let P : Plane := s.waypoint π jB.val + (0, -w)
  have hP_A : P ∈ s.closedStepSeg π jA := by
    refine ⟨1 - w, ⟨by linarith, by linarith⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_A]
    have hsucc : s.waypoint π jB.val = s.waypoint π jA.val + (0, 1) := by
      have := s.waypoint_succ π jA
      rw [show jA.val + 1 = jB.val by dsimp only [jA]; omega, hst_A] at this
      exact this
    change s.waypoint π jA.val + (1 - w) • (0, 1) = s.waypoint π jB.val + (0, -w)
    rw [hsucc]; ext <;> simp; ring
  have hP_C : P ∈ s.closedStepSeg π jC := by
    refine ⟨w / ((m : ℝ) / (d : ℝ)), ⟨by positivity, (div_le_one hmd_pos).mpr hw_md⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_C]
    have hsucc : s.waypoint π jC.val = s.waypoint π jB.val + (-w, 0) := by
      have := s.waypoint_succ π jB
      rw [hst_B] at this; exact this
    rw [hsucc]; ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, P]
      field_simp [hmd_pos.ne']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_zero, P]
      field_simp [hmd_pos.ne']
  have hinter := ((s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp) jA jC
    (by change jB.val - 1 < jB.val + 1; omega)
  have hmem : P ∈ s.closedStepSeg π jA ∩ s.closedStepSeg π jC := ⟨hP_A, hP_C⟩
  rw [hinter, ite_eq_right (by change jB.val + 1 ≠ jB.val - 1 + 1; omega),
    ite_eq_right (by change ¬ (jB.val - 1 = 0 ∧ jB.val + 1 + 1 = m + 2 * d); omega)] at hmem
  exact Set.notMem_empty P hmem

/-- **Lemma A5b (Forbidden Singleton-`B` in `C-A` Gap for `L = 0`)**:
When `δ < (d - 1) / m` and `δ ≤ 1 - 1 / d`, no small `B`-step `jB` (`0 < jB < n - 2`) can be
flanked immediately by a `C`-step at `jB - 1` and an `A`-step at `jB + 1`. -/
theorem giantStep_not_singletonB_CA {m d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 - 1 / (d : ℝ))
    (hL0 : δ * (m : ℝ) / ((d : ℝ) - 1) < 1)
    (π : Equiv.Perm (Fin (m + 2 * d)))
    (hsimp : (giantStepList m d δ hm hd hδ0 (by
      have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
      linarith)).IsSimpleWalk π)
    (jB : Fin (m + 2 * d)) (hjB1 : 1 ≤ jB.val) (hjB2 : jB.val + 1 < m + 2 * d - 1)
    (hC : d + m ≤ (π ⟨jB.val - 1, by omega⟩).val)
    (hB : 0 < (π jB).val ∧ (π jB).val < d)
    (hA : d ≤ (π ⟨jB.val + 1, by omega⟩).val ∧ (π ⟨jB.val + 1, by omega⟩).val < d + m) :
    False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ1 : δ < 1 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let s := giantStepList m d δ hm hd hδ0 hδ1
  let jC : Fin (m + 2 * d) := ⟨jB.val - 1, by omega⟩
  let jA : Fin (m + 2 * d) := ⟨jB.val + 1, by omega⟩
  have hC' : d + m ≤ (π jC).val := hC
  have hA' : d ≤ (π jA).val ∧ (π jA).val < d + m := hA
  let w : ℝ := δ * (m : ℝ) / ((d : ℝ) - 1)
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hmd_pos : 0 < (m : ℝ) / (d : ℝ) := div_pos hm_pos hd_pos
  have hw_md : w ≤ (m : ℝ) / (d : ℝ) := by
    dsimp only [w]; rw [div_le_div_iff₀ hd1_pos hd_pos]
    have : δ * (d : ℝ) ≤ (d : ℝ) - 1 := by
      have := mul_le_mul_of_nonneg_right hδ_le hd_pos.le
      have hr : (1 - 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) - 1 := by field_simp [hd_pos.ne']
      linarith
    nlinarith
  have hst_C : s.steps (π jC) = ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ)) := by
    change giantStepVec m d δ (π jC) = _
    simp [giantStepVec, show (π jC).val ≠ 0 by omega, show ¬ (π jC).val < d by omega,
      show ¬ (π jC).val < d + m by omega]
  have hst_B : s.steps (π jB) = (-w, 0) := by
    change giantStepVec m d δ (π jB) = _
    simp [giantStepVec, show (π jB).val ≠ 0 by omega, hB.2, w]
  have hst_A : s.steps (π jA) = (0, 1) := by
    change giantStepVec m d δ (π jA) = _
    simp [giantStepVec, show (π jA).val ≠ 0 by omega, show ¬ (π jA).val < d by omega, hA'.2]
  let P : Plane := s.waypoint π jB.val + (-w, w)
  have hP_C : P ∈ s.closedStepSeg π jC := by
    have hθ_le : 1 - w / ((m : ℝ) / (d : ℝ)) ≤ 1 := by
      have : 0 ≤ w / ((m : ℝ) / (d : ℝ)) := by positivity
      linarith
    refine ⟨1 - w / ((m : ℝ) / (d : ℝ)),
      ⟨sub_nonneg.mpr ((div_le_one hmd_pos).mpr hw_md), hθ_le⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_C]
    have hsucc :
        s.waypoint π jB.val = s.waypoint π jC.val + ((m : ℝ) / (d : ℝ), -(m : ℝ) / (d : ℝ)) := by
      have := s.waypoint_succ π jC
      rw [show jC.val + 1 = jB.val by dsimp only [jC]; omega, hst_C] at this
      exact this
    ext
    · have h1 := congrArg Prod.fst hsucc
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, P] at h1 ⊢
      field_simp [hmd_pos.ne'] at h1 ⊢; linarith
    · have h2 := congrArg Prod.snd hsucc
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, P] at h2 ⊢
      field_simp [hmd_pos.ne'] at h2 ⊢; linarith
  have hP_A : P ∈ s.closedStepSeg π jA := by
    refine ⟨w, ⟨hw_pos.le, hL0.le⟩, ?_⟩
    rw [s.waypoint_succ_sub, hst_A]
    have hsucc : s.waypoint π jA.val = s.waypoint π jB.val + (-w, 0) := by
      have := s.waypoint_succ π jB
      rw [hst_B] at this; exact this
    rw [hsucc]; ext <;> simp [P]
  have hinter := ((s.isSimpleWalk_iff_closedStepSeg_inter (by omega) π).mp hsimp) jC jA
    (by change jB.val - 1 < jB.val + 1; omega)
  have hmem : P ∈ s.closedStepSeg π jC ∩ s.closedStepSeg π jA := ⟨hP_C, hP_A⟩
  rw [hinter, ite_eq_right (by change jB.val + 1 ≠ jB.val - 1 + 1; omega),
    ite_eq_right (by change ¬ (jB.val - 1 = 0 ∧ jB.val + 1 + 1 = m + 2 * d); omega)] at hmem
  exact Set.notMem_empty P hmem

end GiantStepCrossing

end Rwd
