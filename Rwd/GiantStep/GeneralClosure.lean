/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.GiantStep.GeneralBounds
public import Rwd.HighDepth

/-!
# General-Weight Polynomial-Band Full-`δ` Closure for Giant-Step Three-Ray Walks

Assembles `Rwd.GiantStepGeneralModel` (upper-`δ` conical tail & Tukey depth),
`Rwd.GiantStepGeneralCrossing` (Lemma A1-A5 & weighted cyclic-shift uniqueness),
`Rwd.GiantStepGeneralBounds` (Lemma C for `L_lo ≥ 1`, Unified Small-`δ` + Transition Band via
fixed-point-free involution, and End-Spill), and `Rwd.HighDepth` to prove:

1. **`general_caseB_prob_le`**: General combinatorial Case B tail bound for `(tStar, gMax)`.
2. **`generalGiantStep_treatProb_le_two_caseA_plus_caseB`**: Master rooted decomposition
   `treatProb ≤ 2 * Pr(Simple ∧ Case A+ ∧ s = 0) + 2 * Pr(Simple ∧ Case A+ ∧ s ≥ 1) + CaseB`.
3. **`generalGiantStep_treatProb_le_poly_band`**: **Main Theorem** — for any fixed ray-spread
   `R ≥ 1`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, all `d` in the polynomial band
   `10 ^ 12 * R ^ 8 * n * (log (n + 2)) ^ 2 ≤ d ^ 3` and
   `2 * d + ⌈4 √(n log n)⌉₊ ≤ n`, **ALL** positive ray weights `a : Fin (n - 2 * d) → ℝ`,
   `b : Fin (d - 1) → ℝ`, `c : Fin d → ℝ` with ray-spread `≤ R`, and **EVERY `δ ∈ (0, 1)`**
   (`b0 = (1 - δ) * M`, `∑ b = δ * M`),
   `(generalGiantStepList ...).treatProb ≤ 2 / ((n : ℝ) - 1)`.
-/

@[expose] public section

namespace Rwd

namespace GiantStepGeneralClosure

open StepList GiantStepModel GiantStepGeneralModel GiantStepCrossing GiantStepCombinatorics
open GiantStepFiber GiantStepCaseA GiantStepGeneralCrossing GiantStepGeneralBounds

/-! ### Part 1: General Combinatorial Case B Tail Bound & Master Rooted Decomposition -/

/-- General combinatorial Lemma B tail bound for arbitrary `1 ≤ tStar` and `1 ≤ gMax ≤ m + d`. -/
lemma general_caseB_prob_le {m d tStar gMax : ℕ} (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ht1 : 1 ≤ tStar) (hg1 : 1 ≤ gMax) (hg_le : gMax ≤ m + d) :
    ((Finset.univ.filter fun π : RootedPerm m d hd =>
      tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
        0 < (π.val q).val ∧ (π.val q).val < d ∧
        countA π.val q.val + countC π.val q.val < gMax).card ∨
      tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
        0 < (π.val q).val ∧ (π.val q).val < d ∧
        (m + d) - (countA π.val q.val + countC π.val q.val) < gMax).card).card : ℝ) /
      (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
    2 * (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar := by
  by_cases ht_gt : d - 1 < tStar
  · have hemp : (Finset.univ.filter fun π : RootedPerm m d hd =>
        tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          0 < (π.val q).val ∧ (π.val q).val < d ∧
          countA π.val q.val + countC π.val q.val < gMax).card ∨
        tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          0 < (π.val q).val ∧ (π.val q).val < d ∧
          (m + d) - (countA π.val q.val + countC π.val q.val) < gMax).card) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
      have htotB : (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          0 < (π.val q).val ∧ (π.val q).val < d).card = d - 1 := by
        have h := (count_at_last hd π.val π.property).2.1
        rw [← h]; unfold countB; congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1, h2⟩
          have hlt := q.isLt; by_contra hge
          have hq : q = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq, π.property] at h1; dsimp at h1; omega
        · exact fun h => h.2
      rcases (Finset.mem_filter.mp hπ).2 with h1 | h2
      · have hle : (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            countA π.val q.val + countC π.val q.val < gMax).card ≤ d - 1 := by
          rw [← htotB]; refine Finset.card_le_card fun q hq => ?_
          rcases (Finset.mem_filter.mp hq).2 with ⟨a, b, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b⟩
        omega
      · have hle : (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            (m + d) - (countA π.val q.val + countC π.val q.val) < gMax).card ≤ d - 1 := by
          rw [← htotB]; refine Finset.card_le_card fun q hq => ?_
          rcases (Finset.mem_filter.mp hq).2 with ⟨a, b, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b⟩
        omega
    rw [hemp]; simp only [Finset.card_empty, CharP.cast_eq_zero, zero_div]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    positivity
  · push Not at ht_gt
    let G1 : Finset (Fin (m + d + 1)) := Finset.univ.filter fun g => g.val < gMax
    let G2 : Finset (Fin (m + d + 1)) := Finset.univ.filter fun g => (m + d) - g.val < gMax
    have hG1_card : G1.card = gMax := by
      trans (Finset.range gMax).card
      · refine Finset.card_bij (fun g _ => g.val)
          (fun g hg => Finset.mem_range.mpr (Finset.mem_filter.mp hg).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
      · exact Finset.card_range gMax
    have hG2_card : G2.card = gMax := by
      trans (Finset.range gMax).card
      · refine Finset.card_bij (fun g _ => (m + d) - g.val)
          (fun g hg => Finset.mem_range.mpr (Finset.mem_filter.mp hg).2)
          (fun g₁ _ g₂ _ h => Fin.ext (by have := g₁.isLt; have := g₂.isLt; omega))
          (fun a ha => ⟨⟨(m + d) - a, by have := Finset.mem_range.mp ha; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := Finset.mem_range.mp ha; dsimp only; omega⟩, by
            have := Finset.mem_range.mp ha; dsimp only; omega⟩)
      · exact Finset.card_range gMax
    have hsuf_eq : ∀ (π : RootedPerm m d hd),
        (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          0 < (π.val q).val ∧ (π.val q).val < d ∧
          (m + d) - (countA π.val q.val + countC π.val q.val) < gMax) =
        (Finset.univ.filter fun q : Fin (m + 2 * d) =>
          0 < (π.val q).val ∧ (π.val q).val < d ∧
          (m - countA π.val q.val) + (d - countC π.val q.val) < gMax) := fun π => by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
      all_goals
        have hq_lt : q.val < m + 2 * d - 1 := by
          have := q.isLt; by_contra hge
          have hq : q = ⟨m + 2 * d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq, π.property] at h1; dsimp at h1; omega
        have hA_le : countA π.val q.val ≤ m :=
          le_trans (countA_mono π.val (le_of_lt hq_lt))
            (le_of_eq (count_at_last hd π.val π.property).1)
        have hC_le : countC π.val q.val ≤ d :=
          le_trans (countC_mono π.val (le_of_lt hq_lt))
            (le_of_eq (count_at_last hd π.val π.property).2.2)
        omega
    let P_fiber : Equiv.Perm (Fin (m + d)) × WeakComp (m + d + 1) (d - 1) ×
        Equiv.Perm (Fin (d - 1)) → Prop := fun x =>
      tStar ≤ ∑ g ∈ G1, x.2.1.val g ∨ tStar ≤ ∑ g ∈ G2, x.2.1.val g
    have hcard_eq :
        (Finset.univ.filter fun π : RootedPerm m d hd =>
          tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            countA π.val q.val + countC π.val q.val < gMax).card ∨
          tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            (m + d) - (countA π.val q.val + countC π.val q.val) < gMax).card).card =
        (Finset.univ.filter P_fiber).card := by
      refine Finset.card_bij (fun π _ => (rootedFiberEquiv hd).symm π)
        (fun π hπ => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          set x := (rootedFiberEquiv hd).symm π with hx
          have hπ_eq : π = buildRootedPerm hd x := ((rootedFiberEquiv hd).apply_symm_apply π).symm
          have hcond := (Finset.mem_filter.mp hπ).2
          rw [hsuf_eq π, hπ_eq] at hcond
          rcases hcond with h1 | h2
          · left; rwa [card_smallB_prefix_lt hd x.1 x.2.1 x.2.2 gMax] at h1
          · right; rwa [card_smallB_suffix_lt hd x.1 x.2.1 x.2.2 gMax] at h2)
        (fun _ _ _ _ heq => (rootedFiberEquiv hd).symm.injective heq)
        (fun x hx => by
          refine ⟨buildRootedPerm hd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (rootedFiberEquiv hd).symm_apply_apply x⟩
          rw [hsuf_eq (buildRootedPerm hd x)]
          rcases (Finset.mem_filter.mp hx).2 with h1 | h2
          · left; rwa [card_smallB_prefix_lt hd x.1 x.2.1 x.2.2 gMax]
          · right; rwa [card_smallB_suffix_lt hd x.1 x.2.1 x.2.2 gMax])
    have hcard_le : (Finset.univ.filter P_fiber).card ≤
        Nat.factorial (m + d) * Nat.factorial (d - 1) *
          ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G1, c.val g).card +
           (Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G2, c.val g).card) := by
      let W1 := Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) => tStar ≤ ∑ g ∈ G1, c.val g
      let W2 := Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) => tStar ≤ ∑ g ∈ G2, c.val g
      have hsub : Finset.univ.filter P_fiber ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin (m + d)))) ×ˢ
            ((W1 ∪ W2) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (d - 1))))) := by
        intro ⟨σ, c, τ⟩ hx
        refine Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
        rcases (Finset.mem_filter.mp hx).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      calc (Finset.univ.filter P_fiber).card
          ≤ ((Finset.univ : Finset (Equiv.Perm (Fin (m + d)))) ×ˢ
              ((W1 ∪ W2) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (d - 1)))))).card :=
            Finset.card_le_card hsub
        _ = Nat.factorial (m + d) * (W1 ∪ W2).card * Nat.factorial (d - 1) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
              Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; ring
        _ ≤ Nat.factorial (m + d) * (W1.card + W2.card) * Nat.factorial (d - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_union_le W1 W2))
        _ = _ := by ring
    have hfac : (Nat.factorial (m + 2 * d - 1) : ℝ) =
        (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
          (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      have hnat : Nat.factorial (m + 2 * d - 1) =
          Nat.factorial (m + d) * Nat.factorial (d - 1) *
            Fintype.card (WeakComp (m + d + 1) (d - 1)) := by
        rw [card_weakComp (m + d + 1) (d - 1) (by omega),
          show (d - 1) + (m + d + 1) - 1 = m + 2 * d - 1 by omega]
        have hch := Nat.choose_mul_factorial_mul_factorial (by omega : d - 1 ≤ m + 2 * d - 1)
        rw [show m + 2 * d - 1 - (d - 1) = m + d by omega] at hch; linarith
      exact_mod_cast hnat
    have hW_pos : (0 : ℝ) < (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
      rw [card_weakComp (m + d + 1) (d - 1) (by omega)]
      exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ (d - 1) + (m + d + 1) - 1)
    have ht1_G1 := weakComp_subset_ge_prob_le (M := m + d + 1) (r := d - 1) (t := tStar)
      (by omega) G1 (by rw [hG1_card]; exact hg1) ht_gt
    have ht1_G2 := weakComp_subset_ge_prob_le (M := m + d + 1) (r := d - 1) (t := tStar)
      (by omega) G2 (by rw [hG2_card]; exact hg1) ht_gt
    rw [hG1_card] at ht1_G1; rw [hG2_card] at ht1_G2
    have hexp := choose_add_sub_one_le_exp_pow ht1 hg1
    have hN_eq : ((d - 1 + (m + d + 1) - 1 : ℕ) : ℝ) = ((m + 2 * d - 1 : ℕ) : ℝ) := by
      congr 1; omega
    have hr_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    rw [hN_eq, hr_eq] at ht1_G1 ht1_G2
    have hsingle : (Nat.choose (tStar + gMax - 1) tStar : ℝ) *
        (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) ^ tStar ≤
        (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
          (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar := by
      have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)
    rw [hcard_eq, hfac]
    have hR : ((Finset.univ.filter P_fiber).card : ℝ) ≤
        (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
          (((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G1, c.val g).card : ℝ) +
           ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G2, c.val g).card : ℝ)) := by exact_mod_cast hcard_le
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
      positivity
    calc ((Finset.univ.filter P_fiber).card : ℝ) /
          ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ))
        ≤ ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
            (((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
                tStar ≤ ∑ g ∈ G1, c.val g).card : ℝ) +
             ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
                tStar ≤ ∑ g ∈ G2, c.val g).card : ℝ))) /
          ((Nat.factorial (m + d) : ℝ) * (Nat.factorial (d - 1) : ℝ) *
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ)) :=
          div_le_div_of_nonneg_right hR (by positivity)
      _ = ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G1, c.val g).card : ℝ) /
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) +
          ((Finset.univ.filter fun c : WeakComp (m + d + 1) (d - 1) =>
              tStar ≤ ∑ g ∈ G2, c.val g).card : ℝ) /
            (Fintype.card (WeakComp (m + d + 1) (d - 1)) : ℝ) := by
          field_simp [hfac_pos.ne', hW_pos.ne']
      _ ≤ 2 * (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
            (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar := by linarith

/-- General-weight Case A- predicate on `RootedPerm m d hd`. -/
private def IsCaseANeg_w {m d : ℕ} {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (π : RootedPerm m d hd) : Prop :=
  ∀ k : ℕ, (cFirst hd π.val).val + 1 ≤ k → k ≤ (cLast hd π.val).val →
    ((generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).waypoint π.val k).2 < 0

private lemma revRooted_apply_lt_w {m d : ℕ} (hd : 3 ≤ d) (π : RootedPerm m d hd)
    (j : Fin (m + 2 * d)) (hj : j.val < m + 2 * d - 1) :
    (revRooted hd π).val j = π.val ⟨m + 2 * d - 2 - j.val, by omega⟩ := by
  let n := m + 2 * d
  have : NeZero n := ⟨by omega⟩
  have h1val : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  dsimp only [revRooted]
  simp only [Equiv.trans_apply, cyclicShift_apply, reversePerm_apply]
  congr 1; ext; simp only [Fin.val_rev, Fin.val_add, h1val]
  rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n)]; omega

private lemma cFirst_cLast_revRooted_w {m d : ℕ} (hd : 3 ≤ d) (π : RootedPerm m d hd) :
    (cFirst hd (revRooted hd π).val).val = m + 2 * d - 2 - (cLast hd π.val).val ∧
    (cLast hd (revRooted hd π).val).val = m + 2 * d - 2 - (cFirst hd π.val).val := by
  let n := m + 2 * d
  have hC_lt : ∀ (ρ : RootedPerm m d hd) (j : Fin n), d + m ≤ (ρ.val j).val → j.val < n - 1 := by
    intro ρ j hC; by_contra hge
    have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
    rw [hj_eq, ρ.property] at hC; change d + m ≤ 0 at hC; omega
  have hmem_iff : ∀ j : Fin n, j ∈ cPosSet (revRooted hd π).val ↔
      ∃ i ∈ cPosSet π.val, j.val = n - 2 - i.val := fun j => by
    constructor
    · intro hj
      have hC : d + m ≤ ((revRooted hd π).val j).val := (Finset.mem_filter.mp hj).2
      have hj_lt : j.val < n - 1 := hC_lt (revRooted hd π) j hC
      rw [revRooted_apply_lt_w hd π j hj_lt] at hC
      exact ⟨⟨n - 2 - j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩,
        by dsimp only; omega⟩
    · rintro ⟨i, hi, hjeq⟩
      have hC : d + m ≤ (π.val i).val := (Finset.mem_filter.mp hi).2
      have hi_lt : i.val < n - 1 := hC_lt π i hC
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [revRooted_apply_lt_w hd π j (by omega)]
      have hfin : (⟨n - 2 - j.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
      rw [hfin]; exact hC
  have hcF_mem : cFirst hd π.val ∈ cPosSet π.val := Finset.min'_mem _ _
  have hcL_mem : cLast hd π.val ∈ cPosSet π.val := Finset.max'_mem _ _
  have hcF_lt : (cFirst hd π.val).val < n - 1 := hC_lt π _ (Finset.mem_filter.mp hcF_mem).2
  have hcL_lt : (cLast hd π.val).val < n - 1 := hC_lt π _ (Finset.mem_filter.mp hcL_mem).2
  constructor
  · apply le_antisymm
    · exact Finset.min'_le _ _ ((hmem_iff ⟨n - 2 - (cLast hd π.val).val, by omega⟩).mpr
        ⟨cLast hd π.val, hcL_mem, rfl⟩)
    · have hmem := Finset.min'_mem (cPosSet (revRooted hd π).val) (cPosSet_nonempty hd _)
      rcases (hmem_iff _).mp hmem with ⟨i, hi, heq⟩
      have hle : i.val ≤ (cLast hd π.val).val := Finset.le_max' _ i hi
      change (cFirst hd (revRooted hd π).val).val = n - 2 - i.val at heq; omega
  · apply le_antisymm
    · have hmem := Finset.max'_mem (cPosSet (revRooted hd π).val) (cPosSet_nonempty hd _)
      rcases (hmem_iff _).mp hmem with ⟨i, hi, heq⟩
      have hge : (cFirst hd π.val).val ≤ i.val := Finset.min'_le _ i hi
      change (cLast hd (revRooted hd π).val).val = n - 2 - i.val at heq; omega
    · exact Finset.le_max' _ _ ((hmem_iff ⟨n - 2 - (cFirst hd π.val).val, by omega⟩).mpr
        ⟨cFirst hd π.val, hcF_mem, rfl⟩)

private lemma isCaseAPos_w_revRooted_iff {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (π : RootedPerm m d hd) :
    IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB (revRooted hd π) ↔
    IsCaseANeg_w hm hd ha hb hc hb0 hsumA hsumB π := by
  have ⟨hcF, hcL⟩ := cFirst_cLast_revRooted_w hd π
  have hcL_lt : (cLast hd π.val).val < m + 2 * d - 1 := cLast_lt_last hd π.val π.property
  constructor
  · intro hpos k hk1 hk2
    let k' : ℕ := m + 2 * d - 1 - k
    have hy := generalGiantStep_waypoint_revRooted_snd hm hd a b c b0 ha hb hc hb0 hsumA hsumB
      π (by omega : k' ≤ m + 2 * d - 1)
    have hpos' := hpos k' (by omega) (by omega)
    rw [show m + 2 * d - 1 - k' = k by omega] at hy; linarith
  · intro hneg k hk1 hk2
    have hy := generalGiantStep_waypoint_revRooted_snd hm hd a b c b0 ha hb hc hb0 hsumA hsumB
      π (by omega : k ≤ m + 2 * d - 1)
    have hneg' := hneg (m + 2 * d - 1 - k) (by omega) (by omega)
    linarith

open Classical in
/-- **General-Weight Master Rooted Decomposition**:
`treatProb ≤ 2 * Pr(Simple ∧ Case A+ ∧ s = 0) + 2 * Pr(Simple ∧ Case A+ ∧ s ≥ 1) + CaseB_bound`. -/
theorem generalGiantStep_treatProb_le_two_caseA_plus_caseB {m d : ℕ}
    {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ} {b0 : ℝ}
    (hm : 1 ≤ m) (hd : 3 ≤ d)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    {a_min b_max c_min : ℝ} (hamin : 0 < a_min) (hbmax : 0 < b_max) (hcmin : 0 < c_min)
    (ha_ge : ∀ i, a_min ≤ a i) (hb_le : ∀ j, b j ≤ b_max) (hc_ge : ∀ k, c_min ≤ c k)
    (hg_le : Nat.ceil ((∑ q : Fin (d - 1), b q) / a_min) +
      Nat.ceil ((∑ q : Fin (d - 1), b q) / c_min) - 1 ≤ m + d) :
    let SB := ∑ q : Fin (d - 1), b q
    let tStar := Nat.floor (c_min / b_max) + 1
    let gMax := Nat.ceil (SB / a_min) + Nat.ceil (SB / c_min) - 1
    let caseB_bound : ℝ :=
      if SB ≤ c_min then 0
      else 2 * (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
        (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar
    (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).treatProb ≤
      2 * (((Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        m - countA π.val ((cLast hd π.val).val + 1) = 0).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ)) +
      2 * (((Finset.univ.filter fun π : RootedPerm m d hd =>
        (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).IsSimpleWalk π.val ∧
        IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
        1 ≤ m - countA π.val ((cLast hd π.val).val + 1)).card : ℝ) /
        (Nat.factorial (m + 2 * d - 1) : ℝ)) +
      caseB_bound := by
  intro SB tStar gMax caseB_bound
  let s := generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB
  rw [treatProb_eq_rooted_ratio hd s]
  let S_all := Finset.univ.filter fun π : RootedPerm m d hd => s.IsSimpleWalk π.val
  let S_pos0 := Finset.univ.filter fun π : RootedPerm m d hd =>
    s.IsSimpleWalk π.val ∧ IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
    m - countA π.val ((cLast hd π.val).val + 1) = 0
  let S_pos1 := Finset.univ.filter fun π : RootedPerm m d hd =>
    s.IsSimpleWalk π.val ∧ IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π ∧
    1 ≤ m - countA π.val ((cLast hd π.val).val + 1)
  let S_pos := Finset.univ.filter fun π : RootedPerm m d hd =>
    s.IsSimpleWalk π.val ∧ IsCaseAPos_w hm hd ha hb hc hb0 hsumA hsumB π
  let S_neg := Finset.univ.filter fun π : RootedPerm m d hd =>
    s.IsSimpleWalk π.val ∧ IsCaseANeg_w hm hd ha hb hc hb0 hsumA hsumB π
  let S_B := Finset.univ.filter fun π : RootedPerm m d hd =>
    s.IsSimpleWalk π.val ∧
    ∃ (j : Fin (m + 2 * d)) (θ : ℝ),
      (cFirst hd π.val).val + 1 ≤ j.val ∧ j.val < (cLast hd π.val).val ∧
      0 ≤ θ ∧ θ ≤ 1 ∧ (s.waypoint π.val j.val + θ • s.steps (π.val j)).2 = 0
  have hneg_eq_pos : S_neg.card = S_pos.card := by
    refine Finset.card_bij (fun π _ => revRooted hd π)
      (fun π hπ => by
        rcases (Finset.mem_filter.mp hπ).2 with ⟨hsimp, hneg⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isSimpleWalk_revRooted hd s π).mpr hsimp,
          (isCaseAPos_w_revRooted_iff hm hd ha hb hc hb0 hsumA hsumB π).mpr hneg⟩)
      (fun π₁ _ π₂ _ h => by
        have := congrArg (revRooted hd) h
        rwa [revRooted_involutive, revRooted_involutive] at this)
      (fun π hπ => by
        rcases (Finset.mem_filter.mp hπ).2 with ⟨hsimp, hpos⟩
        refine ⟨revRooted hd π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isSimpleWalk_revRooted hd s π).mpr hsimp,
          (isCaseAPos_w_revRooted_iff hm hd ha hb hc hb0 hsumA hsumB (revRooted hd π)).mp
            (by rwa [revRooted_involutive])⟩, revRooted_involutive hd π⟩)
  have hpos_le : S_pos.card ≤ S_pos0.card + S_pos1.card := by
    have hsub : S_pos ⊆ S_pos0 ∪ S_pos1 := fun π hπ => by
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hsimp, hpos⟩
      by_cases hs0 : m - countA π.val ((cLast hd π.val).val + 1) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hpos, hs0⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hpos, by omega⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hall_le : S_all.card ≤ S_pos.card + S_neg.card + S_B.card := by
    have hsub : S_all ⊆ S_pos ∪ S_neg ∪ S_B := fun π hπ => by
      have hsimp := (Finset.mem_filter.mp hπ).2
      by_cases h0 : ∃ (j : Fin (m + 2 * d)) (θ : ℝ),
          (cFirst hd π.val).val + 1 ≤ j.val ∧ j.val < (cLast hd π.val).val ∧
          0 ≤ θ ∧ θ ≤ 1 ∧ (s.waypoint π.val j.val + θ • s.steps (π.val j)).2 = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, h0⟩)
      · have hno : ∀ (j : Fin (m + 2 * d)),
            (cFirst hd π.val).val + 1 ≤ j.val → j.val < (cLast hd π.val).val →
            ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
              (s.waypoint π.val j.val + θ • s.steps (π.val j)).2 ≠ 0 :=
          fun j hj1 hj2 θ hθ0 hθ1 hy0 => h0 ⟨j, θ, hj1, hj2, hθ0, hθ1, hy0⟩
        rcases generalGiantStep_mid_sign_dichotomy hm hd ha hb hc hb0 hsumA hsumB π.val hno with
          hpos | hneg
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hpos⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp, hneg⟩))
    calc S_all.card ≤ (S_pos ∪ S_neg ∪ S_B).card := Finset.card_le_card hsub
      _ ≤ (S_pos ∪ S_neg).card + S_B.card := Finset.card_union_le _ _
      _ ≤ S_pos.card + S_neg.card + S_B.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hB_prob : (S_B.card : ℝ) / (Nat.factorial (m + 2 * d - 1) : ℝ) ≤ caseB_bound := by
    dsimp only [caseB_bound]
    split_ifs with hSB_le
    · have hemp : S_B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
        rcases (Finset.mem_filter.mp hπ).2 with ⟨hsimp, j, θ, hj1, hj2, hθ0, hθ1, hy0⟩
        have ⟨hgt, _⟩ := generalGiantStep_caseB_of_mid_zero hm hd ha hb hc hb0 hsumA hsumB
          hamin hbmax hcmin ha_ge hb_le hc_ge π.val π.property hsimp j hj1 hj2 θ hθ0 hθ1 hy0
        linarith
      rw [hemp]; simp only [Finset.card_empty, CharP.cast_eq_zero, zero_div]; exact le_rfl
    · push Not at hSB_le
      have hSB_pos : 0 < SB := lt_trans hcmin hSB_le
      have hg1 : 1 ≤ gMax := by
        have h1 : 1 ≤ Nat.ceil (SB / a_min) := Nat.ceil_pos.mpr (div_pos hSB_pos hamin)
        have h2 : 1 ≤ Nat.ceil (SB / c_min) := Nat.ceil_pos.mpr (div_pos hSB_pos hcmin)
        dsimp only [gMax]; omega
      have hsub : S_B ⊆ Finset.univ.filter fun π : RootedPerm m d hd =>
          tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            countA π.val q.val + countC π.val q.val < gMax).card ∨
          tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            (m + d) - (countA π.val q.val + countC π.val q.val) < gMax).card := by
        intro π hπ
        rcases (Finset.mem_filter.mp hπ).2 with ⟨hsimp, j, θ, hj1, hj2, hθ0, hθ1, hy0⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (generalGiantStep_caseB_of_mid_zero hm hd ha hb hc hb0 hsumA hsumB
          hamin hbmax hcmin ha_ge hb_le hc_ge π.val π.property hsimp j hj1 hj2 θ hθ0 hθ1 hy0).2
      have hcard_le : (S_B.card : ℝ) ≤ ((Finset.univ.filter fun π : RootedPerm m d hd =>
          tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            countA π.val q.val + countC π.val q.val < gMax).card ∨
          tStar ≤ (Finset.univ.filter fun q : Fin (m + 2 * d) =>
            0 < (π.val q).val ∧ (π.val q).val < d ∧
            (m + d) - (countA π.val q.val + countC π.val q.val) < gMax).card).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact le_trans (div_le_div_of_nonneg_right hcard_le (by positivity))
        (general_caseB_prob_le hm hd (by dsimp only [tStar]; omega) hg1 hg_le)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 2 * d - 1) : ℝ) := by positivity
  have hcard_R : (S_all.card : ℝ) ≤
      2 * (S_pos0.card : ℝ) + 2 * (S_pos1.card : ℝ) + (S_B.card : ℝ) := by
    have : S_all.card ≤ 2 * S_pos0.card + 2 * S_pos1.card + S_B.card := by omega
    exact_mod_cast this
  have hdiv := div_le_div_of_nonneg_right hcard_R hfac_pos.le
  have hsplit : (2 * (S_pos0.card : ℝ) + 2 * (S_pos1.card : ℝ) + (S_B.card : ℝ)) /
      (Nat.factorial (m + 2 * d - 1) : ℝ) =
      2 * ((S_pos0.card : ℝ) / (Nat.factorial (m + 2 * d - 1) : ℝ)) +
      2 * ((S_pos1.card : ℝ) / (Nat.factorial (m + 2 * d - 1) : ℝ)) +
      (S_B.card : ℝ) / (Nat.factorial (m + 2 * d - 1) : ℝ) := by ring
  linarith

/-! ### Part 2: Ray-Spread Bounds & Case B Exponential Decay -/

/-- From ray-spread `R ≥ 1` on `a`, `b`, `c` with `∑ a = ∑ c = M`, `∑ b = δ M`, extract explicit
positive lower/upper bounds on every ray in terms of `M, δ, R, m, d`. -/
private lemma spread_bounds {m d : ℕ} {a : Fin m → ℝ} {b : Fin (d - 1) → ℝ} {c : Fin d → ℝ}
    {R : ℝ} (hm : 1 ≤ m) (hd : 3 ≤ d) (hR : 1 ≤ R)
    (_ha : ∀ i, 0 < a i) (_hb : ∀ j, 0 < b j) (_hc : ∀ k, 0 < c k)
    (hsumA : ∑ i, a i = ∑ k, c k)
    (hspA : ∀ i₁ i₂, a i₁ ≤ R * a i₂)
    (hspB : ∀ j₁ j₂, b j₁ ≤ R * b j₂)
    (hspC : ∀ k₁ k₂, c k₁ ≤ R * c k₂) :
    let M : ℝ := ∑ k, c k
    let SB : ℝ := ∑ j, b j
    (∀ i, M / (R * (m : ℝ)) ≤ a i ∧ a i ≤ R * M / (m : ℝ)) ∧
    (∀ j, SB / (R * ((d : ℝ) - 1)) ≤ b j ∧ b j ≤ R * SB / ((d : ℝ) - 1)) ∧
    (∀ k, M / (R * (d : ℝ)) ≤ c k ∧ c k ≤ R * M / (d : ℝ)) := by
  intro M SB
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hR_pos : 0 < R := by linarith
  refine ⟨fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ (mul_pos hR_pos hm_pos)]
    have hsum : M ≤ ∑ _i' : Fin m, R * a i := by
      dsimp only [M]; rw [← hsumA]; exact Finset.sum_le_sum fun i' _ => hspA i' i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum; linarith
  · rw [le_div_iff₀ hm_pos]
    have hsum : ∑ _i' : Fin m, a i ≤ R * M := by
      dsimp only [M]; rw [← hsumA, Finset.mul_sum]
      exact Finset.sum_le_sum fun i' _ => hspA i i'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum; linarith
  · rw [div_le_iff₀ (mul_pos hR_pos hd1_pos)]
    have hsum : SB ≤ ∑ _j' : Fin (d - 1), R * b j := Finset.sum_le_sum fun j' _ => hspB j' j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hsum; linarith
  · rw [le_div_iff₀ hd1_pos]
    have hsum : ∑ _j' : Fin (d - 1), b j ≤ R * SB := by
      dsimp only [SB]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j' _ => hspB j j'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hsum; linarith
  · rw [div_le_iff₀ (mul_pos hR_pos hd_pos)]
    have hsum : M ≤ ∑ _k' : Fin d, R * c k := Finset.sum_le_sum fun k' _ => hspC k' k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum; linarith
  · rw [le_div_iff₀ hd_pos]
    have hsum : ∑ _k' : Fin d, c k ≤ R * M := by
      dsimp only [M]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k' _ => hspC k k'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum; linarith

/-- Exponential decay of the general-weight Case B bound when `δ < 1 / (4 * R^2 * √d)` and
`100 * R^4 * d ≤ n` and `20 * log (n + 2) ≤ √d`. -/
private lemma general_caseB_decay {m d : ℕ} {R δ : ℝ} (hd80 : 80 ≤ d) (hR : 1 ≤ R)
    (hm_ge : 98 * R ^ 4 * (d : ℝ) ≤ (m : ℝ))
    (hδ_gt : 1 / (R * (d : ℝ)) < δ) (hδ_sq : δ ≤ 1 / (4 * R ^ 2 * Real.sqrt (d : ℝ)))
    (hlog : 20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ Real.sqrt (d : ℝ)) :
    let tStar := Nat.floor (((d : ℝ) - 1) / (R ^ 2 * δ * (d : ℝ))) + 1
    let gMax := Nat.ceil (R * δ * (m : ℝ)) + Nat.ceil (R * δ * (d : ℝ)) - 1
    2 * (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar ≤
      1 / (16 * ((m + 2 * d : ℕ) : ℝ) ^ 2) := by
  intro tStar gMax
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge80 : (80 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd80
  have hR_pos : 0 < R := by linarith
  have hR4_ge1 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR2_ge1 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hm_ge98 : 98 * (d : ℝ) ≤ (m : ℝ) := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < ((m + 2 * d : ℕ) : ℝ) := by push_cast; linarith
  have hN_ge : 99 * (d : ℝ) ≤ ((m + 2 * d - 1 : ℕ) : ℝ) := by
    have hm98' : 98 * d ≤ m := by exact_mod_cast hm_ge98
    have h99' : 99 * d ≤ m + 2 * d - 1 := by omega
    exact_mod_cast h99'
  have hN_pos : (0 : ℝ) < ((m + 2 * d - 1 : ℕ) : ℝ) := by linarith
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ_gt
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  -- Lower bound `tStar ≥ (d - 1) / (R^2 * δ * d) ≥ 2 * √d`
  have ht_ge_frac : ((d : ℝ) - 1) / (R ^ 2 * δ * (d : ℝ)) < (tStar : ℝ) := by
    dsimp only [tStar]; push_cast; exact Nat.lt_floor_add_one _
  have ht_ge_sqrt : 2 * Real.sqrt (d : ℝ) ≤ (tStar : ℝ) := by
    have h1 : (4 * (d : ℝ) - 4) * Real.sqrt (d : ℝ) / (d : ℝ) ≤
        ((d : ℝ) - 1) / (R ^ 2 * δ * (d : ℝ)) := by
      have hδ' : R ^ 2 * δ * (d : ℝ) ≤ (d : ℝ) / (4 * Real.sqrt (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hδ_sq (mul_nonneg (sq_nonneg R) hd_pos.le)
        have hrew : R ^ 2 * (d : ℝ) * (1 / (4 * R ^ 2 * Real.sqrt (d : ℝ))) =
            (d : ℝ) / (4 * Real.sqrt (d : ℝ)) := by
          field_simp [hR_pos.ne', hsqrt_pos.ne']
        nlinarith
      have hinv := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1)
        (by positivity : 0 < R ^ 2 * δ * (d : ℝ)) hδ'
      have hrew2 : ((d : ℝ) - 1) / ((d : ℝ) / (4 * Real.sqrt (d : ℝ))) =
          (4 * (d : ℝ) - 4) * Real.sqrt (d : ℝ) / (d : ℝ) := by
        field_simp [hd_pos.ne', hsqrt_pos.ne']
      linarith
    have h2 : 2 * Real.sqrt (d : ℝ) ≤ (4 * (d : ℝ) - 4) * Real.sqrt (d : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; nlinarith
    linarith
  -- Upper bound `gMax ≤ R * δ * (m + d) + 1`
  have hg_le : (gMax : ℝ) ≤ R * δ * ((m : ℝ) + (d : ℝ)) + 1 := by
    have hc1 : (Nat.ceil (R * δ * (m : ℝ)) : ℝ) ≤ R * δ * (m : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hc2 : (Nat.ceil (R * δ * (d : ℝ)) : ℝ) ≤ R * δ * (d : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hge1 : 1 ≤ Nat.ceil (R * δ * (m : ℝ)) + Nat.ceil (R * δ * (d : ℝ)) := by
      have := Nat.ceil_pos.mpr (by positivity : 0 < R * δ * (m : ℝ)); omega
    dsimp only [gMax]; rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]; linarith
  -- Base ≤ 1 / 2
  have hbase_le : Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    have ht_pos : (0 : ℝ) < (tStar : ℝ) := by linarith
    have hgt_le : (gMax : ℝ) / (tStar : ℝ) * (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) ≤
        1 / 12 := by
      have h1 : (gMax : ℝ) * ((d : ℝ) - 1) / ((tStar : ℝ) * ((m + 2 * d - 1 : ℕ) : ℝ)) ≤
          (R * δ * ((m : ℝ) + (d : ℝ)) + 1) * (R ^ 2 * δ * (d : ℝ)) /
            ((m + 2 * d - 1 : ℕ) : ℝ) := by
        have ht_inv : ((d : ℝ) - 1) / (tStar : ℝ) ≤ R ^ 2 * δ * (d : ℝ) := by
          rw [div_le_iff₀ ht_pos]
          have := (div_lt_iff₀ (by positivity : 0 < R ^ 2 * δ * (d : ℝ))).mp ht_ge_frac
          linarith
        have hmul := mul_le_mul hg_le ht_inv (div_nonneg (by linarith) ht_pos.le) (by positivity)
        have hdiv := div_le_div_of_nonneg_right hmul hN_pos.le
        have hrew : (gMax : ℝ) * (((d : ℝ) - 1) / (tStar : ℝ)) / ((m + 2 * d - 1 : ℕ) : ℝ) =
            (gMax : ℝ) * ((d : ℝ) - 1) / ((tStar : ℝ) * ((m + 2 * d - 1 : ℕ) : ℝ)) := by ring
        linarith
      have h2 : (R * δ * ((m : ℝ) + (d : ℝ)) + 1) * (R ^ 2 * δ * (d : ℝ)) ≤
          (1 / 12 : ℝ) * ((m + 2 * d - 1 : ℕ) : ℝ) := by
        -- `R^3 * δ^2 * d ≤ R^3 * (1 / (16 * R^4)) = 1 / (16 * R) ≤ 1 / 16`
        have hδ2 : δ ^ 2 ≤ 1 / (16 * R ^ 4 * (d : ℝ)) := by
          have hsq := pow_le_pow_left₀ hδ0.le hδ_sq 2
          have hrew : (1 / (4 * R ^ 2 * Real.sqrt (d : ℝ))) ^ 2 = 1 / (16 * R ^ 4 * (d : ℝ)) := by
            rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
          linarith
        have hR3δ2 : R ^ 3 * δ ^ 2 * (d : ℝ) ≤ 1 / 16 := by
          have hm := mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ R ^ 3 * (d : ℝ))
          have hrew : R ^ 3 * (d : ℝ) * (1 / (16 * R ^ 4 * (d : ℝ))) = 1 / (16 * R) := by
            field_simp [hR_pos.ne', hd_pos.ne']
          have hR16 : 1 / (16 * R) ≤ 1 / 16 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          linarith
        have hmd_le_N : (m : ℝ) + (d : ℝ) ≤ ((m + 2 * d - 1 : ℕ) : ℝ) := by
          have : m + d ≤ m + 2 * d - 1 := by omega
          have hR' : ((m + d : ℕ) : ℝ) ≤ ((m + 2 * d - 1 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hR'; exact hR'
        have hR2δd : R ^ 2 * δ * (d : ℝ) ≤ (1 / 4) * Real.sqrt (d : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hδ_sq (by positivity : 0 ≤ R ^ 2 * (d : ℝ))
          have hrew : R ^ 2 * (d : ℝ) * (1 / (4 * R ^ 2 * Real.sqrt (d : ℝ))) =
              (1 / 4) * Real.sqrt (d : ℝ) := by
            have hsd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
              Real.mul_self_sqrt hd_pos.le
            field_simp [hR_pos.ne', hsqrt_pos.ne']; linarith
          linarith
        have hsq_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
          nlinarith [Real.sq_sqrt hd_pos.le, Real.sqrt_nonneg (d : ℝ)]
        have hexp2 : (R * δ * ((m : ℝ) + (d : ℝ)) + 1) * (R ^ 2 * δ * (d : ℝ)) =
            (R ^ 3 * δ ^ 2 * (d : ℝ)) * ((m : ℝ) + (d : ℝ)) + R ^ 2 * δ * (d : ℝ) := by ring
        nlinarith
      have hrew3 : (gMax : ℝ) / (tStar : ℝ) * (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) =
          (gMax : ℝ) * ((d : ℝ) - 1) / ((tStar : ℝ) * ((m + 2 * d - 1 : ℕ) : ℝ)) := by ring
      rw [hrew3]; exact le_trans h1 (by rw [div_le_iff₀ hN_pos]; exact h2)
    have h1_le : ((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ) ≤ 1 / 99 := by
      rw [div_le_iff₀ hN_pos]; linarith
    have he_le : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hsum_le : (1 + (gMax : ℝ) / (tStar : ℝ)) * (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) ≤
        1 / 99 + 1 / 12 := by
      have : (1 + (gMax : ℝ) / (tStar : ℝ)) * (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) =
          ((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ) +
          (gMax : ℝ) / (tStar : ℝ) * (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) := by ring
      linarith
    nlinarith [Real.exp_pos 1]
  have hbase_nn : 0 ≤ Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ)) := by
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    positivity
  have hpow : (Real.exp 1 * (1 + (gMax : ℝ) / (tStar : ℝ)) *
      (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ tStar ≤ (1 / 2 : ℝ) ^ tStar :=
    pow_le_pow_left₀ hbase_nn hbase_le tStar
  -- `(1 / 2) ^ tStar ≤ exp (-tStar / 2) ≤ 1 / (32 * n ^ 2)` since `tStar ≥ 40 * log (n + 2)`
  have hhalf_exp : (1 / 2 : ℝ) ^ tStar ≤ Real.exp (-(tStar : ℝ) / 2) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hinv := inv_anti₀ (Real.exp_pos (1 / 2 : ℝ)) he2
      rw [← Real.exp_neg] at hinv
      have hneg : -(1 / 2 : ℝ) = -1 / 2 := by ring
      rw [hneg] at hinv; norm_num at hinv ⊢; exact hinv
    calc (1 / 2 : ℝ) ^ tStar ≤ (Real.exp (-1 / 2 : ℝ)) ^ tStar :=
          pow_le_pow_left₀ (by norm_num) h1 tStar
      _ = Real.exp ((tStar : ℝ) * (-1 / 2 : ℝ)) := (Real.exp_natCast_mul tStar _).symm
      _ = Real.exp (-(tStar : ℝ) / 2) := by congr 1; ring
  have hexp_le : Real.exp (-(tStar : ℝ) / 2) ≤ 1 / (32 * ((m + 2 * d : ℕ) : ℝ) ^ 2) := by
    have hn_ge80 : (80 : ℝ) ≤ ((m + 2 * d : ℕ) : ℝ) := by push_cast; linarith
    have hn_ge2 : (2 : ℝ) ≤ ((m + 2 * d : ℕ) : ℝ) := by linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (((m + 2 * d : ℕ) : ℝ) + 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
    have ht_ge_log : 20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ (tStar : ℝ) / 2 := by linarith
    have h32 : 32 * ((m + 2 * d : ℕ) : ℝ) ^ 2 ≤ (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 := by
      have hn80 : (80 : ℝ) ≤ ((m + 2 * d : ℕ) : ℝ) := hn_ge80
      have h1 : (((m + 2 * d : ℕ) : ℝ) + 2) ^ 3 ≤ (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 32 * ((m + 2 * d : ℕ) : ℝ) ^ 2 ≤ (((m + 2 * d : ℕ) : ℝ) + 2) ^ 3 := by nlinarith
      linarith
    have hexp20 : Real.exp (20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2)) =
        (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 := by
      rw [show (20 : ℝ) * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) =
        ((20 : ℕ) : ℝ) * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) by norm_num,
        Real.exp_natCast_mul, Real.exp_log (by linarith)]
    calc Real.exp (-(tStar : ℝ) / 2)
        ≤ Real.exp (-(20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp (20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2)) := by
          rw [Real.exp_neg, one_div]
      _ = 1 / (((m + 2 * d : ℕ) : ℝ) + 2) ^ 20 := by rw [hexp20]
      _ ≤ 1 / (32 * ((m + 2 * d : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) h32
  have h2eq : 2 * (1 / (32 * ((m + 2 * d : ℕ) : ℝ) ^ 2)) =
      1 / (16 * ((m + 2 * d : ℕ) : ℝ) ^ 2) := by ring
  linarith


set_option maxHeartbeats 1200000 in
-- Combines Regimes I, II, and III with real-arithmetic bounds over shared hypotheses.
/-- Low/mid-depth general-weight closure (`10^5 * R^8 * d ≤ m + 2 * d`), covering all `δ ∈ (0, 1)`
via Regime III (upper-`δ` conical tail), Regime I (small-`δ` + transition band involution), and
Regime II (intermediate-`δ`, `L_lo ≥ 4` short-gap capture). -/
private lemma generalGiantStep_treatProb_le_low_depth {m d : ℕ} {R : ℝ}
    (hm_ge1 : 1 ≤ m) (hd_ge_1000 : 1000 ≤ d) (hR : 1 ≤ R)
    (hhigh_d : 10 ^ 5 * R ^ 8 * (d : ℝ) ≤ ((m + 2 * d : ℕ) : ℝ))
    (hpoly : 10 ^ 13 * R ^ 8 * ((m + 2 * d : ℕ) : ℝ) *
      (Real.log (((m + 2 * d : ℕ) : ℝ) + 2)) ^ 2 ≤ (d : ℝ) ^ 3)
    (hlog_sq_d : 2 * 10 ^ 5 * R ^ 4 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ Real.sqrt (d : ℝ))
    (hd_big_R8 : 4 * 10 ^ 5 * R ^ 8 ≤ (d : ℝ))
    (a : Fin m → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
    (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k)
    (hspA : ∀ i₁ i₂, a i₁ ≤ R * a i₂)
    (hspB : ∀ j₁ j₂, b j₁ ≤ R * b j₂)
    (hspC : ∀ k₁ k₂, c k₁ ≤ R * c k₂) :
    (generalGiantStepList hm_ge1 (by omega : 3 ≤ d) a b c b0 ha hb hc hb0 hsumA hsumB).treatProb ≤
      2 / (((m + 2 * d : ℕ) : ℝ) - 1) := by
  classical
  let n : ℕ := m + 2 * d
  have hmn : m + 2 * d = n := rfl
  let s := generalGiantStepList hm_ge1 (by omega : 3 ≤ d) a b c b0 ha hb hc hb0 hsumA hsumB
  have hR_pos : 0 < R := by linarith
  have hR2_ge1 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR4_ge1 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR8_ge1 : 1 ≤ R ^ 8 := one_le_pow₀ hR
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; exact_mod_cast (by omega : 0 < m + 2 * d)
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_exp 1]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by dsimp only [n]; exact_mod_cast (by omega : 3 ≤ m + 2 * d)
      linarith
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
  have hR8_ge_R4 : R ^ 4 ≤ R ^ 8 := by
    have : R ^ 8 = R ^ 4 * R ^ 4 := by ring
    nlinarith
  have hm_ge98 : 98 * R ^ 4 * (d : ℝ) ≤ (m : ℝ) := by
    have hmn_R : (m : ℝ) + 2 * (d : ℝ) = (n : ℝ) := by exact_mod_cast hmn
    nlinarith
  have hm_ge_98d : 98 * d ≤ m := by
    have : 98 * (d : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this
  -- Extract ray bounds from `spread_bounds`
  let M : ℝ := ∑ k, c k
  let SB : ℝ := ∑ j, b j
  have hM_pos : 0 < M := Finset.sum_pos (fun k _ => hc k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hSB_pos : 0 < SB := Finset.sum_pos (fun j _ => hb j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ : ℝ := SB / M
  have hδ0 : 0 < δ := div_pos hSB_pos hM_pos
  have hδ1 : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one hM_pos]; linarith
  have hSB_eq : SB = δ * M := by dsimp only [δ]; field_simp [hM_pos.ne']
  have hb0_eq : b0 = (1 - δ) * M := by linarith
  have ⟨hA_b, hB_b, hC_b⟩ := spread_bounds hm_ge1 (by omega : 3 ≤ d) hR ha hb hc hsumA
    hspA hspB hspC
  let a_min : ℝ := M / (R * (m : ℝ))
  let a_max : ℝ := R * M / (m : ℝ)
  let b_min : ℝ := SB / (R * ((d : ℝ) - 1))
  let b_max : ℝ := R * SB / ((d : ℝ) - 1)
  let c_min : ℝ := M / (R * (d : ℝ))
  let c_max : ℝ := R * M / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
    linarith
  have hamin : 0 < a_min := by dsimp only [a_min]; positivity
  have hbmin : 0 < b_min := by dsimp only [b_min]; positivity
  have hbmax : 0 < b_max := by dsimp only [b_max]; positivity
  have hcmin : 0 < c_min := by dsimp only [c_min]; positivity
  -- Upper-`δ` threshold `δ_*`
  let δstar : ℝ := min (1 / (40 * R ^ 2))
    (min (1 / (4 * R ^ 2 * Real.sqrt (d : ℝ)))
      ((1 / (200 * R ^ 2)) * Real.sqrt ((d : ℝ) / (n : ℝ))))
  by_cases hδ_up : δstar ≤ δ
  · -- **Regime III (Upper-`δ`)**: apply `generalGiantStep_treatProb_le_of_upper_delta`
    let u_min : ℝ := (δ / R) * (M / (d : ℝ))
    have humin : 0 < u_min := by dsimp only [u_min]; positivity
    have hu_b : ∀ j, u_min ≤ b j := fun j => by
      refine le_trans ?_ (hB_b j).1
      change δ / R * (M / (d : ℝ)) ≤ SB / (R * ((d : ℝ) - 1))
      rw [hSB_eq]
      have h1 : (δ / R) * (M / (d : ℝ)) = δ * M / (R * (d : ℝ)) := by ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hu_c : ∀ k, u_min ≤ c k := fun k => by
      refine le_trans ?_ (hC_b k).1
      dsimp only [u_min]
      have h1 : (δ / R) * (M / (d : ℝ)) ≤ (1 / R) * (M / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ1.le hR_pos.le) (by positivity)
      have h2 : (1 / R) * (M / (d : ℝ)) = M / (R * (d : ℝ)) := by ring
      linarith
    let R_cone : ℕ := Nat.ceil (R / Real.sqrt δ)
    have hRc1 : 1 ≤ R_cone := Nat.ceil_pos.mpr (by positivity)
    have hscale : (m : ℝ) * a_max ≤ (R_cone : ℝ) ^ 2 * (d : ℝ) * u_min := by
      have h1 : (m : ℝ) * a_max = R * M := by dsimp only [a_max]; field_simp [hm_pos.ne']
      have h2 : R / Real.sqrt δ ≤ (R_cone : ℝ) := Nat.le_ceil _
      have h3 : R ^ 2 / δ ≤ (R_cone : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h2 2
        rwa [div_pow, Real.sq_sqrt hδ0.le] at this
      have h4 : (R ^ 2 / δ) * (d : ℝ) * u_min = R * M := by
        dsimp only [u_min]; field_simp [hδ0.ne', hR_pos.ne', hd_pos.ne']
      have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (d : ℝ) * u_min)
      linarith
    -- Bound `1080 * (2 * R_cone^2 + 1) * log (n + 2) ≤ d - 1`
    have hinv_δ : 1 / δ ≤ max (40 * R ^ 2)
        (max (4 * R ^ 2 * Real.sqrt (d : ℝ)) (200 * R ^ 2 * Real.sqrt ((n : ℝ) / (d : ℝ)))) := by
      have hδs_pos : 0 < δstar := by
        dsimp only [δstar]; refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
      have h1 : 1 / δ ≤ 1 / δstar := div_le_div_of_nonneg_left zero_le_one hδs_pos hδ_up
      dsimp only [δstar] at h1
      rcases min_cases (1 / (40 * R ^ 2)) (min (1 / (4 * R ^ 2 * Real.sqrt (d : ℝ)))
          ((1 / (200 * R ^ 2)) * Real.sqrt ((d : ℝ) / (n : ℝ)))) with ⟨hm1, _⟩ | ⟨hm1, _⟩
      · rw [hm1, one_div_one_div] at h1; exact le_trans h1 (le_max_left _ _)
      · rw [hm1] at h1
        rcases min_cases (1 / (4 * R ^ 2 * Real.sqrt (d : ℝ)))
            ((1 / (200 * R ^ 2)) * Real.sqrt ((d : ℝ) / (n : ℝ))) with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · rw [hm2, one_div_one_div] at h1
          exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
        · rw [hm2] at h1
          have heq : 1 / ((1 / (200 * R ^ 2)) * Real.sqrt ((d : ℝ) / (n : ℝ))) =
              200 * R ^ 2 * Real.sqrt ((n : ℝ) / (d : ℝ)) := by
            rw [Real.sqrt_div hd_pos.le, Real.sqrt_div hn_pos.le]
            have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
            have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            field_simp [hsd.ne', hsn.ne', hR_pos.ne']
          rw [heq] at h1
          exact le_trans h1 (le_trans (le_max_right _ _) (le_max_right _ _))
    have hRc2_le : ((2 * R_cone ^ 2 + 1 : ℕ) : ℝ) ≤ 4 * R ^ 2 * (1 / δ) + 5 := by
      push_cast
      have hRc_le : (R_cone : ℝ) ≤ R / Real.sqrt δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hsq : (R_cone : ℝ) ^ 2 ≤ (R / Real.sqrt δ + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hRc_le 2
      have h1 : (R / Real.sqrt δ + 1) ^ 2 ≤ 2 * (R / Real.sqrt δ) ^ 2 + 2 := by
        have := sq_nonneg (R / Real.sqrt δ - 1); linarith
      have h2 : (R / Real.sqrt δ) ^ 2 = R ^ 2 * (1 / δ) := by
        rw [div_pow, Real.sq_sqrt hδ0.le]; ring
      linarith
    have hmax_le : max (40 * R ^ 2)
        (max (4 * R ^ 2 * Real.sqrt (d : ℝ)) (200 * R ^ 2 * Real.sqrt ((n : ℝ) / (d : ℝ)))) ≤
        0.9 * (d : ℝ) / (4500 * R ^ 2 * Real.log ((n : ℝ) + 2)) := by
      have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := by linarith
      refine max_le ?_ (max_le ?_ ?_)
      · rw [le_div_iff₀ (by positivity)]
        have hsq_d : (2 * 10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2)) ^ 2 ≤ (d : ℝ) := by
          rw [← Real.sq_sqrt hd_pos.le]; exact pow_le_pow_left₀ (by positivity) hlog_sq_d 2
        nlinarith [hlog_ge1, hR4_ge1]
      · rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hlog_sq_d (Real.sqrt_nonneg (d : ℝ))
        rw [Real.mul_self_sqrt hd_pos.le] at hmul; nlinarith
      · rw [le_div_iff₀ (by positivity)]
        have hsq_lhs : (200 * R ^ 2 * Real.sqrt ((n : ℝ) / (d : ℝ)) *
            (4500 * R ^ 2 * Real.log ((n : ℝ) + 2))) ^ 2 ≤ (0.9 * (d : ℝ)) ^ 2 := by
          have heq : (200 * R ^ 2 * Real.sqrt ((n : ℝ) / (d : ℝ)) *
              (4500 * R ^ 2 * Real.log ((n : ℝ) + 2))) ^ 2 =
              ((900000 : ℝ) ^ 2 * R ^ 8 * (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2) / (d : ℝ) := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt (div_nonneg hn_pos.le hd_pos.le)]; ring
          rw [heq, div_le_iff₀ hd_pos]
          have hrew : (0.9 * (d : ℝ)) ^ 2 * (d : ℝ) = 0.81 * (d : ℝ) ^ 3 := by ring
          rw [hrew]
          have hnn : 0 ≤ R ^ 8 * (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2 := by positivity
          linarith [hpoly]
        nlinarith [sq_nonneg (0.9 * (d : ℝ) -
          200 * R ^ 2 * Real.sqrt ((n : ℝ) / (d : ℝ)) * (4500 * R ^ 2 * Real.log ((n : ℝ) + 2)))]
    have hd_log : 1080 * ((2 * R_cone ^ 2 + 1 : ℕ) : ℝ) *
        Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ ((d - 1 : ℕ) : ℝ) := by
      rw [hmn, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := by linarith
      have h1 : ((2 * R_cone ^ 2 + 1 : ℕ) : ℝ) ≤
          4 * R ^ 2 * (0.9 * (d : ℝ) / (4500 * R ^ 2 * Real.log ((n : ℝ) + 2))) + 5 := by
        have := mul_le_mul_of_nonneg_left (le_trans hinv_δ hmax_le) (by positivity : 0 ≤ 4 * R ^ 2)
        linarith
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1080)) hlog_pos.le
      have h3 : 1080 * (4 * R ^ 2 * (0.9 * (d : ℝ) / (4500 * R ^ 2 * Real.log ((n : ℝ) + 2))) + 5) *
          Real.log ((n : ℝ) + 2) =
          (4320 / 4500) * (0.9 * (d : ℝ)) + 5400 * Real.log ((n : ℝ) + 2) := by
        field_simp [hR_pos.ne', hlog_pos.ne']; ring
      have hsq_d : (2 * 10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2)) ^ 2 ≤ (d : ℝ) := by
        rw [← Real.sq_sqrt hd_pos.le]; exact pow_le_pow_left₀ (by positivity) hlog_sq_d 2
      have h5400 : 5400 * Real.log ((n : ℝ) + 2) ≤ 0.01 * (d : ℝ) := by
        nlinarith [hlog_ge1, hR4_ge1]
      have hd_ge1000_R : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
      linarith
    have hd_min : 16 * (2 * R_cone ^ 2 + 1) ≤ d - 1 := by
      have hR' : ((16 * (2 * R_cone ^ 2 + 1) : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        have h1 : ((16 * (2 * R_cone ^ 2 + 1) : ℕ) : ℝ) =
            16 * ((2 * R_cone ^ 2 + 1 : ℕ) : ℝ) := by push_cast; ring
        have h2 : 16 * ((2 * R_cone ^ 2 + 1 : ℕ) : ℝ) ≤
            1080 * ((2 * R_cone ^ 2 + 1 : ℕ) : ℝ) *
              Real.log (((m + 2 * d : ℕ) : ℝ) + 2) := by
          rw [hmn]; nlinarith [Nat.cast_nonneg (α := ℝ) (2 * R_cone ^ 2 + 1), hlog_ge1]
        linarith
      exact_mod_cast hR'
    exact generalGiantStep_treatProb_le_of_upper_delta hm_ge1 (by omega : 3 ≤ d)
      (by omega : d ≤ m) hRc1 a b c b0 ha hb hc hb0 hsumA hsumB
      humin le_rfl (fun i => (hA_b i).2) hu_b hu_c hscale hd_min hd_log
  · -- Now `0 < δ < δ_*`: geometric preconditions + Case B decay + Master Decomposition!
    push Not at hδ_up
    have hδ_40 : δ < 1 / (40 * R ^ 2) := lt_of_lt_of_le hδ_up (min_le_left _ _)
    have hδ_sq : δ < 1 / (4 * R ^ 2 * Real.sqrt (d : ℝ)) :=
      lt_of_lt_of_le hδ_up (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_nd : δ < (1 / (200 * R ^ 2)) * Real.sqrt ((d : ℝ) / (n : ℝ)) :=
      lt_of_lt_of_le hδ_up (le_trans (min_le_right _ _) (min_le_right _ _))
    have hcmax_b0 : c_max ≤ b0 := by
      dsimp only [c_max]; rw [hb0_eq]
      have h1 : R / (d : ℝ) ≤ 1 - δ := by
        have hR_le_d : R ≤ (d : ℝ) / 10 := by
          have hR8_ge_R : R ≤ R ^ 8 := by
            have h1 : 1 ≤ R ^ 7 := one_le_pow₀ hR
            have h2 : R ^ 8 = R * R ^ 7 := by ring
            nlinarith only [h1, h2, hR]
          linarith only [hR8_ge_R, hd_big_R8]
        have h2 : R / (d : ℝ) ≤ 1 / 10 := by rw [div_le_iff₀ hd_pos]; linarith
        have h3 : δ < 1 / 40 := lt_of_lt_of_le hδ_40
          (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith))
        linarith
      have := mul_le_mul_of_nonneg_right h1 hM_pos.le
      have hrew : R / (d : ℝ) * M = R * M / (d : ℝ) := by ring
      linarith
    have hac : a_max ≤ c_min := by
      dsimp only [a_max, c_min]
      rw [div_le_div_iff₀ hm_pos (mul_pos hR_pos hd_pos)]
      have hR4_ge_R2 : R ^ 2 ≤ R ^ 4 := by
        have h : R ^ 4 = R ^ 2 * R ^ 2 := by ring
        nlinarith only [h, hR2_ge1]
      have h1 : R ^ 2 * (d : ℝ) ≤ (m : ℝ) := by nlinarith only [hR4_ge_R2, hm_ge98, hd_pos]
      nlinarith only [h1, hM_pos]
    have hbc : b_max ≤ c_min := by
      dsimp only [b_max, c_min]; rw [hSB_eq]
      rw [div_le_div_iff₀ hd1_pos (mul_pos hR_pos hd_pos)]
      have h1 : R ^ 2 * δ * (d : ℝ) ≤ (d : ℝ) - 1 := by
        have h2 : R ^ 2 * δ < 1 / 40 := by
          have := mul_lt_mul_of_pos_left hδ_40 (by positivity : 0 < R ^ 2)
          have hrew : R ^ 2 * (1 / (40 * R ^ 2)) = 1 / 40 := by field_simp [hR_pos.ne']
          linarith
        have hd_ge1000_R : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
        nlinarith only [h2, hd_ge1000_R]
      nlinarith only [h1, hM_pos, hR_pos]
    -- Bound `gMax ≤ m + d` and `caseB_bound ≤ 1 / (16 * n^2)`
    have hSB_amin : SB / a_min = R * δ * (m : ℝ) := by
      dsimp only [a_min]; rw [hSB_eq]; field_simp [hM_pos.ne', hR_pos.ne', hm_pos.ne']
    have hSB_cmin : SB / c_min = R * δ * (d : ℝ) := by
      dsimp only [c_min]; rw [hSB_eq]; field_simp [hM_pos.ne', hR_pos.ne', hd_pos.ne']
    have hcmin_bmax : c_min / b_max = ((d : ℝ) - 1) / (R ^ 2 * δ * (d : ℝ)) := by
      dsimp only [c_min, b_max]; rw [hSB_eq]
      field_simp [hM_pos.ne', hR_pos.ne', hd_pos.ne', hd1_pos.ne', hδ0.ne']
    have hg_le : Nat.ceil (SB / a_min) + Nat.ceil (SB / c_min) - 1 ≤ m + d := by
      rw [hSB_amin, hSB_cmin]
      have hRδ : R * δ ≤ 1 / 40 := by
        have := mul_lt_mul_of_pos_left hδ_40 hR_pos
        have hrew : R * (1 / (40 * R ^ 2)) = 1 / (40 * R) := by field_simp [hR_pos.ne']
        have hle : 1 / (40 * R) ≤ 1 / 40 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        linarith
      have h1 : Nat.ceil (R * δ * (m : ℝ)) ≤ m := Nat.ceil_le.mpr (by nlinarith only [hRδ, hm_pos])
      have h2 : Nat.ceil (R * δ * (d : ℝ)) ≤ d := Nat.ceil_le.mpr (by nlinarith only [hRδ, hd_pos])
      omega
    have hmaster := generalGiantStep_treatProb_le_two_caseA_plus_caseB hm_ge1 (by omega : 3 ≤ d)
      ha hb hc hb0 hsumA hsumB hamin hbmax hcmin (fun i => (hA_b i).1) (fun j => (hB_b j).2)
      (fun k => (hC_b k).1) hg_le
    have hcaseB_le : (if SB ≤ c_min then (0 : ℝ) else
        2 * (Real.exp 1 * (1 + ((Nat.ceil (SB / a_min) + Nat.ceil (SB / c_min) - 1 : ℕ) : ℝ) /
          ((Nat.floor (c_min / b_max) + 1 : ℕ) : ℝ)) *
          (((d : ℝ) - 1) / ((m + 2 * d - 1 : ℕ) : ℝ))) ^ (Nat.floor (c_min / b_max) + 1)) ≤
        1 / (16 * (n : ℝ) ^ 2) := by
      split_ifs with hle
      · positivity
      · push Not at hle
        rw [hSB_amin, hSB_cmin, hcmin_bmax]
        have hδ_gt : 1 / (R * (d : ℝ)) < δ := by
          dsimp only [c_min] at hle; rw [hSB_eq] at hle
          have h1 : M / (R * (d : ℝ)) = (1 / (R * (d : ℝ))) * M := by ring
          rw [h1] at hle; exact lt_of_mul_lt_mul_right hle hM_pos.le
        have hlog20 : 20 * Real.log (((m + 2 * d : ℕ) : ℝ) + 2) ≤ Real.sqrt (d : ℝ) := by
          nlinarith only [hlog_sq_d, hlog_ge1, hR4_ge1]
        have hd_dec := general_caseB_decay (by omega : 80 ≤ d) hR hm_ge98 hδ_gt hδ_sq.le hlog20
        rwa [hmn] at hd_dec
    -- Compute `L_up = ⌊b_max / a_min⌋₊` and verify `ρ < 1 / 2` for End-Spill
    have hbmax_amin : b_max / a_min = R ^ 2 * δ * (m : ℝ) / ((d : ℝ) - 1) := by
      dsimp only [b_max, a_min]; rw [hSB_eq]
      field_simp [hM_pos.ne', hR_pos.ne', hm_pos.ne', hd1_pos.ne']
    let L_up : ℕ := Nat.floor (b_max / a_min)
    have hLup_le_real : (L_up : ℝ) ≤ R ^ 2 * δ * (m : ℝ) / ((d : ℝ) - 1) := by
      rw [← hbmax_amin]; exact Nat.floor_le (by positivity)
    let r : ℝ := (d : ℝ) - 1
    let N : ℝ := ((m + 2 * d - 1 : ℕ) : ℝ)
    let ρ : ℝ := Real.exp 1 * ((L_up : ℝ) + 2) * (r / N)
    have hN_ge_half_n : (n : ℝ) / 2 ≤ N := by
      dsimp only [N]; rw [hmn]
      have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]; exact_mod_cast (by omega : 1000 ≤ m + 2 * d)
      have h1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      linarith
    have hN_pos : 0 < N := by linarith
    have hr_pos : 0 < r := hd1_pos
    have hρ_le_half : ρ ≤ 1 / 2 := by
      have h1 : ((L_up : ℝ) + 2) * r ≤ R ^ 2 * δ * (m : ℝ) + 2 * r := by
        have := mul_le_mul_of_nonneg_right hLup_le_real hr_pos.le
        have hrew : R ^ 2 * δ * (m : ℝ) / ((d : ℝ) - 1) * r = R ^ 2 * δ * (m : ℝ) := by
          dsimp only [r]; field_simp [hd1_pos.ne']
        linarith
      have h2 : R ^ 2 * δ ≤ 1 / 40 := by
        have := mul_lt_mul_of_pos_left hδ_40 (by positivity : 0 < R ^ 2)
        have hrew : R ^ 2 * (1 / (40 * R ^ 2)) = 1 / 40 := by field_simp [hR_pos.ne']
        linarith
      have hm_le_N : (m : ℝ) ≤ N := by
        dsimp only [N]; exact_mod_cast (by omega : m ≤ m + 2 * d - 1)
      have hr_le_N : r ≤ N / 98 := by
        have : 98 * d ≤ m + 2 * d - 1 := by omega
        have hR' : 98 * (d : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast this
        dsimp only [r]; linarith
      have h3 : ((L_up : ℝ) + 2) * (r / N) ≤ 1 / 40 + 2 / 98 := by
        rw [mul_div_assoc', div_le_iff₀ hN_pos]
        nlinarith only [h1, h2, hm_le_N, hr_le_N, hm_pos, hr_pos, hN_pos]
      have he_le : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      dsimp only [ρ]; nlinarith only [h3, he_le, Real.exp_pos 1]
    have hspill := generalGiantStep_caseA_pos_spill_prob_le hm_ge1 (by omega : 3 ≤ d)
      ha hb hc hb0 hsumA hsumB hamin hbmax (fun i => (hA_b i).1) (fun j => (hB_b j).2)
      (fun k => (hC_b k).2) hcmax_b0 (lt_of_le_of_lt hρ_le_half (by norm_num))
    -- Helper: closure `2 * (1 - Saved + Spill) / (m + d) + 1 / (16 n^2) ≤ 2 / (n - 1)`
    -- holds whenever `Spill + (d - 1) / (m + d) + 1 / (16 n) ≤ Saved`!
    have hclose_from_gap : ∀ (Saved Spill : ℝ),
        ((Finset.univ.filter fun π : RootedPerm m d (by omega) =>
          s.IsSimpleWalk π.val ∧ IsCaseAPos_w hm_ge1 (by omega) ha hb hc hb0 hsumA hsumB π ∧
          m - countA π.val ((cLast (by omega) π.val).val + 1) = 0).card : ℝ) /
          (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
          (1 / ((m + d : ℕ) : ℝ)) * (1 - Saved) →
        ((Finset.univ.filter fun π : RootedPerm m d (by omega) =>
          s.IsSimpleWalk π.val ∧ IsCaseAPos_w hm_ge1 (by omega) ha hb hc hb0 hsumA hsumB π ∧
          1 ≤ m - countA π.val ((cLast (by omega) π.val).val + 1)).card : ℝ) /
          (Nat.factorial (m + 2 * d - 1) : ℝ) ≤
          (1 / ((m + d : ℕ) : ℝ)) * Spill →
        Spill + ((d : ℝ) - 1) / ((n : ℝ) - 1) + 1 / (32 * (n : ℝ)) ≤ Saved →
        s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
      intro Saved Spill hS0 hS1 hgap
      have hmd_pos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d)
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]; exact_mod_cast (by omega : 2 ≤ m + 2 * d)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn_ge2]
      have hmd_le_n : ((m + d : ℕ) : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]; exact_mod_cast (by omega : m + d ≤ m + 2 * d)
      have hB_in : 1 / (16 * (n : ℝ) ^ 2) ≤ 2 * (1 / ((m + d : ℕ) : ℝ)) * (1 / (32 * (n : ℝ))) := by
        have hrew : 2 * (1 / ((m + d : ℕ) : ℝ)) * (1 / (32 * (n : ℝ))) =
            1 / (16 * ((m + d : ℕ) : ℝ) * (n : ℝ)) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith only [hmd_le_n, hn_pos])
      have htot : s.treatProb ≤
          2 * (1 / ((m + d : ℕ) : ℝ)) * (1 - Saved + Spill + 1 / (32 * (n : ℝ))) := by
        have h1 : s.treatProb ≤ 2 * ((1 / ((m + d : ℕ) : ℝ)) * (1 - Saved)) +
            2 * ((1 / ((m + d : ℕ) : ℝ)) * Spill) + 1 / (16 * (n : ℝ) ^ 2) := by
          linarith only [hmaster, hS0, hS1, hcaseB_le]
        linarith only [h1, hB_in]
      have h1sub : 1 - Saved + Spill + 1 / (32 * (n : ℝ)) ≤
          ((m + d : ℕ) : ℝ) / ((n : ℝ) - 1) := by
        have hmd_eq : ((m + d : ℕ) : ℝ) = ((n : ℝ) - 1) - ((d : ℝ) - 1) := by
          have hmnR : (m : ℝ) + 2 * (d : ℝ) = (n : ℝ) := by exact_mod_cast hmn
          push_cast; linarith only [hmnR]
        rw [hmd_eq, sub_div, div_self hn1_pos.ne']
        linarith only [hgap]
      have hmul := mul_le_mul_of_nonneg_left h1sub (by positivity : 0 ≤ 2 * (1 / ((m + d : ℕ) : ℝ)))
      have hrew2 : 2 * (1 / ((m + d : ℕ) : ℝ)) * (((m + d : ℕ) : ℝ) / ((n : ℝ) - 1)) =
          2 / ((n : ℝ) - 1) := by field_simp [hmd_pos.ne', hn1_pos.ne']
      linarith only [htot, hmul, hrew2]
    -- Split `0 < δ < δ_*` at `δ_mid := 4 * R^2 * (d / m)`
    by_cases hδ_small : δ ≤ 4 * R ^ 2 * ((d : ℝ) / (m : ℝ))
    · -- **Regime I (Small-`δ` + Transition Band)**: Unified Involution Lemma C!
      have h2d : 2 * (d - 1) ≤ m + d + 1 := by omega
      have hsmall := generalGiantStep_caseA_pos_s0_small_prob_le hm_ge1 (by omega : 3 ≤ d) h2d
        ha hb hc hb0 hsumA hsumB (fun i => (hA_b i).2) (fun j => (hB_b j).2)
        (fun k => (hC_b k).1) hac hbc
      refine hclose_from_gap _ _ hsmall hspill ?_
      -- `L_up ≤ 6 * R^4`, so `Spill ≤ 500 * R^12 * (d / n)`
      have hLup_bd : (L_up : ℝ) ≤ 6 * R ^ 4 := by
        have h1 : R ^ 2 * δ * (m : ℝ) ≤ 4 * R ^ 4 * (d : ℝ) := by
          have hm1 := mul_le_mul_of_nonneg_left hδ_small (by positivity : 0 ≤ R ^ 2 * (m : ℝ))
          have hrew : R ^ 2 * (m : ℝ) * (4 * R ^ 2 * ((d : ℝ) / (m : ℝ))) =
              4 * R ^ 4 * (d : ℝ) := by field_simp [hm_pos.ne']
          have hrew2 : R ^ 2 * (m : ℝ) * δ = R ^ 2 * δ * (m : ℝ) := by ring
          linarith only [hm1, hrew, hrew2]
        have h2 : 4 * R ^ 4 * (d : ℝ) / ((d : ℝ) - 1) ≤ 6 * R ^ 4 := by
          rw [div_le_iff₀ hd1_pos]
          have hd1000 : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
          nlinarith only [hd1000, hR4_ge1]
        exact le_trans hLup_le_real (le_trans (div_le_div_of_nonneg_right h1 hd1_pos.le) h2)
      have hSpill_bd : ((L_up : ℝ) * ((L_up : ℝ) + 3) / 2) * (r / N) +
          ((L_up : ℝ) + 1) * ρ ^ 2 / (1 - ρ) ≤ 500 * R ^ 8 * (r / N) := by
        have hlow : ((L_up : ℝ) * ((L_up : ℝ) + 3) / 2) * (r / N) ≤ 30 * R ^ 8 * (r / N) := by
          have : (L_up : ℝ) * ((L_up : ℝ) + 3) / 2 ≤ 30 * R ^ 8 := by
            have hnn : (0 : ℝ) ≤ (L_up : ℝ) := Nat.cast_nonneg _
            have hR8eq : R ^ 8 = (R ^ 4) ^ 2 := by ring
            nlinarith only [hLup_bd, hR4_ge1, hnn, hR8eq]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hhigh : ((L_up : ℝ) + 1) * ρ ^ 2 / (1 - ρ) ≤ 470 * R ^ 8 * (r / N) := by
          have h1ρ : (1 / 2 : ℝ) ≤ 1 - ρ := by linarith
          have he_le : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          have hρ_bd : ρ ≤ 24 * R ^ 4 * (r / N) := by
            dsimp only [ρ]
            have : Real.exp 1 * ((L_up : ℝ) + 2) ≤ 24 * R ^ 4 := by
              nlinarith only [hLup_bd, hR4_ge1, he_le, Real.exp_pos 1]
            exact mul_le_mul_of_nonneg_right this (by positivity)
          have hρ_le_half' : ρ ≤ 1 / 2 := hρ_le_half
          have hdiv : ((L_up : ℝ) + 1) * ρ ^ 2 / (1 - ρ) ≤ 2 * ((L_up : ℝ) + 1) * ρ ^ 2 := by
            rw [div_le_iff₀ (by linarith only [h1ρ])]
            have hnn : 0 ≤ ((L_up : ℝ) + 1) * ρ ^ 2 := by positivity
            nlinarith only [h1ρ, hnn]
          have hstep : 2 * ((L_up : ℝ) + 1) * ρ ^ 2 ≤ ((L_up : ℝ) + 1) * ρ := by
            have hnn : 0 ≤ ((L_up : ℝ) + 1) * ρ := by dsimp only [ρ]; positivity
            have hrew : 2 * ((L_up : ℝ) + 1) * ρ ^ 2 = (2 * ρ) * (((L_up : ℝ) + 1) * ρ) := by ring
            nlinarith only [hρ_le_half', hnn, hrew]
          have hstep2 : ((L_up : ℝ) + 1) * ρ ≤ (7 * R ^ 4) * (24 * R ^ 4 * (r / N)) := by
            have hL1 : (L_up : ℝ) + 1 ≤ 7 * R ^ 4 := by nlinarith only [hLup_bd, hR4_ge1]
            exact mul_le_mul hL1 hρ_bd (by dsimp only [ρ]; positivity) (by positivity)
          have hR8eq : R ^ 8 = R ^ 4 * R ^ 4 := by ring
          nlinarith only [hdiv, hstep, hstep2, div_nonneg hr_pos.le hN_pos.le, hR8_ge1, hR8eq]
        linarith
      -- Lower bound `Saved_small`
      have hd_ge1000_R : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
      have hm_ge98_R : 98 * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_98d
      have hH1_ge : (d : ℝ) / 2 ≤
          ((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1) := by
        have hden : (0 : ℝ) < (m : ℝ) + (d : ℝ) - 1 := by linarith only [hm_pos, hd_ge1000_R]
        have hfrac : (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1) ≤ (d : ℝ) / 4 := by
          rw [div_le_iff₀ hden]; nlinarith only [hm_ge98_R, hd_ge1000_R]
        linarith only [hfrac, hd_ge1000_R]
      have hrN_ge : ((d : ℝ) - 1) / ((n : ℝ) - 1) = r / N := by
        dsimp only [r, N]; rw [hmn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h32n : 1 / (32 * (n : ℝ)) ≤ r / N := by
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
          dsimp only [n]; exact_mod_cast (by omega : 2 ≤ m + 2 * d)
        rw [← hrN_ge, div_le_div_iff₀ (by positivity) (by linarith only [hn_ge2])]
        nlinarith only [hd_ge1000_R, hn_ge2]
      have hLHS_le : ((L_up : ℝ) * ((L_up : ℝ) + 3) / 2) * (r / N) +
          ((L_up : ℝ) + 1) * ρ ^ 2 / (1 - ρ) + ((d : ℝ) - 1) / ((n : ℝ) - 1) +
          1 / (32 * (n : ℝ)) ≤ 502 * R ^ 8 * (r / N) := by
        rw [hrN_ge]
        nlinarith only [hSpill_bd, h32n, div_nonneg hr_pos.le hN_pos.le, hR8_ge1]
      have hd_big : 4 * 10 ^ 5 * R ^ 8 ≤ (d : ℝ) := hd_big_R8
      by_cases hdr : (d : ℝ) * (r / N) ≤ 1
      · have hcoef_ge : (1 / 36 : ℝ) * (r / N) ≤
            (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hdr]))
            (by positivity)
        have hSav_ge : (1 / 72 : ℝ) * (d : ℝ) * (r / N) ≤
            (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N) *
              (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)) := by
          have hm1 := mul_le_mul hcoef_ge hH1_ge (by positivity) (by positivity)
          linarith only [hm1]
        nlinarith only [hLHS_le, hSav_ge, hd_big, div_nonneg hr_pos.le hN_pos.le]
      · push Not at hdr
        have hcoef_ge : (1 / (36 * (d : ℝ) * (r / N))) * (r / N) ≤
            (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hdr]))
            (by positivity)
        have hSav_ge : (1 / 72 : ℝ) ≤
            (1 / (4 + 32 * (d : ℝ) * (r / N))) * (r / N) *
              (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) / ((m : ℝ) + (d : ℝ) - 1)) := by
          have hm1 := mul_le_mul hcoef_ge hH1_ge (by positivity) (by positivity)
          have hrew : (1 / (36 * (d : ℝ) * (r / N))) * (r / N) * ((d : ℝ) / 2) = 1 / 72 := by
            have hrN_pos : 0 < r / N := div_pos hr_pos hN_pos
            field_simp [hd_pos.ne', hrN_pos.ne']; ring
          linarith only [hm1, hrew]
        have hrN_tiny : 502 * R ^ 8 * (r / N) ≤ 1 / 72 := by
          have h1 : 10 ^ 5 * R ^ 8 * r ≤ 2 * N := by
            dsimp only [r]
            have hhigh' : 10 ^ 5 * R ^ 8 * (d : ℝ) ≤ (n : ℝ) := by rwa [hmn] at hhigh_d
            nlinarith only [hN_ge_half_n, hhigh', hR8_ge1]
          have h2 : R ^ 8 * (r / N) ≤ 2 / 10 ^ 5 := by
            rw [mul_div_assoc', div_le_iff₀ hN_pos]; linarith only [h1]
          linarith only [h2]
        linarith only [hLHS_le, hSav_ge, hrN_tiny]
    · -- **Regime II (Intermediate-`δ`, `L_lo ≥ 4`)**: `4 * R^2 * (d / m) < δ < δ_*`
      push Not at hδ_small
      have hbmin_amax : b_min / a_max = δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1)) := by
        dsimp only [b_min, a_max]; rw [hSB_eq]
        field_simp [hM_pos.ne', hR_pos.ne', hm_pos.ne', hd1_pos.ne']
      let L_lo : ℕ := Nat.floor (b_min / a_max)
      have hLlo_ge4 : 4 ≤ L_lo := by
        refine Nat.le_floor ?_
        rw [hbmin_amax, le_div_iff₀ (by positivity)]
        have hm1 := mul_lt_mul_of_pos_left hδ_small hm_pos
        have hrew : (m : ℝ) * (4 * R ^ 2 * ((d : ℝ) / (m : ℝ))) = 4 * R ^ 2 * (d : ℝ) := by
          field_simp [hm_pos.ne']
        push_cast
        nlinarith only [hm1, hrew, hR2_ge1]
      have hLlo_le_m : L_lo ≤ m := by
        have hle : (L_lo : ℝ) ≤ (m : ℝ) := by
          have h1 : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
          rw [hbmin_amax] at h1
          have hd1000 : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
          have h2 : δ / (R ^ 2 * ((d : ℝ) - 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith only [hδ1, hR2_ge1, hd1000]
          have hrew : δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1)) =
              (δ / (R ^ 2 * ((d : ℝ) - 1))) * (m : ℝ) := by ring
          nlinarith only [h1, h2, hrew, hm_pos]
        exact_mod_cast hle
      have hLlo_b : (L_lo : ℝ) * a_max ≤ b_min := by
        have h1 : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
        rwa [le_div_iff₀ (by dsimp only [a_max]; positivity)] at h1
      have hLlo_c : (L_lo : ℝ) * a_max ≤ c_min := by
        have hbm_le_bm : b_min ≤ b_max := by
          dsimp only [b_min, b_max]
          rw [div_le_div_iff₀ (mul_pos hR_pos hd1_pos) hd1_pos]
          have hrew : R * SB * (R * ((d : ℝ) - 1)) = R ^ 2 * (SB * ((d : ℝ) - 1)) := by ring
          have hpos : 0 < SB * ((d : ℝ) - 1) := mul_pos hSB_pos hd1_pos
          nlinarith only [hR2_ge1, hpos, hrew]
        linarith
      have hLge1 := generalGiantStep_caseA_pos_s0_L_ge_1_prob_le hm_ge1 (by omega : 3 ≤ d)
        ha hb hc hb0 hsumA hsumB (fun i => (hA_b i).2) (fun j => (hB_b j).1)
        (fun k => (hC_b k).1) (by omega : 1 ≤ L_lo) hLlo_le_m hLlo_c hLlo_b
      refine hclose_from_gap _ _ hLge1 hspill ?_
      -- Compare `Spill(L_up) + (d-1)/(n-1) + 1/(32 n)` vs `Saved(L_lo)`!
      have hLup_vs_Llo : (L_up : ℝ) ≤ 2 * R ^ 4 * (L_lo : ℝ) := by
        have h1 : (b_min / a_max) / 2 ≤ (L_lo : ℝ) := by
          have hlt := Nat.lt_floor_add_one (b_min / a_max)
          have h4 : (4 : ℝ) ≤ (L_lo : ℝ) := by exact_mod_cast hLlo_ge4
          linarith
        have h2 : b_max / a_min = R ^ 4 * (b_min / a_max) := by
          rw [hbmax_amin, hbmin_amax]; field_simp [hR_pos.ne', hd1_pos.ne']
        have h3 : (L_up : ℝ) ≤ b_max / a_min := Nat.floor_le (by positivity)
        nlinarith only [h1, h2, h3, hR4_ge1]
      have hLup_sqrt : (L_up : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt ((n : ℝ) / (d : ℝ)) := by
        have h1 : R ^ 2 * δ * (m : ℝ) / ((d : ℝ) - 1) ≤
            (1 / 100 : ℝ) * Real.sqrt ((n : ℝ) / (d : ℝ)) := by
          have h2 := mul_lt_mul_of_pos_left hδ_nd (by positivity : 0 < R ^ 2 * (m : ℝ))
          have hrew : R ^ 2 * (m : ℝ) * ((1 / (200 * R ^ 2)) * Real.sqrt ((d : ℝ) / (n : ℝ))) =
              (1 / 200 : ℝ) * (m : ℝ) * Real.sqrt ((d : ℝ) / (n : ℝ)) := by
            field_simp [hR_pos.ne']
          rw [hrew] at h2
          rw [div_le_iff₀ hd1_pos]
          have hmn_le : (m : ℝ) ≤ (n : ℝ) := by
            dsimp only [n]; exact_mod_cast (by omega : m ≤ m + 2 * d)
          have hd1_ge : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by
            have : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
            linarith
          have hsq_id : (n : ℝ) * Real.sqrt ((d : ℝ) / (n : ℝ)) =
              (d : ℝ) * Real.sqrt ((n : ℝ) / (d : ℝ)) := by
            rw [Real.sqrt_div hd_pos.le, Real.sqrt_div hn_pos.le]
            have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
            have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            field_simp [hsd.ne', hsn.ne']
            rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hd_pos.le]
          nlinarith only [h2, hmn_le, hd1_ge, hsq_id,
            Real.sqrt_nonneg ((d : ℝ) / (n : ℝ)), Real.sqrt_nonneg ((n : ℝ) / (d : ℝ))]
        linarith
      -- Now bound `c₁ ≥ 1 / 2`, `H_all` factor `≥ d / 2`, and `Spill ≤ 1 / 200 * min 1 B`
      let c₁ : ℝ := (1 - r / N) / (1 + r * (L_lo : ℝ) / N)
      let B_lo : ℝ := (d : ℝ) * r * (L_lo : ℝ) / N
      have hc1_ge : (1 / 2 : ℝ) ≤ c₁ := by
        dsimp only [c₁]
        have hrN : r / N ≤ 1 / 98 := by
          have : 98 * d ≤ m + 2 * d - 1 := by omega
          have hR' : 98 * (d : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast this
          rw [div_le_iff₀ hN_pos]; dsimp only [r]; linarith only [hR']
        have hrLN : r * (L_lo : ℝ) / N ≤ 1 / 40 := by
          have h1 : r * (L_lo : ℝ) ≤ δ * (m : ℝ) := by
            have hfl : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
            rw [hbmin_amax] at hfl
            have hm1 := mul_le_mul_of_nonneg_left hfl hr_pos.le
            have hrew : r * (δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1))) = δ * (m : ℝ) / R ^ 2 := by
              dsimp only [r]; field_simp [hd1_pos.ne']
            have hdiv1 : δ * (m : ℝ) / R ^ 2 ≤ δ * (m : ℝ) :=
              div_le_self (by positivity) hR2_ge1
            linarith
          have hm_le_N : (m : ℝ) ≤ N := by
            dsimp only [N]; exact_mod_cast (by omega : m ≤ m + 2 * d - 1)
          have hδ40 : δ ≤ 1 / 40 := by
            have := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 40)
              (by nlinarith only [hR2_ge1] : (40 : ℝ) ≤ 40 * R ^ 2)
            linarith
          rw [div_le_iff₀ hN_pos]; nlinarith only [h1, hm_le_N, hδ40, hm_pos]
        rw [le_div_iff₀ (by positivity)]; linarith
      have hH_ge : (d : ℝ) / 2 ≤ ((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) /
          (2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ))) := by
        have hLlo_le_m4 : (L_lo : ℝ) ≤ (m : ℝ) / 4 := by
          have h1 : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
          rw [hbmin_amax] at h1
          have h2 : δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1)) ≤ (m : ℝ) / 4 := by
            have hd1000 : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
            have h4 : (4 : ℝ) ≤ R ^ 2 * ((d : ℝ) - 1) := by nlinarith only [hR2_ge1, hd1000]
            rw [div_le_iff₀ (by positivity)]; nlinarith only [hδ1, h4, hm_pos]
          linarith
        have hden_ge : (m : ℝ) / 2 ≤ (m : ℝ) + (d : ℝ) - (L_lo : ℝ) := by linarith
        have hden_pos : 0 < 2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ)) := by linarith
        have hnum_le : (d : ℝ) * ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) ≤
            (d : ℝ) / 4 * (2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ))) := by
          have hL1 : ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) ≤ (m : ℝ) / 4 := by
            have h1 : r * (L_lo : ℝ) ≤ δ * (m : ℝ) := by
              have hfl : (L_lo : ℝ) ≤ b_min / a_max := Nat.floor_le (by positivity)
              rw [hbmin_amax] at hfl
              have hm1 := mul_le_mul_of_nonneg_left hfl hr_pos.le
              have hrew : r * (δ * (m : ℝ) / (R ^ 2 * ((d : ℝ) - 1))) = δ * (m : ℝ) / R ^ 2 := by
                dsimp only [r]; field_simp [hd1_pos.ne']
              have hdiv1 : δ * (m : ℝ) / R ^ 2 ≤ δ * (m : ℝ) :=
                div_le_self (by positivity) hR2_ge1
              linarith
            have hδ40 : δ ≤ 1 / 40 := by
              have := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 40)
                (by nlinarith only [hR2_ge1] : (40 : ℝ) ≤ 40 * R ^ 2)
              linarith only [this, hδ_40]
            have hm_ge98_R : 98 * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_98d
            dsimp only [r] at h1; nlinarith only [h1, hδ40, hm_ge98_R, hd_pos, hm_pos]
          nlinarith only [hL1, hden_ge, hd_pos]
        have hfrac : (d : ℝ) * ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) /
            (2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ))) ≤ (d : ℝ) / 4 := by
          rw [div_le_iff₀ hden_pos]; exact hnum_le
        have hd_ge1000_R : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
        linarith
      have hSav_ge : (1 / 8 : ℝ) * (B_lo / (1 / 2 + B_lo)) ≤
          (c₁ ^ 2 / (c₁ + B_lo)) * (r * (L_lo : ℝ) / N) *
            (((d : ℝ) - 1) - (d : ℝ) * ((d : ℝ) - 1) * ((L_lo : ℝ) + 1) /
              (2 * ((m : ℝ) + (d : ℝ) - (L_lo : ℝ)))) := by
        have hB_pos : 0 < B_lo := by dsimp only [B_lo]; positivity
        have hc_mono : (1 / 2 : ℝ) ^ 2 / (1 / 2 + B_lo) ≤ c₁ ^ 2 / (c₁ + B_lo) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have hdiff : c₁ ^ 2 * (1 / 2 + B_lo) - (1 / 2 : ℝ) ^ 2 * (c₁ + B_lo) =
              (c₁ - 1 / 2) * (c₁ / 2 + (c₁ + 1 / 2) * B_lo) := by ring
          have hnn : 0 ≤ (c₁ - 1 / 2) * (c₁ / 2 + (c₁ + 1 / 2) * B_lo) :=
            mul_nonneg (by linarith) (by positivity)
          linarith
        have hmul := mul_le_mul
          (mul_le_mul_of_nonneg_right hc_mono (by positivity : 0 ≤ r * (L_lo : ℝ) / N)) hH_ge
          (by positivity) (by positivity)
        have hrew : (1 / 2 : ℝ) ^ 2 / (1 / 2 + B_lo) * (r * (L_lo : ℝ) / N) * ((d : ℝ) / 2) =
            (1 / 8 : ℝ) * (B_lo / (1 / 2 + B_lo)) := by dsimp only [B_lo]; ring
        linarith
      -- Bound `Spill + (d-1)/(n-1) + 1/(32 n)` in both `B_lo ≥ 1` and `B_lo < 1`
      have hLup_ge4 : (4 : ℝ) ≤ (L_up : ℝ) := by
        have h1 : (4 : ℝ) ≤ (L_lo : ℝ) := by exact_mod_cast hLlo_ge4
        have h2 : L_lo ≤ L_up := Nat.floor_mono (by
          rw [hbmin_amax, hbmax_amin]
          rw [div_le_div_iff₀ (by positivity) hd1_pos]
          have hrew : R ^ 2 * δ * (m : ℝ) * (R ^ 2 * ((d : ℝ) - 1)) =
              R ^ 4 * (δ * (m : ℝ) * ((d : ℝ) - 1)) := by ring
          have hpos : 0 < δ * (m : ℝ) * ((d : ℝ) - 1) := mul_pos (mul_pos hδ0 hm_pos) hd1_pos
          nlinarith only [hR4_ge1, hpos, hrew])
        have h2_R : (L_lo : ℝ) ≤ (L_up : ℝ) := by exact_mod_cast h2
        linarith
      have hSpill_le : ((L_up : ℝ) * ((L_up : ℝ) + 3) / 2) * (r / N) +
          ((L_up : ℝ) + 1) * ρ ^ 2 / (1 - ρ) ≤ 50 * (L_up : ℝ) ^ 2 * (r / N) := by
        have hlow : ((L_up : ℝ) * ((L_up : ℝ) + 3) / 2) * (r / N) ≤ (L_up : ℝ) ^ 2 * (r / N) := by
          have : (L_up : ℝ) * ((L_up : ℝ) + 3) / 2 ≤ (L_up : ℝ) ^ 2 := by nlinarith only [hLup_ge4]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hhigh : ((L_up : ℝ) + 1) * ρ ^ 2 / (1 - ρ) ≤ 49 * (L_up : ℝ) ^ 2 * (r / N) := by
          have h1ρ : (1 / 2 : ℝ) ≤ 1 - ρ := by linarith
          have he_le : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          have hdiv : ((L_up : ℝ) + 1) * ρ ^ 2 / (1 - ρ) ≤ 2 * ((L_up : ℝ) + 1) * ρ ^ 2 := by
            rw [div_le_iff₀ (by linarith only [h1ρ])]
            have hnn : 0 ≤ ((L_up : ℝ) + 1) * ρ ^ 2 := by positivity
            nlinarith only [h1ρ, hnn]
          have hstep : 2 * ((L_up : ℝ) + 1) * ρ ^ 2 ≤ ((L_up : ℝ) + 1) * ρ := by
            have hnn : 0 ≤ ((L_up : ℝ) + 1) * ρ := by dsimp only [ρ]; positivity
            have hrew : 2 * ((L_up : ℝ) + 1) * ρ ^ 2 = (2 * ρ) * (((L_up : ℝ) + 1) * ρ) := by ring
            nlinarith only [hρ_le_half, hnn, hrew]
          have hρ_le : ρ ≤ 5 * (L_up : ℝ) * (r / N) := by
            dsimp only [ρ]
            have : Real.exp 1 * ((L_up : ℝ) + 2) ≤ 5 * (L_up : ℝ) := by
              nlinarith only [hLup_ge4, he_le, Real.exp_pos 1]
            exact mul_le_mul_of_nonneg_right this (by positivity)
          have hL1 : (L_up : ℝ) + 1 ≤ 2 * (L_up : ℝ) := by linarith only [hLup_ge4]
          have hprod := mul_le_mul hL1 hρ_le (by dsimp only [ρ]; positivity) (by positivity)
          nlinarith only [hdiv, hstep, hprod, div_nonneg hr_pos.le hN_pos.le]
        linarith
      have hrN_eq : ((d : ℝ) - 1) / ((n : ℝ) - 1) = r / N := by
        dsimp only [r, N]; rw [hmn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h32n : 1 / (32 * (n : ℝ)) ≤ r / N := by
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
          dsimp only [n]; exact_mod_cast (by omega : 2 ≤ m + 2 * d)
        rw [← hrN_eq, div_le_div_iff₀ (by positivity) (by linarith only [hn_ge2])]
        have hd1000 : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_1000
        nlinarith only [hd1000, hn_ge2]
      have hLHS_le : ((L_up : ℝ) * ((L_up : ℝ) + 3) / 2) * (r / N) +
          ((L_up : ℝ) + 1) * ρ ^ 2 / (1 - ρ) + ((d : ℝ) - 1) / ((n : ℝ) - 1) +
          1 / (32 * (n : ℝ)) ≤ 52 * (L_up : ℝ) ^ 2 * (r / N) := by
        rw [hrN_eq]
        have hL2 : (1 : ℝ) ≤ (L_up : ℝ) ^ 2 := by nlinarith only [hLup_ge4]
        nlinarith only [hSpill_le, h32n, div_nonneg hr_pos.le hN_pos.le, hL2]
      by_cases hB1 : 1 ≤ B_lo
      · have hSav_c : (1 / 12 : ℝ) ≤ (1 / 8 : ℝ) * (B_lo / (1 / 2 + B_lo)) := by
          have : (2 / 3 : ℝ) ≤ B_lo / (1 / 2 + B_lo) := by
            rw [le_div_iff₀ (by linarith)]; linarith
          linarith
        have hLup2_rN : 52 * (L_up : ℝ) ^ 2 * (r / N) ≤ 1 / 12 := by
          have hsq : (L_up : ℝ) ^ 2 ≤ (1 / 10000 : ℝ) * ((n : ℝ) / (d : ℝ)) := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg _) hLup_sqrt 2
            rwa [mul_pow, Real.sq_sqrt (div_nonneg hn_pos.le hd_pos.le),
              show (1 / 100 : ℝ) ^ 2 = 1 / 10000 by norm_num] at this
          have hrN_le : r / N ≤ 2 * (d : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ hN_pos hn_pos]; dsimp only [r]
            nlinarith only [hN_ge_half_n, hd_pos, hn_pos]
          have hprod := mul_le_mul hsq hrN_le (by positivity) (by positivity)
          have hrew : (1 / 10000 : ℝ) * ((n : ℝ) / (d : ℝ)) * (2 * (d : ℝ) / (n : ℝ)) =
              1 / 5000 := by
            field_simp [hn_pos.ne', hd_pos.ne']; ring
          linarith
        linarith
      · push Not at hB1
        have hSav_b : (1 / 12 : ℝ) * B_lo ≤ (1 / 8 : ℝ) * (B_lo / (1 / 2 + B_lo)) := by
          have h1 : (2 / 3 : ℝ) * B_lo ≤ B_lo / (1 / 2 + B_lo) := by
            rw [le_div_iff₀ (by dsimp only [B_lo]; positivity)]
            have hB_pos : 0 < B_lo := by dsimp only [B_lo]; positivity
            nlinarith only [hB_pos, hB1]
          linarith
        -- `52 * L_up^2 * (r / N) ≤ 52 * (2 * R^4 * L_lo) * ((1 / 20) √(n / d)) * (r / N)`
        -- `= 5.2 * R^4 * (√(n / d) / d) * B_lo`, with `√(n / d) / d ≤ 1 / (10^6 * R^4)`!
        have hsq_d3 : Real.sqrt ((n : ℝ) / (d : ℝ)) / (d : ℝ) ≤ 1 / (10 ^ 6 * R ^ 4) := by
          rw [div_le_iff₀ hd_pos]
          have hsq : (Real.sqrt ((n : ℝ) / (d : ℝ))) ^ 2 ≤
              ((1 / (10 ^ 6 * R ^ 4)) * (d : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (div_nonneg hn_pos.le hd_pos.le), mul_pow, div_pow, one_pow,
              div_le_iff₀ hd_pos]
            have hrew : 1 / (10 ^ 6 * R ^ 4) ^ 2 * (d : ℝ) ^ 2 * (d : ℝ) =
                (d : ℝ) ^ 3 / (10 ^ 12 * R ^ 8) := by ring
            rw [hrew, le_div_iff₀ (by positivity)]
            have h1 : (n : ℝ) * (10 ^ 12 * R ^ 8) ≤
                10 ^ 13 * R ^ 8 * (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2 := by
              have hsq1 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith only [hlog_ge1]
              have hA : (0 : ℝ) < 10 ^ 12 * R ^ 8 * (n : ℝ) := by positivity
              nlinarith only [hsq1, hA]
            have hpoly' : 10 ^ 13 * R ^ 8 * (n : ℝ) *
                (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (d : ℝ) ^ 3 := by
              rwa [hmn] at hpoly
            linarith only [h1, hpoly']
          have hrhs_nn : (0 : ℝ) ≤ 1 / (10 ^ 6 * R ^ 4) * (d : ℝ) := by positivity
          nlinarith only [hsq, Real.sqrt_nonneg ((n : ℝ) / (d : ℝ)), hrhs_nn]
        have h52 : 52 * (L_up : ℝ) ^ 2 * (r / N) ≤ (1 / 12 : ℝ) * B_lo := by
          have h1 : (L_up : ℝ) ^ 2 ≤
              (2 * R ^ 4 * (L_lo : ℝ)) * ((1 / 100 : ℝ) * Real.sqrt ((n : ℝ) / (d : ℝ))) := by
            rw [sq]; exact mul_le_mul hLup_vs_Llo hLup_sqrt (Nat.cast_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 52)) (by positivity : 0 ≤ r / N)
          have hrew : 52 * ((2 * R ^ 4 * (L_lo : ℝ)) *
              ((1 / 100 : ℝ) * Real.sqrt ((n : ℝ) / (d : ℝ)))) * (r / N) =
              (52 / 50 : ℝ) * R ^ 4 * (Real.sqrt ((n : ℝ) / (d : ℝ)) / (d : ℝ)) * B_lo := by
            dsimp only [B_lo]; field_simp [hd_pos.ne', hN_pos.ne']; norm_num
          rw [hrew] at h2
          have hcoef : (52 / 50 : ℝ) * R ^ 4 * (Real.sqrt ((n : ℝ) / (d : ℝ)) / (d : ℝ)) ≤
              1 / 12 := by
            have hm := mul_le_mul_of_nonneg_left hsq_d3 (by positivity : 0 ≤ (52 / 50 : ℝ) * R ^ 4)
            have hr2 : (52 / 50 : ℝ) * R ^ 4 * (1 / (10 ^ 6 * R ^ 4)) = 52 / (50 * 10 ^ 6) := by
              field_simp [hR_pos.ne']
            linarith
          have hB_nn : 0 ≤ B_lo := by dsimp only [B_lo]; positivity
          nlinarith
        linarith

/-! ### Part 3: Full Polynomial-Band Closure for Arbitrary Bounded-Spread Giant-Step Lists -/

/-- **Main Theorem (General-Weight Polynomial-Band Full-`δ` Closure)**:
For any fixed ray-spread `R ≥ 1`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, all `d : ℕ`
with `10 ^ 12 * R ^ 8 * n * (log (n + 2)) ^ 2 ≤ d ^ 3` and
`2 * d + ⌈4 √(n log n)⌉₊ ≤ n`, **ALL** positive ray weights `a : Fin (n - 2 * d) → ℝ`,
`b : Fin (d - 1) → ℝ`, `c : Fin d → ℝ` with ray-spread `≤ R`, and **EVERY** `b0 > 0` with
`b0 + ∑ b = ∑ c` (equivalently every `δ = (∑ b) / (∑ c) ∈ (0, 1)`):
`(generalGiantStepList ...).treatProb ≤ 2 / ((n : ℝ) - 1)`. -/
theorem generalGiantStep_treatProb_le_poly_band {R : ℝ} (hR : 1 ≤ R) :
    ∃ N₀ : ℕ, ∀ (n d : ℕ), N₀ ≤ n →
      10 ^ 13 * R ^ 8 * (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (d : ℝ) ^ 3 →
      2 * d + ⌈4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌉₊ ≤ n →
      ∃ (hm : 1 ≤ n - 2 * d) (hd : 3 ≤ d),
        ∀ (a : Fin (n - 2 * d) → ℝ) (b : Fin (d - 1) → ℝ) (c : Fin d → ℝ) (b0 : ℝ)
          (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hc : ∀ k, 0 < c k) (hb0 : 0 < b0)
          (hsumA : ∑ i, a i = ∑ k, c k) (hsumB : b0 + ∑ j, b j = ∑ k, c k),
          (∀ i₁ i₂, a i₁ ≤ R * a i₂) →
          (∀ j₁ j₂, b j₁ ≤ R * b j₂) →
          (∀ k₁ k₂, c k₁ ≤ R * c k₂) →
          (generalGiantStepList hm hd a b c b0 ha hb hc hb0 hsumA hsumB).treatProb ≤
            2 / ((n : ℝ) - 1) := by
  -- Choose `N₀` large enough (as a function of `R`) so all asymptotic inequalities hold cleanly:
  -- Using `log (x + 2) ≤ x ^ (1 / 12)` for large `x` (via `isLittleO_log_rpow_atTop`).
  have hlog_o := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)
  rw [Asymptotics.isLittleO_iff] at hlog_o
  have hev := hlog_o (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X₀, hX₀⟩
  obtain ⟨C_R, hCR_ge_base⟩ : ∃ C_R : ℕ, 10 ^ 13 * R ^ 16 + 100 ≤ (C_R : ℝ) :=
    ⟨Nat.ceil (10 ^ 13 * R ^ 16) + 100, by push_cast; linarith [Nat.le_ceil (10 ^ 13 * R ^ 16)]⟩
  obtain ⟨N₀, hN0_X, hN0_1000, hN0_CR⟩ :
      ∃ N₀ : ℕ, Nat.ceil X₀ + 10 ≤ N₀ ∧ 1000 ≤ N₀ ∧ C_R ^ 6 ≤ N₀ :=
    ⟨max (Nat.ceil X₀ + 10) (max 1000 (C_R ^ 6)),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  refine ⟨N₀, fun n d hn hpoly hhigh => ?_⟩
  have hn_ge10 : 1000 ≤ n := le_trans hN0_1000 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hR_pos : 0 < R := by linarith
  have hR2_ge1 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR4_ge1 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR8_ge1 : 1 ≤ R ^ 8 := one_le_pow₀ hR
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_exp 1]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge10
      linarith
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- From `n ≥ N₀ ≥ C_R^6` and `log (n + 2) ≤ (n + 2)^(1/12)`:
  have hlog_rpow : Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ ((1 : ℝ) / 12) := by
    have hgeX : X₀ ≤ (n : ℝ) + 2 := by
      have h1 : Nat.ceil X₀ + 10 ≤ n := le_trans hN0_X hn
      have h2 : X₀ ≤ (Nat.ceil X₀ : ℝ) := Nat.le_ceil X₀
      have h3 : (Nat.ceil X₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil X₀ ≤ n)
      linarith
    have h := hX₀ ((n : ℝ) + 2) hgeX
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      one_mul] at h
    exact h
  -- Hence `d ≥ n^{1/3}` and `d ≥ (10^6 * R^4 * log (n + 2))^2`
  have hd_cube_ge : (n : ℝ) ≤ (d : ℝ) ^ 3 := by
    have h1 : 1 ≤ 10 ^ 13 * R ^ 8 * (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith
    nlinarith
  have hd_ge_rpow : ((n : ℝ)) ^ ((1 : ℝ) / 3) ≤ (d : ℝ) := by
    have h := Real.rpow_le_rpow hn_pos.le hd_cube_ge (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg d)] at h
    norm_num at h; exact h
  have hd_ge_CR : (C_R : ℝ) ^ 2 ≤ (d : ℝ) := by
    have h1 : ((C_R : ℝ) ^ 2) ^ 3 ≤ (n : ℝ) := by
      have : C_R ^ 6 ≤ n := le_trans hN0_CR hn
      have hR' : ((C_R ^ 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      push_cast at hR'
      have hrew : ((C_R : ℝ) ^ 2) ^ 3 = (C_R : ℝ) ^ 6 := by ring
      linarith
    have h2 : ((C_R : ℝ) ^ 2) ^ 3 ≤ (d : ℝ) ^ 3 := le_trans h1 hd_cube_ge
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg d) (by norm_num : 3 ≠ 0)
    linarith
  have hd_ge_1000 : 1000 ≤ d := by
    have hCR_ge : (100 : ℝ) ≤ (C_R : ℝ) := by
      have : (0 : ℝ) ≤ 10 ^ 13 * R ^ 16 := by positivity
      linarith [hCR_ge_base]
    have : (1000 : ℝ) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast this
  have hlog_sq_d : 2 * 10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2) ≤ Real.sqrt (d : ℝ) := by
    -- `(2e5 * R^4)^2 ≤ C_R ≤ n^(1/6)` and `log (n + 2) ≤ (n + 2)^(1/12) ≤ 2 * n^(1/12)`,
    -- while `√d ≥ n^(1/6)`! Wait: `n^(1/6)` vs `n^(1/12) * C_R`:
    -- Better: `C_R * (n + 2)^(1/12) ≤ (n)^(1/6) * (n)^(1/12)`? No, `C_R ≤ n^(1/6)` only gives
    -- `C_R * n^(1/12) ≤ n^(1/4)`! We want `2e5 * R^4 * log(n+2) ≤ √d`,
    -- where `√d ≥ (10^6 R^4) * n^(1/6)`!
    -- YES! Look at `hpoly`: `d^3 ≥ 10^12 * R^8 * n * log^2`, so `d ≥ 10^4 * R^(8/3) * n^(1/3)`!
    -- Even better: `√d = (d^3)^(1/6) ≥ (10^12 * R^8 * n)^(1/6) = 10^2 * R^(4/3) * n^(1/6)`!
    -- And `n^(1/6) = n^(1/12) * n^(1/12) ≥ C_R^(1/2) * n^(1/12) ≥ 10^6 * R^4 * (n+2)^(1/12) / 2`!
    have hR16_ge : R ^ 8 ≤ R ^ 16 := by
      have h1 : 1 ≤ R ^ 8 := hR8_ge1
      have : R ^ 16 = R ^ 8 * R ^ 8 := by ring
      nlinarith
    have hCR_ge : 10 ^ 12 * R ^ 8 ≤ (C_R : ℝ) := by
      nlinarith [hCR_ge_base, hR16_ge, hR8_ge1]
    have hCR_le_n : (C_R : ℝ) ^ 6 ≤ (n : ℝ) := by
      have : C_R ^ 6 ≤ n := le_trans hN0_CR hn
      exact_mod_cast this
    -- Raise both sides to the 12th power: `(2e5 * R^4 * log(n+2))^12 ≤ (2e5 * R^4)^12 * (n+2)`
    -- and `(√d)^12 = d^6 ≥ n^2 ≥ C_R^6 * n ≥ (10^12 * R^8)^6 * n ≥ (2e5 * R^4)^12 * (n + 2)`!
    have h12_lhs : (2 * 10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2)) ^ 12 ≤
        (2 * 10 ^ 5 * R ^ 4) ^ 12 * ((n : ℝ) + 2) := by
      rw [mul_pow]
      have hl : (Real.log ((n : ℝ) + 2)) ^ 12 ≤ (n : ℝ) + 2 := by
        calc (Real.log ((n : ℝ) + 2)) ^ 12
            ≤ (((n : ℝ) + 2) ^ ((1 : ℝ) / 12)) ^ 12 :=
              pow_le_pow_left₀ (by linarith) hlog_rpow 12
          _ = ((n : ℝ) + 2) ^ (((1 : ℝ) / 12) * (12 : ℕ)) :=
              (Real.rpow_mul_natCast (by linarith) _ _).symm
          _ = (n : ℝ) + 2 := by norm_num
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    have h12_rhs : (2 * 10 ^ 5 * R ^ 4) ^ 12 * ((n : ℝ) + 2) ≤ (Real.sqrt (d : ℝ)) ^ 12 := by
      have hsq12 : (Real.sqrt (d : ℝ)) ^ 12 = ((d : ℝ) ^ 3) ^ 2 := by
        rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d),
          show (6 : ℕ) = 3 * 2 by rfl, pow_mul]
      rw [hsq12]
      have hd6 : (n : ℝ) ^ 2 ≤ ((d : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ hn_pos.le hd_cube_ge 2
      have hcoef : (2 * 10 ^ 5 * R ^ 4) ^ 12 * 2 ≤ (C_R : ℝ) ^ 6 := by
        have hbase : (2 * 10 ^ 5 * R ^ 4) ^ 2 * 2 ≤ (C_R : ℝ) := by
          have : (2 * 10 ^ 5 * R ^ 4) ^ 2 * 2 = 8 * 10 ^ 10 * R ^ 8 := by ring
          linarith
        have h6 := pow_le_pow_left₀ (by positivity) hbase 6
        have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
        calc (2 * 10 ^ 5 * R ^ 4) ^ 12 * 2
            ≤ (2 * 10 ^ 5 * R ^ 4) ^ 12 * (2 : ℝ) ^ 6 := by
              nlinarith [pow_nonneg (by positivity : 0 ≤ 2 * 10 ^ 5 * R ^ 4) 12]
          _ = ((2 * 10 ^ 5 * R ^ 4) ^ 2 * 2) ^ 6 := by ring
          _ ≤ (C_R : ℝ) ^ 6 := h6
      have hn2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
        have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge10
        linarith
      have hmid : (2 * 10 ^ 5 * R ^ 4) ^ 12 * ((n : ℝ) + 2) ≤ (C_R : ℝ) ^ 6 * (n : ℝ) := by
        calc _ ≤ (2 * 10 ^ 5 * R ^ 4) ^ 12 * (2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hn2 (by positivity)
          _ = ((2 * 10 ^ 5 * R ^ 4) ^ 12 * 2) * (n : ℝ) := by ring
          _ ≤ (C_R : ℝ) ^ 6 * (n : ℝ) := mul_le_mul_of_nonneg_right hcoef hn_pos.le
      nlinarith
    have h12 : (2 * 10 ^ 5 * R ^ 4 * Real.log ((n : ℝ) + 2)) ^ 12 ≤ (Real.sqrt (d : ℝ)) ^ 12 :=
      le_trans h12_lhs h12_rhs
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 12 ≠ 0)
    linarith
  have hm_ge_ceil : ⌈4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌉₊ ≤ n - 2 * d := by omega
  have hm_ge1 : 1 ≤ n - 2 * d := by
    have hpos : 0 < 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by positivity
    have h1 : 1 ≤ ⌈4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))⌉₊ := Nat.ceil_pos.mpr hpos
    omega
  refine ⟨hm_ge1, by omega, fun a b c b0 ha hb hc hb0 hsumA hsumB hspA hspB hspC => ?_⟩
  let m : ℕ := n - 2 * d
  have hmn : m + 2 * d = n := by dsimp only [m]; omega
  let s := generalGiantStepList hm_ge1 (by omega : 3 ≤ d) a b c b0 ha hb hc hb0 hsumA hsumB
  -- Split: High-Depth (`n < 100 * R^4 * d`) vs Low/Mid-Depth (`100 * R^4 * d ≤ n`)
  by_cases hhigh_d : (n : ℝ) < 10 ^ 5 * R ^ 8 * (d : ℝ)
  · -- **Regime 0 (High Depth)**: `min d m ≥ 4 √(n log n)` ⇒ `HighDepth` closes immediately!
    have hd_ge_high : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (d : ℝ) := by
      -- `16 * n * log n ≤ (n / (100 * R^4))^2` ⇔ `160000 * R^8 * log n ≤ n`
      have hlog_le_n : Real.log (n : ℝ) ≤ ((n : ℝ) + 2) ^ ((1 : ℝ) / 12) :=
        le_trans (Real.log_le_log hn_pos (by linarith)) hlog_rpow
      have hCR_ge16 : 10 ^ 13 * R ^ 16 ≤ (C_R : ℝ) := by linarith [hCR_ge_base]
      have hCR_le_n : (C_R : ℝ) ^ 6 ≤ (n : ℝ) := by
        have : C_R ^ 6 ≤ n := le_trans hN0_CR hn
        exact_mod_cast this
      have h12 : (16 * (10 ^ 5 : ℝ) ^ 2 * R ^ 16 * Real.log (n : ℝ)) ^ 12 ≤ (n : ℝ) ^ 12 := by
        have h1 : (16 * (10 ^ 5 : ℝ) ^ 2 * R ^ 16) ^ 12 * ((n : ℝ) + 2) ≤
            (C_R : ℝ) ^ 12 * (2 * (n : ℝ)) := by
          have : 16 * (10 ^ 5 : ℝ) ^ 2 * R ^ 16 ≤ (C_R : ℝ) := by
            nlinarith [pow_nonneg hR_pos.le 16]
          have h12' := pow_le_pow_left₀ (by positivity) this 12
          have hn2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
            have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge10
            linarith
          exact mul_le_mul h12' hn2 (by linarith) (by positivity)
        have h2 : (C_R : ℝ) ^ 12 * (2 * (n : ℝ)) ≤ (n : ℝ) ^ 12 := by
          have hC12 : (C_R : ℝ) ^ 12 ≤ (n : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hCR_le_n 2
            have hrew : ((C_R : ℝ) ^ 6) ^ 2 = (C_R : ℝ) ^ 12 := by ring
            linarith
          have hn9 : 2 * (n : ℝ) ≤ (n : ℝ) ^ 10 := by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ)) (by norm_num : 2 ≤ 10)
            nlinarith
          have hrew : (n : ℝ) ^ 2 * (n : ℝ) ^ 10 = (n : ℝ) ^ 12 := by ring
          nlinarith [sq_nonneg (n : ℝ)]
        have hl : (Real.log (n : ℝ)) ^ 12 ≤ (n : ℝ) + 2 := by
          calc (Real.log (n : ℝ)) ^ 12
              ≤ (((n : ℝ) + 2) ^ ((1 : ℝ) / 12)) ^ 12 :=
                pow_le_pow_left₀ hlog_n_pos.le hlog_le_n 12
            _ = ((n : ℝ) + 2) ^ (((1 : ℝ) / 12) * (12 : ℕ)) :=
                (Real.rpow_mul_natCast (by linarith) _ _).symm
            _ = (n : ℝ) + 2 := by norm_num
        rw [mul_pow]
        exact le_trans (mul_le_mul_of_nonneg_left hl (by positivity)) (le_trans h1 h2)
      have hlin : 16 * (10 ^ 5 : ℝ) ^ 2 * R ^ 16 * Real.log (n : ℝ) ≤ (n : ℝ) := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt hn_pos.le (by norm_num : 12 ≠ 0); linarith
      have hsq : (4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 ≤ (d : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hd_gt : (n : ℝ) / (10 ^ 5 * R ^ 8) < (d : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        have hsq_d : ((n : ℝ) / (10 ^ 5 * R ^ 8)) ^ 2 ≤ (d : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hd_gt.le 2
        have hrew : ((n : ℝ) / (10 ^ 5 * R ^ 8)) ^ 2 =
            (n : ℝ) ^ 2 / ((10 ^ 5 : ℝ) ^ 2 * R ^ 16) := by
          rw [div_pow, mul_pow]; ring
        have h16 : 16 * (n : ℝ) * Real.log (n : ℝ) ≤
            (n : ℝ) ^ 2 / ((10 ^ 5 : ℝ) ^ 2 * R ^ 16) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ)), Nat.cast_nonneg (α := ℝ) d]
    have hm_ge_high : 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hm_ge_ceil)
    have hmin_ge : 4 * Real.sqrt (((m + 2 * d : ℕ) : ℝ) * Real.log ((m + 2 * d : ℕ) : ℝ)) ≤
        ((min d m : ℕ) : ℝ) := by
      rw [hmn, Nat.cast_min]; exact le_min hd_ge_high hm_ge_high
    have hmin_pos : 1 ≤ min d m := by omega
    have hnd := generalGiantStep_not_hasClosedDepth_pred_min hm_ge1 (by omega : 3 ≤ d)
      a b c b0 ha hb hc hb0 hsumA hsumB
    have hres := treatProb_le_two_div_of_highDepth (d := min d m) (by omega) hmin_pos s hnd hmin_ge
    have hcast : ((n - 2 * d + 2 * d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmn
    rw [hcast] at hres; exact hres
  · push Not at hhigh_d
    have hd_big_R8 : 4 * 10 ^ 5 * R ^ 8 ≤ (d : ℝ) := by
      have hR16 : R ^ 8 ≤ R ^ 16 := by
        have h : R ^ 16 = R ^ 8 * R ^ 8 := by ring
        nlinarith only [h, hR8_ge1]
      have hCR_ge : 10 ^ 12 * R ^ 8 ≤ (C_R : ℝ) := by linarith only [hR16, hCR_ge_base, hR8_ge1]
      have h1 : (1 : ℝ) ≤ (C_R : ℝ) := by linarith only [hCR_ge, hR8_ge1]
      have h2 : (C_R : ℝ) ≤ (C_R : ℝ) ^ 2 := by nlinarith only [h1]
      linarith only [hCR_ge, h2, hd_ge_CR, hR8_ge1]
    have hmn_R : ((m + 2 * d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmn
    have hres := generalGiantStep_treatProb_le_low_depth hm_ge1 hd_ge_1000 hR
      (by rw [hmn_R]; exact hhigh_d) (by rw [hmn_R]; exact hpoly)
      (by rw [hmn_R]; exact hlog_sq_d) hd_big_R8
      a b c b0 ha hb hc hb0 hsumA hsumB hspA hspB hspC
    have hcast : ((n - 2 * d + 2 * d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmn
    rw [hcast] at hres; exact hres

end GiantStepGeneralClosure

end Rwd
