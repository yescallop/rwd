/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.TwoThirds.ClosedSlabDrift
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Quantile-width bounds for the actual closed-slab seam

The only sampling is without replacement, in the two ends of the residual word.
-/

@[expose] public section

namespace Rwd.QuantileSeam

open Finset
open Real (exp)

private abbrev Word (N : ℕ) := Equiv.Perm (Fin N)

private def hits {N : ℕ} (A D : Finset (Fin N)) (σ : Word N) : Finset (Fin N) :=
  A.filter fun i => σ i ∈ D

open Classical in
private noncomputable def allIn {N : ℕ} (A D : Finset (Fin N)) : Finset (Word N) :=
  univ.filter fun σ => ∀ i ∈ A, σ i ∈ D

private lemma allIn_count {N : ℕ} (A D : Finset (Fin N)) :
    (allIn A D).card = D.card.choose A.card * (A.card.factorial * (N - A.card).factorial) := by
  classical
  let f (σ : Word N) := A.map σ.toEmbedding
  have hf (B : Finset (Fin N)) (hB : B ∈ D.powersetCard A.card) :
      (univ.filter fun σ => f σ = B).card = A.card.factorial * (N - A.card).factorial := by
    have he : (univ.filter fun σ => f σ = B) =
        (univ.filter fun σ => ConeComplementCore.corePositions B σ = A) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro rfl
        ext i
        simp [f, ConeComplementCore.corePositions]
      · intro h
        ext b
        simpa [f, ConeComplementCore.corePositions, mem_map_equiv, iff_comm] using
          Finset.ext_iff.mp h (σ.symm b)
    rw [he]
    exact ConeComplementSingleton.card_perm_corePositions_eq B A (mem_powersetCard.mp hB).2 rfl
  have he : allIn A D = univ.filter fun σ => f σ ∈ D.powersetCard A.card := by
    ext σ
    simp only [allIn, f, mem_filter, mem_univ, true_and, mem_powersetCard, card_map,
      and_true, Finset.subset_iff, mem_map_equiv]
    constructor
    · intro h i hi
      simpa using h (σ.symm i) hi
    · intro h i hi
      exact h (x := σ i) (by simpa using hi)
  rw [he, ← sum_card_fiberwise_eq_card_filter, sum_const_nat hf, card_powersetCard]

private lemma desc_bound {N t : ℕ} (hN : 0 < N) (ht : t ≤ N) (a : ℕ) (ha : a ≤ N) :
    (t.descFactorial a : ℝ) ≤ (N.descFactorial a : ℝ) * ((t : ℝ) / N) ^ a := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases hat : t < a + 1
    · rw [Nat.descFactorial_of_lt hat, Nat.cast_zero]
      positivity
    have ha' : a ≤ t := by omega
    have hs : (t - a : ℝ) ≤ (N - a : ℝ) * (t / N) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (t : ℝ) ≤ N)
        (a.cast_nonneg : (0 : ℝ) ≤ a)]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub ha', Nat.cast_sub (ha'.trans ht), pow_succ]
    calc _ ≤ ((N - a : ℝ) * (t / N)) * (N.descFactorial a * ((t : ℝ) / N) ^ a) :=
            mul_le_mul hs (ih (by omega)) (by positivity) (by
              exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ha'.trans ht)) (by positivity))
        _ = _ := by ring

private lemma allIn_le {N : ℕ} (hN : 0 < N) (A D : Finset (Fin N)) :
    ((allIn A D).card : ℝ) ≤ N.factorial * ((D.card : ℝ) / N) ^ A.card := by
  have ha : A.card ≤ N := by simpa using A.card_le_univ
  have ht : D.card ≤ N := by simpa using D.card_le_univ
  have hh := desc_bound hN ht A.card ha
  have hcount : (allIn A D).card = D.card.descFactorial A.card * (N - A.card).factorial := by
    rw [allIn_count, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hcount, Nat.cast_mul, ← Nat.factorial_mul_descFactorial ha, Nat.cast_mul]
  calc _ ≤ (N.descFactorial A.card * ((D.card : ℝ) / N) ^ A.card) * (N - A.card).factorial :=
          mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring

/-- The fraction of residual labels advancing by at least the selected positive width. -/
noncomputable def strongFraction {N : ℕ} (x : Fin N → ℝ) (b : ℝ) : ℝ :=
  ((univ.filter fun i => b ≤ x i).card : ℝ) / N

private lemma product_bound {N : ℕ} (hN : 0 < N) (A D : Finset (Fin N))
    {d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) :
    ∑ σ : Word N, ∏ i ∈ A, ((if σ i ∈ D then d else 0) + q) ≤
      N.factorial * (d * (D.card / (N : ℝ)) + q) ^ A.card := by
  classical
  let r := D.card / (N : ℝ)
  have hterm (B : Finset (Fin N)) :
      ∑ σ : Word N, (∏ i ∈ B, (if σ i ∈ D then d else 0)) * q ^ (A \ B).card =
        ((allIn B D).card : ℝ) * (d ^ B.card * q ^ (A \ B).card) := by
    simp_rw [Finset.prod_ite_zero, prod_const]
    rw [← sum_mul]
    simp [allIn, sum_ite, mul_assoc]
  calc _ = ∑ B ∈ A.powerset, ∑ σ : Word N,
            (∏ i ∈ B, (if σ i ∈ D then d else 0)) * q ^ (A \ B).card := by
          simp_rw [prod_add, prod_const]
          exact sum_comm
      _ ≤ ∑ B ∈ A.powerset, N.factorial * ((d * r) ^ B.card * q ^ (A \ B).card) := by
          apply sum_le_sum
          intro B _
          rw [hterm, mul_pow]
          calc _ ≤ (N.factorial * r ^ B.card) * (d ^ B.card * q ^ (A \ B).card) :=
                  mul_le_mul_of_nonneg_right (allIn_le hN B D) (by positivity)
              _ = _ := by ring
      _ = _ := by
          rw [← mul_sum, ← prod_const (s := A) (b := d * r + q), prod_add]
          simp only [prod_const, r]

private lemma small_strong {N : ℕ} (hN : 0 < N) (A S : Finset (Fin N))
    {g : ℝ} (hg : g = S.card / (N : ℝ)) :
    ((univ.filter fun σ : Word N => ((hits A S σ).card : ℝ) ≤ g * A.card / 2).card : ℝ) ≤
      N.factorial * exp (-(1 / 2 - exp (-1)) * g * A.card) := by
  classical
  let q := exp (-1)
  let d := 1 - q
  let D := Sᶜ
  let E := univ.filter fun σ : Word N => ((hits A S σ).card : ℝ) ≤ g * A.card / 2
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hD : (D.card : ℝ) / N = 1 - g := by
    rw [hg, show D.card = N - S.card by simp [D, card_compl],
      Nat.cast_sub (by simpa using S.card_le_univ)]
    field_simp
  have hprod (σ : Word N) :
      exp (-((hits A S σ).card : ℝ)) = ∏ i ∈ A, ((if σ i ∈ D then d else 0) + q) := by
    rw [show (-((hits A S σ).card : ℝ)) = ∑ i ∈ A, (if σ i ∈ S then (-1 : ℝ) else 0) by
      simp [sum_ite, hits], Real.exp_sum]
    apply prod_congr rfl
    intro i _
    by_cases hi : σ i ∈ S <;> simp [D, d, q, hi]
  have hmark : (E.card : ℝ) * exp (-(g * A.card / 2)) ≤
      ∑ σ : Word N, exp (-((hits A S σ).card : ℝ)) := by
    calc _ = ∑ _σ ∈ E, exp (-(g * A.card / 2)) := by simp
        _ ≤ ∑ σ ∈ E, exp (-((hits A S σ).card : ℝ)) := by
            apply sum_le_sum
            exact fun σ hσ => Real.exp_le_exp.mpr (neg_le_neg (mem_filter.mp hσ).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  simp_rw [hprod] at hmark
  have hmgf := hmark.trans (product_bound hN A D hd hq)
  rw [hD] at hmgf
  have hbase : d * (1 - g) + q ≤ exp (-d * g) := by
    have he := Real.add_one_le_exp (-d * g)
    dsimp [d] at *
    linarith
  have hpos : 0 ≤ d * (1 - g) + q := by
    rw [← hD]
    positivity
  have hp := pow_le_pow_left₀ hpos hbase A.card
  rw [← Real.exp_natCast_mul] at hp
  have hm := hmgf.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  change (E.card : ℝ) ≤ _
  apply (le_div_iff₀ (Real.exp_pos (-(g * A.card / 2)))).mpr at hm
  calc _ ≤ _ := hm
       _ = _ := by
         rw [mul_div_assoc, ← Real.exp_sub]
         congr 2
         dsimp [d, q]
         ring

private lemma large_hits {N : ℕ} (hN : 0 < N) (A D : Finset (Fin N))
    {t β : ℝ} (ht : 0 < t) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hr : exp 1 * A.card * (D.card / (N : ℝ)) ≤ β * t) :
    ((univ.filter fun σ : Word N => t ≤ ((hits A D σ).card : ℝ)).card : ℝ) ≤
      N.factorial * β ^ t := by
  classical
  let u := ⌈t⌉₊
  let E := univ.filter fun σ : Word N => t ≤ ((hits A D σ).card : ℝ)
  have htu : t ≤ (u : ℝ) := Nat.le_ceil _
  have hu : (0 : ℝ) < u := ht.trans_le htu
  have hsub : E ⊆ (A.powersetCard u).biUnion (fun B => allIn B D) := by
    intro σ hσ
    obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq
      (Nat.ceil_le.mpr (mem_filter.mp hσ).2 : u ≤ (hits A D σ).card)
    exact mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨hB.trans (filter_subset _ _), hcard⟩,
      mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp (hB hi)).2⟩⟩
  have hnat := (card_le_card hsub).trans card_biUnion_le
  change (E.card : ℝ) ≤ _
  by_cases hA : u ≤ A.card
  · have hchoose : (A.card.choose u : ℝ) ≤ (exp 1 / u * A.card) ^ u :=
      (single_le_sum (fun i _ => (Nat.cast_nonneg (A.card.choose i) : (0 : ℝ) ≤ _))
        (self_mem_range_succ u)).trans (Real.sum_choose_le_exp_pow hA)
    let r := D.card / (N : ℝ)
    have hsmall : exp 1 / u * A.card * r ≤ β := by
      rw [show exp 1 / u * A.card * r = (exp 1 * A.card * r) / u by ring]
      exact (div_le_iff₀ hu).mpr (hr.trans (mul_le_mul_of_nonneg_left htu hβ))
    have hr' : 0 ≤ r := by dsimp [r]; positivity
    calc _ ≤ ∑ B ∈ A.powersetCard u, ((allIn B D).card : ℝ) := by exact_mod_cast hnat
         _ ≤ ∑ _B ∈ A.powersetCard u, N.factorial * r ^ u := by
             apply sum_le_sum
             intro B hB
             simpa only [(mem_powersetCard.mp hB).2] using allIn_le hN B D
         _ = (A.card.choose u : ℝ) * (N.factorial * r ^ u) := by simp
         _ ≤ (exp 1 / u * A.card) ^ u * (N.factorial * r ^ u) :=
             mul_le_mul_of_nonneg_right hchoose (by positivity)
         _ = N.factorial * (exp 1 / u * A.card * r) ^ u := by rw [mul_pow]; ring
         _ ≤ N.factorial * β ^ u := by gcongr
         _ ≤ _ := by
             rw [← Real.rpow_natCast β u]
             exact mul_le_mul_of_nonneg_left
               (Real.rpow_le_rpow_of_exponent_ge' hβ hβ' ht.le htu) (by positivity)
  · have he : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      apply hA
      exact (Nat.ceil_le.mpr (mem_filter.mp hσ).2).trans (card_le_card (filter_subset _ _))
    rw [he, card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hβ _)

/-- The number of strictly retreating residual labels. Zero-width labels do not retreat. -/
noncomputable def retreatCount {N : ℕ} (x : Fin N → ℝ) : ℕ :=
  (univ.filter fun i => x i < 0).card

private lemma width_sum {N : ℕ} {b V : ℝ} (hb : 0 < b) (x : Fin N → ℝ)
    (hret : ∀ i, x i < 0 → -(V * b) ≤ x i) (A : Finset (Fin N)) (σ : Word N) :
    ((hits A (univ.filter fun i => b ≤ x i) σ).card : ℝ) * b -
      ((hits A (univ.filter fun i => x i < 0) σ).card : ℝ) * (V * b) ≤ ∑ i ∈ A, x (σ i) := by
  classical
  have hh (i : Fin N) :
      (if b ≤ x i then b else 0) - (if x i < 0 then V * b else 0) ≤ x i := by
    split_ifs with hs hr hr
    · linarith
    · linarith
    · linarith [hret i hr]
    · linarith
  have he := sum_le_sum (s := A) fun i _ => hh (σ i)
  rw [sum_sub_distrib] at he
  simpa [sum_ite, hits] using he

private lemma seam_of_marginals {N h : ℕ} (hh : 1 ≤ h) (hhN : 2 * h < N)
    {T : ℝ} (hT : 0 < T) (s : StepList (N + 1)) {x y : Fin N → ℝ}
    (hg : s.steps 0 = (-T, 0)) (hv : ∀ i, s.steps i.succ = (x i, y i)) (B : ℕ → ℝ)
    (hB : ∀ A : Finset (Fin N), h ≤ A.card → A.card ≤ N - h →
      ((ClosedSlab.badAt x A).card : ℝ) ≤ N.factorial * B A.card) :
    s.treatProb ≤ (4 * (h : ℝ) - 2) / N + 2 * ∑ l ∈ Icc h (N - h), B l := by
  have hr := (ClosedSlab.treatProb_le hh hhN hT s hg hv).trans (min_le_right _ _)
  apply hr.trans
  apply add_le_add
  · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro l hl
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hl
  obtain ⟨A, _, hc⟩ := exists_subset_card_eq
    (show l ≤ (univ : Finset (Fin N)).card by simp; omega)
  rw [← ClosedSlab.badAt_ratio x A hc]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [hc, mul_comm] using hB A (hc ▸ h₁) (hc ▸ h₂)

/-- Quantile-width closed-seam bound for the actual simplicity probability. Strong advances
have no upper width limit. Other advances may have width zero, and heights may have ties. -/
theorem treatProb_le {N h : ℕ} (hh : 1 ≤ h) (hhN : 2 * h < N) {T b V g ρ : ℝ}
    (hT : 0 < T) (s : StepList (N + 1)) {x y : Fin N → ℝ} (hgiant : s.steps 0 = (-T, 0))
    (hv : ∀ i, s.steps i.succ = (x i, y i)) (hb : 0 < b) (hV : 1 ≤ V)
    (hret : ∀ i, x i < 0 → -(V * b) ≤ x i) (hfrac : g = strongFraction x b) (hg : 0 < g)
    (hratio : ρ = 2 * exp 1 * V * retreatCount x / (g * N)) (hρ : ρ < 1) :
    s.treatProb ≤ min 1 ((4 * (h : ℝ) - 2) / N + 2 * N *
      (exp (-(1 / 2 - exp (-1)) * g * h) + ρ ^ (g * h / (2 * V)))) := by
  classical
  apply le_min s.treatProb_le_one
  let S := univ.filter fun i => b ≤ x i
  let D := univ.filter fun i => x i < 0
  let c := 1 / 2 - exp (-1)
  have hc : 0 ≤ c := by
    change 0 ≤ 1 / 2 - exp (-1)
    rw [Real.exp_neg, ← one_div]
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hV' : 0 < V := by linarith
  have hρ₀ : 0 ≤ ρ := by rw [hratio]; positivity
  let F (l : ℕ) := exp (-c * g * l) + ρ ^ (g * l / (2 * V))
  have bound (A : Finset (Fin N)) (hA : h ≤ A.card) :
      ((ClosedSlab.badAt x A).card : ℝ) ≤ N.factorial * F A.card := by
    let t := g * A.card / (2 * V)
    have hAr : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    have ht : 0 < t := by dsimp [t]; positivity
    let E := univ.filter fun σ : Word N => ((hits A S σ).card : ℝ) ≤ g * A.card / 2
    let H := univ.filter fun σ : Word N => t ≤ ((hits A D σ).card : ℝ)
    have sub : ClosedSlab.badAt x A ⊆ E ∪ H := by
      intro σ hσ
      by_cases he : σ ∈ E
      · exact mem_union_left _ he
      apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have hs : g * A.card / 2 < ((hits A S σ).card : ℝ) := by
        simpa [E] using he
      have hw := (width_sum hb x hret A σ).trans_lt (mem_filter.mp hσ).2
      change _ * b - ((hits A D σ).card : ℝ) * (V * b) < 0 at hw
      have hsk : ((hits A S σ).card : ℝ) < (hits A D σ).card * V := by
        apply (mul_lt_mul_iff_left₀ hb).mp
        change ((hits A S σ).card : ℝ) * b < _
        linarith only [hw, mul_assoc ((hits A D σ).card : ℝ) V b]
      exact (div_le_iff₀ (by positivity : 0 < 2 * V)).mpr (by linarith [hs.trans hsk])
    have he := small_strong hN A S hfrac
    have hbnd : exp 1 * A.card * (D.card / (N : ℝ)) ≤ ρ * t := by
      change exp 1 * A.card * (retreatCount x / (N : ℝ)) ≤ _
      rw [hratio]
      dsimp [t]
      apply le_of_eq
      field_simp
    have hu := large_hits hN A D ht hρ₀ hρ.le hbnd
    have hz := (card_le_card sub).trans (card_union_le E H)
    calc _ ≤ (E.card : ℝ) + H.card := by exact_mod_cast hz
         _ ≤ _ := by
             rw [show N.factorial * F A.card =
               N.factorial * exp (-c * g * A.card) + N.factorial * ρ ^ t by dsimp [F, t]; ring]
             exact add_le_add he hu
  apply (seam_of_marginals hh hhN hT s hgiant hv F (fun A ha _ => bound A ha)).trans
  rw [mul_assoc (2 : ℝ)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ∑ l ∈ Icc h (N - h), F l ≤ (N : ℝ) * F h
  have mono (l : ℕ) (hl : h ≤ l) : F l ≤ F h := by
    have hr : (h : ℝ) ≤ l := by exact_mod_cast hl
    apply add_le_add
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hg.le)
    · apply Real.rpow_le_rpow_of_exponent_ge' hρ₀ hρ.le (by positivity)
      gcongr
  calc _ ≤ ∑ _l ∈ Icc h (N - h), F h :=
          sum_le_sum fun l hl => mono l (mem_Icc.mp hl).1
       _ ≤ _ := by
         rw [sum_const, nsmul_eq_mul]
         apply mul_le_mul_of_nonneg_right
         · exact_mod_cast (show (Icc h (N - h)).card ≤ N by rw [Nat.card_Icc]; omega)
         · exact add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hρ₀ _)

/-- If all nonretreats have width at least `b`, a single hypergeometric upper tail
suffices. Its geometric sum gives a log-free bound with fixed `h`. -/
theorem treatProb_le_all_advances {N h : ℕ} (hh : 1 ≤ h) (hhN : 2 * h < N)
    {T b V β : ℝ} (hT : 0 < T) (s : StepList (N + 1)) {x y : Fin N → ℝ}
    (hgiant : s.steps 0 = (-T, 0)) (hv : ∀ i, s.steps i.succ = (x i, y i))
    (hb : 0 < b) (hV : 1 ≤ V) (hret : ∀ i, x i < 0 → -(V * b) ≤ x i)
    (hadv : ∀ i, 0 ≤ x i → b ≤ x i) (hβ : β = exp 1 * (1 + V) * retreatCount x / N)
    (hβ' : β < 1) :
    s.treatProb ≤ min 1 ((4 * (h : ℝ) - 2) / N +
      2 * (β ^ (1 / (1 + V)) : ℝ) ^ h / (1 - β ^ (1 / (1 + V)))) := by
  classical
  apply le_min s.treatProb_le_one
  let D := univ.filter fun i => x i < 0
  let q := β ^ (1 / (1 + V))
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < 1 + V := by linarith
  have hβ₀ : 0 ≤ β := by rw [hβ]; positivity
  have hq : 0 ≤ q := Real.rpow_nonneg hβ₀ _
  have hq' : q < 1 := Real.rpow_lt_one hβ₀ hβ' (by positivity)
  have bound (A : Finset (Fin N)) (hA : h ≤ A.card) :
      ((ClosedSlab.badAt x A).card : ℝ) ≤ N.factorial * q ^ A.card := by
    let t := (A.card : ℝ) / (1 + V)
    have hAr : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    have ht : 0 < t := div_pos hAr hden
    have hs : ClosedSlab.badAt x A ⊆ univ.filter fun σ : Word N => t ≤ (hits A D σ).card := by
      intro σ hσ
      apply mem_filter.mpr
      refine ⟨mem_univ _, (div_le_iff₀ hden).mpr ?_⟩
      have step (i : Fin N) : b - (if x i < 0 then (1 + V) * b else 0) ≤ x i := by
        split_ifs with hi
        · linarith [hret i hi]
        · simpa using hadv i (le_of_not_gt hi)
      have hx := sum_le_sum (s := A) fun i _ => step (σ i)
      have ht' : (A.card : ℝ) * b - ((hits A D σ).card : ℝ) * ((1 + V) * b) < 0 := by
        simpa [sum_sub_distrib, sum_ite, hits, D] using hx.trans_lt (mem_filter.mp hσ).2
      apply (mul_le_mul_iff_left₀ hb).mp
      linarith only [ht', mul_assoc ((hits A D σ).card : ℝ) (1 + V) b]
    have hr : exp 1 * A.card * (D.card / (N : ℝ)) ≤ β * t := by
      change exp 1 * A.card * (retreatCount x / (N : ℝ)) ≤ _
      rw [hβ]
      dsimp [t]
      apply le_of_eq
      field_simp
    have he : β ^ t = q ^ A.card := by
      rw [show t = 1 / (1 + V) * A.card by dsimp [t]; ring]
      exact Real.rpow_mul_natCast hβ₀ _ _
    exact (Nat.cast_le.mpr (card_le_card hs)).trans
      (he ▸ large_hits hN A D ht hβ₀ hβ'.le hr)
  have h := seam_of_marginals hh hhN hT s hgiant hv (fun l => q ^ l) (fun A ha _ => bound A ha)
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_div_assoc, ← Finset.Ico_add_one_right_eq_Icc]
  exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq hq') (by positivity)

end Rwd.QuantileSeam
