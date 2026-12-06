/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.ConeGapCrossing

/-!
# Disjoint-Pair Chain Rule and Independent Bernoulli Multiplicative Chernoff Lower Tail

Formalizes two finite-`n` probabilistic engines shared by the Cone-Complement Core Bound
(Step 3, Lemmas 3.2 and 3.4) and the 3-Ray 5-Run Pairing Theorem (Theorem 1, Step 4):

1. **Independent Bernoulli Multiplicative Chernoff Lower Tail (`bernoulli_chernoff_lower`)**:
   For any finite index set `I`, probabilities `p : I → ℝ` in `[0, 1]`, `μ = ∑ i ∈ I, p i`,
   and any `δ ≥ 0`:
   $$\sum_{\substack{S \subseteq I \\ |S| \le (1 - \delta)\mu}}
     \left(\prod_{i \in S} p_i\right)\left(\prod_{i \in I \setminus S} (1 - p_i)\right)
     \le \exp\!\left(-\frac{\delta^2 \mu}{2}\right).$$
2. **Exact Disjoint-Pair Chain Rule on `S_m` (`card_avoid_disjointPairs_le`)**:
   For any finite set `U` of size `m`, disjoint subsets `B, C ⊆ U` of sizes `b, c`, and `k`
   pairwise disjoint ordered pairs `(i_t, j_t)` of slots (`2 k ≤ min b c`), the number of
   bijections `σ` avoiding `(σ i_t ∈ B ∧ σ j_t ∈ C) ∨ (σ i_t ∈ C ∧ σ j_t ∈ B)` at every `t`
   satisfies
   $$\#\{\sigma \text{ avoiding all } k \text{ pairs}\}
     \le m! \left(1 - \frac{2 (b - 2k)(c - 2k)}{m (m - 1)}\right)^k.$$
-/

@[expose] public section

namespace Rwd

namespace ConeGapChernoff

/-- Elementary second-order bound: `exp (-t) ≤ 1 - t + t ^ 2 / 2` for all `t ≥ 0`. -/
lemma exp_neg_le_one_sub_add_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hf_deriv : ∀ x, HasDerivAt f (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h4 := (h1.add h2).sub h3
    convert h4 using 1
    ring
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hf_deriv x).differentiableAt
    · intro x
      rw [(hf_deriv x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have h0 : f 0 ≤ f t := hmono ht
  simp only [f, neg_zero, Real.exp_zero] at h0
  linarith

/-- Product-of-sums identity for independent Bernoulli weights over a `Finset`:
`∑ S ∈ I.powerset, (∏ i ∈ S, a i) * (∏ i ∈ I \ S, b i) = ∏ i ∈ I, (a i + b i)`. -/
lemma sum_powerset_prod_mul_prod_sdiff {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a b : ι → ℝ) :
    ∑ S ∈ I.powerset, (∏ i ∈ S, a i) * (∏ i ∈ I \ S, b i) = ∏ i ∈ I, (a i + b i) := by
  induction I using Finset.induction with
  | empty => simp
  | insert x I hx ih =>
    rw [Finset.prod_insert hx, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro S₁ hS₁ S₂ hS₂ hEq
        have hx₁ : x ∉ S₁ := fun h => hx (Finset.mem_powerset.mp hS₁ h)
        have hx₂ : x ∉ S₂ := fun h => hx (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun T => T.erase x) hEq
        simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this)]
      have h1 :
          ∑ S ∈ I.powerset, (∏ i ∈ S, a i) * (∏ i ∈ insert x I \ S, b i) =
            b x * ∑ S ∈ I.powerset, (∏ i ∈ S, a i) * (∏ i ∈ I \ S, b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
        have hsdiff : insert x I \ S = insert x (I \ S) := Finset.insert_sdiff_of_notMem I hxS
        have hxIS : x ∉ I \ S := fun h => hx (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.prod_insert hxIS]; ring
      have h2 :
          ∑ S ∈ I.powerset, (∏ i ∈ insert x S, a i) * (∏ i ∈ insert x I \ insert x S, b i) =
            a x * ∑ S ∈ I.powerset, (∏ i ∈ S, a i) * (∏ i ∈ I \ S, b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
        have hsdiff : insert x I \ insert x S = I \ S := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyI, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hyI, fun hyS => hnot (Or.inr hyS)⟩
          · rintro ⟨hyI, hyS⟩
            refine ⟨Or.inr hyI, ?_⟩
            rintro (rfl | h)
            · exact hx hyI
            · exact hyS h
        rw [Finset.prod_insert hxS, hsdiff]; ring
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact hx (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self x T))

/-- Nonnegative product monotonicity over a `Finset`. -/
private lemma prod_le_prod_nonneg {ι : Type*} (I : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) (hfg : ∀ i ∈ I, f i ≤ g i) :
    ∏ i ∈ I, f i ≤ ∏ i ∈ I, g i := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert x I hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx : 0 ≤ f x := hf x (Finset.mem_insert_self x I)
    have hgx : 0 ≤ g x := hfx.trans (hfg x (Finset.mem_insert_self x I))
    have hI_nonneg : 0 ≤ ∏ i ∈ I, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg x (Finset.mem_insert_self x I)) hih hI_nonneg hgx

/-- **Independent Bernoulli Multiplicative Chernoff Lower Tail**:
For any finite set `I`, `p : I → ℝ` with `0 ≤ p i ≤ 1`, `μ = ∑ i ∈ I, p i`, and `δ ≥ 0`:
`∑_{S ⊆ I, |S| ≤ (1 - δ) μ} (∏_{i ∈ S} p i) (∏_{i ∈ I \ S} (1 - p i)) ≤ exp (-δ^2 μ / 2)`. -/
theorem bernoulli_chernoff_lower {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (p : ι → ℝ) (hp0 : ∀ i ∈ I, 0 ≤ p i) (hp1 : ∀ i ∈ I, p i ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ S ∈ I.powerset.filter (fun S => (S.card : ℝ) ≤ (1 - δ) * ∑ i ∈ I, p i),
        (∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i)) ≤
      Real.exp (-(δ ^ 2 * ∑ i ∈ I, p i) / 2) := by
  set μ : ℝ := ∑ i ∈ I, p i
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg hp0
  have hexp_pos : 0 < Real.exp (-δ * ((1 - δ) * μ)) := Real.exp_pos _
  -- Step 1: Exponential Markov on `S ∈ I.powerset`.
  have hmarkov :
      Real.exp (-δ * ((1 - δ) * μ)) *
          ∑ S ∈ I.powerset.filter (fun S => (S.card : ℝ) ≤ (1 - δ) * μ),
            (∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i)) ≤
        ∑ S ∈ I.powerset,
          Real.exp (-δ * (S.card : ℝ)) * ((∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i))) := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ I.powerset.filter (fun S => (S.card : ℝ) ≤ (1 - δ) * μ),
            Real.exp (-δ * ((1 - δ) * μ)) * ((∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i)))
        ≤ ∑ S ∈ I.powerset.filter (fun S => (S.card : ℝ) ≤ (1 - δ) * μ),
            Real.exp (-δ * (S.card : ℝ)) * ((∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i))) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hcard : (S.card : ℝ) ≤ (1 - δ) * μ := (Finset.mem_filter.mp hS).2
          have hSsub : S ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hw : 0 ≤ (∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i)) :=
            mul_nonneg (Finset.prod_nonneg fun i hi => hp0 i (hSsub hi))
              (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hp1 i (Finset.mem_sdiff.mp hi).1))
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith)) hw
      _ ≤ ∑ S ∈ I.powerset,
            Real.exp (-δ * (S.card : ℝ)) * ((∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ => ?_
          have hSsub : S ⊆ I := Finset.mem_powerset.mp hS
          exact mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (Finset.prod_nonneg fun i hi => hp0 i (hSsub hi))
              (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hp1 i (Finset.mem_sdiff.mp hi).1)))
  -- Step 2: Factorize MGF using `sum_powerset_prod_mul_prod_sdiff`.
  have hmgf_eq :
      ∑ S ∈ I.powerset,
          Real.exp (-δ * (S.card : ℝ)) * ((∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i))) =
        ∏ i ∈ I, (Real.exp (-δ) * p i + (1 - p i)) := by
    rw [← sum_powerset_prod_mul_prod_sdiff I (fun i => Real.exp (-δ) * p i) (fun i => 1 - p i)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_natCast_mul]
    ring_nf
  -- Step 3: Upper-bound each factor `1 - p i * (1 - exp (-δ)) ≤ exp (-p i * (1 - exp (-δ)))`.
  have hmgf_le :
      ∏ i ∈ I, (Real.exp (-δ) * p i + (1 - p i)) ≤
        Real.exp (-μ * (1 - Real.exp (-δ))) := by
    have hterm : ∀ i ∈ I,
        Real.exp (-δ) * p i + (1 - p i) ≤ Real.exp (-p i * (1 - Real.exp (-δ))) := by
      intro i _
      have h := Real.add_one_le_exp (-p i * (1 - Real.exp (-δ)))
      linarith
    have hnonneg : ∀ i ∈ I, 0 ≤ Real.exp (-δ) * p i + (1 - p i) := by
      intro i hi
      have h1 : 0 ≤ Real.exp (-δ) * p i := mul_nonneg (Real.exp_pos _).le (hp0 i hi)
      have h2 : 0 ≤ 1 - p i := sub_nonneg.mpr (hp1 i hi)
      linarith
    calc ∏ i ∈ I, (Real.exp (-δ) * p i + (1 - p i))
        ≤ ∏ i ∈ I, Real.exp (-p i * (1 - Real.exp (-δ))) :=
          prod_le_prod_nonneg I _ _ hnonneg hterm
      _ = Real.exp (∑ i ∈ I, (-p i * (1 - Real.exp (-δ)))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-μ * (1 - Real.exp (-δ))) := by
          congr 1
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  -- Step 4: Divide by `exp (-δ * (1 - δ) * μ)` and apply `exp_neg_le_one_sub_add_sq_div_two`.
  have hdiv :
      ∑ S ∈ I.powerset.filter (fun S => (S.card : ℝ) ≤ (1 - δ) * μ),
          (∏ i ∈ S, p i) * (∏ i ∈ I \ S, (1 - p i)) ≤
        Real.exp (-μ * (1 - Real.exp (-δ))) / Real.exp (-δ * ((1 - δ) * μ)) := by
    rw [le_div_iff₀ hexp_pos, mul_comm]
    exact hmarkov.trans (hmgf_eq.le.trans hmgf_le)
  refine hdiv.trans ?_
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hexp_bound := exp_neg_le_one_sub_add_sq_div_two hδ
  nlinarith

/-- Elementary natural-number bound: if `b + c ≤ m`, then `2 * (b * c) ≤ m * (m - 1)`. -/
private lemma two_mul_mul_le_mul_pred {b c m : ℕ} (h : b + c ≤ m) :
    2 * (b * c) ≤ m * (m - 1) := by
  cases b with
  | zero => simp
  | succ b' =>
    cases c with
    | zero => simp
    | succ c' =>
      have hm : b' + c' + 2 ≤ m := by omega
      have h1 : 2 * ((b' + 1) * (c' + 1)) ≤ (b' + c' + 2) * (b' + c' + 1) := by nlinarith
      have h2 : (b' + c' + 2) * (b' + c' + 1) ≤ m * (m - 1) :=
        Nat.mul_le_mul hm (by omega)
      exact h1.trans h2

/-- **Exact Disjoint-Pair Chain Rule (Step 3, Lemma 3.4)**:
For any `k : ℕ`, any finite set `U` of size `m`, disjoint `B, C ⊆ U` of sizes `b, c` with
`2 * k ≤ b` and `2 * k ≤ c`, and any injective list of `2 * k` slot indices (represented as
`k` disjoint pairs `(i_t, j_t)` in `Fin m`), the number of bijections `σ : Fin m ≃ U` that
avoid `((σ i_t ∈ B ∧ σ j_t ∈ C) ∨ (σ i_t ∈ C ∧ σ j_t ∈ B))` for all `t : Fin k` is at most
`m! * (1 - 2 * ((b - 2 * k) * (c - 2 * k) : ℝ) / (m * (m - 1) : ℝ)) ^ k`. -/
theorem card_avoid_disjointPairs_le :
    ∀ (k : ℕ) {α : Type*} [DecidableEq α] (U B C : Finset α),
      B ⊆ U → C ⊆ U → Disjoint B C →
      2 * k ≤ B.card → 2 * k ≤ C.card →
      ∀ (pairs : Fin k → Fin U.card × Fin U.card),
        (∀ t, (pairs t).1 ≠ (pairs t).2) →
        (∀ t₁ t₂, t₁ ≠ t₂ →
          (pairs t₁).1 ≠ (pairs t₂).1 ∧ (pairs t₁).1 ≠ (pairs t₂).2 ∧
          (pairs t₁).2 ≠ (pairs t₂).1 ∧ (pairs t₁).2 ≠ (pairs t₂).2) →
        ((Finset.univ.filter fun σ : Fin U.card ≃ U =>
            ∀ t : Fin k,
              ¬ (((σ (pairs t).1).val ∈ B ∧ (σ (pairs t).2).val ∈ C) ∨
                 ((σ (pairs t).1).val ∈ C ∧ (σ (pairs t).2).val ∈ B))).card : ℝ) ≤
          (U.card.factorial : ℝ) *
            (1 - 2 * (((B.card - 2 * k) * (C.card - 2 * k) : ℕ) : ℝ) /
              ((U.card * (U.card - 1) : ℕ) : ℝ)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro α _ U B C _ _ _ _ _ pairs _ _
    simp only [pow_zero, mul_one]
    have hcard : Fintype.card (Fin U.card ≃ U) = U.card.factorial := by
      have e : (Fin U.card ≃ U) ≃ Equiv.Perm (Fin U.card) :=
        Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (Fintype.card_coe U))
      rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
    have hle :
        (Finset.univ.filter fun σ : Fin U.card ≃ U =>
          ∀ t : Fin 0, ¬ (((σ (pairs t).1).val ∈ B ∧ (σ (pairs t).2).val ∈ C) ∨
            ((σ (pairs t).1).val ∈ C ∧ (σ (pairs t).2).val ∈ B))).card ≤ U.card.factorial := by
      calc _ ≤ (Finset.univ : Finset (Fin U.card ≃ U)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = U.card.factorial := by rw [Finset.card_univ, hcard]
    exact_mod_cast hle
  | succ k ih =>
    intro α _ U B C hBU hCU hBC hBk hCk pairs hne hdisj
    have hBC_card : B.card + C.card ≤ U.card := by
      rw [← Finset.card_union_of_disjoint hBC]
      exact Finset.card_le_card (Finset.union_subset hBU hCU)
    have hm4 : 4 ≤ U.card := by omega
    have hden_pos : (0 : ℝ) < ((U.card * (U.card - 1) : ℕ) : ℝ) := by
      have : 0 < U.card * (U.card - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    set i₀ : Fin U.card := (pairs (Fin.last k)).1
    set j₀ : Fin U.card := (pairs (Fin.last k)).2
    have hij₀ : i₀ ≠ j₀ := hne (Fin.last k)
    let GoodPairs : Finset (α × α) :=
      (U ×ˢ U).filter fun p => p.1 ≠ p.2 ∧ ¬ ((p.1 ∈ B ∧ p.2 ∈ C) ∨ (p.1 ∈ C ∧ p.2 ∈ B))
    have hGoodPairs_card : GoodPairs.card = U.card * (U.card - 1) - 2 * (B.card * C.card) := by
      have hOffDiag : ((U ×ˢ U).filter fun p => p.1 ≠ p.2).card = U.card * (U.card - 1) := by
        have : (U ×ˢ U).filter (fun p => p.1 ≠ p.2) = U.offDiag := by
          ext ⟨x, y⟩; simp [Finset.mem_offDiag, and_assoc]
        rw [this, Finset.offDiag_card]
        cases hU : U.card with
        | zero => omega
        | succ m =>
          change (m + 1) * (m + 1) - (m + 1) = (m + 1) * m
          rw [Nat.mul_succ, Nat.add_sub_cancel]
      have hBad1 : (B ×ˢ C).card = B.card * C.card := Finset.card_product B C
      have hBad2 : (C ×ˢ B).card = C.card * B.card := Finset.card_product C B
      have hDisjBad : Disjoint (B ×ˢ C) (C ×ˢ B) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
      have hBadSub : (B ×ˢ C) ∪ (C ×ˢ B) ⊆ (U ×ˢ U).filter (fun p => p.1 ≠ p.2) := by
        intro ⟨x, y⟩ h
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact Finset.mem_product.mpr ⟨hBU (Finset.mem_product.mp h1).1,
              hCU (Finset.mem_product.mp h1).2⟩
          · exact Finset.mem_product.mpr ⟨hCU (Finset.mem_product.mp h2).1,
              hBU (Finset.mem_product.mp h2).2⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · intro heq
            exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp h1).1
              (heq ▸ (Finset.mem_product.mp h1).2)
          · intro heq
            exact Finset.disjoint_left.mp hBC (heq ▸ (Finset.mem_product.mp h2).2)
              (Finset.mem_product.mp h2).1
      have hEq : GoodPairs = ((U ×ˢ U).filter fun p => p.1 ≠ p.2) \ ((B ×ˢ C) ∪ (C ×ˢ B)) := by
        ext ⟨x, y⟩
        simp only [GoodPairs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_product]
        tauto
      rw [hEq, Finset.card_sdiff_of_subset hBadSub, hOffDiag,
        Finset.card_union_of_disjoint hDisjBad, hBad1, hBad2]
      ring_nf
    let AvoidAll := Finset.univ.filter fun σ : Fin U.card ≃ U =>
      ∀ t : Fin (k + 1),
        ¬ (((σ (pairs t).1).val ∈ B ∧ (σ (pairs t).2).val ∈ C) ∨
           ((σ (pairs t).1).val ∈ C ∧ (σ (pairs t).2).val ∈ B))
    have hfiber_sum :
        AvoidAll.card =
          ∑ p ∈ GoodPairs,
            (AvoidAll.filter fun σ => (σ i₀).val = p.1 ∧ (σ j₀).val = p.2).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hσ
          refine ⟨((σ i₀).val, (σ j₀).val), ?_, hσ, rfl, rfl⟩
          have hlast := (Finset.mem_filter.mp hσ).2 (Fin.last k)
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(σ i₀).property, (σ j₀).property⟩, ?_, hlast⟩
          intro heq
          exact hij₀ (σ.injective (Subtype.ext heq))
        · rintro ⟨_, _, hσ, _, _⟩; exact hσ
      · intro p₁ _ p₂ _ hne_p
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        exact hne_p (Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2))
    set q : ℝ :=
      1 - 2 * (((B.card - 2 * (k + 1)) * (C.card - 2 * (k + 1)) : ℕ) : ℝ) /
        ((U.card * (U.card - 1) : ℕ) : ℝ)
    have hq_nonneg : 0 ≤ q := by
      dsimp only [q]
      rw [sub_nonneg, div_le_one hden_pos]
      have h1 : 2 * ((B.card - 2 * (k + 1)) * (C.card - 2 * (k + 1))) ≤
          U.card * (U.card - 1) :=
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))).trans
          (two_mul_mul_le_mul_pred hBC_card)
      exact_mod_cast h1
    have hfiber_le : ∀ p ∈ GoodPairs,
        ((AvoidAll.filter fun σ => (σ i₀).val = p.1 ∧ (σ j₀).val = p.2).card : ℝ) ≤
          ((U.card - 2).factorial : ℝ) * q ^ k := by
      intro p hp
      obtain ⟨hpUU, hpne, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1U, hp2U⟩ := Finset.mem_product.mp hpUU
      let U' : Finset α := (U.erase p.1).erase p.2
      have hp2_in : p.2 ∈ U.erase p.1 := Finset.mem_erase.mpr ⟨hpne.symm, hp2U⟩
      have hU'_card : U'.card = U.card - 2 := by
        rw [Finset.card_erase_of_mem hp2_in, Finset.card_erase_of_mem hp1U]; omega
      let B' : Finset α := B ∩ U'
      let C' : Finset α := C ∩ U'
      have hB'U' : B' ⊆ U' := Finset.inter_subset_right
      have hC'U' : C' ⊆ U' := Finset.inter_subset_right
      have hB'C' : Disjoint B' C' := hBC.mono Finset.inter_subset_left Finset.inter_subset_left
      have hB'_card : B.card - 2 ≤ B'.card := by
        have h1 : (B \ U') ⊆ {p.1, p.2} := by
          intro x hx
          obtain ⟨hxB, hxnot⟩ := Finset.mem_sdiff.mp hx
          simp only [U', Finset.mem_erase, not_and_or, not_not] at hxnot
          rcases hxnot with rfl | (rfl | hxnotU)
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert_self _ _
          · exact absurd (hBU hxB) hxnotU
        have h2 : (B \ U').card ≤ 2 :=
          (Finset.card_le_card h1).trans Finset.card_le_two
        have h3 : B.card = B'.card + (B \ U').card := (Finset.card_inter_add_card_sdiff B U').symm
        omega
      have hC'_card : C.card - 2 ≤ C'.card := by
        have h1 : (C \ U') ⊆ {p.1, p.2} := by
          intro x hx
          obtain ⟨hxC, hxnot⟩ := Finset.mem_sdiff.mp hx
          simp only [U', Finset.mem_erase, not_and_or, not_not] at hxnot
          rcases hxnot with rfl | (rfl | hxnotU)
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert_self _ _
          · exact absurd (hCU hxC) hxnotU
        have h2 : (C \ U').card ≤ 2 :=
          (Finset.card_le_card h1).trans Finset.card_le_two
        have h3 : C.card = C'.card + (C \ U').card := (Finset.card_inter_add_card_sdiff C U').symm
        omega
      let DomRest : Finset (Fin U.card) := (Finset.univ.erase i₀).erase j₀
      have hDom_card : DomRest.card = U'.card := by
        have hj₀_in : j₀ ∈ (Finset.univ : Finset (Fin U.card)).erase i₀ :=
          Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hj₀_in, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, hU'_card]; omega
      let eDom : Fin U'.card ≃ DomRest :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hDom_card])).symm
      have hmemDom : ∀ (t : Fin k), (pairs t.castSucc).1 ∈ DomRest ∧
          (pairs t.castSucc).2 ∈ DomRest := by
        intro t
        have hlt : t.castSucc ≠ Fin.last k := Fin.castSucc_ne_last t
        have hd := hdisj t.castSucc (Fin.last k) hlt
        exact ⟨Finset.mem_erase.mpr ⟨hd.2.1, Finset.mem_erase.mpr ⟨hd.1, Finset.mem_univ _⟩⟩,
          Finset.mem_erase.mpr ⟨hd.2.2.2, Finset.mem_erase.mpr ⟨hd.2.2.1, Finset.mem_univ _⟩⟩⟩
      let pairs' : Fin k → Fin U'.card × Fin U'.card := fun t =>
        (eDom.symm ⟨(pairs t.castSucc).1, (hmemDom t).1⟩,
         eDom.symm ⟨(pairs t.castSucc).2, (hmemDom t).2⟩)
      have hne' : ∀ t, (pairs' t).1 ≠ (pairs' t).2 := by
        intro t h
        have := congrArg (fun x => (eDom x).val) h
        simp only [pairs', Equiv.apply_symm_apply] at this
        exact hne t.castSucc this
      have hdisj' : ∀ t₁ t₂, t₁ ≠ t₂ →
          (pairs' t₁).1 ≠ (pairs' t₂).1 ∧ (pairs' t₁).1 ≠ (pairs' t₂).2 ∧
          (pairs' t₁).2 ≠ (pairs' t₂).1 ∧ (pairs' t₁).2 ≠ (pairs' t₂).2 := by
        intro t₁ t₂ ht
        have h := hdisj t₁.castSucc t₂.castSucc (fun heq => ht (Fin.castSucc_inj.mp heq))
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          have := congrArg (fun x => (eDom x).val) heq <;>
          simp only [pairs', Equiv.apply_symm_apply] at this
        · exact h.1 this
        · exact h.2.1 this
        · exact h.2.2.1 this
        · exact h.2.2.2 this
      let Avoid' := Finset.univ.filter fun τ : Fin U'.card ≃ U' =>
        ∀ t : Fin k,
          ¬ (((τ (pairs' t).1).val ∈ B' ∧ (τ (pairs' t).2).val ∈ C') ∨
             ((τ (pairs' t).1).val ∈ C' ∧ (τ (pairs' t).2).val ∈ B'))
      have hcard_le_avoid' :
          (AvoidAll.filter fun σ => (σ i₀).val = p.1 ∧ (σ j₀).val = p.2).card ≤ Avoid'.card := by
        have hrest_mem : ∀ (σ : Fin U.card ≃ U),
            (σ i₀).val = p.1 → (σ j₀).val = p.2 → ∀ x : Fin U'.card,
              (σ (eDom x).val).val ∈ U' := by
          intro σ h1 h2 x
          have hxDom := (eDom x).property
          have hne_j : (eDom x).val ≠ j₀ := (Finset.mem_erase.mp hxDom).1
          have hne_i : (eDom x).val ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hxDom).2).1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (σ (eDom x).val).property⟩⟩
          · intro heq; exact hne_j (σ.injective (Subtype.ext (heq.trans h2.symm)))
          · intro heq; exact hne_i (σ.injective (Subtype.ext (heq.trans h1.symm)))
        let restrictEquiv : ∀ (σ : Fin U.card ≃ U),
            (σ i₀).val = p.1 → (σ j₀).val = p.2 → (Fin U'.card ≃ U') := fun σ h1 h2 =>
          Equiv.ofBijective (fun x : Fin U'.card => ⟨(σ (eDom x).val).val, hrest_mem σ h1 h2 x⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ heq => by
              have hval : (σ (eDom x₁).val).val = (σ (eDom x₂).val).val :=
                congrArg (Subtype.val : U' → α) heq
              exact eDom.injective (Subtype.ext (σ.injective (Subtype.ext hval))),
              by rw [Fintype.card_fin, Fintype.card_coe]⟩)
        let fMap : (Fin U.card ≃ U) → (Fin U'.card ≃ U') := fun σ =>
          if h : (σ i₀).val = p.1 ∧ (σ j₀).val = p.2 then restrictEquiv σ h.1 h.2
          else (Fintype.equivFinOfCardEq (Fintype.card_coe U')).symm
        refine Finset.card_le_card_of_injOn fMap ?_ ?_
        · intro σ hσ
          obtain ⟨hσA, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hσ)
          have hfσ : fMap σ = restrictEquiv σ h1 h2 := by
            simp only [fMap, h1, h2, and_self, ↓reduceDIte]
          rw [hfσ]
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩)
          have ht := (Finset.mem_filter.mp hσA).2 t.castSucc
          simp only [restrictEquiv, Equiv.ofBijective_apply, pairs', Equiv.apply_symm_apply]
          rintro (⟨hB1, hC2⟩ | ⟨hC1, hB2⟩)
          · exact ht (Or.inl ⟨(Finset.mem_inter.mp hB1).1, (Finset.mem_inter.mp hC2).1⟩)
          · exact ht (Or.inr ⟨(Finset.mem_inter.mp hC1).1, (Finset.mem_inter.mp hB2).1⟩)
        · intro σ₁ hσ₁ σ₂ hσ₂ hEq
          obtain ⟨_, h1₁, h2₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hσ₁)
          obtain ⟨_, h1₂, h2₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hσ₂)
          have hf1 : fMap σ₁ = restrictEquiv σ₁ h1₁ h2₁ := by
            simp only [fMap, h1₁, h2₁, and_self, ↓reduceDIte]
          have hf2 : fMap σ₂ = restrictEquiv σ₂ h1₂ h2₂ := by
            simp only [fMap, h1₂, h2₂, and_self, ↓reduceDIte]
          rw [hf1, hf2] at hEq
          ext x
          by_cases hx1 : x = i₀
          · subst hx1; exact h1₁.trans h1₂.symm
          · by_cases hx2 : x = j₀
            · subst hx2; exact h2₁.trans h2₂.symm
            · have hxDom : x ∈ DomRest :=
                Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩⟩
              have hval := congrArg (fun τ : Fin U'.card ≃ U' =>
                (τ (eDom.symm ⟨x, hxDom⟩)).val) hEq
              simpa [restrictEquiv] using hval
      have hIH := ih U' B' C' hB'U' hC'U' hB'C' (by omega) (by omega) pairs' hne' hdisj'
      have hfrac_le :
          1 - 2 * (((B'.card - 2 * k) * (C'.card - 2 * k) : ℕ) : ℝ) /
            ((U'.card * (U'.card - 1) : ℕ) : ℝ) ≤ q := by
        dsimp only [q]
        apply sub_le_sub_left
        have hnum : (B.card - 2 * (k + 1)) * (C.card - 2 * (k + 1)) ≤
            (B'.card - 2 * k) * (C'.card - 2 * k) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hden' : U'.card * (U'.card - 1) ≤ U.card * (U.card - 1) := by
          rw [hU'_card]; exact Nat.mul_le_mul (by omega) (by omega)
        have hden'_pos : (0 : ℝ) < ((U'.card * (U'.card - 1) : ℕ) : ℝ) := by
          rw [hU'_card]
          have : 0 < (U.card - 2) * (U.card - 2 - 1) := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        calc 2 * (((B.card - 2 * (k + 1)) * (C.card - 2 * (k + 1)) : ℕ) : ℝ) /
              ((U.card * (U.card - 1) : ℕ) : ℝ)
            ≤ 2 * (((B'.card - 2 * k) * (C'.card - 2 * k) : ℕ) : ℝ) /
              ((U.card * (U.card - 1) : ℕ) : ℝ) := by
                apply div_le_div_of_nonneg_right _ hden_pos.le
                have : (((B.card - 2 * (k + 1)) * (C.card - 2 * (k + 1)) : ℕ) : ℝ) ≤
                    (((B'.card - 2 * k) * (C'.card - 2 * k) : ℕ) : ℝ) := by exact_mod_cast hnum
                linarith
          _ ≤ 2 * (((B'.card - 2 * k) * (C'.card - 2 * k) : ℕ) : ℝ) /
              ((U'.card * (U'.card - 1) : ℕ) : ℝ) := by
                apply div_le_div_of_nonneg_left (by positivity) hden'_pos
                exact_mod_cast hden'
      have hbase_nonneg :
          0 ≤ 1 - 2 * (((B'.card - 2 * k) * (C'.card - 2 * k) : ℕ) : ℝ) /
            ((U'.card * (U'.card - 1) : ℕ) : ℝ) := by
        have hden'_pos : (0 : ℝ) < ((U'.card * (U'.card - 1) : ℕ) : ℝ) := by
          rw [hU'_card]
          have : 0 < (U.card - 2) * (U.card - 2 - 1) := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        rw [sub_nonneg, div_le_one hden'_pos]
        have hB'C'_sum : B'.card + C'.card ≤ U'.card := by
          rw [← Finset.card_union_of_disjoint hB'C']
          exact Finset.card_le_card (Finset.union_subset hB'U' hC'U')
        have hle2 : 2 * ((B'.card - 2 * k) * (C'.card - 2 * k)) ≤ U'.card * (U'.card - 1) :=
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))).trans
            (two_mul_mul_le_mul_pred hB'C'_sum)
        exact_mod_cast hle2
      calc ((AvoidAll.filter fun σ => (σ i₀).val = p.1 ∧ (σ j₀).val = p.2).card : ℝ)
          ≤ (Avoid'.card : ℝ) := by exact_mod_cast hcard_le_avoid'
        _ ≤ (U'.card.factorial : ℝ) *
              (1 - 2 * (((B'.card - 2 * k) * (C'.card - 2 * k) : ℕ) : ℝ) /
                ((U'.card * (U'.card - 1) : ℕ) : ℝ)) ^ k := hIH
        _ ≤ (U'.card.factorial : ℝ) * q ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nonneg hfrac_le k)
                (Nat.cast_nonneg _)
        _ = ((U.card - 2).factorial : ℝ) * q ^ k := by rw [hU'_card]
    have hsum :
        (AvoidAll.card : ℝ) ≤ (GoodPairs.card : ℝ) * (((U.card - 2).factorial : ℝ) * q ^ k) := by
      rw [hfiber_sum, Nat.cast_sum]
      calc ∑ p ∈ GoodPairs,
              ((AvoidAll.filter fun σ => (σ i₀).val = p.1 ∧ (σ j₀).val = p.2).card : ℝ)
          ≤ ∑ _p ∈ GoodPairs, (((U.card - 2).factorial : ℝ) * q ^ k) :=
            Finset.sum_le_sum hfiber_le
        _ = (GoodPairs.card : ℝ) * (((U.card - 2).factorial : ℝ) * q ^ k) := by simp
    have hGood_le : (GoodPairs.card : ℝ) ≤ ((U.card * (U.card - 1) : ℕ) : ℝ) * q := by
      dsimp only [q]
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hden_pos.ne', hGoodPairs_card]
      have hbc_le : 2 * (B.card * C.card) ≤ U.card * (U.card - 1) :=
        two_mul_mul_le_mul_pred hBC_card
      rw [Nat.cast_sub hbc_le]
      have hsub : (B.card - 2 * (k + 1)) * (C.card - 2 * (k + 1)) ≤ B.card * C.card :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      have hsubR : (((B.card - 2 * (k + 1)) * (C.card - 2 * (k + 1)) : ℕ) : ℝ) ≤
          ((B.card * C.card : ℕ) : ℝ) := by exact_mod_cast hsub
      push_cast at hsubR ⊢
      linarith
    have hfact : ((U.card * (U.card - 1) : ℕ) : ℝ) * ((U.card - 2).factorial : ℝ) =
        (U.card.factorial : ℝ) := by
      have hN : U.card * (U.card - 1) * (U.card - 2).factorial = U.card.factorial := by
        obtain ⟨m, hm⟩ : ∃ m, U.card = m + 2 := ⟨U.card - 2, by omega⟩
        rw [hm]
        simp [Nat.factorial_succ]
        ring
      exact_mod_cast hN
    calc (AvoidAll.card : ℝ)
        ≤ (GoodPairs.card : ℝ) * (((U.card - 2).factorial : ℝ) * q ^ k) := hsum
      _ ≤ (((U.card * (U.card - 1) : ℕ) : ℝ) * q) * (((U.card - 2).factorial : ℝ) * q ^ k) :=
            mul_le_mul_of_nonneg_right hGood_le
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_nonneg k))
      _ = (((U.card * (U.card - 1) : ℕ) : ℝ) * ((U.card - 2).factorial : ℝ)) * (q ^ k * q) := by
            ring
      _ = (U.card.factorial : ℝ) * q ^ (k + 1) := by rw [hfact, pow_succ]

end ConeGapChernoff

end Rwd
