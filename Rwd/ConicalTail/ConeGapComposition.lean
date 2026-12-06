/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Rwd.ConicalTail.ConeGapChernoff

/-!
# Finite-`n` Weak-Composition Gap-Run Length Bound via Exact Geometric Conditioning

Formalizes **Step 3, Lemma 3.2** (Finite-`n` Gap-Run Length Bound in `S_n`) completely
elementarily, with zero infinite measure theory and zero Stirling approximations:

1. `negBinom_mode_ge_one_div`: for `1 ≤ m` and `N : ℕ`, with `p = m / (N + m)`,
   $$\binom{N + m - 1}{m - 1} p^m (1 - p)^N \ge \frac{1}{(N + m)(N + m + 1)}.$$
2. `card_weakComp_smallGaps_le`: for `1 ≤ m`, `1 ≤ N`, `1 ≤ L₀`, `p = m / (N + m)`,
   `ρ = ∑ ℓ ∈ Finset.Icc 1 L₀, p * (1 - p)^ℓ`, and any `δ ≥ 0`:
   $$\left|\left\{L : \mathrm{Fin}\,m \to \mathrm{Fin}\,(N + 1) \;\middle|\;
       \sum_j L_j = N \;\land\; |\{j : 1 \le L_j \le L_0\}| \le (1 - \delta) m \rho\right\}\right|$$
   $$\le (N + m)(N + m + 1) \binom{N + m - 1}{m - 1}
     \exp\!\left(-\frac{\delta^2 m \rho}{2}\right).$$
-/

@[expose] public section

namespace Rwd

namespace ConeGapComposition

open ConeGapCrossing ConeGapChernoff

/-- Truncated geometric sum bound: for `0 < p ≤ 1`,
`∑ ℓ ∈ Finset.range (N + 1), p * (1 - p) ^ ℓ ≤ 1`. -/
lemma sum_geom_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (N : ℕ) :
    ∑ ℓ ∈ Finset.range (N + 1), p * (1 - p) ^ ℓ ≤ 1 := by
  rw [← Finset.mul_sum]
  have hne : 1 - p ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have h1 : p * (((1 - p) ^ (N + 1) - 1) / (1 - p - 1)) = 1 - (1 - p) ^ (N + 1) := by
    have hp_neg : 1 - p - 1 = -p := by ring
    rw [hp_neg]
    field_simp [hp0.ne']
    ring
  rw [h1]
  have hpow : 0 ≤ (1 - p) ^ (N + 1) := pow_nonneg (by linarith) _
  linarith

/-- **Negative-Binomial Mode Pigeonhole Lower Bound**:
For `1 ≤ m` and any `N : ℕ`, with `n = N + m` and `p = m / n`:
`((n * (n + 1) : ℝ))⁻¹ ≤ C(N + m - 1, m - 1) * p^m * (1 - p)^N`. -/
theorem negBinom_mode_ge_one_div {m N : ℕ} (hm : 1 ≤ m) :
    (((N + m : ℝ) * (N + m + 1 : ℝ)))⁻¹ ≤
      (((N + m - 1).choose (m - 1) : ℕ) : ℝ) *
        ((m : ℝ) / (N + m : ℝ)) ^ m * (1 - (m : ℝ) / (N + m : ℝ)) ^ N := by
  have hn : 1 ≤ N + m := by omega
  have hmn : m ≤ N + m := by omega
  have hn_pos : (0 : ℝ) < (N + m : ℝ) := by exact_mod_cast (show 0 < N + m by omega)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbin := binomial_mode_ge_one_div_succ hn hmn
  have hsub : N + m - m = N := by omega
  rw [hsub] at hbin
  have habsorb : m * (N + m).choose m = (N + m) * (N + m - 1).choose (m - 1) := by
    have h := Nat.add_one_mul_choose_eq (N + m - 1) (m - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm] at h
    linarith
  have habsorbR : (m : ℝ) * (((N + m).choose m : ℕ) : ℝ) =
      (N + m : ℝ) * (((N + m - 1).choose (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast habsorb
  have hchoose_eq : (((N + m - 1).choose (m - 1) : ℕ) : ℝ) =
      ((m : ℝ) / (N + m : ℝ)) * (((N + m).choose m : ℕ) : ℝ) := by
    field_simp [hn_pos.ne']
    linarith
  rw [hchoose_eq]
  have hcast : ((N + m : ℕ) : ℝ) = (N + m : ℝ) := by push_cast; rfl
  rw [hcast] at hbin
  have hm_div : ((N + m : ℝ))⁻¹ ≤ (m : ℝ) / (N + m : ℝ) := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hm_ge1 hn_pos.le
  calc (((N + m : ℝ) * (N + m + 1 : ℝ)))⁻¹
      = ((N + m : ℝ))⁻¹ * ((N + m + 1 : ℝ))⁻¹ := mul_inv _ _
    _ ≤ ((m : ℝ) / (N + m : ℝ)) *
          ((((N + m).choose m : ℕ) : ℝ) * ((m : ℝ) / (N + m : ℝ)) ^ m *
            (1 - (m : ℝ) / (N + m : ℝ)) ^ N) := by
          apply mul_le_mul hm_div hbin (by positivity) (by positivity)
    _ = ((m : ℝ) / (N + m : ℝ)) * (((N + m).choose m : ℕ) : ℝ) *
          ((m : ℝ) / (N + m : ℝ)) ^ m * (1 - (m : ℝ) / (N + m : ℝ)) ^ N := by ring

/-- Nonnegative product monotonicity over a `Finset`. -/
private lemma prod_le_prod_of_nonneg' {ι : Type*} (I : Finset ι) (f g : ι → ℝ)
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

/-- **Finite-`n` Weak-Composition Gap-Run Length Bound (Step 3, Lemma 3.2)**:
Let `m ≥ 1`, `N ≥ 1`, `L₀ ≥ 1`, `p = m / (N + m)`, and `ρ = ∑ ℓ ∈ Icc 1 L₀, p * (1 - p)^ℓ`.
Then for any `δ ≥ 0`, the number of weak compositions `L : Fin m → Fin (N + 1)` of `N` with
`#{j | 1 ≤ L j ≤ L₀} ≤ (1 - δ) * m * ρ` is at most
`(N + m) * (N + m + 1) * C(N + m - 1, m - 1) * exp (-δ^2 * m * ρ / 2)`. -/
theorem card_weakComp_smallGaps_le {m N L₀ : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let p : ℝ := (m : ℝ) / (N + m : ℝ)
    let ρ : ℝ := ∑ ℓ ∈ Finset.Icc 1 L₀, p * (1 - p) ^ ℓ
    ((Finset.univ.filter fun L : Fin m → Fin (N + 1) =>
        (∑ j : Fin m, (L j).val) = N ∧
        (((Finset.univ.filter fun j : Fin m => 1 ≤ (L j).val ∧ (L j).val ≤ L₀).card : ℝ) ≤
          (1 - δ) * (m : ℝ) * ρ)).card : ℝ) ≤
      (N + m : ℝ) * (N + m + 1 : ℝ) * (((N + m - 1).choose (m - 1) : ℕ) : ℝ) *
        Real.exp (-(δ ^ 2 * ((m : ℝ) * ρ)) / 2) := by
  intro p ρ
  have hn_pos : (0 : ℝ) < (N + m : ℝ) := by positivity
  have hp0 : 0 < p := div_pos (by positivity) hn_pos
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hn_pos]; linarith [show (0 : ℝ) ≤ N by positivity]
  have hq0 : 0 < 1 - p := by
    dsimp only [p]; rw [sub_pos, div_lt_one hn_pos]
    have hNpos : (0 : ℝ) < N := by positivity
    linarith
  let E : Finset (Fin m → Fin (N + 1)) :=
    Finset.univ.filter fun L =>
      (∑ j : Fin m, (L j).val) = N ∧
      (((Finset.univ.filter fun j : Fin m => 1 ≤ (L j).val ∧ (L j).val ≤ L₀).card : ℝ) ≤
        (1 - δ) * (m : ℝ) * ρ)
  let w : (Fin m → Fin (N + 1)) → ℝ := fun L => ∏ j : Fin m, p * (1 - p) ^ (L j).val
  have hw_eq : ∀ L ∈ E, w L = p ^ m * (1 - p) ^ N := by
    intro L hL
    have hsumL : (∑ j : Fin m, (L j).val) = N := (Finset.mem_filter.mp hL).2.1
    dsimp only [w]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, hsumL]
  have hE_weight : (E.card : ℝ) * (p ^ m * (1 - p) ^ N) = ∑ L ∈ E, w L := by
    rw [Finset.sum_congr rfl hw_eq, Finset.sum_const, nsmul_eq_mul]
  let smallSet : (Fin m → Fin (N + 1)) → Finset (Fin m) := fun L =>
    Finset.univ.filter fun j : Fin m => 1 ≤ (L j).val ∧ (L j).val ≤ L₀
  let LowS : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Fin m)).powerset.filter fun S =>
      (S.card : ℝ) ≤ (1 - δ) * (m : ℝ) * ρ
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun ℓ _ => mul_nonneg hp0.le (pow_nonneg hq0.le ℓ)
  have hρ1 : ρ ≤ 1 := by
    have hsub_range : Finset.Icc 1 L₀ ⊆ Finset.range (L₀ + 1) := by
      intro ℓ hℓ
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hℓ).2; omega)
    calc ρ = ∑ ℓ ∈ Finset.Icc 1 L₀, p * (1 - p) ^ ℓ := rfl
      _ ≤ ∑ ℓ ∈ Finset.range (L₀ + 1), p * (1 - p) ^ ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun ℓ _ _ =>
              mul_nonneg hp0.le (pow_nonneg hq0.le ℓ)
      _ ≤ 1 := sum_geom_le_one hp0 hp1 L₀
  let A_in : Finset (Fin (N + 1)) :=
    Finset.univ.filter fun x : Fin (N + 1) => 1 ≤ x.val ∧ x.val ≤ L₀
  let A_out : Finset (Fin (N + 1)) :=
    Finset.univ.filter fun x : Fin (N + 1) => ¬ (1 ≤ x.val ∧ x.val ≤ L₀)
  have hA_in_le : ∑ x ∈ A_in, p * (1 - p) ^ x.val ≤ ρ := by
    have hinj : ∀ x ∈ A_in, x.val ∈ Finset.Icc 1 L₀ := fun x hx =>
      Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2
    calc ∑ x ∈ A_in, p * (1 - p) ^ x.val
        = ∑ ℓ ∈ A_in.image Fin.val, p * (1 - p) ^ ℓ := by
            rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 L₀, p * (1 - p) ^ ℓ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ℓ _ _ =>
              mul_nonneg hp0.le (pow_nonneg hq0.le ℓ)
            intro ℓ hℓ
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hℓ
            exact hinj x hx
  have hA_out_le : ∑ x ∈ A_out, p * (1 - p) ^ x.val ≤ 1 - ρ := by
    let Mmax : ℕ := max N L₀
    have hdisj : Disjoint (A_out.image Fin.val) (Finset.Icc 1 L₀) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp hx).2 (Finset.mem_Icc.mp h2)
    have hsub : (A_out.image Fin.val) ∪ Finset.Icc 1 L₀ ⊆ Finset.range (Mmax + 1) := by
      intro ℓ hℓ
      rcases Finset.mem_union.mp hℓ with h1 | h2
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_range.mpr (by have := x.isLt; omega)
      · exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp h2).2; omega)
    have hsum_le :
        (∑ x ∈ A_out, p * (1 - p) ^ x.val) + ρ ≤ 1 := by
      calc (∑ x ∈ A_out, p * (1 - p) ^ x.val) + ρ
          = (∑ ℓ ∈ A_out.image Fin.val, p * (1 - p) ^ ℓ) +
              ∑ ℓ ∈ Finset.Icc 1 L₀, p * (1 - p) ^ ℓ := by
                rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
        _ = ∑ ℓ ∈ (A_out.image Fin.val) ∪ Finset.Icc 1 L₀, p * (1 - p) ^ ℓ :=
              (Finset.sum_union hdisj).symm
        _ ≤ ∑ ℓ ∈ Finset.range (Mmax + 1), p * (1 - p) ^ ℓ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ =>
                mul_nonneg hp0.le (pow_nonneg hq0.le ℓ)
        _ ≤ 1 := sum_geom_le_one hp0 hp1 Mmax
    linarith
  have hsum_E_le :
      ∑ L ∈ E, w L ≤
        ∑ S ∈ LowS, (∏ _j ∈ S, ρ) * (∏ _j ∈ (Finset.univ : Finset (Fin m)) \ S, (1 - ρ)) := by
    have hpart :
        ∑ L ∈ E, w L = ∑ S ∈ LowS, ∑ L ∈ E.filter (fun L => smallSet L = S), w L := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext L
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hL
          refine ⟨smallSet L, ?_, hL, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp hL).2.2⟩
        · rintro ⟨_, _, hL, _⟩; exact hL
      · intro S₁ _ S₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro L h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    refine Finset.sum_le_sum fun S _ => ?_
    let T : Finset (Fin m → Fin (N + 1)) :=
      Fintype.piFinset fun j : Fin m => if j ∈ S then A_in else A_out
    have hsubT : E.filter (fun L => smallSet L = S) ⊆ T := by
      intro L hL
      have hS : smallSet L = S := (Finset.mem_filter.mp hL).2
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        have hj' : j ∈ smallSet L := hS.symm ▸ hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2⟩
      · simp only [hj, ↓reduceIte]
        have hj' : j ∉ smallSet L := fun h => hj (hS ▸ h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc =>
          hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩
    calc ∑ L ∈ E.filter (fun L => smallSet L = S), w L
        ≤ ∑ L ∈ T, w L :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubT fun L _ _ =>
            Finset.prod_nonneg fun j _ => mul_nonneg hp0.le (pow_nonneg hq0.le _)
      _ = ∏ j : Fin m, ∑ x ∈ (if j ∈ S then A_in else A_out), p * (1 - p) ^ x.val :=
          (Finset.prod_univ_sum (t := fun j : Fin m => if j ∈ S then A_in else A_out)
            (f := fun _ (x : Fin (N + 1)) => p * (1 - p) ^ x.val)).symm
      _ ≤ ∏ j : Fin m, (if j ∈ S then ρ else 1 - ρ) := by
          apply prod_le_prod_of_nonneg' Finset.univ
          · intro j _
            exact Finset.sum_nonneg fun x _ => mul_nonneg hp0.le (pow_nonneg hq0.le _)
          · intro j _
            by_cases hj : j ∈ S
            · simpa [hj] using hA_in_le
            · simpa [hj] using hA_out_le
      _ = (∏ _j ∈ S, ρ) * (∏ _j ∈ (Finset.univ : Finset (Fin m)) \ S, (1 - ρ)) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => by simp [hj]
          · refine Finset.prod_congr rfl fun j hj => by
              have hnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
              simp [hnot]
  have hchern := bernoulli_chernoff_lower (Finset.univ : Finset (Fin m))
    (fun _ => ρ) (fun _ _ => hρ0) (fun _ _ => hρ1) hδ
  have hsum_ρ : ∑ _j ∈ (Finset.univ : Finset (Fin m)), ρ = (m : ℝ) * ρ := by simp
  rw [hsum_ρ] at hchern
  have hLowS_eq : LowS = (Finset.univ : Finset (Fin m)).powerset.filter
      (fun S => (S.card : ℝ) ≤ (1 - δ) * ((m : ℝ) * ρ)) := by
    ext S; simp [LowS, mul_assoc]
  rw [← hLowS_eq] at hchern
  have hbound1 : (E.card : ℝ) * (p ^ m * (1 - p) ^ N) ≤
      Real.exp (-(δ ^ 2 * ((m : ℝ) * ρ)) / 2) :=
    hE_weight.le.trans (hsum_E_le.trans hchern)
  have hmode := negBinom_mode_ge_one_div (m := m) (N := N) hm
  have hden_pos : (0 : ℝ) < (N + m : ℝ) * (N + m + 1 : ℝ) := by positivity
  have hmode' : 1 ≤ ((N + m : ℝ) * (N + m + 1 : ℝ)) *
      ((((N + m - 1).choose (m - 1) : ℕ) : ℝ) * (p ^ m * (1 - p) ^ N)) := by
    rw [inv_le_iff_one_le_mul₀ hden_pos] at hmode
    dsimp only [p]
    linarith
  calc (E.card : ℝ)
      = (E.card : ℝ) * 1 := (mul_one _).symm
    _ ≤ (E.card : ℝ) * (((N + m : ℝ) * (N + m + 1 : ℝ)) *
          ((((N + m - 1).choose (m - 1) : ℕ) : ℝ) * (p ^ m * (1 - p) ^ N))) :=
        mul_le_mul_of_nonneg_left hmode' (Nat.cast_nonneg _)
    _ = ((N + m : ℝ) * (N + m + 1 : ℝ) * (((N + m - 1).choose (m - 1) : ℕ) : ℝ)) *
          ((E.card : ℝ) * (p ^ m * (1 - p) ^ N)) := by ring
    _ ≤ ((N + m : ℝ) * (N + m + 1 : ℝ) * (((N + m - 1).choose (m - 1) : ℕ) : ℝ)) *
          Real.exp (-(δ ^ 2 * ((m : ℝ) * ρ)) / 2) :=
        mul_le_mul_of_nonneg_left hbound1 (by positivity)

end ConeGapComposition

end Rwd
