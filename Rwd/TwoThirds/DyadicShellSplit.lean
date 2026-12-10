/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.Basic

/-!
# Dyadic `x`-Shelling & Per-Shell Angular-Rank Split

For any finite set `J` of steps with positive `x`-components `c₀ ≤ x i < 2^B * c₀` and distinct
slopes `y i / x i`, this module partitions `J` into `B` dyadic `x`-shells `[2^m c₀, 2^(m+1) c₀)`
and peels off at most `2 * R` slope-extreme steps per shell (`P ⊆ J` with `P.card ≤ 2 * R * B`).
Every remaining interior step `j ∈ J \ P` is then guaranteed to have disjoint upper and lower
sets `J_pos, J_neg ⊆ J` of size `≥ R` each, all within a factor of `2` in `x`-length
(`x j / 2 < x i < 2 * x j`) and strictly above/below the ray of `j`
(`0 < det2 (x j, y j) (x i, y i)` on `J_pos`, `< 0` on `J_neg`).
-/

@[expose] public section

namespace Rwd

private lemma card_filter_lt_rank_le {α : Type*} (S : Finset α)
    (f : α → ℝ) (hinj : Set.InjOn f S) (R : ℕ) :
    (S.filter fun j => (S.filter fun i => f j < f i).card < R).card ≤ R := by
  let T := S.filter fun j => (S.filter fun i => f j < f i).card < R
  let g : α → ℕ := fun j => (S.filter fun i => f j < f i).card
  have hmaps : Set.MapsTo g T (Finset.range R) := fun j hj => by
    simp only [Finset.mem_coe, Finset.mem_range]
    exact (Finset.mem_filter.mp hj).2
  have hginj : Set.InjOn g T := by
    intro a ha b hb hab
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
    by_contra hne
    have hfne : f a ≠ f b := fun h => hne (hinj haS hbS h)
    rcases lt_or_gt_of_ne hfne with hlt | hgt
    · have hss : (S.filter fun i => f b < f i) ⊂ (S.filter fun i => f a < f i) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hlt⟩, by simp⟩
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiS, hbi⟩
          exact Finset.mem_filter.mpr ⟨hiS, lt_trans hlt hbi⟩
      exact (Finset.card_lt_card hss).ne' hab
    · have hss : (S.filter fun i => f a < f i) ⊂ (S.filter fun i => f b < f i) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨a, Finset.mem_filter.mpr ⟨haS, hgt⟩, by simp⟩
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiS, hai⟩
          exact Finset.mem_filter.mpr ⟨hiS, lt_trans hgt hai⟩
      exact (Finset.card_lt_card hss).ne hab
  calc T.card ≤ (Finset.range R).card := Finset.card_le_card_of_injOn g hmaps hginj
    _ = R := Finset.card_range R

private lemma card_filter_lt_lowerRank_le {α : Type*} (S : Finset α)
    (f : α → ℝ) (hinj : Set.InjOn f S) (R : ℕ) :
    (S.filter fun j => (S.filter fun i => f i < f j).card < R).card ≤ R := by
  have hneg : Set.InjOn (fun x => -f x) S := fun a ha b hb h => hinj ha hb (neg_inj.mp h)
  have h := card_filter_lt_rank_le S (fun x => -f x) hneg R
  convert h using 2
  ext j
  simp only [Finset.mem_filter, neg_lt_neg_iff]

private lemma exists_dyadic_shell {c₀ x : ℝ} (B : ℕ)
    (hlo : c₀ ≤ x) (hhi : x < (2 : ℝ) ^ B * c₀) :
    ∃ m < B, (2 : ℝ) ^ m * c₀ ≤ x ∧ x < (2 : ℝ) ^ (m + 1) * c₀ := by
  induction B with
  | zero =>
    simp at hhi
    linarith
  | succ B ih =>
    by_cases hmid : x < (2 : ℝ) ^ B * c₀
    · rcases ih hmid with ⟨m, hmB, h1, h2⟩
      exact ⟨m, by omega, h1, h2⟩
    · push Not at hmid
      exact ⟨B, by omega, hmid, hhi⟩

/-- **Dyadic `x`-Shelling & Per-Shell Angular-Rank Split**:
given a finite set `J` of planar steps `(x i, y i)` with `c₀ ≤ x i < 2^B * c₀` (`c₀ > 0`) and
distinct slopes `y i / x i`, there exists a peeled subset `P ⊆ J` with `P.card ≤ 2 * R * B` such
that every remaining step `j ∈ J \ P` has disjoint sets `J_pos, J_neg ⊆ J` of size `≥ R` each,
with every `i ∈ J_pos ∪ J_neg` satisfying `x j / 2 < x i < 2 * x j`,
`0 < det2 (x j, y j) (x i, y i)` on `J_pos`, and `det2 (x j, y j) (x i, y i) < 0` on `J_neg`. -/
theorem dyadic_slope_shell_split {α : Type*} [DecidableEq α] (J : Finset α)
    (x y : α → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) (B R : ℕ)
    (hx_lo : ∀ i ∈ J, c₀ ≤ x i) (hx_hi : ∀ i ∈ J, x i < (2 : ℝ) ^ B * c₀)
    (hslope_inj : Set.InjOn (fun i => y i / x i) J) :
    ∃ P ⊆ J, P.card ≤ 2 * R * B ∧
      ∀ j ∈ J \ P, ∃ J_pos J_neg : Finset α,
        J_pos ⊆ J ∧ J_neg ⊆ J ∧ Disjoint J_pos J_neg ∧
        R ≤ J_pos.card ∧ R ≤ J_neg.card ∧
        (∀ i ∈ J_pos, x j / 2 < x i ∧ x i < 2 * x j ∧ 0 < det2 (x j, y j) (x i, y i)) ∧
        (∀ i ∈ J_neg, x j / 2 < x i ∧ x i < 2 * x j ∧ det2 (x j, y j) (x i, y i) < 0) := by
  classical
  let slope : α → ℝ := fun i => y i / x i
  let shell : ℕ → Finset α := fun m =>
    J.filter fun i => (2 : ℝ) ^ m * c₀ ≤ x i ∧ x i < (2 : ℝ) ^ (m + 1) * c₀
  let peel : ℕ → Finset α := fun m =>
    (shell m).filter fun j =>
      ((shell m).filter fun i => slope j < slope i).card < R ∨
      ((shell m).filter fun i => slope i < slope j).card < R
  let P : Finset α := (Finset.range B).biUnion peel
  have hP_sub : P ⊆ J := by
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨m, _, hjm⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hjm).1).1
  have hpeel_card : ∀ m : ℕ, (peel m).card ≤ 2 * R := by
    intro m
    have hsub_S : shell m ⊆ J := Finset.filter_subset _ _
    have hinj_m : Set.InjOn slope (shell m) := hslope_inj.mono (by exact_mod_cast hsub_S)
    have h1 := card_filter_lt_rank_le (shell m) slope hinj_m R
    have h2 := card_filter_lt_lowerRank_le (shell m) slope hinj_m R
    have hunion : peel m =
        ((shell m).filter fun j => ((shell m).filter fun i => slope j < slope i).card < R) ∪
        ((shell m).filter fun j => ((shell m).filter fun i => slope i < slope j).card < R) := by
      ext j; simp only [peel, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hunion]
    calc (((shell m).filter fun j => ((shell m).filter fun i => slope j < slope i).card < R) ∪
          ((shell m).filter fun j => ((shell m).filter fun i => slope i < slope j).card < R)).card
        ≤ ((shell m).filter fun j => ((shell m).filter fun i => slope j < slope i).card < R).card +
          ((shell m).filter fun j => ((shell m).filter fun i => slope i < slope j).card < R).card :=
          Finset.card_union_le _ _
      _ ≤ R + R := Nat.add_le_add h1 h2
      _ = 2 * R := by omega
  have hP_card : P.card ≤ 2 * R * B := by
    calc P.card ≤ ∑ m ∈ Finset.range B, (peel m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.range B, (2 * R) := Finset.sum_le_sum fun m _ => hpeel_card m
      _ = 2 * R * B := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  refine ⟨P, hP_sub, hP_card, ?_⟩
  intro j hj
  rcases Finset.mem_sdiff.mp hj with ⟨hjJ, hjnotP⟩
  rcases exists_dyadic_shell B (hx_lo j hjJ) (hx_hi j hjJ) with ⟨m, hmB, hj_lo, hj_hi⟩
  have hj_shell : j ∈ shell m := Finset.mem_filter.mpr ⟨hjJ, hj_lo, hj_hi⟩
  have hj_notpeel : j ∉ peel m := fun h =>
    hjnotP (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hmB, h⟩)
  have hge_both :
      R ≤ ((shell m).filter fun i => slope j < slope i).card ∧
      R ≤ ((shell m).filter fun i => slope i < slope j).card := by
    simp only [peel, Finset.mem_filter, hj_shell, true_and, not_or, not_lt] at hj_notpeel
    exact hj_notpeel
  let J_pos := (shell m).filter fun i => slope j < slope i
  let J_neg := (shell m).filter fun i => slope i < slope j
  have hJpos_sub : J_pos ⊆ J := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hJneg_sub : J_neg ⊆ J := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hdisj : Disjoint J_pos J_neg := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    linarith
  have hxj_pos : 0 < x j := lt_of_lt_of_le hc₀ (hx_lo j hjJ)
  refine ⟨J_pos, J_neg, hJpos_sub, hJneg_sub, hdisj, hge_both.1, hge_both.2, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_sh, hsl⟩
    rcases Finset.mem_filter.mp hi_sh with ⟨hiJ, hi_lo, hi_hi⟩
    have hxi_pos : 0 < x i := lt_of_lt_of_le hc₀ (hx_lo i hiJ)
    have hpow : (2 : ℝ) ^ (m + 1) * c₀ = 2 * ((2 : ℝ) ^ m * c₀) := by rw [pow_succ]; ring
    have hdet : 0 < det2 (x j, y j) (x i, y i) := by
      dsimp only [slope] at hsl
      rw [div_lt_div_iff₀ hxj_pos hxi_pos] at hsl
      unfold det2; dsimp; linarith
    exact ⟨by linarith, by linarith, hdet⟩
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_sh, hsl⟩
    rcases Finset.mem_filter.mp hi_sh with ⟨hiJ, hi_lo, hi_hi⟩
    have hxi_pos : 0 < x i := lt_of_lt_of_le hc₀ (hx_lo i hiJ)
    have hpow : (2 : ℝ) ^ (m + 1) * c₀ = 2 * ((2 : ℝ) ^ m * c₀) := by rw [pow_succ]; ring
    have hdet : det2 (x j, y j) (x i, y i) < 0 := by
      dsimp only [slope] at hsl
      rw [div_lt_div_iff₀ hxi_pos hxj_pos] at hsl
      unfold det2; dsimp; linarith
    exact ⟨by linarith, by linarith, hdet⟩

end Rwd
