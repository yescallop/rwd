/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Rwd.ThreeRay.CircleCount

/-!
# Giant-C Tournament Bound and Discrete Karamata Convexity Inequality

This module formalizes the all-population Giant-`C` tournament and discrete convexity bound
for the three-ray first-return model:

* `giantC_tournament_sum_ge`: If `b : Fin k → ℝ` is nonnegative with `∑ j, b j = 1`, `cStar > 1/2`,
  and `L : Fin k → ℕ` satisfies `1 ≤ L j` and `cStar < arcSum b j (L j)` for all `j`,
  then for every subset `S : Finset (Fin k)`,
  `S.card * (S.card + 1) ≤ 2 * ∑ j ∈ S, L j`.
* `discrete_karamata_noninc_convex`: For any non-increasing discrete-convex `f : ℕ → ℤ`,
  monotone `a : Fin k → ℕ`, and `b : Fin k → ℕ` with `∑_{i < t} b i ≤ ∑_{i < t} a i` for all
  `t ≤ k`, we have `∑ i, f (a i) ≤ ∑ i, f (b i)`.
* `sum_choose_sub_exceedLen_le`: Combining the tournament prefix bound, discrete Karamata
  convexity for `L ↦ Nat.choose (k + r - 1 - L) (r - 1)`, and the hockey-stick identity gives
  `∑ j : Fin k, Nat.choose (k + r - 1 - L j) (r - 1) ≤ Nat.choose (k + r - 1) r`
  for all `k ≥ 1` and `r ≥ 1`.
-/

@[expose] public section

namespace Rwd

open scoped BigOperators
open Finset

/-! ### Section 1: Cyclic Arc Partition and Giant-C Tournament Bound -/

private lemma arcSum_mono {k : ℕ} [NeZero k] (b : Fin k → ℝ) (hb : ∀ j, 0 ≤ b j)
    (j : Fin k) {m n : ℕ} (hmn : m ≤ n) :
    arcSum b j m ≤ arcSum b j n := by
  unfold arcSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun _ _ _ => hb _)

private lemma arcSum_add_arcSum {k : ℕ} [NeZero k] (b : Fin k → ℝ) (j : Fin k) (m n : ℕ) :
    arcSum b j m + arcSum b (j + Fin.ofNat k m) n = arcSum b j (m + n) := by
  unfold arcSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have h : j + Fin.ofNat k m + Fin.ofNat k t = j + Fin.ofNat k (m + t) := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod]
    calc (j.val + m % k + t) % k = (j.val + (m % k + t)) % k := by rw [Nat.add_assoc]
      _ = (j.val + (m % k + t) % k) % k := by rw [Nat.add_mod_mod]
      _ = (j.val + (m + t) % k) % k := by rw [Nat.mod_add_mod]
      _ = (j.val + (m + t)) % k := by rw [Nat.add_mod_mod]
  rw [h]

private lemma fin_sub_val_eq {k : ℕ} [NeZero k] (a b : Fin k) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else k + a.val - b.val := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.val_sub]
  split_ifs with h
  · have h1 : k - b.val + a.val = k + (a.val - b.val) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have h1 : k - b.val + a.val = k + a.val - b.val := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_val_eq {k : ℕ} [NeZero k] (a b : Fin k) :
    (a + b).val = if a.val + b.val < k then a.val + b.val else a.val + b.val - k := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : a.val + b.val = k + (a.val + b.val - k) := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma arcSum_full {k : ℕ} [NeZero k] (b : Fin k → ℝ) (j : Fin k) :
    arcSum b j k = ∑ t : Fin k, b t := by
  unfold arcSum
  rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ => b (j + Fin.ofNat k t)) k]
  have hfun : ∀ t : Fin k, j + Fin.ofNat k t.val = j + t := by
    intro t
    apply Fin.ext
    simp [Fin.val_add]
  simp_rw [hfun]
  let e : Fin k ≃ Fin k :=
    { toFun := fun t => j + t
      invFun := fun t => t - j
      left_inv := fun t => by
        apply Fin.ext
        have hj := j.isLt
        have ht := t.isLt
        rw [fin_sub_val_eq, fin_add_val_eq]
        split_ifs <;> omega
      right_inv := fun t => by
        apply Fin.ext
        have hj := j.isLt
        have ht := t.isLt
        rw [fin_add_val_eq, fin_sub_val_eq]
        split_ifs <;> omega }
  exact Fintype.sum_equiv e (fun t => b (j + t)) b (fun _ => rfl)

private lemma fin_sub_add_sub_val {k : ℕ} [NeZero k] {j j' : Fin k} (hne : j ≠ j') :
    (j' - j).val + (j - j').val = k := by
  have hne_val : j.val ≠ j'.val := fun h => hne (Fin.ext h)
  rw [fin_sub_val_eq, fin_sub_val_eq]
  split_ifs <;> omega

private lemma fin_add_ofNat_sub {k : ℕ} [NeZero k] (j j' : Fin k) :
    j + Fin.ofNat k (j' - j).val = j' := by
  apply Fin.ext
  have hj := j.isLt
  have hj' := j'.isLt
  have hof : (Fin.ofNat k (j' - j).val).val = (j' - j).val := by
    simp
  rw [fin_add_val_eq, hof, fin_sub_val_eq]
  split_ifs <;> omega

/-- **Giant-C Tournament Prefix-Length Sum Bound**:
Suppose `b : Fin k → ℝ` is nonnegative with `∑ j, b j = 1`, `cStar > 1/2`, and `L : Fin k → ℕ`
satisfies `1 ≤ L j` and `cStar < arcSum b j (L j)` for every `j : Fin k`.
Then for every subset `S : Finset (Fin k)`,
`S.card * (S.card + 1) ≤ 2 * ∑ j ∈ S, L j`. -/
theorem giantC_tournament_sum_ge {k : ℕ} [NeZero k]
    (b : Fin k → ℝ) (hb_nonneg : ∀ j : Fin k, 0 ≤ b j) (hb_sum : ∑ j : Fin k, b j = 1)
    (cStar : ℝ) (hc : (1 : ℝ) / 2 < cStar)
    (L : Fin k → ℕ) (hL_pos : ∀ j, 1 ≤ L j)
    (hL_cross : ∀ j : Fin k, cStar < arcSum b j (L j))
    (S : Finset (Fin k)) :
    S.card * (S.card + 1) ≤ 2 * ∑ j ∈ S, L j := by
  let succ (j : Fin k) : Finset (Fin k) :=
    S.filter fun j' => j' ≠ j ∧ (j' - j).val < L j
  have hsucc_card : ∀ j ∈ S, (succ j).card ≤ L j - 1 := by
    intro j _
    have hsub : succ j ⊆ (Finset.Ico 1 (L j)).image (fun d => j + Fin.ofNat k d) := by
      intro j' hj'
      rcases Finset.mem_filter.mp hj' with ⟨_, hne, hlt⟩
      refine Finset.mem_image.mpr ⟨(j' - j).val, Finset.mem_Ico.mpr ⟨?_, hlt⟩, ?_⟩
      · have hne_val : j'.val ≠ j.val := fun h => hne (Fin.ext h)
        have hj := j.isLt
        have hj' := j'.isLt
        rw [fin_sub_val_eq]
        split_ifs <;> omega
      · exact fin_add_ofNat_sub j j'
    calc (succ j).card ≤ ((Finset.Ico 1 (L j)).image (fun d => j + Fin.ofNat k d)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Ico 1 (L j)).card := Finset.card_image_le
      _ = L j - 1 := Nat.card_Ico 1 (L j)
  -- For any two distinct `j, j' ∈ S`, either `j' ∈ succ j` or `j ∈ succ j'`.
  have htour : ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → j' ∈ succ j ∨ j ∈ succ j' := by
    intro j hj j' hj' hne
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hge1 : L j ≤ (j' - j).val := by
      by_contra hlt; push Not at hlt
      exact h1 (Finset.mem_filter.mpr ⟨hj', hne.symm, hlt⟩)
    have hge2 : L j' ≤ (j - j').val := by
      by_contra hlt; push Not at hlt
      exact h2 (Finset.mem_filter.mpr ⟨hj, hne, hlt⟩)
    have hsum1 : cStar < arcSum b j (j' - j).val :=
      lt_of_lt_of_le (hL_cross j) (arcSum_mono b hb_nonneg j hge1)
    have hsum2 : cStar < arcSum b j' (j - j').val :=
      lt_of_lt_of_le (hL_cross j') (arcSum_mono b hb_nonneg j' hge2)
    have hpart : arcSum b j (j' - j).val + arcSum b j' (j - j').val = 1 := by
      have h := arcSum_add_arcSum b j (j' - j).val (j - j').val
      rw [fin_add_ofNat_sub j j', fin_sub_add_sub_val hne, arcSum_full, hb_sum] at h
      exact h
    linarith
  -- Double count ordered distinct pairs in `S × S`.
  have hpair_le : S.card * (S.card - 1) ≤ 2 * ∑ j ∈ S, (succ j).card := by
    let offDiag := S.offDiag
    have hcard_off : offDiag.card = S.card * (S.card - 1) := by
      rw [Finset.offDiag_card]
      cases h : S.card with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_sub_cancel]
    let E1 : Finset (Fin k × Fin k) := offDiag.filter fun p => p.2 ∈ succ p.1
    let E2 : Finset (Fin k × Fin k) := offDiag.filter fun p => p.1 ∈ succ p.2
    have hcov : offDiag ⊆ E1 ∪ E2 := by
      intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
      rcases htour p.1 h1 p.2 h2 hne with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hE1_eq : E1.card = ∑ j ∈ S, (succ j).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hoff, hmem⟩
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_offDiag.mp hoff).1, hmem⟩
      · intro p1 _ p2 _ h
        cases p1; cases p2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
        rcases Finset.mem_filter.mp h2 with ⟨h2S, hne, _⟩
        exact ⟨(q.1, q.2),
          Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2S, hne.symm⟩, h2⟩, rfl⟩
    have hE2_eq : E2.card = E1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hoff, hmem⟩
        rcases Finset.mem_offDiag.mp hoff with ⟨h1, h2, hne⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, hmem⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hoff, hmem⟩
        rcases Finset.mem_offDiag.mp hoff with ⟨h1, h2, hne⟩
        exact ⟨(p.2, p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, hmem⟩, rfl⟩
    calc S.card * (S.card - 1) = offDiag.card := hcard_off.symm
      _ ≤ (E1 ∪ E2).card := Finset.card_le_card hcov
      _ ≤ E1.card + E2.card := Finset.card_union_le E1 E2
      _ = 2 * ∑ j ∈ S, (succ j).card := by rw [hE2_eq, hE1_eq]; ring
  have hsum_succ : ∑ j ∈ S, (succ j).card ≤ ∑ j ∈ S, (L j - 1) :=
    Finset.sum_le_sum hsucc_card
  have hsum_L : ∑ j ∈ S, (L j - 1) + S.card = ∑ j ∈ S, L j := by
    calc ∑ j ∈ S, (L j - 1) + S.card
        = ∑ j ∈ S, (L j - 1) + ∑ _j ∈ S, 1 := by simp
      _ = ∑ j ∈ S, (L j - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ j ∈ S, L j := Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hL_pos j))
  have hmul : S.card * (S.card + 1) = S.card * (S.card - 1) + 2 * S.card := by
    cases h : S.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-! ### Section 2: Discrete Weak-Majorization Karamata Inequality -/

private lemma sum_Ico_sub_succ (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    f a - f b = ∑ u ∈ Finset.Ico a b, (f u - f (u + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ← ih]
    ring

private lemma tangent_bound_of_discrete_convex (f : ℕ → ℤ)
    (hconv : ∀ n, f (n + 1) - f (n + 2) ≤ f n - f (n + 1)) :
    ∀ a b : ℕ, (f a - f (a + 1)) * ((a : ℤ) - (b : ℤ)) ≤ f b - f a := by
  have hΔ_anti : ∀ u v : ℕ, u ≤ v → f v - f (v + 1) ≤ f u - f (u + 1) := by
    intro u v huv
    induction huv with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (hconv m) ih
  intro a b
  by_cases hab : a ≤ b
  · have htel := sum_Ico_sub_succ f hab
    have hle : ∑ u ∈ Finset.Ico a b, (f u - f (u + 1)) ≤
        ∑ _u ∈ Finset.Ico a b, (f a - f (a + 1)) :=
      Finset.sum_le_sum fun u hu => hΔ_anti a u (Finset.mem_Ico.mp hu).1
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Int.ofNat_sub hab] at hle
    linarith
  · have hba : b ≤ a := by omega
    have htel := sum_Ico_sub_succ f hba
    have hge : ∑ _u ∈ Finset.Ico b a, (f a - f (a + 1)) ≤
        ∑ u ∈ Finset.Ico b a, (f u - f (u + 1)) :=
      Finset.sum_le_sum fun u hu => hΔ_anti u a (le_of_lt (Finset.mem_Ico.mp hu).2)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Int.ofNat_sub hba] at hge
    linarith

/-- **Discrete Weak-Majorization Karamata Inequality**:
If `f : ℕ → ℤ` is non-increasing and discrete-convex, `a : Fin k → ℕ` is monotone,
and `∑_{i < t} b i ≤ ∑_{i < t} a i` for all `t ≤ k`, then
`∑ i : Fin k, f (a i) ≤ ∑ i : Fin k, f (b i)`. -/
theorem discrete_karamata_noninc_convex {k : ℕ} (f : ℕ → ℤ)
    (hanti : ∀ n, f (n + 1) ≤ f n)
    (hconv : ∀ n, f (n + 1) - f (n + 2) ≤ f n - f (n + 1))
    (a b : Fin k → ℕ) (ha_mono : Monotone a)
    (hmaj : ∀ t : ℕ, t ≤ k →
      ∑ i : Fin k with i.val < t, (b i : ℤ) ≤ ∑ i : Fin k with i.val < t, (a i : ℤ)) :
    ∑ i : Fin k, f (a i) ≤ ∑ i : Fin k, f (b i) := by
  have hΔ_anti : ∀ u v : ℕ, u ≤ v → f v - f (v + 1) ≤ f u - f (u + 1) := by
    intro u v huv
    induction huv with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (hconv m) ih
  have hstep1 : ∑ i : Fin k, (f (a i) - f (a i + 1)) * ((a i : ℤ) - (b i : ℤ)) ≤
      ∑ i : Fin k, (f (b i) - f (a i)) :=
    Finset.sum_le_sum fun i _ => tangent_bound_of_discrete_convex f hconv (a i) (b i)
  let w : Fin k → ℤ := fun i => f (a i) - f (a i + 1)
  let d : Fin k → ℤ := fun i => (a i : ℤ) - (b i : ℤ)
  have hw_nonneg : ∀ i : Fin k, 0 ≤ w i := fun i => by
    dsimp [w]; linarith [hanti (a i)]
  have hw_anti : ∀ i j : Fin k, i ≤ j → w j ≤ w i := fun i j hij =>
    hΔ_anti (a i) (a j) (ha_mono hij)
  have hD_nonneg : ∀ t : ℕ, t ≤ k → 0 ≤ ∑ i : Fin k with i.val < t, d i := by
    intro t ht
    have h := hmaj t ht
    dsimp [d]
    rw [Finset.sum_sub_distrib]
    linarith
  have habel : ∀ m : ℕ, (hm : m ≤ k) →
      (if hm' : m < k then w ⟨m, hm'⟩ else 0) * (∑ i : Fin k with i.val < m, d i) ≤
      ∑ i : Fin k with i.val < m, w i * d i := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have hm_le : m ≤ k := Nat.le_of_lt hm_lt
      have hih := ih hm_le
      simp only [hm_lt, ↓reduceDIte] at hih
      have hsplit : ∀ g : Fin k → ℤ,
          ∑ i : Fin k with i.val < m + 1, g i =
          (∑ i : Fin k with i.val < m, g i) + g ⟨m, hm_lt⟩ := by
        intro g
        have heq : (Finset.univ.filter fun i : Fin k => i.val < m + 1) =
            insert ⟨m, hm_lt⟩ (Finset.univ.filter fun i : Fin k => i.val < m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [heq, Finset.sum_insert]
        · ring
        · simp
      rw [hsplit d, hsplit (fun i => w i * d i)]
      have hwm : (if hm' : m + 1 < k then w ⟨m + 1, hm'⟩ else 0) ≤ w ⟨m, hm_lt⟩ := by
        split_ifs with hlt
        · exact hw_anti ⟨m, hm_lt⟩ ⟨m + 1, hlt⟩ (Nat.le_succ m)
        · exact hw_nonneg ⟨m, hm_lt⟩
      have hDm1 : 0 ≤ (∑ i : Fin k with i.val < m, d i) + d ⟨m, hm_lt⟩ := by
        rw [← hsplit d]; exact hD_nonneg (m + 1) hm
      have hmul_le : (if hm' : m + 1 < k then w ⟨m + 1, hm'⟩ else 0) *
          ((∑ i : Fin k with i.val < m, d i) + d ⟨m, hm_lt⟩) ≤
          w ⟨m, hm_lt⟩ * ((∑ i : Fin k with i.val < m, d i) + d ⟨m, hm_lt⟩) :=
        mul_le_mul_of_nonneg_right hwm hDm1
      linarith
  have habel_k := habel k le_rfl
  simp only [lt_irrefl, ↓reduceDIte, zero_mul] at habel_k
  have huniv : (Finset.univ.filter fun i : Fin k => i.val < k) = Finset.univ := by
    ext i; simp
  rw [huniv] at habel_k
  rw [Finset.sum_sub_distrib] at hstep1
  linarith

/-! ### Section 3: Binomial Discrete Convexity, Hockey-Stick Identity, and Giant-C Corollary -/

private lemma choose_sub_anti (N m : ℕ) :
    ∀ n : ℕ, (Nat.choose (N - (n + 1)) m : ℤ) ≤ (Nat.choose (N - n) m : ℤ) := by
  intro n
  exact_mod_cast Nat.choose_le_choose m (Nat.sub_le_sub_left (Nat.le_succ n) N)

private lemma choose_sub_discrete_convex (N m : ℕ) :
    ∀ n : ℕ,
      (Nat.choose (N - (n + 1)) m : ℤ) - (Nat.choose (N - (n + 2)) m : ℤ) ≤
      (Nat.choose (N - n) m : ℤ) - (Nat.choose (N - (n + 1)) m : ℤ) := by
  intro n
  cases m with
  | zero => simp
  | succ m =>
    by_cases h1 : n + 2 ≤ N
    · have ha : N - n = (N - (n + 1)) + 1 := by omega
      have hb : N - (n + 1) = (N - (n + 2)) + 1 := by omega
      have hpa : Nat.choose (N - n) (m + 1) =
          Nat.choose (N - (n + 1)) m + Nat.choose (N - (n + 1)) (m + 1) := by
        rw [ha, Nat.choose_succ_succ]
      have hpb : Nat.choose (N - (n + 1)) (m + 1) =
          Nat.choose (N - (n + 2)) m + Nat.choose (N - (n + 2)) (m + 1) := by
        rw [hb, Nat.choose_succ_succ]
      have hmono : Nat.choose (N - (n + 2)) m ≤ Nat.choose (N - (n + 1)) m :=
        Nat.choose_le_choose m (by omega)
      omega
    · have h2 : N - (n + 2) = 0 := by omega
      rw [h2, Nat.choose_zero_succ]
      by_cases h3 : n + 1 ≤ N
      · have hN : N = n + 1 := by omega
        subst hN
        have h4 : (n + 1) - (n + 1) = 0 := by omega
        have h5 : (n + 1) - n = 1 := by omega
        rw [h4, h5, Nat.choose_zero_succ]
        simp only [Nat.cast_zero, sub_zero]
        have : (0 : ℤ) ≤ (Nat.choose 1 (m + 1) : ℤ) := Nat.cast_nonneg _
        linarith
      · have h4 : N - (n + 1) = 0 := by omega
        rw [h4, Nat.choose_zero_succ]
        simp only [Nat.cast_zero, sub_self, sub_zero]
        exact Nat.cast_nonneg _

private lemma sum_choose_hockey_stick (k r : ℕ) (hr : 1 ≤ r) :
    ∑ i : Fin k, Nat.choose (k + r - 1 - (i.val + 1)) (r - 1) = Nat.choose (k + r - 1) r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [Nat.add_sub_cancel_left]
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.add_sub_cancel_left]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    have h0 : (k + 1) + (1 + r') - 1 - 1 = k + r' := by omega
    have htail : ∀ i : Fin k,
        (k + 1) + (1 + r') - 1 - (i.val + 1 + 1) = k + (1 + r') - 1 - (i.val + 1) := by
      intro i; omega
    simp_rw [h0, htail]
    rw [ih]
    have h1 : k + (1 + r') - 1 = k + r' := by omega
    have h2 : (k + 1) + (1 + r') - 1 = (k + r') + 1 := by omega
    have h3 : 1 + r' = r' + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]

private lemma two_mul_sum_range_succ (t : ℕ) :
    2 * ∑ m ∈ Finset.range t, (m + 1) = t * (t + 1) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **All-Population Giant-C Tournament Convexity Bound**:
If `b : Fin k → ℝ` is nonnegative with `∑ j, b j = 1`, `cStar > 1/2`, and `L : Fin k → ℕ`
satisfies `1 ≤ L j` and `cStar < arcSum b j (L j)` for all `j : Fin k`, then for every `r ≥ 1`,
`∑ j : Fin k, Nat.choose (k + r - 1 - L j) (r - 1) ≤ Nat.choose (k + r - 1) r`. -/
theorem sum_choose_sub_exceedLen_le {k r : ℕ} [NeZero k] (hr : 1 ≤ r)
    (b : Fin k → ℝ) (hb_nonneg : ∀ j : Fin k, 0 ≤ b j) (hb_sum : ∑ j : Fin k, b j = 1)
    (cStar : ℝ) (hc : (1 : ℝ) / 2 < cStar)
    (L : Fin k → ℕ) (hL_pos : ∀ j, 1 ≤ L j)
    (hL_cross : ∀ j : Fin k, cStar < arcSum b j (L j)) :
    ∑ j : Fin k, Nat.choose (k + r - 1 - L j) (r - 1) ≤ Nat.choose (k + r - 1) r := by
  let σ : Equiv.Perm (Fin k) := Tuple.sort L
  let a : Fin k → ℕ := L ∘ σ
  have ha_mono : Monotone a := Tuple.monotone_sort L
  let bseq : Fin k → ℕ := fun i => i.val + 1
  have hmaj : ∀ t : ℕ, t ≤ k →
      ∑ i : Fin k with i.val < t, (bseq i : ℤ) ≤ ∑ i : Fin k with i.val < t, (a i : ℤ) := by
    intro t ht
    let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.val < t
    let S : Finset (Fin k) := I.image σ
    have hS_card : S.card = t := by
      rw [Finset.card_image_of_injective _ σ.injective]
      rw [← Finset.card_range t]
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h
        exact Fin.ext h
      · intro m hm
        have hmt : m < t := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmt ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmt⟩, rfl⟩
    have hsum_a : ∑ i ∈ I, a i = ∑ j ∈ S, L j := by
      rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
      rfl
    have hsum_b : 2 * ∑ i ∈ I, bseq i = t * (t + 1) := by
      have hbij : ∑ i ∈ I, bseq i = ∑ m ∈ Finset.range t, (m + 1) := by
        refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i1 _ i2 _ h
          exact Fin.ext h
        · intro m hm
          have hmt : m < t := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_of_lt_of_le hmt ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmt⟩, rfl⟩
        · intro i _; rfl
      rw [hbij, two_mul_sum_range_succ]
    have htour := giantC_tournament_sum_ge b hb_nonneg hb_sum cStar hc L hL_pos hL_cross S
    rw [hS_card, ← hsum_a] at htour
    have hnat : ∑ i ∈ I, bseq i ≤ ∑ i ∈ I, a i := by omega
    exact_mod_cast hnat
  let f : ℕ → ℤ := fun n => (Nat.choose (k + r - 1 - n) (r - 1) : ℤ)
  have hkar := discrete_karamata_noninc_convex f
    (choose_sub_anti (k + r - 1) (r - 1))
    (choose_sub_discrete_convex (k + r - 1) (r - 1))
    a bseq ha_mono hmaj
  have hperm : ∑ j : Fin k, f (L j) = ∑ i : Fin k, f (a i) :=
    (Equiv.sum_comp σ (fun j => f (L j))).symm
  rw [← hperm] at hkar
  dsimp only [f, bseq] at hkar
  have hnat_le : ∑ j : Fin k, Nat.choose (k + r - 1 - L j) (r - 1) ≤
      ∑ i : Fin k, Nat.choose (k + r - 1 - (i.val + 1)) (r - 1) := by
    exact_mod_cast hkar
  exact le_trans hnat_le (le_of_eq (sum_choose_hockey_stick k r hr))

end Rwd
