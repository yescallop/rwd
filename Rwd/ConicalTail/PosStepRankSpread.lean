/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.PosStepRankEnergy

/-!
# Exact Positive-Step Rank-Spreading Theorem & Rank-Energy Depth Closure

Establishes the sharp rank-distribution lower bound for the `d` positive-`x` steps of any
general-position step list `s : StepList n` with exact closed Tukey depth `d`
(`¬ s.HasClosedDepth (d - 1)`):

1. **`card_pos_negRight_lt_le`** & **`card_pos_negLeft_lt_le`**:
   For every threshold `T : ℕ` (`T ≤ n - d`), at most `T` positive-`x` steps satisfy
   `(negRight s d p).card < T`, and at most `T` positive-`x` steps satisfy
   `(negLeft s d p).card < T`.
2. **`sum_min_negRank_ge`**:
   Summing over `T = 1, ..., d / 2` yields the sharp quadratic lower bound
   `(d / 2) * (d - d / 2 - 1) ≤ ∑ p ∈ posIndices n d, min |L(p)| |R(p)|`.
3. **`treatProb_le_two_div_of_rankEnergy_depth`**:
   Combining with `PosStepRankEnergy.sum_min_negRank_lt_of_gt_two_div`, any general-position
   `s : StepList n` (`24 ≤ n`, `3 ≤ d`, `2 * d ≤ n`, exact closed Tukey depth `d`) satisfying
   `80 * n * log (12 * d * (3 + log (d * (d - 1)))) ≤ (d / 2) * (d - d / 2 - 1)` confirms
   `s.treatProb ≤ 2 / (n - 1)`.
-/

@[expose] public section

namespace Rwd

namespace PosStepRankSpread

open scoped BigOperators
open StepList PosStepRankEnergy

/-- Linear functional `v ↦ det2 u v`. -/
private def det2LeftLin (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun v := det2 u v
  map_add' v w := by simp only [det2, Prod.fst_add, Prod.snd_add]; ring
  map_smul' r v := by simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    RingHom.id_apply]; ring

/-- Linear functional `v ↦ det2 v u`. -/
private def det2RightLin (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun v := det2 v u
  map_add' v w := by simp only [det2, Prod.fst_add, Prod.snd_add]; ring
  map_smul' r v := by simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    RingHom.id_apply]; ring

/-- Local copy of `negRank` bijection on `negIndices n d` (since `AngularAlternative.negRank_bij`
is private). -/
private lemma negRank_bij' {n d : ℕ} (hn : 3 ≤ n) (hdn : d ≤ n) {s : StepList n}
    (hgp : s.IsGeneralPosition) (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (∀ i ∈ negIndices n d, s.negRank d i < n - d) ∧
    (∀ i ∈ negIndices n d, ∀ j ∈ negIndices n d,
      s.negRank d i < s.negRank d j ↔ s.negSlope i < s.negSlope j) ∧
    (∀ r < n - d, ∃ i ∈ negIndices n d, s.negRank d i = r) := by
  classical
  have hinj := s.negSlope_injOn hn hgp hdown
  have hmono : ∀ i ∈ negIndices n d, ∀ j ∈ negIndices n d,
      s.negSlope i < s.negSlope j → s.negRank d i < s.negRank d j := by
    intro i hi j hj hlt
    unfold negRank
    refine Finset.card_lt_card ⟨fun x hx => ?_, ?_⟩
    · rcases Finset.mem_filter.mp hx with ⟨hxN, hxlt⟩
      exact Finset.mem_filter.mpr ⟨hxN, lt_trans hxlt hlt⟩
    · intro hsub
      have hi_in : i ∈ (negIndices n d).filter fun x => s.negSlope x < s.negSlope j :=
        Finset.mem_filter.mpr ⟨hi, hlt⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (hsub hi_in)).2
  have hiff : ∀ i ∈ negIndices n d, ∀ j ∈ negIndices n d,
      s.negRank d i < s.negRank d j ↔ s.negSlope i < s.negSlope j := by
    intro i hi j hj
    refine ⟨fun hr => ?_, hmono i hi j hj⟩
    rcases lt_trichotomy (s.negSlope i) (s.negSlope j) with hlt | heq | hgt
    · exact hlt
    · exfalso; have hij := hinj hi hj heq; subst hij; exact lt_irrefl _ hr
    · exfalso; have := hmono j hj i hi hgt; omega
  have hlt_card : ∀ i ∈ negIndices n d, s.negRank d i < n - d := by
    intro i hi
    rw [← card_negIndices hdn]
    unfold negRank
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub hi)).2
  have hrank_inj : Set.InjOn (s.negRank d) (negIndices n d : Set (Fin n)) := by
    intro i hi j hj heq
    by_contra hij
    rcases lt_trichotomy (s.negSlope i) (s.negSlope j) with hlt | hslope | hgt
    · have := hmono i hi j hj hlt; omega
    · exact hij (hinj hi hj hslope)
    · have := hmono j hj i hi hgt; omega
  have him_eq : (negIndices n d).image (s.negRank d) = Finset.range (n - d) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (hlt_card i hi)
    · rw [Finset.card_image_of_injOn hrank_inj, card_negIndices hdn, Finset.card_range]
  refine ⟨hlt_card, hiff, fun r hr => ?_⟩
  exact Finset.mem_image.mp (him_eq.symm ▸ Finset.mem_range.mpr hr)

/-- Sign of `det2 (s.steps i) (s.steps j)` for two negative-`x` steps in terms of `negSlope`. -/
private lemma det2_neg_iff_negSlope_lt {n : ℕ} (s : StepList n) {i j : Fin n}
    (hxi : (s.steps i).1 < 0) (hxj : (s.steps j).1 < 0) :
    0 < det2 (s.steps i) (s.steps j) ↔ s.negSlope i < s.negSlope j := by
  have heq : det2 (s.steps i) (s.steps j) =
      (s.steps i).1 * (s.steps j).1 * (s.negSlope j - s.negSlope i) := by
    simp only [det2, negSlope]
    field_simp [hxi.ne, hxj.ne]
  rw [heq]
  have hpos : 0 < (s.steps i).1 * (s.steps j).1 := mul_pos_of_neg_of_neg hxi hxj
  constructor
  · intro h; nlinarith
  · intro h; exact mul_pos hpos (sub_pos.mpr h)

/-- Sign of `det2 (s.steps p) (s.steps u)` for `x_p > 0` and `x_u < 0`. -/
private lemma det2_pos_neg_eq {n : ℕ} (s : StepList n) {p u : Fin n}
    (hxp : 0 < (s.steps p).1) (hxu : (s.steps u).1 < 0) :
    det2 (s.steps p) (s.steps u) =
      (s.steps p).1 * (-(s.steps u).1) * ((s.steps p).2 / (s.steps p).1 - s.negSlope u) := by
  simp only [det2, negSlope]
  field_simp [hxp.ne', hxu.ne]
  ring

/-- **Bottom-Fringe Rank-Spreading Bound**:
For any general-position `s : StepList n` (`n ≥ 4`, `1 ≤ d`, `d ≤ n`) with
`¬ s.HasClosedDepth (d - 1)`, positive `x` on `< d`, negative `x` on `≥ d`, and any `T ≤ n - d`,
at most `T` positive-`x` steps have `(negRight s d p).card < T`. -/
theorem card_pos_negRight_lt_le {n d T : ℕ} (hn : 4 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hT : T ≤ n - d) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hdepth : ¬ s.HasClosedDepth (d - 1))
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    ((posIndices n d).filter fun p => (negRight s d p).card < T).card ≤ T := by
  classical
  by_cases hT0 : T = 0
  · subst hT0; simp
  by_cases hdT : d ≤ T
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by rw [card_posIndices hdn]; exact hdT)
  by_cases hTnd : T = n - d
  · exfalso
    have hnd_pos : 1 ≤ n - d := by omega
    have hnd_lt : n - d ≤ d - 1 := by omega
    let ℓ : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun v => -v.1
        map_add' := fun _ _ => by simp; ring
        map_smul' := fun _ _ => by simp }
    have hhd : s.HasClosedDepth (n - d) := by
      refine ⟨negIndices n d, ℓ, (card_negIndices hdn).le, ?_, ?_⟩
      · have hne : (negIndices n d).Nonempty :=
          Finset.card_pos.mp (by rw [card_negIndices hdn]; omega)
        obtain ⟨u, hu⟩ := hne
        refine ⟨u, hu, ?_⟩
        change 0 < -(s.steps u).1
        linarith [hdown u (Finset.mem_filter.mp hu).2]
      · intro j hj
        have hlt : j.val < d := by
          by_contra hge; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
        change -(s.steps j).1 ≤ 0
        linarith [hup j hlt]
    exact hdepth (hhd.mono hnd_lt)
  have hT_lt : T < n - d := by omega
  obtain ⟨_, hiff, hsurj⟩ := negRank_bij' (by omega) hdn hgp hdown
  obtain ⟨u₀, hu₀N, hr₀⟩ := hsurj T hT_lt
  obtain ⟨u₁, hu₁N, hr₁⟩ := hsurj 0 (by omega)
  have hxu₀ : (s.steps u₀).1 < 0 := hdown u₀ (Finset.mem_filter.mp hu₀N).2
  have hxu₁ : (s.steps u₁).1 < 0 := hdown u₁ (Finset.mem_filter.mp hu₁N).2
  let ℓ : Plane →ₗ[ℝ] ℝ := det2RightLin (s.steps u₀)
  let U : Finset (Fin n) := Finset.univ.filter fun j => 0 < ℓ (s.steps j)
  have hu₁U : u₁ ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change 0 < det2 (s.steps u₁) (s.steps u₀)
    exact (det2_neg_iff_negSlope_lt s hxu₁ hxu₀).mpr ((hiff u₁ hu₁N u₀ hu₀N).mp (by omega))
  have hU_sub : U ⊆ s.botTrim d T ∪
      ((posIndices n d).filter fun p => T ≤ (negRight s d p).card) := by
    intro j hj
    have hpos : 0 < det2 (s.steps j) (s.steps u₀) := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_union]
    by_cases hjlt : j.val < d
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, ?_⟩
      have hxj : 0 < (s.steps j).1 := hup j hjlt
      have hslope_lt : s.negSlope u₀ < (s.steps j).2 / (s.steps j).1 := by
        have heq := det2_pos_neg_eq s hxj hxu₀
        have hmul_pos : 0 < (s.steps j).1 * (-(s.steps u₀).1) := mul_pos hxj (by linarith)
        nlinarith
      have hsub_bot : s.botTrim d T ⊆ negRight s d j := by
        intro u hu
        have huN : u ∈ negIndices n d := (Finset.mem_filter.mp hu).1
        have hur : s.negRank d u < T := (Finset.mem_filter.mp hu).2
        have hxu : (s.steps u).1 < 0 := hdown u (Finset.mem_filter.mp huN).2
        have hsl : s.negSlope u < s.negSlope u₀ := (hiff u huN u₀ hu₀N).mp (by omega)
        refine Finset.mem_filter.mpr ⟨huN, ?_⟩
        rw [det2_pos_neg_eq s hxj hxu]
        exact mul_pos (mul_pos hxj (by linarith)) (by linarith)
      calc T = (s.botTrim d T).card := (s.card_botTrim (by omega) hdn hT hgp hdown).symm
        _ ≤ (negRight s d j).card := Finset.card_le_card hsub_bot
    · left
      have hjN : j ∈ negIndices n d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hxj : (s.steps j).1 < 0 := hdown j (by omega)
      have hsl : s.negSlope j < s.negSlope u₀ := (det2_neg_iff_negSlope_lt s hxj hxu₀).mp hpos
      have hrj : s.negRank d j < T := hr₀ ▸ (hiff j hjN u₀ hu₀N).mpr hsl
      exact Finset.mem_filter.mpr ⟨hjN, hrj⟩
  have hpart : ((posIndices n d).filter fun p => (negRight s d p).card < T).card +
      ((posIndices n d).filter fun p => T ≤ (negRight s d p).card).card = d := by
    have hdisj : Disjoint ((posIndices n d).filter fun p => (negRight s d p).card < T)
        ((posIndices n d).filter fun p => T ≤ (negRight s d p).card) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : ((posIndices n d).filter fun p => (negRight s d p).card < T) ∪
        ((posIndices n d).filter fun p => T ≤ (negRight s d p).card) = posIndices n d := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp; by_cases h : (negRight s d p).card < T
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_posIndices hdn]
  have hUcard : U.card ≤ T + ((posIndices n d).filter fun p => T ≤ (negRight s d p).card).card := by
    calc U.card ≤ (s.botTrim d T ∪
            ((posIndices n d).filter fun p => T ≤ (negRight s d p).card)).card :=
          Finset.card_le_card hU_sub
      _ ≤ (s.botTrim d T).card +
            ((posIndices n d).filter fun p => T ≤ (negRight s d p).card).card :=
          Finset.card_union_le _ _
      _ = T + ((posIndices n d).filter fun p => T ≤ (negRight s d p).card).card := by
          rw [s.card_botTrim (by omega) hdn hT hgp hdown]
  have hhd : s.HasClosedDepth U.card := by
    refine ⟨U, ℓ, le_rfl, ⟨u₁, hu₁U, (Finset.mem_filter.mp hu₁U).2⟩, fun j hj => ?_⟩
    by_contra hgt
    push Not at hgt
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  by_contra hgt
  exact hdepth (hhd.mono (by omega))

/-- **Top-Fringe Rank-Spreading Bound**:
For any general-position `s : StepList n` (`n ≥ 4`, `1 ≤ d`, `d ≤ n`) with
`¬ s.HasClosedDepth (d - 1)`, positive `x` on `< d`, negative `x` on `≥ d`, and any `T ≤ n - d`,
at most `T` positive-`x` steps have `(negLeft s d p).card < T`. -/
theorem card_pos_negLeft_lt_le {n d T : ℕ} (hn : 4 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hT : T ≤ n - d) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hdepth : ¬ s.HasClosedDepth (d - 1))
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    ((posIndices n d).filter fun p => (negLeft s d p).card < T).card ≤ T := by
  classical
  by_cases hT0 : T = 0
  · subst hT0; simp
  by_cases hdT : d ≤ T
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by rw [card_posIndices hdn]; exact hdT)
  by_cases hTnd : T = n - d
  · exfalso
    have hnd_pos : 1 ≤ n - d := by omega
    have hnd_lt : n - d ≤ d - 1 := by omega
    let ℓ : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun v => -v.1
        map_add' := fun _ _ => by simp; ring
        map_smul' := fun _ _ => by simp }
    have hhd : s.HasClosedDepth (n - d) := by
      refine ⟨negIndices n d, ℓ, (card_negIndices hdn).le, ?_, ?_⟩
      · have hne : (negIndices n d).Nonempty :=
          Finset.card_pos.mp (by rw [card_negIndices hdn]; omega)
        obtain ⟨u, hu⟩ := hne
        refine ⟨u, hu, ?_⟩
        change 0 < -(s.steps u).1
        linarith [hdown u (Finset.mem_filter.mp hu).2]
      · intro j hj
        have hlt : j.val < d := by
          by_contra hge; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
        change -(s.steps j).1 ≤ 0
        linarith [hup j hlt]
    exact hdepth (hhd.mono hnd_lt)
  have hT_lt : T < n - d := by omega
  obtain ⟨_, hiff, hsurj⟩ := negRank_bij' (by omega) hdn hgp hdown
  obtain ⟨u₀, hu₀N, hr₀⟩ := hsurj (n - d - T - 1) (by omega)
  obtain ⟨u₁, hu₁N, hr₁⟩ := hsurj (n - d - 1) (by omega)
  have hxu₀ : (s.steps u₀).1 < 0 := hdown u₀ (Finset.mem_filter.mp hu₀N).2
  have hxu₁ : (s.steps u₁).1 < 0 := hdown u₁ (Finset.mem_filter.mp hu₁N).2
  let ℓ : Plane →ₗ[ℝ] ℝ := det2LeftLin (s.steps u₀)
  let U : Finset (Fin n) := Finset.univ.filter fun j => 0 < ℓ (s.steps j)
  have hu₁U : u₁ ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change 0 < det2 (s.steps u₀) (s.steps u₁)
    exact (det2_neg_iff_negSlope_lt s hxu₀ hxu₁).mpr ((hiff u₀ hu₀N u₁ hu₁N).mp (by omega))
  have hU_sub : U ⊆ s.topTrim d T ∪
      ((posIndices n d).filter fun p => T ≤ (negLeft s d p).card) := by
    intro j hj
    have hpos : 0 < det2 (s.steps u₀) (s.steps j) := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_union]
    by_cases hjlt : j.val < d
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, ?_⟩
      have hxj : 0 < (s.steps j).1 := hup j hjlt
      have hneg : det2 (s.steps j) (s.steps u₀) < 0 := by
        have hskew : det2 (s.steps j) (s.steps u₀) = -det2 (s.steps u₀) (s.steps j) := by
          simp only [det2]; ring
        linarith
      have hslope_lt : (s.steps j).2 / (s.steps j).1 < s.negSlope u₀ := by
        have heq := det2_pos_neg_eq s hxj hxu₀
        have hmul_pos : 0 < (s.steps j).1 * (-(s.steps u₀).1) := mul_pos hxj (by linarith)
        nlinarith
      have hsub_top : s.topTrim d T ⊆ negLeft s d j := by
        intro u hu
        have huN : u ∈ negIndices n d := (Finset.mem_filter.mp hu).1
        have hur : n - d - T ≤ s.negRank d u := (Finset.mem_filter.mp hu).2
        have hxu : (s.steps u).1 < 0 := hdown u (Finset.mem_filter.mp huN).2
        have hsl : s.negSlope u₀ < s.negSlope u := (hiff u₀ hu₀N u huN).mp (by omega)
        refine Finset.mem_filter.mpr ⟨huN, ?_⟩
        rw [det2_pos_neg_eq s hxj hxu]
        have hmul_pos : 0 < (s.steps j).1 * (-(s.steps u).1) := mul_pos hxj (by linarith)
        nlinarith
      calc T = (s.topTrim d T).card := (s.card_topTrim (by omega) hdn hT hgp hdown).symm
        _ ≤ (negLeft s d j).card := Finset.card_le_card hsub_top
    · left
      have hjN : j ∈ negIndices n d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hxj : (s.steps j).1 < 0 := hdown j (by omega)
      have hsl : s.negSlope u₀ < s.negSlope j := (det2_neg_iff_negSlope_lt s hxu₀ hxj).mp hpos
      have hrj : n - d - T - 1 < s.negRank d j := hr₀ ▸ (hiff u₀ hu₀N j hjN).mpr hsl
      exact Finset.mem_filter.mpr ⟨hjN, by omega⟩
  have hpart : ((posIndices n d).filter fun p => (negLeft s d p).card < T).card +
      ((posIndices n d).filter fun p => T ≤ (negLeft s d p).card).card = d := by
    have hdisj : Disjoint ((posIndices n d).filter fun p => (negLeft s d p).card < T)
        ((posIndices n d).filter fun p => T ≤ (negLeft s d p).card) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : ((posIndices n d).filter fun p => (negLeft s d p).card < T) ∪
        ((posIndices n d).filter fun p => T ≤ (negLeft s d p).card) = posIndices n d := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp; by_cases h : (negLeft s d p).card < T
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_posIndices hdn]
  have hUcard : U.card ≤ T + ((posIndices n d).filter fun p => T ≤ (negLeft s d p).card).card := by
    calc U.card ≤ (s.topTrim d T ∪
            ((posIndices n d).filter fun p => T ≤ (negLeft s d p).card)).card :=
          Finset.card_le_card hU_sub
      _ ≤ (s.topTrim d T).card +
            ((posIndices n d).filter fun p => T ≤ (negLeft s d p).card).card :=
          Finset.card_union_le _ _
      _ = T + ((posIndices n d).filter fun p => T ≤ (negLeft s d p).card).card := by
          rw [s.card_topTrim (by omega) hdn hT hgp hdown]
  have hhd : s.HasClosedDepth U.card := by
    refine ⟨U, ℓ, le_rfl, ⟨u₁, hu₁U, (Finset.mem_filter.mp hu₁U).2⟩, fun j hj => ?_⟩
    by_contra hgt
    push Not at hgt
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  by_contra hgt
  exact hdepth (hhd.mono (by omega))

/-- **Sharp Quadratic Positive-Step Rank-Sum Lower Bound**:
For any general-position `s : StepList n` (`n ≥ 4`, `1 ≤ d`, `2 * d ≤ n`) with exact closed Tukey
depth `d` (`¬ s.HasClosedDepth (d - 1)`), positive `x` on `< d`, negative `x` on `≥ d`:
$$(d / 2) \cdot (d - d / 2 - 1)
  \le \sum_{p \in \mathrm{posIndices}\,n\,d} \min(|L(p)|, |R(p)|).$$ -/
theorem sum_min_negRank_ge {n d : ℕ} (hn : 4 ≤ n) (hd1 : 1 ≤ d) (h2d : 2 * d ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition)
    (hdepth : ¬ s.HasClosedDepth (d - 1))
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    (d / 2) * (d - d / 2 - 1) ≤
      ∑ p ∈ posIndices n d, min (negLeft s d p).card (negRight s d p).card := by
  classical
  let k : ℕ := d / 2
  have hlayer : ∀ T : ℕ, 1 ≤ T → T ≤ k →
      d - 2 * T ≤ ((posIndices n d).filter fun p =>
        T ≤ min (negLeft s d p).card (negRight s d p).card).card := by
    intro T _ hTk
    have hL := card_pos_negLeft_lt_le hn hd1 (by omega) (by omega) s hgp hdepth hup hdown (T := T)
    have hR := card_pos_negRight_lt_le hn hd1 (by omega) (by omega) s hgp hdepth hup hdown (T := T)
    have hsub : ((posIndices n d).filter fun p =>
        min (negLeft s d p).card (negRight s d p).card < T) ⊆
        ((posIndices n d).filter fun p => (negLeft s d p).card < T) ∪
        ((posIndices n d).filter fun p => (negRight s d p).card < T) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hmin⟩
      rw [Finset.mem_union]
      by_cases h1 : (negLeft s d p).card < T
      · exact Or.inl (Finset.mem_filter.mpr ⟨hpP, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hpP, by omega⟩)
    have hlt_le : ((posIndices n d).filter fun p =>
        min (negLeft s d p).card (negRight s d p).card < T).card ≤ 2 * T := by
      calc _ ≤ (((posIndices n d).filter fun p => (negLeft s d p).card < T) ∪
              ((posIndices n d).filter fun p => (negRight s d p).card < T)).card :=
            Finset.card_le_card hsub
        _ ≤ ((posIndices n d).filter fun p => (negLeft s d p).card < T).card +
              ((posIndices n d).filter fun p => (negRight s d p).card < T).card :=
            Finset.card_union_le _ _
        _ ≤ T + T := Nat.add_le_add hL hR
        _ = 2 * T := by ring
    have hpart : ((posIndices n d).filter fun p =>
          min (negLeft s d p).card (negRight s d p).card < T).card +
        ((posIndices n d).filter fun p =>
          T ≤ min (negLeft s d p).card (negRight s d p).card).card = d := by
      have hdisj : Disjoint
          ((posIndices n d).filter fun p => min (negLeft s d p).card (negRight s d p).card < T)
          ((posIndices n d).filter fun p =>
            T ≤ min (negLeft s d p).card (negRight s d p).card) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion :
          ((posIndices n d).filter fun p => min (negLeft s d p).card (negRight s d p).card < T) ∪
          ((posIndices n d).filter fun p => T ≤ min (negLeft s d p).card (negRight s d p).card) =
          posIndices n d := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          by_cases h : min (negLeft s d p).card (negRight s d p).card < T
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_posIndices (by omega)]
    omega
  have hsum_layers :
      ∑ T ∈ Finset.Icc 1 k, (d - 2 * T) ≤
        ∑ T ∈ Finset.Icc 1 k, ((posIndices n d).filter fun p =>
          T ≤ min (negLeft s d p).card (negRight s d p).card).card :=
    Finset.sum_le_sum fun T hT => hlayer T (Finset.mem_Icc.mp hT).1 (Finset.mem_Icc.mp hT).2
  have hswap :
      ∑ T ∈ Finset.Icc 1 k, ((posIndices n d).filter fun p =>
          T ≤ min (negLeft s d p).card (negRight s d p).card).card ≤
        ∑ p ∈ posIndices n d, min (negLeft s d p).card (negRight s d p).card := by
    have heq :
        ∑ T ∈ Finset.Icc 1 k, ((posIndices n d).filter fun p =>
            T ≤ min (negLeft s d p).card (negRight s d p).card).card =
          ∑ p ∈ posIndices n d, ((Finset.Icc 1 k).filter fun T =>
            T ≤ min (negLeft s d p).card (negRight s d p).card).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [heq]
    refine Finset.sum_le_sum fun p _ => ?_
    have hsub : ((Finset.Icc 1 k).filter fun T =>
        T ≤ min (negLeft s d p).card (negRight s d p).card) ⊆
        Finset.Icc 1 (min (negLeft s d p).card (negRight s d p).card) := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTI, hTle⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hTI).1, hTle⟩
    calc ((Finset.Icc 1 k).filter fun T =>
            T ≤ min (negLeft s d p).card (negRight s d p).card).card
        ≤ (Finset.Icc 1 (min (negLeft s d p).card (negRight s d p).card)).card :=
          Finset.card_le_card hsub
      _ = min (negLeft s d p).card (negRight s d p).card := by simp
  have harith : k * (d - k - 1) ≤ ∑ T ∈ Finset.Icc 1 k, (d - 2 * T) := by
    have hind : ∀ m : ℕ, 2 * m ≤ d → m * (d - m - 1) = ∑ T ∈ Finset.Icc 1 m, (d - 2 * T) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ← ih (by omega)]
        zify [show m + 1 ≤ d by omega, show m ≤ d by omega, show 2 * (m + 1) ≤ d by omega,
          show 1 ≤ d - m by omega, show 1 ≤ d - (m + 1) by omega]
        ring
    exact (hind k (by dsimp only [k]; omega)).le
  exact harith.trans (hsum_layers.trans hswap)

/-- **Rank-Energy Depth Closure**:
For any general-position `s : StepList n` (`24 ≤ n`, `3 ≤ d`, `2 * d ≤ n`, exact closed Tukey
depth `d`, positive `x` on `< d`, negative `x` on `≥ d`), if
`80 * n * log (12 * d * (3 + log (d * (d - 1)))) ≤ (d / 2) * (d - d / 2 - 1)`,
then `s.treatProb ≤ 2 / (n - 1)`. -/
theorem treatProb_le_two_div_of_rankEnergy_depth {n d : ℕ} (hn : 24 ≤ n) (hd3 : 3 ≤ d)
    (h2d : 2 * d ≤ n) (s : StepList n) (hgp : s.IsGeneralPosition)
    (hdepth : s.HasClosedDepth d) (hndepth : ¬ s.HasClosedDepth (d - 1))
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (hcond : 80 * (n : ℝ) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
      (((d / 2) * (d - d / 2 - 1) : ℕ) : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  by_contra hgt
  push Not at hgt
  have hlt := sum_min_negRank_lt_of_gt_two_div hn hd3 h2d hgp hdepth hup hdown hgt
  have hge : (((d / 2) * (d - d / 2 - 1) : ℕ) : ℝ) ≤
      ∑ p ∈ posIndices n d, (min (negLeft s d p).card (negRight s d p).card : ℝ) := by
    have hnat := sum_min_negRank_ge (by omega) (by omega) h2d s hgp hndepth hup hdown
    exact_mod_cast hnat
  linarith

end PosStepRankSpread

end Rwd
