/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.RangeRetaining
public import Rwd.TwoThirds.AngularAlternative

/-!
# Positive-Step Rank-Energy Triple Bound

For any general-position step list `s : StepList n` (`n ≥ 4`, `d ≤ n`) with positive `x`-steps on
`posIndices n d = {i | i.val < d}` and negative `x`-steps on `negIndices n d = {i | d ≤ i.val}`,
each positive-`x` step `p` splits the `n - d` negative-`x` steps into:
- `negLeft s d p = {u ∈ negIndices | det2 (s.steps p) (s.steps u) < 0}`,
- `negRight s d p = {v ∈ negIndices | 0 < det2 (s.steps p) (s.steps v)}`.

Main results:
1. **`sum_negLeft_mul_negRight_le_strictEnclosingTripleCount`**:
   Every triple `{p, u, v}` with `p ∈ posIndices`, `u ∈ negLeft p`, `v ∈ negRight p` strictly
   encloses the origin (via the exact identity
   `x_p * det2 v u = (-x_u) * det2 p v + (-x_v) * (-det2 p u)`), and `(p, u, v) ↦ {p, u, v}` is
   injective, giving
   $$\sum_{p < d} |L(p)| \cdot (n - d - |L(p)|) \le s.\mathrm{strictEnclosingTripleCount}.$$
2. **`sum_min_negRank_lt_of_gt_two_div`**:
   Combining with `RangeRetaining.treatProb_le_two_div_of_strictEnclosingTriples`, any
   hypothetical general-position counterexample (`24 ≤ n`, `3 ≤ d`, `2 * d ≤ n`,
   `s.HasClosedDepth d`, `2 / (n - 1) < s.treatProb`) satisfies
   $$\sum_{p < d} \min\bigl(|L(p)|,\, n - d - |L(p)|\bigr)
     < 80 \cdot n \cdot \log\bigl(12 \cdot d \cdot (3 + \log(d \cdot (d - 1)))\bigr).$$
-/

@[expose] public section

namespace Rwd

namespace PosStepRankEnergy

open scoped BigOperators
open StepList

/-- Negative-`x` steps strictly clockwise of `s.steps p` (`det2 (s.steps p) (s.steps u) < 0`). -/
noncomputable def negLeft {n : ℕ} (s : StepList n) (d : ℕ) (p : Fin n) : Finset (Fin n) := by
  classical
  exact (negIndices n d).filter fun u => det2 (s.steps p) (s.steps u) < 0

/-- Negative-`x` steps strictly counterclockwise of `s.steps p`
(`0 < det2 (s.steps p) (s.steps v)`). -/
noncomputable def negRight {n : ℕ} (s : StepList n) (d : ℕ) (p : Fin n) : Finset (Fin n) := by
  classical
  exact (negIndices n d).filter fun v => 0 < det2 (s.steps p) (s.steps v)

/-- In general position (`n ≥ 4`), `negLeft s d p` and `negRight s d p` partition `negIndices n d`
for every `p ∈ posIndices n d`, so `(negLeft s d p).card + (negRight s d p).card = n - d`. -/
lemma card_negLeft_add_card_negRight {n d : ℕ} (hn : 4 ≤ n) (hdn : d ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) {p : Fin n} (hp : p ∈ posIndices n d) :
    (negLeft s d p).card + (negRight s d p).card = n - d := by
  classical
  have hdisj : Disjoint (negLeft s d p) (negRight s d p) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [negLeft, negRight, Finset.mem_filter] at hu1 hu2
    linarith
  have hunion : negLeft s d p ∪ negRight s d p = negIndices n d := by
    ext u
    simp only [Finset.mem_union, negLeft, negRight, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      have hp_lt : p.val < d := (Finset.mem_filter.mp hp).2
      have hu_ge : d ≤ u.val := (Finset.mem_filter.mp hu).2
      have hpu : p ≠ u := fun h => by rw [h] at hp_lt; omega
      have hne_univ : ({p} : Finset (Fin n)) ∪ {u} ≠ Finset.univ := by
        intro heq
        have h1 : (({p} : Finset (Fin n)) ∪ {u}).card ≤ 2 :=
          (Finset.card_union_le _ _).trans (by simp)
        rw [heq, Finset.card_univ, Fintype.card_fin] at h1
        omega
      have hdet : det2 (s.steps p) (s.steps u) ≠ 0 := by
        have h := hgp.2 {p} {u} (Finset.disjoint_singleton.mpr hpu)
          (Finset.singleton_nonempty p) (Finset.singleton_nonempty u) hne_univ
        simpa only [Finset.sum_singleton] using h
      rcases lt_or_gt_of_ne hdet with hlt | hgt
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr ⟨hu, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_negIndices hdn]

/-- **Positive-Step Rank-Energy Strict-Triple Lower Bound**:
$$\sum_{p \in \mathrm{posIndices}\,n\,d} |L(p)| \cdot |R(p)|
  \le s.\mathrm{strictEnclosingTripleCount}.$$ -/
theorem sum_negLeft_mul_negRight_le_strictEnclosingTripleCount {n d : ℕ}
    (s : StepList n)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    ∑ p ∈ posIndices n d, (negLeft s d p).card * (negRight s d p).card ≤
      s.strictEnclosingTripleCount := by
  classical
  let S : Finset (Σ _ : Fin n, Fin n × Fin n) :=
    (posIndices n d).sigma fun p => negLeft s d p ×ˢ negRight s d p
  have hScard : S.card =
      ∑ p ∈ posIndices n d, (negLeft s d p).card * (negRight s d p).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ => Finset.card_product _ _
  rw [← hScard]
  unfold StepList.strictEnclosingTripleCount
  let f : (Σ _ : Fin n, Fin n × Fin n) → Finset (Fin n) := fun x => {x.1, x.2.1, x.2.2}
  have hinj : Set.InjOn f ↑S := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_product, posIndices,
      negLeft, negRight, negIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨hp1, ⟨hu1_ge, hu1_lt⟩, ⟨hv1_ge, hv1_gt⟩⟩ := hx₁
    obtain ⟨hp2, ⟨hu2_ge, hu2_lt⟩, ⟨hv2_ge, hv2_gt⟩⟩ := hx₂
    have hmem_p : x₁.1 ∈ f x₂ := heq ▸ Finset.mem_insert_self _ _
    have hp_eq : x₁.1 = x₂.1 := by
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem_p
      rcases hmem_p with h | h | h
      · exact h
      · exfalso; rw [h] at hp1; omega
      · exfalso; rw [h] at hp1; omega
    have hmem_u : x₁.2.1 ∈ f x₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hu_eq : x₁.2.1 = x₂.2.1 := by
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem_u
      rcases hmem_u with h | h | h
      · exfalso; rw [h] at hu1_ge; omega
      · exact h
      · exfalso; rw [h, hp_eq] at hu1_lt; linarith
    have hmem_v : x₁.2.2 ∈ f x₂ :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hv_eq : x₁.2.2 = x₂.2.2 := by
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem_v
      rcases hmem_v with h | h | h
      · exfalso; rw [h] at hv1_ge; omega
      · exfalso; rw [h, hp_eq] at hv1_gt; linarith
      · exact h
    rcases x₁ with ⟨p₁, u₁, v₁⟩
    rcases x₂ with ⟨p₂, u₂, v₂⟩
    dsimp only at hp_eq hu_eq hv_eq
    subst hp_eq; subst hu_eq; subst hv_eq; rfl
  let T : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter s.IsStrictEnclosingTriple
  have hmaps : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    simp only [S, Finset.mem_sigma, Finset.mem_product, posIndices, negLeft, negRight,
      negIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hp, ⟨hu_ge, hu_lt⟩, ⟨hv_ge, hv_gt⟩⟩ := hx
    have hpu : x.1 ≠ x.2.1 := fun h => by rw [h] at hp; omega
    have hpv : x.1 ≠ x.2.2 := fun h => by rw [h] at hp; omega
    have huv : x.2.1 ≠ x.2.2 := fun h => by rw [h] at hu_lt; linarith
    have hcard3 : (f x).card = 3 := by
      dsimp only [f]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [huv]
      · simp [hpu, hpv]
    have hxp : 0 < (s.steps x.1).1 := hup x.1 hp
    have hxu : (s.steps x.2.1).1 < 0 := hdown x.2.1 hu_ge
    have hxv : (s.steps x.2.2).1 < 0 := hdown x.2.2 hv_ge
    have hvu : 0 < det2 (s.steps x.2.2) (s.steps x.2.1) := by
      have hid : (s.steps x.1).1 * det2 (s.steps x.2.2) (s.steps x.2.1) =
          (-(s.steps x.2.1).1) * det2 (s.steps x.1) (s.steps x.2.2) +
          (-(s.steps x.2.2).1) * (-det2 (s.steps x.1) (s.steps x.2.1)) := by
        simp only [det2]; ring
      nlinarith
    have hup_det : 0 < det2 (s.steps x.2.1) (s.steps x.1) := by
      have hskew : det2 (s.steps x.2.1) (s.steps x.1) = -det2 (s.steps x.1) (s.steps x.2.1) := by
        simp only [det2]; ring
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩,
      hcard3, x.1, by simp [f], x.2.2, by simp [f], x.2.1, by simp [f],
      hv_gt, hvu, hup_det⟩
  have hsub : S.image f ⊆ T := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact hmaps x hx
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- **Total Positive-Step Boundary-Distance Bound for Hypothetical Counterexamples**:
For any general-position `s : StepList n` with `24 ≤ n`, `3 ≤ d`, `2 * d ≤ n`,
`s.HasClosedDepth d`, positive `x` on `< d`, negative `x` on `≥ d`, and `2 / (n - 1) < s.treatProb`:
$$\sum_{p \in \mathrm{posIndices}\,n\,d} \min\bigl(|L(p)|,\, |R(p)|\bigr)
  < 80 \cdot n \cdot \log\bigl(12 \cdot d \cdot (3 + \log(d \cdot (d - 1)))\bigr).$$ -/
theorem sum_min_negRank_lt_of_gt_two_div {n d : ℕ} (hn : 24 ≤ n) (hd3 : 3 ≤ d)
    (h2d : 2 * d ≤ n) {s : StepList n} (hgp : s.IsGeneralPosition)
    (hdepth : s.HasClosedDepth d)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (hgt : 2 / ((n : ℝ) - 1) < s.treatProb) :
    (∑ p ∈ posIndices n d, (min (negLeft s d p).card (negRight s d p).card : ℝ)) <
      80 * (n : ℝ) * Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
  have hB_lt :
      (s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) <
        20 * Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hgt (s.treatProb_le_two_div_of_strictEnclosingTriples hn hd3 hdepth hge)
  have hn_R : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
  have hB_lt_mul :
      (s.strictEnclosingTripleCount : ℝ) <
        20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
          Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
    rw [div_lt_iff₀ hden_pos] at hB_lt
    linarith
  have hsum_le_B :
      ∑ p ∈ posIndices n d, ((negLeft s d p).card : ℝ) * ((negRight s d p).card : ℝ) ≤
        (s.strictEnclosingTripleCount : ℝ) := by
    have hnat := sum_negLeft_mul_negRight_le_strictEnclosingTripleCount s hup hdown
    exact_mod_cast hnat
  have hterm_ge : ∀ p ∈ posIndices n d,
      ((n : ℝ) / 4) * (min (negLeft s d p).card (negRight s d p).card : ℝ) ≤
        ((negLeft s d p).card : ℝ) * ((negRight s d p).card : ℝ) := by
    intro p hp
    have hadd := card_negLeft_add_card_negRight (by omega) (by omega) s hgp hp
    have hmax_ge : n ≤ 4 * max (negLeft s d p).card (negRight s d p).card := by omega
    have hmax_R : (n : ℝ) ≤ 4 * (max (negLeft s d p).card (negRight s d p).card : ℝ) := by
      exact_mod_cast hmax_ge
    have hprod_eq :
        (min (negLeft s d p).card (negRight s d p).card : ℝ) *
          (max (negLeft s d p).card (negRight s d p).card : ℝ) =
        ((negLeft s d p).card : ℝ) * ((negRight s d p).card : ℝ) := by
      have hnat : min (negLeft s d p).card (negRight s d p).card *
          max (negLeft s d p).card (negRight s d p).card =
          (negLeft s d p).card * (negRight s d p).card :=
        min_mul_max _ _
      exact_mod_cast hnat
    have hmin_nn : (0 : ℝ) ≤ (min (negLeft s d p).card (negRight s d p).card : ℝ) :=
      by positivity
    nlinarith
  have hsum_min_le :
      ((n : ℝ) / 4) *
        (∑ p ∈ posIndices n d, (min (negLeft s d p).card (negRight s d p).card : ℝ)) ≤
      (s.strictEnclosingTripleCount : ℝ) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm_ge).trans hsum_le_B
  have hnum_le : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlog_nn : 0 ≤ Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
    have hd_R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hinner : 0 ≤ Real.log ((d : ℝ) * ((d : ℝ) - 1)) := Real.log_nonneg (by nlinarith)
    exact Real.log_nonneg (by nlinarith)
  have hrhs_le :
      20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
      ((n : ℝ) / 4) *
        (80 * (n : ℝ) * Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))))) := by
    have h20 : 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ 20 * (n : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h20 hlog_nn
    linarith
  have hlt :
      ((n : ℝ) / 4) *
        (∑ p ∈ posIndices n d, (min (negLeft s d p).card (negRight s d p).card : ℝ)) <
      ((n : ℝ) / 4) *
        (80 * (n : ℝ) * Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1)))))) :=
    lt_of_le_of_lt hsum_min_le (lt_of_lt_of_le hB_lt_mul hrhs_le)
  exact lt_of_mul_lt_mul_left hlt (by linarith)

end PosStepRankEnergy

end Rwd
