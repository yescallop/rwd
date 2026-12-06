/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ConicalTail.PosStepRankEnergy

/-!
# Exact Positive/Negative Decomposition of `strictEnclosingTripleCount`

For ANY step list `s : StepList n` separated by `x = 0` (`x > 0` on `posIndices n d`, `x < 0` on
`negIndices n d` — no general-position assumption needed!), defines for each `u ∈ negIndices n d`:
- `posLeft s d u = {p ∈ posIndices n d | det2 (s.steps p) (s.steps u) < 0}`,
- `posRight s d u = {p ∈ posIndices n d | 0 < det2 (s.steps p) (s.steps u)}`,

and establishes the **exact** combinatorial identity:

1. **`strictEnclosingTripleCount_eq_pos_add_neg`**:
   $$s.\mathrm{strictEnclosingTripleCount}
     = \sum_{p \in \mathrm{posIndices}\,n\,d} |\mathrm{negLeft}(p)| \cdot |\mathrm{negRight}(p)|
     + \sum_{u \in \mathrm{negIndices}\,n\,d} |\mathrm{posLeft}(u)| \cdot |\mathrm{posRight}(u)|.$$
2. **`card_posLeft_add_card_posRight`**: In general position (`n ≥ 4`),
   `|\mathrm{posLeft}(u)| + |\mathrm{posRight}(u)| = d` for every `u ∈ negIndices n d`.
3. **`treatProb_le_two_div_of_posNegEnergy`**: Direct `2 / (n - 1)` closure whenever the exact sum
   of the two rank energies is at least `20 * (n - 1) * (n - 2) * log (12 * F(d))`.
4. **`sum_min_posRank_lt_of_gt_two_div`**: For any general-position hypothetical counterexample
   (`24 ≤ n`, `3 ≤ d`, `d ≤ n`, `s.HasClosedDepth d`, `2 / (n - 1) < s.treatProb`),
   $$\sum_{u \in \mathrm{negIndices}\,n\,d} \min(|L^+(u)|, |R^+(u)|)
     < \frac{40 (n - 1)(n - 2)}{d} \cdot \log\bigl(12 d (3 + \log(d(d - 1)))\bigr).$$
-/

@[expose] public section

namespace Rwd

namespace StrictTripleExactDecomp

open scoped BigOperators
open StepList PosStepRankEnergy

/-- Positive-`x` steps with `det2 (s.steps p) (s.steps u) < 0`. -/
noncomputable def posLeft {n : ℕ} (s : StepList n) (d : ℕ) (u : Fin n) : Finset (Fin n) := by
  classical
  exact (posIndices n d).filter fun p => det2 (s.steps p) (s.steps u) < 0

/-- Positive-`x` steps with `0 < det2 (s.steps p) (s.steps u)`. -/
noncomputable def posRight {n : ℕ} (s : StepList n) (d : ℕ) (u : Fin n) : Finset (Fin n) := by
  classical
  exact (posIndices n d).filter fun p => 0 < det2 (s.steps p) (s.steps u)

/-- Exact 2D Cramer identity for the `x`-coordinate. -/
private lemma det2_cramer_fst (a b c : Plane) :
    det2 b c * a.1 + det2 c a * b.1 + det2 a b * c.1 = 0 := by
  simp only [det2]; ring

/-- In general position (`n ≥ 4`), `posLeft s d u` and `posRight s d u` partition
`posIndices n d`, so `(posLeft s d u).card + (posRight s d u).card = d`. -/
lemma card_posLeft_add_card_posRight {n d : ℕ} (hn : 4 ≤ n) (hdn : d ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition) {u : Fin n} (hu : u ∈ negIndices n d) :
    (posLeft s d u).card + (posRight s d u).card = d := by
  classical
  have hdisj : Disjoint (posLeft s d u) (posRight s d u) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [posLeft, posRight, Finset.mem_filter] at hp1 hp2; linarith
  have hunion : posLeft s d u ∪ posRight s d u = posIndices n d := by
    ext p
    simp only [Finset.mem_union, posLeft, posRight, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hp_lt : p.val < d := (Finset.mem_filter.mp hp).2
      have hu_ge : d ≤ u.val := (Finset.mem_filter.mp hu).2
      have hpu : p ≠ u := fun h => by rw [h] at hp_lt; omega
      have hne_univ : ({p} : Finset (Fin n)) ∪ {u} ≠ Finset.univ := by
        intro heq
        have h1 : (({p} : Finset (Fin n)) ∪ {u}).card ≤ 2 :=
          (Finset.card_union_le _ _).trans (by simp)
        rw [heq, Finset.card_univ, Fintype.card_fin] at h1; omega
      have hdet : det2 (s.steps p) (s.steps u) ≠ 0 := by
        simpa only [Finset.sum_singleton] using
          hgp.2 {p} {u} (Finset.disjoint_singleton.mpr hpu)
            (Finset.singleton_nonempty p) (Finset.singleton_nonempty u) hne_univ
      rcases lt_or_gt_of_ne hdet with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_posIndices hdn]

/-- **Exact Positive/Negative Decomposition of `strictEnclosingTripleCount`**:
For any `s : StepList n` with `x > 0` on `posIndices n d` and `x < 0` on `negIndices n d`:
$$s.\mathrm{strictEnclosingTripleCount}
  = \sum_{p \in \mathrm{posIndices}\,n\,d} |\mathrm{negLeft}(p)| \cdot |\mathrm{negRight}(p)|
  + \sum_{u \in \mathrm{negIndices}\,n\,d} |\mathrm{posLeft}(u)| \cdot |\mathrm{posRight}(u)|.$$ -/
theorem strictEnclosingTripleCount_eq_pos_add_neg {n d : ℕ} (s : StepList n)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0) :
    s.strictEnclosingTripleCount =
      (∑ p ∈ posIndices n d, (negLeft s d p).card * (negRight s d p).card) +
      (∑ u ∈ negIndices n d, (posLeft s d u).card * (posRight s d u).card) := by
  classical
  let SP : Finset (Σ _ : Fin n, Fin n × Fin n) :=
    (posIndices n d).sigma fun p => negLeft s d p ×ˢ negRight s d p
  let SN : Finset (Σ _ : Fin n, Fin n × Fin n) :=
    (negIndices n d).sigma fun u => posLeft s d u ×ˢ posRight s d u
  have hSP_card : SP.card = ∑ p ∈ posIndices n d, (negLeft s d p).card * (negRight s d p).card := by
    simp only [SP, Finset.card_sigma, Finset.card_product]
  have hSN_card : SN.card = ∑ u ∈ negIndices n d, (posLeft s d u).card * (posRight s d u).card := by
    simp only [SN, Finset.card_sigma, Finset.card_product]
  rw [← hSP_card, ← hSN_card, ← Finset.card_disjSum]
  unfold StepList.strictEnclosingTripleCount
  let f : (Σ _ : Fin n, Fin n × Fin n) ⊕ (Σ _ : Fin n, Fin n × Fin n) → Finset (Fin n)
    | Sum.inl ⟨p, (u, v)⟩ => {p, u, v}
    | Sum.inr ⟨u, (p, q)⟩ => {p, q, u}
  symm
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_disjSum.mp hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases a with ⟨p, ⟨u, v⟩⟩
      rcases Finset.mem_sigma.mp ha with ⟨hp, huv⟩
      rcases Finset.mem_product.mp huv with ⟨huL, hvR⟩
      dsimp only at hp huL hvR
      have hp_lt : p.val < d := (Finset.mem_filter.mp hp).2
      have huN : u ∈ negIndices n d := (Finset.mem_filter.mp huL).1
      have hvN : v ∈ negIndices n d := (Finset.mem_filter.mp hvR).1
      have hu_ge : d ≤ u.val := (Finset.mem_filter.mp huN).2
      have hv_ge : d ≤ v.val := (Finset.mem_filter.mp hvN).2
      have hpu_det : det2 (s.steps p) (s.steps u) < 0 := (Finset.mem_filter.mp huL).2
      have hpv_det : 0 < det2 (s.steps p) (s.steps v) := (Finset.mem_filter.mp hvR).2
      have hpu : p ≠ u := fun h => by rw [h] at hp_lt; omega
      have hpv : p ≠ v := fun h => by rw [h] at hp_lt; omega
      have huv_ne : u ≠ v := fun h => by rw [h] at hpu_det; linarith
      have hcard3 : ({p, u, v} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hpu, hpv]),
          Finset.card_insert_of_notMem (by simp [huv_ne]), Finset.card_singleton]
      have hvu_det : 0 < det2 (s.steps v) (s.steps u) := by
        have hid : (s.steps p).1 * det2 (s.steps v) (s.steps u) =
            (-(s.steps u).1) * det2 (s.steps p) (s.steps v) +
            (-(s.steps v).1) * (-det2 (s.steps p) (s.steps u)) := by
          simp only [det2]; ring
        have hxp : 0 < (s.steps p).1 := hup p hp_lt
        have hxu : (s.steps u).1 < 0 := hdown u hu_ge
        have hxv : (s.steps v).1 < 0 := hdown v hv_ge
        nlinarith
      have hup_det : 0 < det2 (s.steps u) (s.steps p) := by
        have : det2 (s.steps u) (s.steps p) = -det2 (s.steps p) (s.steps u) := by
          simp only [det2]; ring
        linarith
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩, hcard3,
          p, by simp [f], v, by simp [f], u, by simp [f], hpv_det, hvu_det, hup_det⟩
    · rcases b with ⟨u, ⟨p, q⟩⟩
      rcases Finset.mem_sigma.mp hb with ⟨hu, hpq⟩
      rcases Finset.mem_product.mp hpq with ⟨hpL, hqR⟩
      dsimp only at hu hpL hqR
      have hu_ge : d ≤ u.val := (Finset.mem_filter.mp hu).2
      have hpP : p ∈ posIndices n d := (Finset.mem_filter.mp hpL).1
      have hqP : q ∈ posIndices n d := (Finset.mem_filter.mp hqR).1
      have hp_lt : p.val < d := (Finset.mem_filter.mp hpP).2
      have hq_lt : q.val < d := (Finset.mem_filter.mp hqP).2
      have hpu_det : det2 (s.steps p) (s.steps u) < 0 := (Finset.mem_filter.mp hpL).2
      have hqu_det : 0 < det2 (s.steps q) (s.steps u) := (Finset.mem_filter.mp hqR).2
      have hpq_ne : p ≠ q := fun h => by rw [h] at hpu_det; linarith
      have hpu : p ≠ u := fun h => by rw [h] at hp_lt; omega
      have hqu : q ≠ u := fun h => by rw [h] at hq_lt; omega
      have hcard3 : ({p, q, u} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hpu]),
          Finset.card_insert_of_notMem (by simp [hqu]), Finset.card_singleton]
      have hpq_det : 0 < det2 (s.steps p) (s.steps q) := by
        have hid : (-(s.steps u).1) * det2 (s.steps p) (s.steps q) =
            (s.steps p).1 * det2 (s.steps q) (s.steps u) +
            (s.steps q).1 * (-det2 (s.steps p) (s.steps u)) := by
          simp only [det2]; ring
        have hxp : 0 < (s.steps p).1 := hup p hp_lt
        have hxq : 0 < (s.steps q).1 := hup q hq_lt
        have hxu : (s.steps u).1 < 0 := hdown u hu_ge
        nlinarith
      have hup_det : 0 < det2 (s.steps u) (s.steps p) := by
        have : det2 (s.steps u) (s.steps p) = -det2 (s.steps p) (s.steps u) := by
          simp only [det2]; ring
        linarith
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩, hcard3,
          p, by simp [f], q, by simp [f], u, by simp [f], hpq_det, hqu_det, hup_det⟩
  · intro x₁ hx₁ x₂ hx₂ hfx
    rcases Finset.mem_disjSum.mp hx₁ with ⟨⟨p₁, ⟨u₁, v₁⟩⟩, h1, rfl⟩ | ⟨⟨u₁, ⟨p₁, q₁⟩⟩, h1, rfl⟩ <;>
    rcases Finset.mem_disjSum.mp hx₂ with ⟨⟨p₂, ⟨u₂, v₂⟩⟩, h2, rfl⟩ | ⟨⟨u₂, ⟨p₂, q₂⟩⟩, h2, rfl⟩
    · -- Both in SP (1 pos, 2 neg)
      dsimp only [f] at hfx
      rcases Finset.mem_sigma.mp h1 with ⟨hp1, huv1⟩
      rcases Finset.mem_product.mp huv1 with ⟨hu1, hv1⟩
      rcases Finset.mem_sigma.mp h2 with ⟨hp2, huv2⟩
      rcases Finset.mem_product.mp huv2 with ⟨hu2, hv2⟩
      dsimp only at hp1 hu1 hv1 hp2 hu2 hv2
      have hp1_lt := (Finset.mem_filter.mp hp1).2
      have hp2_lt := (Finset.mem_filter.mp hp2).2
      have hu1_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2
      have hv1_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2
      have hu2_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2
      have hv2_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2
      have hp_eq : p₁ = p₂ := by
        have hmem : p₁ ∈ ({p₂, u₂, v₂} : Finset (Fin n)) := hfx ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · rfl
        · omega
        · omega
      subst hp_eq
      have hu1_det := (Finset.mem_filter.mp hu1).2
      have hv1_det := (Finset.mem_filter.mp hv1).2
      have hu2_det := (Finset.mem_filter.mp hu2).2
      have hv2_det := (Finset.mem_filter.mp hv2).2
      have hu_eq : u₁ = u₂ := by
        have hmem : u₁ ∈ ({p₁, u₂, v₂} : Finset (Fin n)) := hfx ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · omega
        · rfl
        · linarith
      have hv_eq : v₁ = v₂ := by
        have hmem : v₁ ∈ ({p₁, u₂, v₂} : Finset (Fin n)) := hfx ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · omega
        · linarith
        · rfl
      subst hu_eq; subst hv_eq; rfl
    · -- SP vs SN: impossible (1 pos vs 2 pos)
      exfalso
      dsimp only [f] at hfx
      rcases Finset.mem_sigma.mp h1 with ⟨hp1, huv1⟩
      rcases Finset.mem_product.mp huv1 with ⟨hu1, hv1⟩
      rcases Finset.mem_sigma.mp h2 with ⟨hu2, hpq2⟩
      rcases Finset.mem_product.mp hpq2 with ⟨hp2, hq2⟩
      dsimp only at hp1 hu1 hv1 hu2 hp2 hq2
      have hp1_lt := (Finset.mem_filter.mp hp1).2
      have hu1_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2
      have hv1_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2
      have hp2_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
      have hq2_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
      have hp2_in : p₂ ∈ ({p₁, u₁, v₁} : Finset (Fin n)) := hfx.symm ▸ by simp
      have hq2_in : q₂ ∈ ({p₁, u₁, v₁} : Finset (Fin n)) := hfx.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_in hq2_in
      have hp_eq : p₂ = p₁ := by rcases hp2_in with rfl | rfl | rfl <;> first | rfl | omega
      have hq_eq : q₂ = p₁ := by rcases hq2_in with rfl | rfl | rfl <;> first | rfl | omega
      have hdet1 := (Finset.mem_filter.mp hp2).2
      have hdet2 := (Finset.mem_filter.mp hq2).2
      rw [hp_eq] at hdet1; rw [hq_eq] at hdet2; linarith
    · -- SN vs SP: impossible (2 pos vs 1 pos)
      exfalso
      dsimp only [f] at hfx
      rcases Finset.mem_sigma.mp h1 with ⟨hu1, hpq1⟩
      rcases Finset.mem_product.mp hpq1 with ⟨hp1, hq1⟩
      rcases Finset.mem_sigma.mp h2 with ⟨hp2, huv2⟩
      rcases Finset.mem_product.mp huv2 with ⟨hu2, hv2⟩
      dsimp only at hu1 hp1 hq1 hp2 hu2 hv2
      have hp2_lt := (Finset.mem_filter.mp hp2).2
      have hu2_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2
      have hv2_ge := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2
      have hp1_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have hq1_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
      have hp1_in : p₁ ∈ ({p₂, u₂, v₂} : Finset (Fin n)) := hfx ▸ by simp
      have hq1_in : q₁ ∈ ({p₂, u₂, v₂} : Finset (Fin n)) := hfx ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_in hq1_in
      have hp_eq : p₁ = p₂ := by rcases hp1_in with rfl | rfl | rfl <;> first | rfl | omega
      have hq_eq : q₁ = p₂ := by rcases hq1_in with rfl | rfl | rfl <;> first | rfl | omega
      have hdet1 := (Finset.mem_filter.mp hp1).2
      have hdet2 := (Finset.mem_filter.mp hq1).2
      rw [hp_eq] at hdet1; rw [hq_eq] at hdet2; linarith
    · -- Both in SN (2 pos, 1 neg)
      dsimp only [f] at hfx
      rcases Finset.mem_sigma.mp h1 with ⟨hu1, hpq1⟩
      rcases Finset.mem_product.mp hpq1 with ⟨hp1, hq1⟩
      rcases Finset.mem_sigma.mp h2 with ⟨hu2, hpq2⟩
      rcases Finset.mem_product.mp hpq2 with ⟨hp2, hq2⟩
      dsimp only at hu1 hp1 hq1 hu2 hp2 hq2
      have hu1_ge := (Finset.mem_filter.mp hu1).2
      have hu2_ge := (Finset.mem_filter.mp hu2).2
      have hp1_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have hq1_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
      have hp2_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
      have hq2_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
      have hu_eq : u₁ = u₂ := by
        have hmem : u₁ ∈ ({p₂, q₂, u₂} : Finset (Fin n)) := hfx ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · omega
        · omega
        · rfl
      subst hu_eq
      have hp1_det := (Finset.mem_filter.mp hp1).2
      have hq1_det := (Finset.mem_filter.mp hq1).2
      have hp2_det := (Finset.mem_filter.mp hp2).2
      have hq2_det := (Finset.mem_filter.mp hq2).2
      have hp_eq : p₁ = p₂ := by
        have hmem : p₁ ∈ ({p₂, q₂, u₁} : Finset (Fin n)) := hfx ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · rfl
        · linarith
        · omega
      have hq_eq : q₁ = q₂ := by
        have hmem : q₁ ∈ ({p₂, q₂, u₁} : Finset (Fin n)) := hfx ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · linarith
        · rfl
        · omega
      subst hp_eq; subst hq_eq; rfl
  · -- Surjectivity onto strict origin-enclosing triples
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨_, hcard3, a, haT, b, hbT, c, hcT, hab, hbc, hca⟩
    have hab_ne : a ≠ b := fun h => by rw [h] at hab; simp only [det2] at hab; linarith
    have hbc_ne : b ≠ c := fun h => by rw [h] at hbc; simp only [det2] at hbc; linarith
    have hca_ne : c ≠ a := fun h => by rw [h] at hca; simp only [det2] at hca; linarith
    have hT_eq : T = {a, b, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcard3, Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]),
          Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
    have hdet_anti : ∀ x y : Fin n, det2 (s.steps x) (s.steps y) = -det2 (s.steps y) (s.steps x) :=
      fun x y => by simp only [det2]; ring
    have mkSP : ∀ (p v u : Fin n), p.val < d → d ≤ v.val → d ≤ u.val →
        0 < det2 (s.steps p) (s.steps v) → 0 < det2 (s.steps u) (s.steps p) →
        T = {p, u, v} →
        ∃ x, ∃ (_ : x ∈ SP.disjSum SN), f x = T := by
      intro p v u hp hv hu hpv hup' hTeq
      have hmem : (⟨p, (u, v)⟩ : Σ _ : Fin n, Fin n × Fin n) ∈ SP := by
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ?_⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            by rw [hdet_anti p u]; linarith⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hpv⟩
      exact ⟨Sum.inl ⟨p, (u, v)⟩, Finset.inl_mem_disjSum.mpr hmem, hTeq.symm⟩
    have mkSN : ∀ (p q u : Fin n), p.val < d → q.val < d → d ≤ u.val →
        0 < det2 (s.steps q) (s.steps u) → 0 < det2 (s.steps u) (s.steps p) →
        T = {p, q, u} →
        ∃ x, ∃ (_ : x ∈ SP.disjSum SN), f x = T := by
      intro p q u hp hq hu hqu hup' hTeq
      have hmem : (⟨u, (p, q)⟩ : Σ _ : Fin n, Fin n × Fin n) ∈ SN := by
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
            by rw [hdet_anti p u]; linarith⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, hqu⟩
      exact ⟨Sum.inr ⟨u, (p, q)⟩, Finset.inr_mem_disjSum.mpr hmem, hTeq.symm⟩
    by_cases ha : a.val < d <;> by_cases hb : b.val < d <;> by_cases hc : c.val < d
    · exfalso
      have h0 := det2_cramer_fst (s.steps a) (s.steps b) (s.steps c)
      have := hup a ha; have := hup b hb; have := hup c hc
      nlinarith
    · exact mkSN a b c ha hb (by omega) hbc hca hT_eq
    · exact mkSN c a b hc ha (by omega) hab hbc (by rw [hT_eq]; ext x; simp; tauto)
    · exact mkSP a b c ha (by omega) (by omega) hab hca (by rw [hT_eq]; ext x; simp; tauto)
    · exact mkSN b c a hb hc (by omega) hca hab (by rw [hT_eq]; ext x; simp; tauto)
    · exact mkSP b c a hb (by omega) (by omega) hbc hab (by rw [hT_eq]; ext x; simp; tauto)
    · exact mkSP c a b hc (by omega) (by omega) hca hbc (by rw [hT_eq]; ext x; simp; tauto)
    · exfalso
      have h0 := det2_cramer_fst (s.steps a) (s.steps b) (s.steps c)
      have := hdown a (by omega); have := hdown b (by omega); have := hdown c (by omega)
      nlinarith

/-- **Direct `2 / (n - 1)` Closure via Exact Positive+Negative Rank Energy**. -/
theorem treatProb_le_two_div_of_posNegEnergy {n d : ℕ} (hn : 24 ≤ n) (hd3 : 3 ≤ d)
    (s : StepList n)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (hd : s.HasClosedDepth d)
    (henergy : 20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
      (((∑ p ∈ posIndices n d, (negLeft s d p).card * (negRight s d p).card) +
        (∑ u ∈ negIndices n d, (posLeft s d u).card * (posRight s d u).card) : ℕ) : ℝ)) :
    s.treatProb ≤ 2 / ((n : ℝ) - 1) := by
  have heq := strictEnclosingTripleCount_eq_pos_add_neg s hup hdown
  have hden : (0 : ℝ) < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hdiv : 20 * Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
      (s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    rw [heq, le_div_iff₀ hden]; linarith
  exact s.treatProb_le_two_div_of_strictEnclosingTriples hn hd3 hd hdiv

/-- **Negative-Step Minimum Positive-Rank Bound for Hypothetical Counterexamples**:
For any general-position hypothetical counterexample (`24 ≤ n`, `3 ≤ d`, `d ≤ n`,
`s.HasClosedDepth d`, `2 / (n - 1) < s.treatProb`):
$$\sum_{u \in \mathrm{negIndices}\,n\,d} \min(|L^+(u)|, |R^+(u)|)
  < \frac{40 (n - 1)(n - 2)}{d} \cdot \log\bigl(12 d (3 + \log(d(d - 1)))\bigr).$$ -/
theorem sum_min_posRank_lt_of_gt_two_div {n d : ℕ} (hn : 24 ≤ n) (hd3 : 3 ≤ d) (hdn : d ≤ n)
    (s : StepList n) (hgp : s.IsGeneralPosition)
    (hup : ∀ i : Fin n, i.val < d → 0 < (s.steps i).1)
    (hdown : ∀ i : Fin n, d ≤ i.val → (s.steps i).1 < 0)
    (hd : s.HasClosedDepth d)
    (hgt : 2 / ((n : ℝ) - 1) < s.treatProb) :
    ((∑ u ∈ negIndices n d, min (posLeft s d u).card (posRight s d u).card : ℕ) : ℝ) <
      (40 * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (d : ℝ)) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
  have heq := strictEnclosingTripleCount_eq_pos_add_neg s hup hdown
  have hB_lt : (s.strictEnclosingTripleCount : ℝ) <
      20 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by
    by_contra hle; push Not at hle
    have hden : (0 : ℝ) < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hdiv : 20 * Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) ≤
        (s.strictEnclosingTripleCount : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      rw [le_div_iff₀ hden]; linarith
    exact not_le_of_gt hgt (s.treatProb_le_two_div_of_strictEnclosingTriples hn hd3 hd hdiv)
  have hsum_le : d * (∑ u ∈ negIndices n d, min (posLeft s d u).card (posRight s d u).card) ≤
      2 * (∑ u ∈ negIndices n d, (posLeft s d u).card * (posRight s d u).card) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hadd := card_posLeft_add_card_posRight (by omega) hdn s hgp hu
    rcases le_total (posLeft s d u).card (posRight s d u).card with hle | hle
    · rw [min_eq_left hle]
      have h2 : d ≤ 2 * (posRight s d u).card := by omega
      calc d * (posLeft s d u).card ≤ (2 * (posRight s d u).card) * (posLeft s d u).card :=
            Nat.mul_le_mul_right _ h2
        _ = 2 * ((posLeft s d u).card * (posRight s d u).card) := by ring
    · rw [min_eq_right hle]
      have h2 : d ≤ 2 * (posLeft s d u).card := by omega
      calc d * (posRight s d u).card ≤ (2 * (posLeft s d u).card) * (posRight s d u).card :=
            Nat.mul_le_mul_right _ h2
        _ = 2 * ((posLeft s d u).card * (posRight s d u).card) := by ring
  have hsum_B : d * (∑ u ∈ negIndices n d, min (posLeft s d u).card (posRight s d u).card) ≤
      2 * s.strictEnclosingTripleCount := by
    rw [heq]; omega
  have hR : (d : ℝ) *
      ((∑ u ∈ negIndices n d, min (posLeft s d u).card (posRight s d u).card : ℕ) : ℝ) ≤
      2 * (s.strictEnclosingTripleCount : ℝ) := by exact_mod_cast hsum_B
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hprod_lt : (d : ℝ) *
      ((∑ u ∈ negIndices n d, min (posLeft s d u).card (posRight s d u).card : ℕ) : ℝ) <
      40 * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        Real.log (12 * ((d : ℝ) * (3 + Real.log ((d : ℝ) * ((d : ℝ) - 1))))) := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hd_pos]
  linarith

end StrictTripleExactDecomp

end Rwd
